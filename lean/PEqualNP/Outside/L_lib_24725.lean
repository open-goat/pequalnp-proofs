import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24725

open PEqualNP.UniformTemplate

lemma adj_irrefl (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [h1, h2, Nat.min_comm, Nat.max_comm]

def pack4 (n x1 x2 x3 x4 : ℕ) : ℕ :=
  x1 + n * (x2 + n * (x3 + n * x4))

lemma pack4_lt {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) (h4 : x4 < n) :
    pack4 n x1 x2 x3 x4 < n ^ 4 := by
  unfold pack4
  have hn : 1 ≤ n := by omega
  have ha : x3 + n * x4 < n * n := by nlinarith
  have hb : x2 + n * (x3 + n * x4) < n * (n * n) := by nlinarith
  have hc : x1 + n * (x2 + n * (x3 + n * x4)) < n * (n * (n * n)) := by nlinarith
  have hpow : n ^ 4 = n * (n * (n * n)) := by ring
  omega

lemma dig_pack4_1 {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) :
    dig n (pack4 n x1 x2 x3 x4) 1 = x1 := by
  unfold dig pack4
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

lemma dig_pack4_2 {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) (h2 : x2 < n) :
    dig n (pack4 n x1 x2 x3 x4) 2 = x2 := by
  unfold dig pack4
  have hn : 0 < n := by omega
  have hd : (x1 + n * (x2 + n * (x3 + n * x4))) / n = x2 + n * (x3 + n * x4) := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add]
  simp [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

lemma dig_pack4_3 {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) :
    dig n (pack4 n x1 x2 x3 x4) 3 = x3 := by
  unfold dig pack4
  have hn : 0 < n := by omega
  have hpow : n ^ (3 - 1) = n * n := by simp [pow_two]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hd1 : (x1 + n * (x2 + n * (x3 + n * x4))) / n = x2 + n * (x3 + n * x4) := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add]
  rw [hd1]
  have hd2 : (x2 + n * (x3 + n * x4)) / n = x3 + n * x4 := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, Nat.zero_add]
  rw [hd2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]

lemma dig_pack4_4 {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) (h4 : x4 < n) :
    dig n (pack4 n x1 x2 x3 x4) 4 = x4 := by
  unfold dig pack4
  have hn : 0 < n := by omega
  have hpow : n ^ (4 - 1) = n * n * n := by ring
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hd1 : (x1 + n * (x2 + n * (x3 + n * x4))) / n = x2 + n * (x3 + n * x4) := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add]
  rw [hd1]
  have hd2 : (x2 + n * (x3 + n * x4)) / n = x3 + n * x4 := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, Nat.zero_add]
  rw [hd2]
  have hd3 : (x3 + n * x4) / n = x4 := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h3, Nat.zero_add]
  rw [hd3, Nat.mod_eq_of_lt h4]

lemma pack4_dig {n t : ℕ} (hn : 1 ≤ n) (ht : t < n ^ 4) :
    pack4 n (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) = t := by
  unfold pack4 dig
  have h0 : 0 < n := by omega
  have h2 : n ^ (2 - 1) = n := by simp
  have h3 : n ^ (3 - 1) = n * n := by simp [pow_two]
  have h4 : n ^ (4 - 1) = n * n * n := by ring
  simp only [Nat.sub_self, pow_zero, Nat.div_one, h2, h3, h4]
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hlt : t / n / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow4 : n ^ 4 = n * (n * n * n) := by ring
    nlinarith
  rw [Nat.mod_eq_of_lt hlt]
  have e3 : (t / n / n) % n + n * (t / n / n / n) = t / n / n := Nat.mod_add_div _ _
  rw [e3]
  have e2 : (t / n) % n + n * (t / n / n) = t / n := Nat.mod_add_div _ _
  rw [e2]
  exact Nat.mod_add_div t n

lemma dig_lt {n t a : ℕ} (hn : 1 ≤ n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ (by omega)

lemma setDig_pack4_1 {n x1 x2 x3 x4 w : ℕ} (h1 : x1 < n) :
    setDig n (pack4 n x1 x2 x3 x4) 1 w = pack4 n w x2 x3 x4 := by
  unfold setDig
  rw [dig_pack4_1 h1]
  unfold pack4
  simp
  omega

lemma setDig_pack4_2 {n x1 x2 x3 x4 w : ℕ} (h1 : x1 < n) (h2 : x2 < n) :
    setDig n (pack4 n x1 x2 x3 x4) 2 w = pack4 n x1 w x3 x4 := by
  unfold setDig
  rw [dig_pack4_2 h1 h2]
  unfold pack4
  simp only [Nat.reduceSub, pow_one]
  have hsub : x1 + n * (x2 + n * (x3 + n * x4)) - x2 * n = x1 + n * (n * (x3 + n * x4)) := by
    have : x1 + n * (x2 + n * (x3 + n * x4)) = x1 + n * (n * (x3 + n * x4)) + x2 * n := by ring
    omega
  rw [hsub]
  ring

lemma setDig_pack4_3 {n x1 x2 x3 x4 w : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) :
    setDig n (pack4 n x1 x2 x3 x4) 3 w = pack4 n x1 x2 w x4 := by
  unfold setDig
  rw [dig_pack4_3 h1 h2 h3]
  unfold pack4
  have hsub : x1 + n * (x2 + n * (x3 + n * x4)) - x3 * n ^ (3 - 1) =
      x1 + n * (x2 + n * (n * x4)) := by
    have : x1 + n * (x2 + n * (x3 + n * x4)) =
        x1 + n * (x2 + n * (n * x4)) + x3 * n ^ (3 - 1) := by ring
    omega
  rw [hsub]
  ring

lemma setDig_pack4_4 {n x1 x2 x3 x4 w : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) (h4 : x4 < n) :
    setDig n (pack4 n x1 x2 x3 x4) 4 w = pack4 n x1 x2 x3 w := by
  unfold setDig
  rw [dig_pack4_4 h1 h2 h3 h4]
  unfold pack4
  have hsub : x1 + n * (x2 + n * (x3 + n * x4)) - x4 * n ^ (4 - 1) =
      x1 + n * (x2 + n * x3) := by
    have : x1 + n * (x2 + n * (x3 + n * x4)) =
        x1 + n * (x2 + n * x3) + x4 * n ^ (4 - 1) := by ring
    omega
  rw [hsub]
  ring

lemma testBit_fold_maskOf (l : List ℕ) (p : ℕ → Bool) (acc t : ℕ) :
    Nat.testBit (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc) t =
      (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases htx : t = x
      · subst htx; simp [hpx]
      · have hne : (x ≤ t && Nat.testBit 1 (t - x)) = false := by
          cases hle : decide (x ≤ t)
          · simp_all
          · have hlt : 0 < t - x := by
              have : x ≤ t := of_decide_eq_true hle
              omega
            have htb : Nat.testBit 1 (t - x) = false := by
              cases h : t - x with
              | zero => omega
              | succ k => simp [Nat.testBit_succ]
            simp [htb]
        simp [htx, hne]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases htx : t = x
      · subst htx; simp [hpxf]
      · simp [htx]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_fold_maskOf]
  simp [List.mem_range]

lemma testBit_two_pow_sub_one (N t : ℕ) :
    Nat.testBit (2 ^ N - 1) t = decide (t < N) := by
  induction N generalizing t with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [hpow]
    cases t with
    | zero => simp [Nat.testBit_zero]
    | succ s =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv, ih s]
      simp

lemma foldRound_length (n r m : ℕ) (prv acc : List ℕ) (rest : List Rule) :
    (rest.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).length =
      acc.length + rest.length := by
  induction rest generalizing acc with
  | nil => simp
  | cons rl rs ih =>
    simp only [List.foldl_cons, List.length_cons, List.length_nil, ih, List.length_append]
    omega

lemma foldRound_getD_lt (n r m : ℕ) (prv acc : List ℕ) (rest : List Rule) (j : ℕ)
    (hj : j < acc.length) :
    (rest.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).getD j 0 =
      acc.getD j 0 := by
  induction rest generalizing acc with
  | nil => rfl
  | cons rl rs ih =>
    simp only [List.foldl_cons]
    have hj' : j < (acc ++ [evalRule n r m prv acc rl]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [ih _ hj']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma getRel_round_eq (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (i : ℕ) (rl : Rule)
    (hi : 1 ≤ i) (hget : rules[i - 1]? = some rl) :
    ∃ pref : List ℕ,
      (∀ p, 1 ≤ p → p < i → getRel pref p = getRel (UniformTemplate.round n r m rules prv) p) ∧
      getRel (UniformTemplate.round n r m rules prv) i = evalRule n r m prv pref rl := by
  have hlt : i - 1 < rules.length := by
    by_contra h
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
  have hsplit : rules = rules.take (i - 1) ++ rl :: rules.drop i := by
    have h1 := List.take_append_drop (i - 1) rules
    have hdrop : rules.drop (i - 1) = rl :: rules.drop i := by
      have heq : rules[i - 1] = rl := by
        have := List.getElem?_eq_getElem hlt
        rw [hget] at this
        exact Option.some.inj this.symm
      have hd := List.drop_eq_getElem_cons hlt
      rw [heq, show i - 1 + 1 = i by omega] at hd
      exact hd
    rw [← hdrop]
    exact h1.symm
  let pref := (rules.take (i - 1)).foldl (fun cur r0 => cur ++ [evalRule n r m prv cur r0]) []
  have hplen : pref.length = i - 1 := by
    simp [pref, foldRound_length, List.length_take, Nat.min_eq_left (by omega : i - 1 ≤ rules.length)]
  refine ⟨pref, ?_, ?_⟩
  · intro p hp1 hpi
    unfold getRel UniformTemplate.round
    conv_rhs => rw [hsplit]
    rw [List.foldl_append]
    have hpl : p - 1 < pref.length := by omega
    exact (foldRound_getD_lt n r m prv pref (rl :: rules.drop i) (p - 1) hpl).symm
  · unfold getRel UniformTemplate.round
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    have hlt2 : i - 1 < (pref ++ [evalRule n r m prv pref rl]).length := by
      simp [hplen]
    rw [foldRound_getD_lt n r m prv (pref ++ [evalRule n r m prv pref rl]) (rules.drop i) (i - 1) hlt2]
    simp [List.getD_eq_getElem?_getD, hplen]

lemma iter_succ_right (n r m : ℕ) (rules : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m rules (k + 1) s = UniformTemplate.round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n r m rules s)

lemma evalRule_high_zero (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, ∀ t, n ^ r ≤ t → Nat.testBit x t = false)
    (hcur : ∀ x ∈ cur, ∀ t, n ^ r ≤ t → Nat.testBit x t = false) :
    ∀ t, n ^ r ≤ t → Nat.testBit (evalRule n r m prv cur rl) t = false := by
  intro t ht
  have hget : ∀ (l : List ℕ), (∀ x ∈ l, ∀ u, n ^ r ≤ u → Nat.testBit x u = false) →
      ∀ j, Nat.testBit (getRel l j) t = false := by
    intro l hl j
    unfold getRel
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j - 1]? with
    | none => simp
    | some v => exact hl v (List.mem_of_getElem? h) t ht
  cases rl with
  | E a b => simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | eq a b => simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | lt a b => simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | ex a i => simp [evalRule, testBit_maskOf, Nat.not_lt.mpr ht]
  | and i k => simp [evalRule, Nat.testBit_and, hget cur hcur i]
  | or i k => simp [evalRule, Nat.testBit_or, hget cur hcur i, hget cur hcur k]
  | not i => simp [evalRule, Nat.testBit_xor, Nat.not_lt.mpr ht, hget cur hcur i]
  | prev i => exact hget prv hprv i

lemma foldRound_high_zero (n r m : ℕ) (prv acc : List ℕ) (rest : List Rule)
    (hprv : ∀ x ∈ prv, ∀ t, n ^ r ≤ t → Nat.testBit x t = false)
    (hacc : ∀ x ∈ acc, ∀ t, n ^ r ≤ t → Nat.testBit x t = false) :
    ∀ x ∈ rest.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc,
      ∀ t, n ^ r ≤ t → Nat.testBit x t = false := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons rl rs ih =>
    apply ih
    intro x hx t ht
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hacc x hx t ht
    · exact evalRule_high_zero n r m prv acc rl hprv hacc t ht

lemma iter_high_zero (n r m : ℕ) (rules : List Rule) (k : ℕ) :
    ∀ x ∈ iter n r m rules k (rules.map fun _ => 0),
      ∀ t, n ^ r ≤ t → Nat.testBit x t = false := by
  induction k with
  | zero =>
    intro x hx t _
    simp only [iter, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩
    simp
  | succ k ih =>
    rw [iter_succ_right]
    apply foldRound_high_zero n r m _ [] rules ih
    intro x hx; simp at hx

def B (n m : ℕ) (rules : List Rule) (k i : ℕ) (x1 x2 x3 x4 : Fin n) : Prop :=
  Nat.testBit (getRel (iter n 4 m rules k (rules.map fun _ => 0)) i)
    (pack4 n x1.val x2.val x3.val x4.val) = true

lemma B_zero (n m : ℕ) (rules : List Rule) (i : ℕ) (x1 x2 x3 x4 : Fin n) :
    ¬ B n m rules 0 i x1 x2 x3 x4 := by
  unfold B iter getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (rules.map fun _ => 0)[i - 1]? with
  | none => simp
  | some v =>
    have hv : v = 0 := by
      have hm := List.mem_of_getElem? h
      simp only [List.mem_map] at hm
      rcases hm with ⟨_, _, rfl⟩
      rfl
    subst hv
    simp

lemma answer_iff_B (n m : ℕ) (rules : List Rule) (hn : 1 ≤ n) :
    answer n 4 m rules = true ↔
      ∀ x1 x2 x3 x4 : Fin n, B n m rules (rules.length * n ^ 4) rules.length x1 x2 x3 x4 := by
  unfold answer B
  simp only [beq_iff_eq]
  constructor
  · intro heq x1 x2 x3 x4
    rw [heq, testBit_two_pow_sub_one]
    exact decide_eq_true (pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt)
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 4
    · simp only [ht, decide_true]
      let x1 : Fin n := ⟨dig n t 1, dig_lt hn⟩
      let x2 : Fin n := ⟨dig n t 2, dig_lt hn⟩
      let x3 : Fin n := ⟨dig n t 3, dig_lt hn⟩
      let x4 : Fin n := ⟨dig n t 4, dig_lt hn⟩
      have h := hall x1 x2 x3 x4
      rwa [pack4_dig hn ht] at h
    · simp only [ht, decide_false]
      have hge : n ^ 4 ≤ t := Nat.le_of_not_lt ht
      have hhi := iter_high_zero n 4 m rules (rules.length * n ^ 4)
      unfold getRel
      rw [List.getD_eq_getElem?_getD]
      cases h : (iter n 4 m rules (rules.length * n ^ 4) (rules.map fun _ => 0))[rules.length - 1]? with
      | none => simp
      | some v => exact hhi v (List.mem_of_getElem? h) t hge

lemma wfAux_append (r d : ℕ) (ord : Bool) (j : ℕ) (a b : List Rule) :
    wfAux r d ord j (a ++ b) = (wfAux r d ord j a && wfAux r d ord (j + a.length) b) := by
  induction a generalizing j with
  | nil => simp [wfAux]
  | cons rl rs ih =>
    simp only [List.cons_append, wfAux, List.length_cons, ih]
    have hj : j + 1 + rs.length = j + (rs.length + 1) := by omega
    rw [hj, Bool.and_assoc]

lemma wfAux_getElem (r d : ℕ) (ord : Bool) (j : ℕ) (l : List Rule)
    (hwf : wfAux r d ord j l = true) (idx : ℕ) (rl : Rule) (hget : l[idx]? = some rl) :
    match rl with
    | .E a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
    | .eq a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
    | .lt a b => ord = true ∧ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
    | .and p q => 1 ≤ p ∧ p ≤ j + idx ∧ 1 ≤ q ∧ q ≤ j + idx
    | .or p q => 1 ≤ p ∧ p ≤ j + idx ∧ 1 ≤ q ∧ q ≤ j + idx
    | .not p => 1 ≤ p ∧ p ≤ j + idx
    | .ex a p => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ p ∧ p ≤ j + idx
    | .prev p => 1 ≤ p ∧ p ≤ d := by
  induction l generalizing j idx with
  | nil => simp at hget
  | cons r0 rs ih =>
    simp only [wfAux, Bool.and_eq_true] at hwf
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      cases r0 <;> simp_all
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      have h := ih (j + 1) hwf.2 idx' hget
      have hj : j + 1 + idx' = j + (idx' + 1) := by omega
      cases rl <;> simpa [hj] using h

def coord {n : ℕ} (x1 x2 x3 x4 : Fin n) : ℕ → ℕ
  | 1 => x1.val
  | 2 => x2.val
  | 3 => x3.val
  | _ => x4.val

lemma dig_pack4_coord {n : ℕ} (x1 x2 x3 x4 : Fin n) (a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    dig n (pack4 n x1.val x2.val x3.val x4.val) a = coord x1 x2 x3 x4 a := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact dig_pack4_1 x1.isLt
  · exact dig_pack4_2 x1.isLt x2.isLt
  · exact dig_pack4_3 x1.isLt x2.isLt x3.isLt
  · exact dig_pack4_4 x1.isLt x2.isLt x3.isLt x4.isLt

lemma B_E (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i a b : ℕ) (hget : rules[i]? = some (.E a b))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      adj m (coord x1 x2 x3 x4 a) (coord x1 x2 x3 x4 b) = true := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.E a b) hget
  obtain ⟨pref, _, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.E a b) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and]
  rw [dig_pack4_coord x1 x2 x3 x4 a hb.1 hb.2.1, dig_pack4_coord x1 x2 x3 x4 b hb.2.2.1 hb.2.2.2]

lemma B_eq (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i a b : ℕ) (hget : rules[i]? = some (.eq a b))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      coord x1 x2 x3 x4 a = coord x1 x2 x3 x4 b := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.eq a b) hget
  obtain ⟨pref, _, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.eq a b) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, beq_iff_eq]
  rw [dig_pack4_coord x1 x2 x3 x4 a hb.1 hb.2.1, dig_pack4_coord x1 x2 x3 x4 b hb.2.2.1 hb.2.2.2]

lemma B_lt (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i a b : ℕ) (hget : rules[i]? = some (.lt a b))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      coord x1 x2 x3 x4 a < coord x1 x2 x3 x4 b := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.lt a b) hget
  obtain ⟨pref, _, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.lt a b) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, decide_eq_true_eq]
  rw [dig_pack4_coord x1 x2 x3 x4 a hb.2.1 hb.2.2.1, dig_pack4_coord x1 x2 x3 x4 b hb.2.2.2.1 hb.2.2.2.2]

lemma B_and (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p q : ℕ) (hget : rules[i]? = some (.and p q))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      B n m rules (k + 1) p x1 x2 x3 x4 ∧ B n m rules (k + 1) q x1 x2 x3 x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.and p q) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.and p q) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, Nat.testBit_and, Bool.and_eq_true]
  rw [hpref p hb.1 (by omega), hpref q hb.2.2.1 (by omega)]

lemma B_or (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p q : ℕ) (hget : rules[i]? = some (.or p q))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      B n m rules (k + 1) p x1 x2 x3 x4 ∨ B n m rules (k + 1) q x1 x2 x3 x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.or p q) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.or p q) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, Nat.testBit_or, Bool.or_eq_true]
  rw [hpref p hb.1 (by omega), hpref q hb.2.2.1 (by omega)]

lemma B_not (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p : ℕ) (hget : rules[i]? = some (.not p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      ¬ B n m rules (k + 1) p x1 x2 x3 x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.not p) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.not p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, Nat.testBit_xor, testBit_two_pow_sub_one]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_xor, Bool.not_eq_true']
  rw [hpref p hb.1 (by omega)]
  cases Nat.testBit (getRel (UniformTemplate.round n 4 m rules (iter n 4 m rules k (List.map (fun x => 0) rules))) p) (pack4 n x1.val x2.val x3.val x4.val) <;> simp

lemma B_prev (rules : List Rule)
    (i p : ℕ) (hget : rules[i]? = some (.prev p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      B n m rules k p x1 x2 x3 x4 := by
  obtain ⟨pref, _, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.prev p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule]

lemma B_ex1 (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p : ℕ) (hget : rules[i]? = some (.ex 1 p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      ∃ w : Fin n, B n m rules (k + 1) p w x2 x3 x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.ex 1 p) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.ex 1 p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  rw [hpref p hb.2.2.1 (by omega)]
  constructor
  · rintro ⟨w, hw, htb⟩
    rw [setDig_pack4_1 x1.isLt] at htb
    exact ⟨⟨w, hw⟩, htb⟩
  · rintro ⟨w, htb⟩
    refine ⟨w.val, w.isLt, ?_⟩
    rw [setDig_pack4_1 x1.isLt]
    exact htb

lemma B_ex2 (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p : ℕ) (hget : rules[i]? = some (.ex 2 p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      ∃ w : Fin n, B n m rules (k + 1) p x1 w x3 x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.ex 2 p) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.ex 2 p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  rw [hpref p hb.2.2.1 (by omega)]
  constructor
  · rintro ⟨w, hw, htb⟩
    rw [setDig_pack4_2 x1.isLt x2.isLt] at htb
    exact ⟨⟨w, hw⟩, htb⟩
  · rintro ⟨w, htb⟩
    refine ⟨w.val, w.isLt, ?_⟩
    rw [setDig_pack4_2 x1.isLt x2.isLt]
    exact htb

lemma B_ex3 (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p : ℕ) (hget : rules[i]? = some (.ex 3 p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      ∃ w : Fin n, B n m rules (k + 1) p x1 x2 w x4 := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.ex 3 p) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.ex 3 p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  rw [hpref p hb.2.2.1 (by omega)]
  constructor
  · rintro ⟨w, hw, htb⟩
    rw [setDig_pack4_3 x1.isLt x2.isLt x3.isLt] at htb
    exact ⟨⟨w, hw⟩, htb⟩
  · rintro ⟨w, htb⟩
    refine ⟨w.val, w.isLt, ?_⟩
    rw [setDig_pack4_3 x1.isLt x2.isLt x3.isLt]
    exact htb

lemma B_ex4 (rules : List Rule) (hwf : WellFormed 4 true rules = true)
    (i p : ℕ) (hget : rules[i]? = some (.ex 4 p))
    (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    B n m rules (k + 1) (i + 1) x1 x2 x3 x4 ↔
      ∃ w : Fin n, B n m rules (k + 1) p x1 x2 x3 w := by
  have hb := wfAux_getElem 4 rules.length true 0 rules (Bool.and_eq_true _ _ |>.mp hwf).2 i (.ex 4 p) hget
  obtain ⟨pref, hpref, heq⟩ := getRel_round_eq n 4 m rules (iter n 4 m rules k (rules.map fun _ => 0)) (i + 1) (.ex 4 p) (by omega) hget
  unfold B
  rw [iter_succ_right, heq, evalRule, testBit_maskOf]
  simp only [pack4_lt x1.isLt x2.isLt x3.isLt x4.isLt, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  rw [hpref p hb.2.2.1 (by omega)]
  constructor
  · rintro ⟨w, hw, htb⟩
    rw [setDig_pack4_4 x1.isLt x2.isLt x3.isLt x4.isLt] at htb
    exact ⟨⟨w, hw⟩, htb⟩
  · rintro ⟨w, htb⟩
    refine ⟨w.val, w.isLt, ?_⟩
    rw [setDig_pack4_4 x1.isLt x2.isLt x3.isLt x4.isLt]
    exact htb

def encodeCol : ℕ → (ℕ → Fin 3) → ℕ
  | 0, _ => 0
  | k + 1, f => encodeCol k f + (f k).val * 3 ^ k

lemma encodeCol_lt (n : ℕ) (f : ℕ → Fin 3) : encodeCol n f < 3 ^ n := by
  induction n with
  | zero => simp [encodeCol]
  | succ k ih =>
    simp only [encodeCol]
    have hfk : (f k).val ≤ 2 := by omega
    have hpow : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by ring
    nlinarith

lemma dig_encodeCol (n : ℕ) (f : ℕ → Fin 3) (u : ℕ) (hu : u < n) :
    dig 3 (encodeCol n f) (u + 1) = (f u).val := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [encodeCol, dig, Nat.add_sub_cancel]
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < 3 ^ u := by positivity
      have hdiv : (encodeCol u f + (f u).val * 3 ^ u) / 3 ^ u = (f u).val := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (encodeCol_lt u f), Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (f u).isLt]
    · have hult : u < k := by omega
      have hpow : 3 ^ k = 3 ^ (k - u) * 3 ^ u := by
        rw [← pow_add, show k - u + u = k by omega]
      have hpos : 0 < 3 ^ u := by positivity
      have hmul : (f k).val * 3 ^ k = ((f k).val * 3 ^ (k - u)) * 3 ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos]
      have hdiv3 : 3 ∣ 3 ^ (k - u) := dvd_pow_self 3 (by omega)
      rcases hdiv3 with ⟨q, hq⟩
      rw [hq, show (f k).val * (3 * q) = 3 * ((f k).val * q) by ring, Nat.add_mul_mod_self_left]
      exact ih hult

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔
      ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun u => ⟨dig 3 c (u + 1), dig_lt (by omega)⟩, ?_⟩
    intro u v hu hv hadj heq
    have h := hc u hu v hv
    have hval : dig 3 c (u + 1) = dig 3 c (v + 1) := congrArg Fin.val heq
    rcases h with h1 | h2
    · rw [hadj] at h1; exact Bool.noConfusion h1
    · simp [hval] at h2
  · rintro ⟨f, hf⟩
    refine ⟨encodeCol n f, encodeCol_lt n f, ?_⟩
    intro u hu v hv
    by_cases hadj : adj m u v = true
    · right
      rw [dig_encodeCol n f u hu, dig_encodeCol n f v hv]
      have hne := hf u v hu hv hadj
      have hval : (f u).val ≠ (f v).val := fun h => hne (Fin.ext h)
      exact beq_false_of_ne hval
    · left
      exact Bool.eq_false_iff.mpr hadj

def chunk0 : List Rule := [
  .E 1 2, .E 1 3, .E 1 4, .E 2 3, .E 2 4, .E 3 4,
  .eq 1 2, .eq 1 3, .eq 1 4, .eq 2 3, .eq 2 4, .eq 3 4,
  .lt 1 2, .lt 1 3, .lt 2 1, .lt 2 3, .lt 3 1, .lt 3 2,
  .lt 3 4, .prev 29, .prev 32, .and 1 2, .and 22 4, .and 3 2,
  .and 24 6, .and 21 25, .ex 4 26, .or 20 23, .or 28 27, .and 20 25,
  .ex 3 30, .or 21 31, .and 10 29, .ex 3 33, .ex 2 34, .ex 1 35,
  .not 36, .and 14 18, .ex 3 38, .not 39, .and 13 40, .and 16 17,
  .ex 3 42, .not 43, .and 15 44, .and 10 41
]
def chunk1 : List Rule := [
  .ex 2 46, .and 8 41, .ex 1 48, .and 47 49, .ex 3 50, .and 10 51,
  .ex 2 52, .and 53 49, .ex 3 54, .or 41 51, .or 56 55, .not 57,
  .and 1 13, .and 59 58, .ex 2 60, .ex 1 61, .not 62, .and 41 1,
  .ex 1 64, .and 7 65, .ex 2 66, .and 51 1, .ex 1 68, .and 7 69,
  .ex 2 70, .and 55 1, .ex 1 72, .and 7 73, .ex 2 74, .not 67,
  .not 71, .not 75, .ex 2 15, .not 79, .ex 2 13, .not 81,
  .prev 116, .prev 118, .prev 124, .prev 130, .prev 134, .and 7 83,
  .ex 1 88, .and 45 89, .ex 2 90, .and 7 84
]
def chunk2 : List Rule := [
  .ex 1 92, .and 45 93, .ex 2 94, .and 7 85, .ex 1 96, .and 45 97,
  .ex 2 98, .and 7 86, .ex 1 100, .and 45 101, .ex 2 102, .and 7 87,
  .ex 1 104, .and 45 105, .ex 2 106, .and 76 77, .and 108 78, .and 77 78,
  .and 76 78, .and 91 109, .and 103 108, .or 83 80, .or 114 112, .or 115 113,
  .or 84 91, .or 117 103, .and 95 110, .and 99 77, .and 107 77, .or 85 119,
  .or 122 120, .or 123 121, .and 95 76, .and 99 111, .and 107 76, .or 86 125,
  .or 128 126, .or 129 127, .and 107 78, .or 87 95, .or 132 99, .or 133 131,
  .or 116 118, .or 135 124, .or 136 130, .or 137 134
]
def chunk3 : List Rule := [
  .and 82 138, .ex 1 139, .not 8, .not 10, .not 2, .not 4,
  .and 141 142, .and 145 143, .and 146 144, .ex 3 147, .not 148, .and 59 149,
  .ex 2 150, .ex 1 151, .not 9, .not 11, .not 12, .not 3,
  .not 5, .not 6, .and 153 154, .and 159 155, .and 160 156, .and 161 157,
  .and 162 158, .ex 4 163, .not 164, .and 23 13, .and 166 16, .and 167 165,
  .ex 3 168, .ex 2 169, .ex 1 170, .or 152 171, .and 7 151, .ex 1 173,
  .and 15 174, .ex 2 175, .not 176, .and 151 177, .and 178 150, .ex 1 179,
  .and 7 180, .ex 2 181, .and 13 182, .ex 1 183
]
def chunk4 : List Rule := [
  .not 184, .and 180 185, .and 7 186, .ex 2 187, .and 7 170, .ex 1 189,
  .and 15 190, .ex 2 191, .not 192, .and 170 193, .and 194 168, .ex 3 195,
  .ex 1 196, .and 7 197, .ex 2 198, .and 13 199, .ex 1 200, .not 201,
  .and 197 202, .and 194 203, .and 204 168, .ex 2 205, .ex 1 206, .and 8 207,
  .ex 3 208, .and 14 209, .ex 1 210, .not 211, .and 207 212, .and 7 203,
  .ex 2 214, .and 8 213, .ex 3 216, .not 152, .and 152 178, .and 218 194,
  .or 219 220, .and 152 188, .and 218 215, .or 222 223, .and 218 217, .and 7 221,
  .ex 1 226, .and 227 1, .ex 2 228, .and 7 224
]
def chunk5 : List Rule := [
  .ex 1 230, .and 231 1, .ex 2 232, .and 7 225, .ex 1 234, .and 235 1,
  .ex 2 236, .or 224 225, .or 238 229, .or 221 225, .or 240 233, .or 221 224,
  .or 242 237, .and 7 239, .ex 1 244, .and 7 241, .ex 1 246, .and 7 243,
  .ex 1 248, .and 8 239, .ex 1 250, .and 8 241, .ex 1 252, .and 8 243,
  .ex 1 254, .and 10 251, .and 4 249, .or 256 257, .and 4 247, .or 256 259,
  .and 10 253, .or 261 257, .and 4 245, .or 261 263, .and 10 255, .or 265 259,
  .or 265 263, .prev 300, .prev 305, .prev 310, .prev 315, .prev 321,
  .prev 326, .prev 331, .prev 336, .prev 342
]
def chunk6 : List Rule := [
  .and 10 268, .ex 2 277, .and 10 269, .ex 2 279, .and 10 270, .ex 2 281,
  .and 10 271, .ex 2 283, .and 10 272, .ex 2 285, .and 10 273, .ex 2 287,
  .and 10 274, .ex 2 289, .and 10 275, .ex 2 291, .and 10 276, .ex 2 293,
  .and 280 262, .and 282 266, .or 295 296, .ex 3 297, .or 268 7, .or 299 298,
  .and 278 258, .and 282 267, .or 301 302, .ex 3 303, .or 269 304, .and 278 260,
  .and 280 264, .or 306 307, .ex 3 308, .or 270 309, .and 286 262, .and 288 266,
  .or 311 312, .ex 3 313, .or 271 314, .and 284 258, .and 288 267, .or 316 317,
  .ex 3 318, .or 272 7, .or 320 319, .and 284 260
]
def chunk7 : List Rule := [
  .and 286 264, .or 322 323, .ex 3 324, .or 273 325, .and 292 262, .and 294 266,
  .or 327 328, .ex 3 329, .or 274 330, .and 290 258, .and 294 267, .or 332 333,
  .ex 3 334, .or 275 335, .and 290 260, .and 292 264, .or 337 338, .ex 3 339,
  .or 276 7, .or 341 340, .or 305 310, .and 7 343, .ex 2 344, .or 315 326,
  .and 7 346, .ex 2 347, .or 331 336, .and 7 349, .ex 2 350, .and 345 348,
  .and 352 351, .ex 1 353, .not 354, .not 7, .not 1, .and 356 141,
  .and 358 153, .and 359 16, .and 360 19, .and 361 357, .and 362 143, .and 363 156,
  .ex 4 364, .ex 3 365, .ex 2 366, .not 367
]
def chunk8 : List Rule := [
  .ex 1 368, .and 7 368, .ex 1 370, .and 15 371, .ex 2 372, .not 373,
  .and 368 374, .and 7 375, .ex 1 376, .and 377 356, .and 378 357, .ex 2 379,
  .and 7 380, .ex 1 381, .and 15 382, .ex 2 383, .not 384, .and 380 385,
  .and 13 382, .ex 2 387, .not 388, .and 380 389, .and 7 390, .ex 1 391,
  .and 386 392, .and 393 1, .ex 2 394, .ex 1 395, .not 396, .and 397 390,
  .or 375 386, .or 399 398, .or 375 390, .not 400, .and 7 402, .ex 1 403,
  .and 8 402, .ex 1 405, .and 402 404, .and 407 1, .and 406 404, .and 409 4,
  .prev 416, .prev 419, .and 412 410, .ex 3 413
]
def chunk9 : List Rule := [
  .or 411 408, .or 415 414, .and 411 410, .ex 2 417, .or 412 418, .and 7 416,
  .ex 2 420, .ex 1 421, .not 422, .not 401, .and 7 424, .ex 1 425,
  .and 8 424, .ex 1 427, .and 424 426, .and 429 1, .and 428 426, .and 431 4,
  .prev 438, .prev 441, .and 434 432, .ex 3 435, .or 433 430, .or 437 436,
  .and 433 432, .ex 2 439, .or 434 440, .and 7 438, .ex 2 442, .ex 1 443,
  .not 444, .or 423 445, .not 63, .not 172, .not 369, .and 63 140,
  .and 447 172, .and 451 355, .and 447 448, .and 453 369, .and 454 446, .and 453 449,
  .and 456 37, .or 450 452, .or 458 455, .or 459 457
]

def myRules : List Rule :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9

lemma chunk0_len : chunk0.length = 46 := rfl
lemma chunk1_len : chunk1.length = 46 := rfl
lemma chunk2_len : chunk2.length = 46 := rfl
lemma chunk3_len : chunk3.length = 46 := rfl
lemma chunk4_len : chunk4.length = 46 := rfl
lemma chunk5_len : chunk5.length = 46 := rfl
lemma chunk6_len : chunk6.length = 46 := rfl
lemma chunk7_len : chunk7.length = 46 := rfl
lemma chunk8_len : chunk8.length = 46 := rfl
lemma chunk9_len : chunk9.length = 46 := rfl

lemma myRules_len_eq : myRules.length = 460 := by
  simp only [myRules, List.length_append, chunk0_len, chunk1_len, chunk2_len, chunk3_len,
    chunk4_len, chunk5_len, chunk6_len, chunk7_len, chunk8_len, chunk9_len]

lemma myRules_len : myRules.length ≤ 2048 := by
  rw [myRules_len_eq]; omega

lemma wf_c0 : wfAux 4 460 true 0 chunk0 = true := by decide
lemma wf_c1 : wfAux 4 460 true 46 chunk1 = true := by decide
lemma wf_c2 : wfAux 4 460 true 92 chunk2 = true := by decide
lemma wf_c3 : wfAux 4 460 true 138 chunk3 = true := by decide
lemma wf_c4 : wfAux 4 460 true 184 chunk4 = true := by decide
lemma wf_c5 : wfAux 4 460 true 230 chunk5 = true := by decide
lemma wf_c6 : wfAux 4 460 true 276 chunk6 = true := by decide
lemma wf_c7 : wfAux 4 460 true 322 chunk7 = true := by decide
lemma wf_c8 : wfAux 4 460 true 368 chunk8 = true := by decide
lemma wf_c9 : wfAux 4 460 true 414 chunk9 = true := by decide

lemma myRules_wf : WellFormed 4 true myRules = true := by
  unfold WellFormed
  rw [myRules_len_eq]
  have hne : myRules.isEmpty = false := by
    have := myRules_len_eq
    cases h : myRules <;> simp_all
  rw [hne]
  simp only [Bool.not_false, Bool.true_and, myRules, wfAux_append, List.length_append,
    chunk0_len, chunk1_len, chunk2_len, chunk3_len, chunk4_len, chunk5_len, chunk6_len,
    chunk7_len, chunk8_len]
  norm_num only
  simp only [wf_c0, wf_c1, wf_c2, wf_c3, wf_c4, wf_c5, wf_c6, wf_c7, wf_c8, wf_c9, Bool.and_true]

lemma get_c0 (j : ℕ) (h : j < 46) : myRules[j]? = chunk0[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_left (by rw [chunk0_len]; exact h)]

lemma get_c1 (j : ℕ) (h : j < 46) : myRules[46 + j]? = chunk1[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega)]
  rw [chunk0_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk1_len]; exact h)]

lemma get_c2 (j : ℕ) (h : j < 46) : myRules[92 + j]? = chunk2[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk2_len]; exact h)]

lemma get_c3 (j : ℕ) (h : j < 46) : myRules[138 + j]? = chunk3[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk3_len]; exact h)]

lemma get_c4 (j : ℕ) (h : j < 46) : myRules[184 + j]? = chunk4[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk4_len]; exact h)]

lemma get_c5 (j : ℕ) (h : j < 46) : myRules[230 + j]? = chunk5[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 230 + j - 46 = 184 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk4_len]; omega), chunk4_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk5_len]; exact h)]

lemma get_c6 (j : ℕ) (h : j < 46) : myRules[276 + j]? = chunk6[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 276 + j - 46 = 230 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 230 + j - 46 = 184 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk4_len]; omega), chunk4_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk5_len]; omega), chunk5_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk6_len]; exact h)]

lemma get_c7 (j : ℕ) (h : j < 46) : myRules[322 + j]? = chunk7[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 322 + j - 46 = 276 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 276 + j - 46 = 230 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 230 + j - 46 = 184 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk4_len]; omega), chunk4_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk5_len]; omega), chunk5_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk6_len]; omega), chunk6_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk7_len]; exact h)]

lemma get_c8 (j : ℕ) (h : j < 46) : myRules[368 + j]? = chunk8[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 368 + j - 46 = 322 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 322 + j - 46 = 276 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 276 + j - 46 = 230 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 230 + j - 46 = 184 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk4_len]; omega), chunk4_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk5_len]; omega), chunk5_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk6_len]; omega), chunk6_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk7_len]; omega), chunk7_len, show 46 + j - 46 = j by omega]
  rw [List.getElem?_append_left (by rw [chunk8_len]; exact h)]

lemma get_c9 (j : ℕ) (h : j < 46) : myRules[414 + j]? = chunk9[j]? := by
  simp only [myRules, List.append_assoc]
  rw [List.getElem?_append_right (by rw [chunk0_len]; omega), chunk0_len, show 414 + j - 46 = 368 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk1_len]; omega), chunk1_len, show 368 + j - 46 = 322 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk2_len]; omega), chunk2_len, show 322 + j - 46 = 276 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk3_len]; omega), chunk3_len, show 276 + j - 46 = 230 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk4_len]; omega), chunk4_len, show 230 + j - 46 = 184 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk5_len]; omega), chunk5_len, show 184 + j - 46 = 138 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk6_len]; omega), chunk6_len, show 138 + j - 46 = 92 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk7_len]; omega), chunk7_len, show 92 + j - 46 = 46 + j by omega]
  rw [List.getElem?_append_right (by rw [chunk8_len]; omega), chunk8_len, show 46 + j - 46 = j by omega]

abbrev M (n m k i : ℕ) (x1 x2 x3 x4 : Fin n) : Prop := B n m myRules k i x1 x2 x3 x4

lemma b_and (i p q : ℕ) (h : myRules[i]? = some (.and p q)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ M n m (k + 1) p x1 x2 x3 x4 ∧ M n m (k + 1) q x1 x2 x3 x4 :=
  B_and myRules myRules_wf i p q h n m k x1 x2 x3 x4

lemma b_or (i p q : ℕ) (h : myRules[i]? = some (.or p q)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ M n m (k + 1) p x1 x2 x3 x4 ∨ M n m (k + 1) q x1 x2 x3 x4 :=
  B_or myRules myRules_wf i p q h n m k x1 x2 x3 x4

lemma b_not (i p : ℕ) (h : myRules[i]? = some (.not p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ ¬ M n m (k + 1) p x1 x2 x3 x4 :=
  B_not myRules myRules_wf i p h n m k x1 x2 x3 x4

lemma b_prev (i p : ℕ) (h : myRules[i]? = some (.prev p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ M n m k p x1 x2 x3 x4 :=
  B_prev myRules i p h n m k x1 x2 x3 x4

lemma b_ex1 (i p : ℕ) (h : myRules[i]? = some (.ex 1 p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ ∃ w : Fin n, M n m (k + 1) p w x2 x3 x4 :=
  B_ex1 myRules myRules_wf i p h n m k x1 x2 x3 x4

lemma b_ex2 (i p : ℕ) (h : myRules[i]? = some (.ex 2 p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ ∃ w : Fin n, M n m (k + 1) p x1 w x3 x4 :=
  B_ex2 myRules myRules_wf i p h n m k x1 x2 x3 x4

lemma b_ex3 (i p : ℕ) (h : myRules[i]? = some (.ex 3 p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ ∃ w : Fin n, M n m (k + 1) p x1 x2 w x4 :=
  B_ex3 myRules myRules_wf i p h n m k x1 x2 x3 x4

lemma b_ex4 (i p : ℕ) (h : myRules[i]? = some (.ex 4 p)) (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) (i + 1) x1 x2 x3 x4 ↔ ∃ w : Fin n, M n m (k + 1) p x1 x2 x3 w :=
  B_ex4 myRules myRules_wf i p h n m k x1 x2 x3 x4

lemma b_E12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 1 x1 x2 x3 x4 ↔ adj m x1.val x2.val = true := B_E myRules myRules_wf 0 1 2 (get_c0 0 (by decide)) n m k x1 x2 x3 x4
lemma b_E13 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 2 x1 x2 x3 x4 ↔ adj m x1.val x3.val = true := B_E myRules myRules_wf 1 1 3 (get_c0 1 (by decide)) n m k x1 x2 x3 x4
lemma b_E14 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 3 x1 x2 x3 x4 ↔ adj m x1.val x4.val = true := B_E myRules myRules_wf 2 1 4 (get_c0 2 (by decide)) n m k x1 x2 x3 x4
lemma b_E23 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 4 x1 x2 x3 x4 ↔ adj m x2.val x3.val = true := B_E myRules myRules_wf 3 2 3 (get_c0 3 (by decide)) n m k x1 x2 x3 x4
lemma b_E24 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 5 x1 x2 x3 x4 ↔ adj m x2.val x4.val = true := B_E myRules myRules_wf 4 2 4 (get_c0 4 (by decide)) n m k x1 x2 x3 x4
lemma b_E34 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 6 x1 x2 x3 x4 ↔ adj m x3.val x4.val = true := B_E myRules myRules_wf 5 3 4 (get_c0 5 (by decide)) n m k x1 x2 x3 x4
lemma b_eq12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 7 x1 x2 x3 x4 ↔ x1.val = x2.val := B_eq myRules myRules_wf 6 1 2 (get_c0 6 (by decide)) n m k x1 x2 x3 x4
lemma b_eq13 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 8 x1 x2 x3 x4 ↔ x1.val = x3.val := B_eq myRules myRules_wf 7 1 3 (get_c0 7 (by decide)) n m k x1 x2 x3 x4
lemma b_eq14 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 9 x1 x2 x3 x4 ↔ x1.val = x4.val := B_eq myRules myRules_wf 8 1 4 (get_c0 8 (by decide)) n m k x1 x2 x3 x4
lemma b_eq23 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 10 x1 x2 x3 x4 ↔ x2.val = x3.val := B_eq myRules myRules_wf 9 2 3 (get_c0 9 (by decide)) n m k x1 x2 x3 x4
lemma b_eq24 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 11 x1 x2 x3 x4 ↔ x2.val = x4.val := B_eq myRules myRules_wf 10 2 4 (get_c0 10 (by decide)) n m k x1 x2 x3 x4
lemma b_eq34 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 12 x1 x2 x3 x4 ↔ x3.val = x4.val := B_eq myRules myRules_wf 11 3 4 (get_c0 11 (by decide)) n m k x1 x2 x3 x4
lemma b_lt12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 13 x1 x2 x3 x4 ↔ x1.val < x2.val := B_lt myRules myRules_wf 12 1 2 (get_c0 12 (by decide)) n m k x1 x2 x3 x4
lemma b_lt13 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 14 x1 x2 x3 x4 ↔ x1.val < x3.val := B_lt myRules myRules_wf 13 1 3 (get_c0 13 (by decide)) n m k x1 x2 x3 x4
lemma b_lt21 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 15 x1 x2 x3 x4 ↔ x2.val < x1.val := B_lt myRules myRules_wf 14 2 1 (get_c0 14 (by decide)) n m k x1 x2 x3 x4
lemma b_lt23 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 16 x1 x2 x3 x4 ↔ x2.val < x3.val := B_lt myRules myRules_wf 15 2 3 (get_c0 15 (by decide)) n m k x1 x2 x3 x4
lemma b_lt31 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 17 x1 x2 x3 x4 ↔ x3.val < x1.val := B_lt myRules myRules_wf 16 3 1 (get_c0 16 (by decide)) n m k x1 x2 x3 x4
lemma b_lt32 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 18 x1 x2 x3 x4 ↔ x3.val < x2.val := B_lt myRules myRules_wf 17 3 2 (get_c0 17 (by decide)) n m k x1 x2 x3 x4
lemma b_lt34 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) : M n m (k + 1) 19 x1 x2 x3 x4 ↔ x3.val < x4.val := B_lt myRules myRules_wf 18 3 4 (get_c0 18 (by decide)) n m k x1 x2 x3 x4

lemma spec_oddN (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 29 x1 x2 x3 x4 ↔ ((M n m k 29 x1 x2 x3 x4 ∨ ((adj m x1.val x2.val = true ∧ adj m x1.val x3.val = true) ∧ adj m x2.val x3.val = true)) ∨ (∃ w1 : Fin n, (M n m k 32 x1 x2 x3 w1 ∧ ((adj m x1.val w1.val = true ∧ adj m x1.val x3.val = true) ∧ adj m x3.val w1.val = true)))) := by
  simp only [b_or 28 28 27 (get_c0 28 (by decide)), b_or 27 20 23 (get_c0 27 (by decide)), b_prev 19 29 (get_c0 19 (by decide)), b_and 22 22 4 (get_c0 22 (by decide)), b_and 21 1 2 (get_c0 21 (by decide)), b_E12, b_E13, b_E23, b_ex4 26 26 (get_c0 26 (by decide)), b_and 25 21 25 (get_c0 25 (by decide)), b_prev 20 32 (get_c0 20 (by decide)), b_and 24 24 6 (get_c0 24 (by decide)), b_and 23 3 2 (get_c0 23 (by decide)), b_E14, b_E34]

lemma spec_evenN (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 32 x1 x2 x3 x4 ↔ (M n m k 32 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, (M n m k 29 x1 x2 w1 x4 ∧ ((adj m x1.val x4.val = true ∧ adj m x1.val w1.val = true) ∧ adj m w1.val x4.val = true)))) := by
  simp only [b_or 31 21 31 (get_c0 31 (by decide)), b_prev 20 32 (get_c0 20 (by decide)), b_ex3 30 30 (get_c0 30 (by decide)), b_and 29 20 25 (get_c0 29 (by decide)), b_prev 19 29 (get_c0 19 (by decide)), b_and 24 24 6 (get_c0 24 (by decide)), b_and 23 3 2 (get_c0 23 (by decide)), b_E14, b_E13, b_E34]

lemma spec_ans_A (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 37 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, (∃ w2 : Fin n, (∃ w3 : Fin n, (w2.val = w3.val ∧ M n m (k + 1) 29 w1 w2 w3 x4))))) := by
  simp only [b_not 36 36 (get_c0 36 (by decide)), b_ex1 35 35 (get_c0 35 (by decide)), b_ex2 34 34 (get_c0 34 (by decide)), b_ex3 33 33 (get_c0 33 (by decide)), b_and 32 10 29 (get_c0 32 (by decide)), b_eq23]

lemma spec_succ12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 41 x1 x2 x3 x4 ↔ (x1.val < x2.val ∧ (¬ (∃ w1 : Fin n, (x1.val < w1.val ∧ w1.val < x2.val)))) := by
  simp only [b_and 40 13 40 (get_c0 40 (by decide)), b_lt12, b_not 39 39 (get_c0 39 (by decide)), b_ex3 38 38 (get_c0 38 (by decide)), b_and 37 14 18 (get_c0 37 (by decide)), b_lt13, b_lt32]

lemma spec_succ21 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 45 x1 x2 x3 x4 ↔ (x2.val < x1.val ∧ (¬ (∃ w1 : Fin n, (x2.val < w1.val ∧ w1.val < x1.val)))) := by
  simp only [b_and 44 15 44 (get_c0 44 (by decide)), b_lt21, b_not 43 43 (get_c0 43 (by decide)), b_ex3 42 42 (get_c0 42 (by decide)), b_and 41 16 17 (get_c0 41 (by decide)), b_lt23, b_lt31]

lemma spec_succ13 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 47 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 41 x1 w1 x3 x4)) := by
  simp only [b_ex2 46 46 (get_c1 0 (by decide)), b_and 45 10 41 (get_c0 45 (by decide)), b_eq23]

lemma spec_succ32 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 49 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 41 w1 x2 x3 x4)) := by
  simp only [b_ex1 48 48 (get_c1 2 (by decide)), b_and 47 8 41 (get_c1 1 (by decide)), b_eq13]

lemma spec_step2_12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 51 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 47 x1 x2 w1 x4 ∧ M n m (k + 1) 49 x1 x2 w1 x4)) := by
  simp only [b_ex3 50 50 (get_c1 4 (by decide)), b_and 49 47 49 (get_c1 3 (by decide))]

lemma spec_step2_13 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 53 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 51 x1 w1 x3 x4)) := by
  simp only [b_ex2 52 52 (get_c1 6 (by decide)), b_and 51 10 51 (get_c1 5 (by decide)), b_eq23]

lemma spec_step3_12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 55 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 53 x1 x2 w1 x4 ∧ M n m (k + 1) 49 x1 x2 w1 x4)) := by
  simp only [b_ex3 54 54 (get_c1 8 (by decide)), b_and 53 53 49 (get_c1 7 (by decide))]

lemma spec_G_B (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 63 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, (∃ w2 : Fin n, ((adj m w1.val w2.val = true ∧ w1.val < w2.val) ∧ (¬ ((M n m (k + 1) 41 w1 w2 x3 x4 ∨ M n m (k + 1) 51 w1 w2 x3 x4) ∨ M n m (k + 1) 55 w1 w2 x3 x4)))))) := by
  simp only [b_not 62 62 (get_c1 16 (by decide)), b_ex1 61 61 (get_c1 15 (by decide)), b_ex2 60 60 (get_c1 14 (by decide)), b_and 59 59 58 (get_c1 13 (by decide)), b_and 58 1 13 (get_c1 12 (by decide)), b_E12, b_lt12, b_not 57 57 (get_c1 11 (by decide)), b_or 56 56 55 (get_c1 10 (by decide)), b_or 55 41 51 (get_c1 9 (by decide))]

lemma spec_hasE1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 67 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (∃ w2 : Fin n, (M n m (k + 1) 41 w2 w1 x3 x4 ∧ adj m w2.val w1.val = true)))) := by
  simp only [b_ex2 66 66 (get_c1 20 (by decide)), b_and 65 7 65 (get_c1 19 (by decide)), b_eq12, b_ex1 64 64 (get_c1 18 (by decide)), b_and 63 41 1 (get_c1 17 (by decide)), b_E12]

lemma spec_hasE2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 71 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (∃ w2 : Fin n, (M n m (k + 1) 51 w2 w1 x3 x4 ∧ adj m w2.val w1.val = true)))) := by
  simp only [b_ex2 70 70 (get_c1 24 (by decide)), b_and 69 7 69 (get_c1 23 (by decide)), b_eq12, b_ex1 68 68 (get_c1 22 (by decide)), b_and 67 51 1 (get_c1 21 (by decide)), b_E12]

lemma spec_hasE3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 75 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (∃ w2 : Fin n, (M n m (k + 1) 55 w2 w1 x3 x4 ∧ adj m w2.val w1.val = true)))) := by
  simp only [b_ex2 74 74 (get_c1 28 (by decide)), b_and 73 7 73 (get_c1 27 (by decide)), b_eq12, b_ex1 72 72 (get_c1 26 (by decide)), b_and 71 55 1 (get_c1 25 (by decide)), b_E12]

lemma spec_isFirst (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 80 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, w1.val < x1.val)) := by
  simp only [b_not 79 79 (get_c1 33 (by decide)), b_ex2 78 15 (get_c1 32 (by decide)), b_lt21]

lemma spec_isLast (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 82 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, x1.val < w1.val)) := by
  simp only [b_not 81 81 (get_c1 35 (by decide)), b_ex2 80 13 (get_c1 34 (by decide)), b_lt12]

lemma spec_prevS0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 91 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 45 x1 w1 x3 x4 ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m k 116 w2 w1 x3 x4)))) := by
  simp only [b_ex2 90 90 (get_c1 44 (by decide)), b_and 89 45 89 (get_c1 43 (by decide)), b_ex1 88 88 (get_c1 42 (by decide)), b_and 87 7 83 (get_c1 41 (by decide)), b_eq12, b_prev 82 116 (get_c1 36 (by decide))]

lemma spec_prevS1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 95 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 45 x1 w1 x3 x4 ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m k 118 w2 w1 x3 x4)))) := by
  simp only [b_ex2 94 94 (get_c2 2 (by decide)), b_and 93 45 93 (get_c2 1 (by decide)), b_ex1 92 92 (get_c2 0 (by decide)), b_and 91 7 84 (get_c1 45 (by decide)), b_eq12, b_prev 83 118 (get_c1 37 (by decide))]

lemma spec_prevS2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 99 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 45 x1 w1 x3 x4 ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m k 124 w2 w1 x3 x4)))) := by
  simp only [b_ex2 98 98 (get_c2 6 (by decide)), b_and 97 45 97 (get_c2 5 (by decide)), b_ex1 96 96 (get_c2 4 (by decide)), b_and 95 7 85 (get_c2 3 (by decide)), b_eq12, b_prev 84 124 (get_c1 38 (by decide))]

lemma spec_prevS3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 103 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 45 x1 w1 x3 x4 ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m k 130 w2 w1 x3 x4)))) := by
  simp only [b_ex2 102 102 (get_c2 10 (by decide)), b_and 101 45 101 (get_c2 9 (by decide)), b_ex1 100 100 (get_c2 8 (by decide)), b_and 99 7 86 (get_c2 7 (by decide)), b_eq12, b_prev 85 130 (get_c1 39 (by decide))]

lemma spec_prevS4 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 107 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 45 x1 w1 x3 x4 ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m k 134 w2 w1 x3 x4)))) := by
  simp only [b_ex2 106 106 (get_c2 14 (by decide)), b_and 105 45 105 (get_c2 13 (by decide)), b_ex1 104 104 (get_c2 12 (by decide)), b_and 103 7 87 (get_c2 11 (by decide)), b_eq12, b_prev 86 134 (get_c1 40 (by decide))]

lemma spec_S0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 116 x1 x2 x3 x4 ↔ (((M n m k 116 x1 x2 x3 x4 ∨ M n m (k + 1) 80 x1 x2 x3 x4) ∨ (M n m (k + 1) 91 x1 x2 x3 x4 ∧ (((¬ M n m (k + 1) 67 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 71 x1 x2 x3 x4)) ∧ (¬ M n m (k + 1) 75 x1 x2 x3 x4)))) ∨ (M n m (k + 1) 103 x1 x2 x3 x4 ∧ ((¬ M n m (k + 1) 67 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 71 x1 x2 x3 x4)))) := by
  simp only [b_or 115 115 113 (get_c2 23 (by decide)), b_or 114 114 112 (get_c2 22 (by decide)), b_or 113 83 80 (get_c2 21 (by decide)), b_prev 82 116 (get_c1 36 (by decide)), b_and 111 91 109 (get_c2 19 (by decide)), b_and 108 108 78 (get_c2 16 (by decide)), b_and 107 76 77 (get_c2 15 (by decide)), b_not 75 67 (get_c1 29 (by decide)), b_not 76 71 (get_c1 30 (by decide)), b_not 77 75 (get_c1 31 (by decide)), b_and 112 103 108 (get_c2 20 (by decide))]

lemma spec_S1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 118 x1 x2 x3 x4 ↔ ((M n m k 118 x1 x2 x3 x4 ∨ M n m (k + 1) 91 x1 x2 x3 x4) ∨ M n m (k + 1) 103 x1 x2 x3 x4) := by
  simp only [b_or 117 117 103 (get_c2 25 (by decide)), b_or 116 84 91 (get_c2 24 (by decide)), b_prev 83 118 (get_c1 37 (by decide))]

lemma spec_S2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 124 x1 x2 x3 x4 ↔ (((M n m k 124 x1 x2 x3 x4 ∨ (M n m (k + 1) 95 x1 x2 x3 x4 ∧ ((¬ M n m (k + 1) 71 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 75 x1 x2 x3 x4)))) ∨ (M n m (k + 1) 99 x1 x2 x3 x4 ∧ (¬ M n m (k + 1) 71 x1 x2 x3 x4))) ∨ (M n m (k + 1) 107 x1 x2 x3 x4 ∧ (¬ M n m (k + 1) 71 x1 x2 x3 x4))) := by
  simp only [b_or 123 123 121 (get_c2 31 (by decide)), b_or 122 122 120 (get_c2 30 (by decide)), b_or 121 85 119 (get_c2 29 (by decide)), b_prev 84 124 (get_c1 38 (by decide)), b_and 118 95 110 (get_c2 26 (by decide)), b_and 109 77 78 (get_c2 17 (by decide)), b_not 76 71 (get_c1 30 (by decide)), b_not 77 75 (get_c1 31 (by decide)), b_and 119 99 77 (get_c2 27 (by decide)), b_and 120 107 77 (get_c2 28 (by decide))]

lemma spec_S3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 130 x1 x2 x3 x4 ↔ (((M n m k 130 x1 x2 x3 x4 ∨ (M n m (k + 1) 95 x1 x2 x3 x4 ∧ (¬ M n m (k + 1) 67 x1 x2 x3 x4))) ∨ (M n m (k + 1) 99 x1 x2 x3 x4 ∧ ((¬ M n m (k + 1) 67 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 75 x1 x2 x3 x4)))) ∨ (M n m (k + 1) 107 x1 x2 x3 x4 ∧ (¬ M n m (k + 1) 67 x1 x2 x3 x4))) := by
  simp only [b_or 129 129 127 (get_c2 37 (by decide)), b_or 128 128 126 (get_c2 36 (by decide)), b_or 127 86 125 (get_c2 35 (by decide)), b_prev 85 130 (get_c1 39 (by decide)), b_and 124 95 76 (get_c2 32 (by decide)), b_not 75 67 (get_c1 29 (by decide)), b_and 125 99 111 (get_c2 33 (by decide)), b_and 110 76 78 (get_c2 18 (by decide)), b_not 77 75 (get_c1 31 (by decide)), b_and 126 107 76 (get_c2 34 (by decide))]

lemma spec_S4 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 134 x1 x2 x3 x4 ↔ (((M n m k 134 x1 x2 x3 x4 ∨ M n m (k + 1) 95 x1 x2 x3 x4) ∨ M n m (k + 1) 99 x1 x2 x3 x4) ∨ (M n m (k + 1) 107 x1 x2 x3 x4 ∧ (¬ M n m (k + 1) 75 x1 x2 x3 x4))) := by
  simp only [b_or 133 133 131 (get_c2 41 (by decide)), b_or 132 132 99 (get_c2 40 (by decide)), b_or 131 87 95 (get_c2 39 (by decide)), b_prev 86 134 (get_c1 40 (by decide)), b_and 130 107 78 (get_c2 38 (by decide)), b_not 77 75 (get_c1 31 (by decide))]

lemma spec_ans_B (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 140 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (M n m (k + 1) 82 w1 x2 x3 x4 ∧ ((((M n m (k + 1) 116 w1 x2 x3 x4 ∨ M n m (k + 1) 118 w1 x2 x3 x4) ∨ M n m (k + 1) 124 w1 x2 x3 x4) ∨ M n m (k + 1) 130 w1 x2 x3 x4) ∨ M n m (k + 1) 134 w1 x2 x3 x4))) := by
  simp only [b_ex1 139 139 (get_c3 1 (by decide)), b_and 138 82 138 (get_c3 0 (by decide)), b_or 137 137 134 (get_c2 45 (by decide)), b_or 136 136 130 (get_c2 44 (by decide)), b_or 135 135 124 (get_c2 43 (by decide)), b_or 134 116 118 (get_c2 42 (by decide))]

lemma spec_isDomEdge (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 150 x1 x2 x3 x4 ↔ ((adj m x1.val x2.val = true ∧ x1.val < x2.val) ∧ (¬ (∃ w1 : Fin n, ((((¬ x1.val = w1.val) ∧ (¬ x2.val = w1.val)) ∧ (¬ adj m x1.val w1.val = true)) ∧ (¬ adj m x2.val w1.val = true))))) := by
  simp only [b_and 149 59 149 (get_c3 11 (by decide)), b_and 58 1 13 (get_c1 12 (by decide)), b_E12, b_lt12, b_not 148 148 (get_c3 10 (by decide)), b_ex3 147 147 (get_c3 9 (by decide)), b_and 146 146 144 (get_c3 8 (by decide)), b_and 145 145 143 (get_c3 7 (by decide)), b_and 144 141 142 (get_c3 6 (by decide)), b_not 140 8 (get_c3 2 (by decide)), b_eq13, b_not 141 10 (get_c3 3 (by decide)), b_eq23, b_not 142 2 (get_c3 4 (by decide)), b_E13, b_not 143 4 (get_c3 5 (by decide)), b_E23]

lemma spec_hasDomEdge (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 152 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (∃ w2 : Fin n, M n m (k + 1) 150 w1 w2 x3 x4)) := by
  simp only [b_ex1 151 151 (get_c3 13 (by decide)), b_ex2 150 150 (get_c3 12 (by decide))]

lemma spec_isDomTri (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 168 x1 x2 x3 x4 ↔ (((((adj m x1.val x2.val = true ∧ adj m x1.val x3.val = true) ∧ adj m x2.val x3.val = true) ∧ x1.val < x2.val) ∧ x2.val < x3.val) ∧ (¬ (∃ w1 : Fin n, ((((((¬ x1.val = w1.val) ∧ (¬ x2.val = w1.val)) ∧ (¬ x3.val = w1.val)) ∧ (¬ adj m x1.val w1.val = true)) ∧ (¬ adj m x2.val w1.val = true)) ∧ (¬ adj m x3.val w1.val = true))))) := by
  simp only [b_and 167 167 165 (get_c3 29 (by decide)), b_and 166 166 16 (get_c3 28 (by decide)), b_and 165 23 13 (get_c3 27 (by decide)), b_and 22 22 4 (get_c0 22 (by decide)), b_and 21 1 2 (get_c0 21 (by decide)), b_E12, b_E13, b_E23, b_lt12, b_lt23, b_not 164 164 (get_c3 26 (by decide)), b_ex4 163 163 (get_c3 25 (by decide)), b_and 162 162 158 (get_c3 24 (by decide)), b_and 161 161 157 (get_c3 23 (by decide)), b_and 160 160 156 (get_c3 22 (by decide)), b_and 159 159 155 (get_c3 21 (by decide)), b_and 158 153 154 (get_c3 20 (by decide)), b_not 152 9 (get_c3 14 (by decide)), b_eq14, b_not 153 11 (get_c3 15 (by decide)), b_eq24, b_not 154 12 (get_c3 16 (by decide)), b_eq34, b_not 155 3 (get_c3 17 (by decide)), b_E14, b_not 156 5 (get_c3 18 (by decide)), b_E24, b_not 157 6 (get_c3 19 (by decide)), b_E34]

lemma spec_hasDomTri (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 171 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (∃ w2 : Fin n, (∃ w3 : Fin n, M n m (k + 1) 168 w1 w2 w3 x4))) := by
  simp only [b_ex1 170 170 (get_c3 32 (by decide)), b_ex2 169 169 (get_c3 31 (by decide)), b_ex3 168 168 (get_c3 30 (by decide))]

lemma spec_G_C (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 172 x1 x2 x3 x4 ↔ (M n m (k + 1) 152 x1 x2 x3 x4 ∨ M n m (k + 1) 171 x1 x2 x3 x4) := by
  simp only [b_or 171 152 171 (get_c3 33 (by decide))]

lemma spec_isEA (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 178 x1 x2 x3 x4 ↔ ((∃ w1 : Fin n, M n m (k + 1) 150 x1 w1 x3 x4) ∧ (¬ (∃ w2 : Fin n, (w2.val < x1.val ∧ (∃ w3 : Fin n, (w3.val = w2.val ∧ (∃ w4 : Fin n, M n m (k + 1) 150 w3 w4 x3 x4))))))) := by
  simp only [b_and 177 151 177 (get_c3 39 (by decide)), b_ex2 150 150 (get_c3 12 (by decide)), b_not 176 176 (get_c3 38 (by decide)), b_ex2 175 175 (get_c3 37 (by decide)), b_and 174 15 174 (get_c3 36 (by decide)), b_lt21, b_ex1 173 173 (get_c3 35 (by decide)), b_and 172 7 151 (get_c3 34 (by decide)), b_eq12]

lemma spec_isEB2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 186 x1 x2 x3 x4 ↔ ((∃ w1 : Fin n, (M n m (k + 1) 178 w1 x2 x3 x4 ∧ M n m (k + 1) 150 w1 x2 x3 x4)) ∧ (¬ (∃ w2 : Fin n, (w2.val < x2.val ∧ (∃ w3 : Fin n, (w2.val = w3.val ∧ (∃ w4 : Fin n, (M n m (k + 1) 178 w4 w3 x3 x4 ∧ M n m (k + 1) 150 w4 w3 x3 x4)))))))) := by
  simp only [b_and 185 180 185 (get_c4 1 (by decide)), b_ex1 179 179 (get_c3 41 (by decide)), b_and 178 178 150 (get_c3 40 (by decide)), b_not 184 184 (get_c4 0 (by decide)), b_ex1 183 183 (get_c3 45 (by decide)), b_and 182 13 182 (get_c3 44 (by decide)), b_lt12, b_ex2 181 181 (get_c3 43 (by decide)), b_and 180 7 180 (get_c3 42 (by decide)), b_eq12]

lemma spec_isEB1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 188 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ M n m (k + 1) 186 x1 w1 x3 x4)) := by
  simp only [b_ex2 187 187 (get_c4 3 (by decide)), b_and 186 7 186 (get_c4 2 (by decide)), b_eq12]

lemma spec_isTA (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 194 x1 x2 x3 x4 ↔ ((∃ w1 : Fin n, (∃ w2 : Fin n, M n m (k + 1) 168 x1 w1 w2 x4)) ∧ (¬ (∃ w3 : Fin n, (w3.val < x1.val ∧ (∃ w4 : Fin n, (w4.val = w3.val ∧ (∃ w5 : Fin n, (∃ w6 : Fin n, M n m (k + 1) 168 w4 w5 w6 x4)))))))) := by
  simp only [b_and 193 170 193 (get_c4 9 (by decide)), b_ex2 169 169 (get_c3 31 (by decide)), b_ex3 168 168 (get_c3 30 (by decide)), b_not 192 192 (get_c4 8 (by decide)), b_ex2 191 191 (get_c4 7 (by decide)), b_and 190 15 190 (get_c4 6 (by decide)), b_lt21, b_ex1 189 189 (get_c4 5 (by decide)), b_and 188 7 170 (get_c4 4 (by decide)), b_eq12]

lemma spec_isTB2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 203 x1 x2 x3 x4 ↔ ((∃ w1 : Fin n, (∃ w2 : Fin n, (M n m (k + 1) 194 w1 x2 w2 x4 ∧ M n m (k + 1) 168 w1 x2 w2 x4))) ∧ (¬ (∃ w3 : Fin n, (w3.val < x2.val ∧ (∃ w4 : Fin n, (w3.val = w4.val ∧ (∃ w5 : Fin n, (∃ w6 : Fin n, (M n m (k + 1) 194 w5 w4 w6 x4 ∧ M n m (k + 1) 168 w5 w4 w6 x4))))))))) := by
  simp only [b_and 202 197 202 (get_c4 18 (by decide)), b_ex1 196 196 (get_c4 12 (by decide)), b_ex3 195 195 (get_c4 11 (by decide)), b_and 194 194 168 (get_c4 10 (by decide)), b_not 201 201 (get_c4 17 (by decide)), b_ex1 200 200 (get_c4 16 (by decide)), b_and 199 13 199 (get_c4 15 (by decide)), b_lt12, b_ex2 198 198 (get_c4 14 (by decide)), b_and 197 7 197 (get_c4 13 (by decide)), b_eq12]

lemma spec_isTB1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 215 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ M n m (k + 1) 203 x1 w1 x3 x4)) := by
  simp only [b_ex2 214 214 (get_c4 30 (by decide)), b_and 213 7 203 (get_c4 29 (by decide)), b_eq12]

lemma spec_isTC3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 213 x1 x2 x3 x4 ↔ ((∃ w1 : Fin n, (∃ w2 : Fin n, ((M n m (k + 1) 194 w1 w2 x3 x4 ∧ M n m (k + 1) 203 w1 w2 x3 x4) ∧ M n m (k + 1) 168 w1 w2 x3 x4))) ∧ (¬ (∃ w3 : Fin n, (w3.val < x3.val ∧ (∃ w4 : Fin n, (w3.val = w4.val ∧ (∃ w5 : Fin n, (∃ w6 : Fin n, ((M n m (k + 1) 194 w5 w6 w4 x4 ∧ M n m (k + 1) 203 w5 w6 w4 x4) ∧ M n m (k + 1) 168 w5 w6 w4 x4))))))))) := by
  simp only [b_and 212 207 212 (get_c4 28 (by decide)), b_ex1 206 206 (get_c4 22 (by decide)), b_ex2 205 205 (get_c4 21 (by decide)), b_and 204 204 168 (get_c4 20 (by decide)), b_and 203 194 203 (get_c4 19 (by decide)), b_not 211 211 (get_c4 27 (by decide)), b_ex1 210 210 (get_c4 26 (by decide)), b_and 209 14 209 (get_c4 25 (by decide)), b_lt13, b_ex3 208 208 (get_c4 24 (by decide)), b_and 207 8 207 (get_c4 23 (by decide)), b_eq13]

lemma spec_isTC1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 217 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ M n m (k + 1) 213 x1 x2 w1 x4)) := by
  simp only [b_ex3 216 216 (get_c4 32 (by decide)), b_and 215 8 213 (get_c4 31 (by decide)), b_eq13]

lemma spec_isA (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 221 x1 x2 x3 x4 ↔ ((M n m (k + 1) 152 x1 x2 x3 x4 ∧ M n m (k + 1) 178 x1 x2 x3 x4) ∨ ((¬ M n m (k + 1) 152 x1 x2 x3 x4) ∧ M n m (k + 1) 194 x1 x2 x3 x4)) := by
  simp only [b_or 220 219 220 (get_c4 36 (by decide)), b_and 218 152 178 (get_c4 34 (by decide)), b_and 219 218 194 (get_c4 35 (by decide)), b_not 217 152 (get_c4 33 (by decide))]

lemma spec_isB (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 224 x1 x2 x3 x4 ↔ ((M n m (k + 1) 152 x1 x2 x3 x4 ∧ M n m (k + 1) 188 x1 x2 x3 x4) ∨ ((¬ M n m (k + 1) 152 x1 x2 x3 x4) ∧ M n m (k + 1) 215 x1 x2 x3 x4)) := by
  simp only [b_or 223 222 223 (get_c4 39 (by decide)), b_and 221 152 188 (get_c4 37 (by decide)), b_and 222 218 215 (get_c4 38 (by decide)), b_not 217 152 (get_c4 33 (by decide))]

lemma spec_isC (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 225 x1 x2 x3 x4 ↔ ((¬ M n m (k + 1) 152 x1 x2 x3 x4) ∧ M n m (k + 1) 217 x1 x2 x3 x4) := by
  simp only [b_and 224 218 217 (get_c4 40 (by decide)), b_not 217 152 (get_c4 33 (by decide))]

lemma spec_adjA (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 229 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, ((∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 221 w2 w1 x3 x4)) ∧ adj m x1.val w1.val = true)) := by
  simp only [b_ex2 228 228 (get_c4 44 (by decide)), b_and 227 227 1 (get_c4 43 (by decide)), b_ex1 226 226 (get_c4 42 (by decide)), b_and 225 7 221 (get_c4 41 (by decide)), b_eq12, b_E12]

lemma spec_adjB (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 233 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, ((∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 224 w2 w1 x3 x4)) ∧ adj m x1.val w1.val = true)) := by
  simp only [b_ex2 232 232 (get_c5 2 (by decide)), b_and 231 231 1 (get_c5 1 (by decide)), b_ex1 230 230 (get_c5 0 (by decide)), b_and 229 7 224 (get_c4 45 (by decide)), b_eq12, b_E12]

lemma spec_adjC (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 237 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, ((∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 225 w2 w1 x3 x4)) ∧ adj m x1.val w1.val = true)) := by
  simp only [b_ex2 236 236 (get_c5 6 (by decide)), b_and 235 235 1 (get_c5 5 (by decide)), b_ex1 234 234 (get_c5 4 (by decide)), b_and 233 7 225 (get_c5 3 (by decide)), b_eq12, b_E12]

lemma spec_forb0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 239 x1 x2 x3 x4 ↔ ((M n m (k + 1) 224 x1 x2 x3 x4 ∨ M n m (k + 1) 225 x1 x2 x3 x4) ∨ M n m (k + 1) 229 x1 x2 x3 x4) := by
  simp only [b_or 238 238 229 (get_c5 8 (by decide)), b_or 237 224 225 (get_c5 7 (by decide))]

lemma spec_forb1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 241 x1 x2 x3 x4 ↔ ((M n m (k + 1) 221 x1 x2 x3 x4 ∨ M n m (k + 1) 225 x1 x2 x3 x4) ∨ M n m (k + 1) 233 x1 x2 x3 x4) := by
  simp only [b_or 240 240 233 (get_c5 10 (by decide)), b_or 239 221 225 (get_c5 9 (by decide))]

lemma spec_forb2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 243 x1 x2 x3 x4 ↔ ((M n m (k + 1) 221 x1 x2 x3 x4 ∨ M n m (k + 1) 224 x1 x2 x3 x4) ∨ M n m (k + 1) 237 x1 x2 x3 x4) := by
  simp only [b_or 242 242 237 (get_c5 12 (by decide)), b_or 241 221 224 (get_c5 11 (by decide))]

lemma spec_forb0_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 245 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x2.val ∧ M n m (k + 1) 239 w1 x2 x3 x4)) := by
  simp only [b_ex1 244 244 (get_c5 14 (by decide)), b_and 243 7 239 (get_c5 13 (by decide)), b_eq12]

lemma spec_forb1_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 247 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x2.val ∧ M n m (k + 1) 241 w1 x2 x3 x4)) := by
  simp only [b_ex1 246 246 (get_c5 16 (by decide)), b_and 245 7 241 (get_c5 15 (by decide)), b_eq12]

lemma spec_forb2_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 249 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x2.val ∧ M n m (k + 1) 243 w1 x2 x3 x4)) := by
  simp only [b_ex1 248 248 (get_c5 18 (by decide)), b_and 247 7 243 (get_c5 17 (by decide)), b_eq12]

lemma spec_forb0_3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 251 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 239 w1 x2 x3 x4)) := by
  simp only [b_ex1 250 250 (get_c5 20 (by decide)), b_and 249 8 239 (get_c5 19 (by decide)), b_eq13]

lemma spec_forb1_3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 253 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 241 w1 x2 x3 x4)) := by
  simp only [b_ex1 252 252 (get_c5 22 (by decide)), b_and 251 8 241 (get_c5 21 (by decide)), b_eq13]

lemma spec_forb2_3 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 255 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m (k + 1) 243 w1 x2 x3 x4)) := by
  simp only [b_ex1 254 254 (get_c5 24 (by decide)), b_and 253 8 243 (get_c5 23 (by decide)), b_eq13]

lemma spec_Step_0_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 258 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 251 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 249 x1 x2 x3 x4)) := by
  simp only [b_or 257 256 257 (get_c5 27 (by decide)), b_and 255 10 251 (get_c5 25 (by decide)), b_eq23, b_and 256 4 249 (get_c5 26 (by decide)), b_E23]

lemma spec_Step_0_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 260 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 251 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 247 x1 x2 x3 x4)) := by
  simp only [b_or 259 256 259 (get_c5 29 (by decide)), b_and 255 10 251 (get_c5 25 (by decide)), b_eq23, b_and 258 4 247 (get_c5 28 (by decide)), b_E23]

lemma spec_Step_1_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 262 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 253 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 249 x1 x2 x3 x4)) := by
  simp only [b_or 261 261 257 (get_c5 31 (by decide)), b_and 260 10 253 (get_c5 30 (by decide)), b_eq23, b_and 256 4 249 (get_c5 26 (by decide)), b_E23]

lemma spec_Step_1_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 264 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 253 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 245 x1 x2 x3 x4)) := by
  simp only [b_or 263 261 263 (get_c5 33 (by decide)), b_and 260 10 253 (get_c5 30 (by decide)), b_eq23, b_and 262 4 245 (get_c5 32 (by decide)), b_E23]

lemma spec_Step_2_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 266 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 255 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 247 x1 x2 x3 x4)) := by
  simp only [b_or 265 265 259 (get_c5 35 (by decide)), b_and 264 10 255 (get_c5 34 (by decide)), b_eq23, b_and 258 4 247 (get_c5 28 (by decide)), b_E23]

lemma spec_Step_2_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 267 x1 x2 x3 x4 ↔ ((x2.val = x3.val ∧ M n m (k + 1) 255 x1 x2 x3 x4) ∨ (adj m x2.val x3.val = true ∧ M n m (k + 1) 245 x1 x2 x3 x4)) := by
  simp only [b_or 266 265 263 (get_c5 36 (by decide)), b_and 264 10 255 (get_c5 34 (by decide)), b_eq23, b_and 262 4 245 (get_c5 32 (by decide)), b_E23]

lemma spec_pImp13_0_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 278 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 300 x1 w1 x3 x4)) := by
  simp only [b_ex2 277 277 (get_c6 1 (by decide)), b_and 276 10 268 (get_c6 0 (by decide)), b_eq23, b_prev 267 300 (get_c5 37 (by decide))]

lemma spec_pImp13_0_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 280 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 305 x1 w1 x3 x4)) := by
  simp only [b_ex2 279 279 (get_c6 3 (by decide)), b_and 278 10 269 (get_c6 2 (by decide)), b_eq23, b_prev 268 305 (get_c5 38 (by decide))]

lemma spec_pImp13_0_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 282 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 310 x1 w1 x3 x4)) := by
  simp only [b_ex2 281 281 (get_c6 5 (by decide)), b_and 280 10 270 (get_c6 4 (by decide)), b_eq23, b_prev 269 310 (get_c5 39 (by decide))]

lemma spec_pImp13_1_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 284 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 315 x1 w1 x3 x4)) := by
  simp only [b_ex2 283 283 (get_c6 7 (by decide)), b_and 282 10 271 (get_c6 6 (by decide)), b_eq23, b_prev 270 315 (get_c5 40 (by decide))]

lemma spec_pImp13_1_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 286 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 321 x1 w1 x3 x4)) := by
  simp only [b_ex2 285 285 (get_c6 9 (by decide)), b_and 284 10 272 (get_c6 8 (by decide)), b_eq23, b_prev 271 321 (get_c5 41 (by decide))]

lemma spec_pImp13_1_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 288 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 326 x1 w1 x3 x4)) := by
  simp only [b_ex2 287 287 (get_c6 11 (by decide)), b_and 286 10 273 (get_c6 10 (by decide)), b_eq23, b_prev 272 326 (get_c5 42 (by decide))]

lemma spec_pImp13_2_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 290 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 331 x1 w1 x3 x4)) := by
  simp only [b_ex2 289 289 (get_c6 13 (by decide)), b_and 288 10 274 (get_c6 12 (by decide)), b_eq23, b_prev 273 331 (get_c5 43 (by decide))]

lemma spec_pImp13_2_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 292 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 336 x1 w1 x3 x4)) := by
  simp only [b_ex2 291 291 (get_c6 15 (by decide)), b_and 290 10 275 (get_c6 14 (by decide)), b_eq23, b_prev 274 336 (get_c5 44 (by decide))]

lemma spec_pImp13_2_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 294 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (w1.val = x3.val ∧ M n m k 342 x1 w1 x3 x4)) := by
  simp only [b_ex2 293 293 (get_c6 17 (by decide)), b_and 292 10 276 (get_c6 16 (by decide)), b_eq23, b_prev 275 342 (get_c5 45 (by decide))]

lemma spec_Imp_0_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 300 x1 x2 x3 x4 ↔ ((M n m k 300 x1 x2 x3 x4 ∨ x1.val = x2.val) ∨ (∃ w1 : Fin n, ((M n m (k + 1) 280 x1 x2 w1 x4 ∧ M n m (k + 1) 262 x1 x2 w1 x4) ∨ (M n m (k + 1) 282 x1 x2 w1 x4 ∧ M n m (k + 1) 266 x1 x2 w1 x4)))) := by
  simp only [b_or 299 299 298 (get_c6 23 (by decide)), b_or 298 268 7 (get_c6 22 (by decide)), b_prev 267 300 (get_c5 37 (by decide)), b_eq12, b_ex3 297 297 (get_c6 21 (by decide)), b_or 296 295 296 (get_c6 20 (by decide)), b_and 294 280 262 (get_c6 18 (by decide)), b_and 295 282 266 (get_c6 19 (by decide))]

lemma spec_Imp_0_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 305 x1 x2 x3 x4 ↔ (M n m k 305 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 278 x1 x2 w1 x4 ∧ M n m (k + 1) 258 x1 x2 w1 x4) ∨ (M n m (k + 1) 282 x1 x2 w1 x4 ∧ M n m (k + 1) 267 x1 x2 w1 x4)))) := by
  simp only [b_or 304 269 304 (get_c6 28 (by decide)), b_prev 268 305 (get_c5 38 (by decide)), b_ex3 303 303 (get_c6 27 (by decide)), b_or 302 301 302 (get_c6 26 (by decide)), b_and 300 278 258 (get_c6 24 (by decide)), b_and 301 282 267 (get_c6 25 (by decide))]

lemma spec_Imp_0_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 310 x1 x2 x3 x4 ↔ (M n m k 310 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 278 x1 x2 w1 x4 ∧ M n m (k + 1) 260 x1 x2 w1 x4) ∨ (M n m (k + 1) 280 x1 x2 w1 x4 ∧ M n m (k + 1) 264 x1 x2 w1 x4)))) := by
  simp only [b_or 309 270 309 (get_c6 33 (by decide)), b_prev 269 310 (get_c5 39 (by decide)), b_ex3 308 308 (get_c6 32 (by decide)), b_or 307 306 307 (get_c6 31 (by decide)), b_and 305 278 260 (get_c6 29 (by decide)), b_and 306 280 264 (get_c6 30 (by decide))]

lemma spec_Imp_1_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 315 x1 x2 x3 x4 ↔ (M n m k 315 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 286 x1 x2 w1 x4 ∧ M n m (k + 1) 262 x1 x2 w1 x4) ∨ (M n m (k + 1) 288 x1 x2 w1 x4 ∧ M n m (k + 1) 266 x1 x2 w1 x4)))) := by
  simp only [b_or 314 271 314 (get_c6 38 (by decide)), b_prev 270 315 (get_c5 40 (by decide)), b_ex3 313 313 (get_c6 37 (by decide)), b_or 312 311 312 (get_c6 36 (by decide)), b_and 310 286 262 (get_c6 34 (by decide)), b_and 311 288 266 (get_c6 35 (by decide))]

lemma spec_Imp_1_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 321 x1 x2 x3 x4 ↔ ((M n m k 321 x1 x2 x3 x4 ∨ x1.val = x2.val) ∨ (∃ w1 : Fin n, ((M n m (k + 1) 284 x1 x2 w1 x4 ∧ M n m (k + 1) 258 x1 x2 w1 x4) ∨ (M n m (k + 1) 288 x1 x2 w1 x4 ∧ M n m (k + 1) 267 x1 x2 w1 x4)))) := by
  simp only [b_or 320 320 319 (get_c6 44 (by decide)), b_or 319 272 7 (get_c6 43 (by decide)), b_prev 271 321 (get_c5 41 (by decide)), b_eq12, b_ex3 318 318 (get_c6 42 (by decide)), b_or 317 316 317 (get_c6 41 (by decide)), b_and 315 284 258 (get_c6 39 (by decide)), b_and 316 288 267 (get_c6 40 (by decide))]

lemma spec_Imp_1_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 326 x1 x2 x3 x4 ↔ (M n m k 326 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 284 x1 x2 w1 x4 ∧ M n m (k + 1) 260 x1 x2 w1 x4) ∨ (M n m (k + 1) 286 x1 x2 w1 x4 ∧ M n m (k + 1) 264 x1 x2 w1 x4)))) := by
  simp only [b_or 325 273 325 (get_c7 3 (by decide)), b_prev 272 326 (get_c5 42 (by decide)), b_ex3 324 324 (get_c7 2 (by decide)), b_or 323 322 323 (get_c7 1 (by decide)), b_and 321 284 260 (get_c6 45 (by decide)), b_and 322 286 264 (get_c7 0 (by decide))]

lemma spec_Imp_2_0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 331 x1 x2 x3 x4 ↔ (M n m k 331 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 292 x1 x2 w1 x4 ∧ M n m (k + 1) 262 x1 x2 w1 x4) ∨ (M n m (k + 1) 294 x1 x2 w1 x4 ∧ M n m (k + 1) 266 x1 x2 w1 x4)))) := by
  simp only [b_or 330 274 330 (get_c7 8 (by decide)), b_prev 273 331 (get_c5 43 (by decide)), b_ex3 329 329 (get_c7 7 (by decide)), b_or 328 327 328 (get_c7 6 (by decide)), b_and 326 292 262 (get_c7 4 (by decide)), b_and 327 294 266 (get_c7 5 (by decide))]

lemma spec_Imp_2_1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 336 x1 x2 x3 x4 ↔ (M n m k 336 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, ((M n m (k + 1) 290 x1 x2 w1 x4 ∧ M n m (k + 1) 258 x1 x2 w1 x4) ∨ (M n m (k + 1) 294 x1 x2 w1 x4 ∧ M n m (k + 1) 267 x1 x2 w1 x4)))) := by
  simp only [b_or 335 275 335 (get_c7 13 (by decide)), b_prev 274 336 (get_c5 44 (by decide)), b_ex3 334 334 (get_c7 12 (by decide)), b_or 333 332 333 (get_c7 11 (by decide)), b_and 331 290 258 (get_c7 9 (by decide)), b_and 332 294 267 (get_c7 10 (by decide))]

lemma spec_Imp_2_2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 342 x1 x2 x3 x4 ↔ ((M n m k 342 x1 x2 x3 x4 ∨ x1.val = x2.val) ∨ (∃ w1 : Fin n, ((M n m (k + 1) 290 x1 x2 w1 x4 ∧ M n m (k + 1) 260 x1 x2 w1 x4) ∨ (M n m (k + 1) 292 x1 x2 w1 x4 ∧ M n m (k + 1) 264 x1 x2 w1 x4)))) := by
  simp only [b_or 341 341 340 (get_c7 19 (by decide)), b_or 340 276 7 (get_c7 18 (by decide)), b_prev 275 342 (get_c5 45 (by decide)), b_eq12, b_ex3 339 339 (get_c7 17 (by decide)), b_or 338 337 338 (get_c7 16 (by decide)), b_and 336 290 260 (get_c7 14 (by decide)), b_and 337 292 264 (get_c7 15 (by decide))]

lemma spec_badC0 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 345 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (M n m (k + 1) 305 x1 w1 x3 x4 ∨ M n m (k + 1) 310 x1 w1 x3 x4))) := by
  simp only [b_ex2 344 344 (get_c7 22 (by decide)), b_and 343 7 343 (get_c7 21 (by decide)), b_eq12, b_or 342 305 310 (get_c7 20 (by decide))]

lemma spec_badC1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 348 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (M n m (k + 1) 315 x1 w1 x3 x4 ∨ M n m (k + 1) 326 x1 w1 x3 x4))) := by
  simp only [b_ex2 347 347 (get_c7 25 (by decide)), b_and 346 7 346 (get_c7 24 (by decide)), b_eq12, b_or 345 315 326 (get_c7 23 (by decide))]

lemma spec_badC2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 351 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (x1.val = w1.val ∧ (M n m (k + 1) 331 x1 w1 x3 x4 ∨ M n m (k + 1) 336 x1 w1 x3 x4))) := by
  simp only [b_ex2 350 350 (get_c7 28 (by decide)), b_and 349 7 349 (get_c7 27 (by decide)), b_eq12, b_or 348 331 336 (get_c7 26 (by decide))]

lemma spec_ans_C (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 355 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, ((M n m (k + 1) 345 w1 x2 x3 x4 ∧ M n m (k + 1) 348 w1 x2 x3 x4) ∧ M n m (k + 1) 351 w1 x2 x3 x4))) := by
  simp only [b_not 354 354 (get_c7 32 (by decide)), b_ex1 353 353 (get_c7 31 (by decide)), b_and 352 352 351 (get_c7 30 (by decide)), b_and 351 345 348 (get_c7 29 (by decide))]

lemma spec_isAlmostUniv (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 368 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, (∃ w2 : Fin n, (∃ w3 : Fin n, ((((((((¬ x1.val = w1.val) ∧ (¬ x1.val = w2.val)) ∧ (¬ x1.val = w3.val)) ∧ w1.val < w2.val) ∧ w2.val < w3.val) ∧ (¬ adj m x1.val w1.val = true)) ∧ (¬ adj m x1.val w2.val = true)) ∧ (¬ adj m x1.val w3.val = true)))))) := by
  simp only [b_not 367 367 (get_c7 45 (by decide)), b_ex2 366 366 (get_c7 44 (by decide)), b_ex3 365 365 (get_c7 43 (by decide)), b_ex4 364 364 (get_c7 42 (by decide)), b_and 363 363 156 (get_c7 41 (by decide)), b_and 362 362 143 (get_c7 40 (by decide)), b_and 361 361 357 (get_c7 39 (by decide)), b_and 360 360 19 (get_c7 38 (by decide)), b_and 359 359 16 (get_c7 37 (by decide)), b_and 358 358 153 (get_c7 36 (by decide)), b_and 357 356 141 (get_c7 35 (by decide)), b_not 355 7 (get_c7 33 (by decide)), b_eq12, b_not 140 8 (get_c3 2 (by decide)), b_eq13, b_not 152 9 (get_c3 14 (by decide)), b_eq14, b_lt23, b_lt34, b_not 356 1 (get_c7 34 (by decide)), b_E12, b_not 142 2 (get_c3 4 (by decide)), b_E13, b_not 155 3 (get_c3 17 (by decide)), b_E14]

lemma spec_G_D (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 369 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, M n m (k + 1) 368 w1 x2 x3 x4) := by
  simp only [b_ex1 368 368 (get_c8 0 (by decide))]

lemma spec_isA10 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 375 x1 x2 x3 x4 ↔ (M n m (k + 1) 368 x1 x2 x3 x4 ∧ (¬ (∃ w1 : Fin n, (w1.val < x1.val ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 368 w2 w1 x3 x4)))))) := by
  simp only [b_and 374 368 374 (get_c8 6 (by decide)), b_not 373 373 (get_c8 5 (by decide)), b_ex2 372 372 (get_c8 4 (by decide)), b_and 371 15 371 (get_c8 3 (by decide)), b_lt21, b_ex1 370 370 (get_c8 2 (by decide)), b_and 369 7 368 (get_c8 1 (by decide)), b_eq12]

lemma spec_isNonNb (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 380 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (((∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 375 w2 w1 x3 x4)) ∧ (¬ x1.val = w1.val)) ∧ (¬ adj m x1.val w1.val = true))) := by
  simp only [b_ex2 379 379 (get_c8 11 (by decide)), b_and 378 378 357 (get_c8 10 (by decide)), b_and 377 377 356 (get_c8 9 (by decide)), b_ex1 376 376 (get_c8 8 (by decide)), b_and 375 7 375 (get_c8 7 (by decide)), b_eq12, b_not 355 7 (get_c7 33 (by decide)), b_not 356 1 (get_c7 34 (by decide)), b_E12]

lemma spec_isU10 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 386 x1 x2 x3 x4 ↔ (M n m (k + 1) 380 x1 x2 x3 x4 ∧ (¬ (∃ w1 : Fin n, (w1.val < x1.val ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 380 w2 w1 x3 x4)))))) := by
  simp only [b_and 385 380 385 (get_c8 17 (by decide)), b_not 384 384 (get_c8 16 (by decide)), b_ex2 383 383 (get_c8 15 (by decide)), b_and 382 15 382 (get_c8 14 (by decide)), b_lt21, b_ex1 381 381 (get_c8 13 (by decide)), b_and 380 7 380 (get_c8 12 (by decide)), b_eq12]

lemma spec_isW10 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 390 x1 x2 x3 x4 ↔ (M n m (k + 1) 380 x1 x2 x3 x4 ∧ (¬ (∃ w1 : Fin n, (x1.val < w1.val ∧ (∃ w2 : Fin n, (w2.val = w1.val ∧ M n m (k + 1) 380 w2 w1 x3 x4)))))) := by
  simp only [b_and 389 380 389 (get_c8 21 (by decide)), b_not 388 388 (get_c8 20 (by decide)), b_ex2 387 387 (get_c8 19 (by decide)), b_and 386 13 382 (get_c8 18 (by decide)), b_lt12, b_ex1 381 381 (get_c8 13 (by decide)), b_and 380 7 380 (get_c8 12 (by decide)), b_eq12]

lemma spec_uwEdge (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 396 x1 x2 x3 x4 ↔ (∃ w1 : Fin n, (∃ w2 : Fin n, ((M n m (k + 1) 386 w1 w2 x3 x4 ∧ (∃ w3 : Fin n, (w3.val = w2.val ∧ M n m (k + 1) 390 w3 w2 x3 x4))) ∧ adj m w1.val w2.val = true))) := by
  simp only [b_ex1 395 395 (get_c8 27 (by decide)), b_ex2 394 394 (get_c8 26 (by decide)), b_and 393 393 1 (get_c8 25 (by decide)), b_and 392 386 392 (get_c8 24 (by decide)), b_ex1 391 391 (get_c8 23 (by decide)), b_and 390 7 390 (get_c8 22 (by decide)), b_eq12, b_E12]

lemma spec_inS1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 400 x1 x2 x3 x4 ↔ ((M n m (k + 1) 375 x1 x2 x3 x4 ∨ M n m (k + 1) 386 x1 x2 x3 x4) ∨ ((¬ M n m (k + 1) 396 x1 x2 x3 x4) ∧ M n m (k + 1) 390 x1 x2 x3 x4)) := by
  simp only [b_or 399 399 398 (get_c8 31 (by decide)), b_or 398 375 386 (get_c8 30 (by decide)), b_and 397 397 390 (get_c8 29 (by decide)), b_not 396 396 (get_c8 28 (by decide))]

lemma spec_inS2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 401 x1 x2 x3 x4 ↔ (M n m (k + 1) 375 x1 x2 x3 x4 ∨ M n m (k + 1) 390 x1 x2 x3 x4) := by
  simp only [b_or 400 375 390 (get_c8 32 (by decide))]

lemma spec_eD1_12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 408 x1 x2 x3 x4 ↔ (((¬ M n m (k + 1) 400 x1 x2 x3 x4) ∧ (∃ w1 : Fin n, (w1.val = x2.val ∧ (¬ M n m (k + 1) 400 w1 x2 x3 x4)))) ∧ adj m x1.val x2.val = true) := by
  simp only [b_and 407 407 1 (get_c8 39 (by decide)), b_and 406 402 404 (get_c8 38 (by decide)), b_not 401 400 (get_c8 33 (by decide)), b_ex1 403 403 (get_c8 35 (by decide)), b_and 402 7 402 (get_c8 34 (by decide)), b_eq12, b_E12]

lemma spec_eD1_32 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 410 x1 x2 x3 x4 ↔ (((∃ w1 : Fin n, (w1.val = x3.val ∧ (¬ M n m (k + 1) 400 w1 x2 x3 x4))) ∧ (∃ w2 : Fin n, (w2.val = x2.val ∧ (¬ M n m (k + 1) 400 w2 x2 x3 x4)))) ∧ adj m x2.val x3.val = true) := by
  simp only [b_and 409 409 4 (get_c8 41 (by decide)), b_and 408 406 404 (get_c8 40 (by decide)), b_ex1 405 405 (get_c8 37 (by decide)), b_and 404 8 402 (get_c8 36 (by decide)), b_eq13, b_not 401 400 (get_c8 33 (by decide)), b_ex1 403 403 (get_c8 35 (by decide)), b_and 402 7 402 (get_c8 34 (by decide)), b_eq12, b_E23]

lemma spec_oddD1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 416 x1 x2 x3 x4 ↔ ((M n m k 416 x1 x2 x3 x4 ∨ M n m (k + 1) 408 x1 x2 x3 x4) ∨ (∃ w1 : Fin n, (M n m k 419 x1 x2 w1 x4 ∧ M n m (k + 1) 410 x1 x2 w1 x4))) := by
  simp only [b_or 415 415 414 (get_c9 1 (by decide)), b_or 414 411 408 (get_c9 0 (by decide)), b_prev 410 416 (get_c8 42 (by decide)), b_ex3 413 413 (get_c8 45 (by decide)), b_and 412 412 410 (get_c8 44 (by decide)), b_prev 411 419 (get_c8 43 (by decide))]

lemma spec_evenD1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 419 x1 x2 x3 x4 ↔ (M n m k 419 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, (M n m k 416 x1 w1 x3 x4 ∧ M n m (k + 1) 410 x1 w1 x3 x4))) := by
  simp only [b_or 418 412 418 (get_c9 4 (by decide)), b_prev 411 419 (get_c8 43 (by decide)), b_ex2 417 417 (get_c9 3 (by decide)), b_and 416 411 410 (get_c9 2 (by decide)), b_prev 410 416 (get_c8 42 (by decide))]

lemma spec_bipD1 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 423 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, (∃ w2 : Fin n, (w1.val = w2.val ∧ M n m (k + 1) 416 w1 w2 x3 x4)))) := by
  simp only [b_not 422 422 (get_c9 8 (by decide)), b_ex1 421 421 (get_c9 7 (by decide)), b_ex2 420 420 (get_c9 6 (by decide)), b_and 419 7 416 (get_c9 5 (by decide)), b_eq12]

lemma spec_eD2_12 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 430 x1 x2 x3 x4 ↔ (((¬ M n m (k + 1) 401 x1 x2 x3 x4) ∧ (∃ w1 : Fin n, (w1.val = x2.val ∧ (¬ M n m (k + 1) 401 w1 x2 x3 x4)))) ∧ adj m x1.val x2.val = true) := by
  simp only [b_and 429 429 1 (get_c9 15 (by decide)), b_and 428 424 426 (get_c9 14 (by decide)), b_not 423 401 (get_c9 9 (by decide)), b_ex1 425 425 (get_c9 11 (by decide)), b_and 424 7 424 (get_c9 10 (by decide)), b_eq12, b_E12]

lemma spec_eD2_32 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 432 x1 x2 x3 x4 ↔ (((∃ w1 : Fin n, (w1.val = x3.val ∧ (¬ M n m (k + 1) 401 w1 x2 x3 x4))) ∧ (∃ w2 : Fin n, (w2.val = x2.val ∧ (¬ M n m (k + 1) 401 w2 x2 x3 x4)))) ∧ adj m x2.val x3.val = true) := by
  simp only [b_and 431 431 4 (get_c9 17 (by decide)), b_and 430 428 426 (get_c9 16 (by decide)), b_ex1 427 427 (get_c9 13 (by decide)), b_and 426 8 424 (get_c9 12 (by decide)), b_eq13, b_not 423 401 (get_c9 9 (by decide)), b_ex1 425 425 (get_c9 11 (by decide)), b_and 424 7 424 (get_c9 10 (by decide)), b_eq12, b_E23]

lemma spec_oddD2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 438 x1 x2 x3 x4 ↔ ((M n m k 438 x1 x2 x3 x4 ∨ M n m (k + 1) 430 x1 x2 x3 x4) ∨ (∃ w1 : Fin n, (M n m k 441 x1 x2 w1 x4 ∧ M n m (k + 1) 432 x1 x2 w1 x4))) := by
  simp only [b_or 437 437 436 (get_c9 23 (by decide)), b_or 436 433 430 (get_c9 22 (by decide)), b_prev 432 438 (get_c9 18 (by decide)), b_ex3 435 435 (get_c9 21 (by decide)), b_and 434 434 432 (get_c9 20 (by decide)), b_prev 433 441 (get_c9 19 (by decide))]

lemma spec_evenD2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 441 x1 x2 x3 x4 ↔ (M n m k 441 x1 x2 x3 x4 ∨ (∃ w1 : Fin n, (M n m k 438 x1 w1 x3 x4 ∧ M n m (k + 1) 432 x1 w1 x3 x4))) := by
  simp only [b_or 440 434 440 (get_c9 26 (by decide)), b_prev 433 441 (get_c9 19 (by decide)), b_ex2 439 439 (get_c9 25 (by decide)), b_and 438 433 432 (get_c9 24 (by decide)), b_prev 432 438 (get_c9 18 (by decide))]

lemma spec_bipD2 (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 445 x1 x2 x3 x4 ↔ (¬ (∃ w1 : Fin n, (∃ w2 : Fin n, (w1.val = w2.val ∧ M n m (k + 1) 438 w1 w2 x3 x4)))) := by
  simp only [b_not 444 444 (get_c9 30 (by decide)), b_ex1 443 443 (get_c9 29 (by decide)), b_ex2 442 442 (get_c9 28 (by decide)), b_and 441 7 438 (get_c9 27 (by decide)), b_eq12]

lemma spec_ans_D (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 446 x1 x2 x3 x4 ↔ (M n m (k + 1) 423 x1 x2 x3 x4 ∨ M n m (k + 1) 445 x1 x2 x3 x4) := by
  simp only [b_or 445 423 445 (get_c9 31 (by decide))]

lemma spec_final (n m k : ℕ) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 460 x1 x2 x3 x4 ↔ ((((M n m (k + 1) 63 x1 x2 x3 x4 ∧ M n m (k + 1) 140 x1 x2 x3 x4) ∨ (((¬ M n m (k + 1) 63 x1 x2 x3 x4) ∧ M n m (k + 1) 172 x1 x2 x3 x4) ∧ M n m (k + 1) 355 x1 x2 x3 x4)) ∨ ((((¬ M n m (k + 1) 63 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 172 x1 x2 x3 x4)) ∧ M n m (k + 1) 369 x1 x2 x3 x4) ∧ M n m (k + 1) 446 x1 x2 x3 x4)) ∨ ((((¬ M n m (k + 1) 63 x1 x2 x3 x4) ∧ (¬ M n m (k + 1) 172 x1 x2 x3 x4)) ∧ (¬ M n m (k + 1) 369 x1 x2 x3 x4)) ∧ M n m (k + 1) 37 x1 x2 x3 x4)) := by
  simp only [b_or 459 459 457 (get_c9 45 (by decide)), b_or 458 458 455 (get_c9 44 (by decide)), b_or 457 450 452 (get_c9 43 (by decide)), b_and 449 63 140 (get_c9 35 (by decide)), b_and 451 451 355 (get_c9 37 (by decide)), b_and 450 447 172 (get_c9 36 (by decide)), b_not 446 63 (get_c9 32 (by decide)), b_and 454 454 446 (get_c9 40 (by decide)), b_and 453 453 369 (get_c9 39 (by decide)), b_and 452 447 448 (get_c9 38 (by decide)), b_not 447 172 (get_c9 33 (by decide)), b_and 456 456 37 (get_c9 42 (by decide)), b_and 455 453 449 (get_c9 41 (by decide)), b_not 448 369 (get_c9 34 (by decide))]

def WalkIn (n m : ℕ) (S : ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u < n ∧ S u ∧ u = v
  | k + 1, u, v => v < n ∧ S v ∧ ∃ w, WalkIn n m S k u w ∧ adj m w v = true

lemma walkIn_bounds {n m : ℕ} {S : ℕ → Prop} {k u v : ℕ} (hw : WalkIn n m S k u v) :
    u < n ∧ S u ∧ v < n ∧ S v := by
  induction k generalizing v with
  | zero =>
    rcases hw with ⟨hu, hSu, rfl⟩
    exact ⟨hu, hSu, hu, hSu⟩
  | succ k ih =>
    rcases hw with ⟨hv, hSv, w, hwk, _⟩
    have hb := ih hwk
    exact ⟨hb.1, hb.2.1, hv, hSv⟩

lemma walkIn_trans {n m : ℕ} {S : ℕ → Prop} {k1 k2 u v w : ℕ}
    (h1 : WalkIn n m S k1 u v) (h2 : WalkIn n m S k2 v w) :
    WalkIn n m S (k1 + k2) u w := by
  induction k2 generalizing w with
  | zero =>
    rcases h2 with ⟨_, _, rfl⟩
    simpa using h1
  | succ k2 ih =>
    rcases h2 with ⟨hw, hSw, x, hwx, hxw⟩
    exact ⟨hw, hSw, x, ih hwx, hxw⟩

lemma walkIn_rev {n m : ℕ} {S : ℕ → Prop} {k u v : ℕ}
    (hw : WalkIn n m S k u v) : WalkIn n m S k v u := by
  induction k generalizing v with
  | zero =>
    rcases hw with ⟨hu, hSu, rfl⟩
    exact ⟨hu, hSu, rfl⟩
  | succ k ih =>
    rcases hw with ⟨hv, hSv, w, hwk, hwv⟩
    have hbw := walkIn_bounds hwk
    have h1 : WalkIn n m S 1 v w := ⟨hbw.2.2.1, hbw.2.2.2, v, ⟨hv, hSv, rfl⟩, by rw [adj_symm]; exact hwv⟩
    have hcomp := walkIn_trans h1 (ih hwk)
    rwa [Nat.add_comm] at hcomp

lemma walkIn_twoCol_sound {n m : ℕ} {S : ℕ → Prop} {f : ℕ → Bool}
    (hf : ∀ u v, u < n → v < n → S u → S v → adj m u v = true → f u ≠ f v)
    {k u v : ℕ} (hw : WalkIn n m S k u v) :
    (k % 2 = 0 → f u = f v) ∧ (k % 2 = 1 → f u ≠ f v) := by
  induction k generalizing v with
  | zero =>
    rcases hw with ⟨_, _, rfl⟩
    simp
  | succ k ih =>
    rcases hw with ⟨hv, hSv, w, hwk, hwv⟩
    have hbw := walkIn_bounds hwk
    have hne : f w ≠ f v := hf w v hbw.2.2.1 hv hbw.2.2.2 hSv hwv
    have hih := ih hwk
    constructor
    · intro hev
      have hodd : k % 2 = 1 := by omega
      have h1 := hih.2 hodd
      cases hfu : f u <;> cases hfw : f w <;> cases hfv : f v <;> simp_all
    · intro hodd
      have hev : k % 2 = 0 := by omega
      have h1 := hih.1 hev
      rw [h1]; exact hne

lemma walkIn_split {n m : ℕ} {S : ℕ → Prop} {k u v : ℕ} (hw : WalkIn n m S k u v) :
    ∃ g : Fin (k + 1) → Fin n,
      ∀ i : Fin (k + 1), WalkIn n m S i.val u (g i).val ∧ WalkIn n m S (k - i.val) (g i).val v := by
  induction k generalizing v with
  | zero =>
    rcases hw with ⟨hu, hSu, rfl⟩
    refine ⟨fun _ => ⟨u, hu⟩, fun i => ?_⟩
    have hi : i.val = 0 := by omega
    simp [hi, WalkIn, hu, hSu]
  | succ k ih =>
    rcases hw with ⟨hv, hSv, w, hwk, hwv⟩
    obtain ⟨g, hg⟩ := ih hwk
    refine ⟨fun i => if hi : i.val ≤ k then g ⟨i.val, by omega⟩ else ⟨v, hv⟩, fun i => ?_⟩
    by_cases hi : i.val ≤ k
    · simp only [hi, ↓reduceDIte]
      have hgi := hg ⟨i.val, by omega⟩
      refine ⟨hgi.1, ?_⟩
      have hsub : k + 1 - i.val = (k - i.val) + 1 := by omega
      rw [hsub]
      exact ⟨hv, hSv, w, hgi.2, hwv⟩
    · have hieq : i.val = k + 1 := by omega
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [hieq, hnot, ↓reduceDIte, Nat.sub_self]
      exact ⟨⟨hv, hSv, w, hwk, hwv⟩, ⟨hv, hSv, rfl⟩⟩

lemma walkIn_short {n m : ℕ} {S : ℕ → Prop} {k u v : ℕ} (hw : WalkIn n m S k u v) :
    ∃ k' < n, WalkIn n m S k' u v := by
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hkn : k < n
    · exact ⟨k, hkn, hw⟩
    · obtain ⟨g, hg⟩ := walkIn_split hw
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (k + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
      have hlt : i.val < j.val ∨ j.val < i.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      rcases hlt with h1 | h1
      · have hcomp := walkIn_trans (hg i).1 (heq ▸ (hg j).2)
        have hsmall : i.val + (k - j.val) < k := by omega
        exact ih (i.val + (k - j.val)) hsmall hcomp
      · have hcomp := walkIn_trans (hg j).1 (heq.symm ▸ (hg i).2)
        have hsmall : j.val + (k - i.val) < k := by omega
        exact ih (j.val + (k - i.val)) hsmall hcomp

lemma twoCol_of_no_odd_walk {n m : ℕ} {S : ℕ → Prop}
    (hno : ∀ k u, k ≤ 2 * n → k % 2 = 1 → ¬ WalkIn n m S k u u) :
    ∃ f : ℕ → Bool, ∀ u v, u < n → v < n → S u → S v → adj m u v = true → f u ≠ f v := by
  classical
  let Reach (u v : ℕ) : Prop := ∃ k, WalkIn n m S k u v
  have hrep_ex : ∀ u, u < n ∧ S u → ∃ r, Reach r u := fun u hu => ⟨u, 0, hu.1, hu.2, rfl⟩
  let rep (u : ℕ) : ℕ := if h : u < n ∧ S u then Nat.find (hrep_ex u h) else 0
  have hrep_reach : ∀ u (h : u < n ∧ S u), Reach (rep u) u := fun u h => by
    simp only [rep, h, ↓reduceDIte]
    exact Nat.find_spec (hrep_ex u h)
  let dist (u : ℕ) : ℕ := if h : u < n ∧ S u then Nat.find (hrep_reach u h) else 0
  have hdist_walk : ∀ u (h : u < n ∧ S u), WalkIn n m S (dist u) (rep u) u := fun u h => by
    simp only [dist, h, ↓reduceDIte]
    exact Nat.find_spec (hrep_reach u h)
  have hdist_lt : ∀ u (h : u < n ∧ S u), dist u < n := fun u h => by
    obtain ⟨k', hk', hwk'⟩ := walkIn_short (hdist_walk u h)
    have hle : dist u ≤ k' := by
      simp only [dist, h, ↓reduceDIte]
      exact Nat.find_min' (hrep_reach u h) hwk'
    omega
  refine ⟨fun u => decide (dist u % 2 = 1), ?_⟩
  intro u v hu hv hSu hSv hadj heq
  have hru : rep u = rep v := by
    have hiff : ∀ r, Reach r u ↔ Reach r v := by
      intro r
      constructor
      · rintro ⟨k, hwk⟩
        exact ⟨k + 1, hv, hSv, u, hwk, hadj⟩
      · rintro ⟨k, hwk⟩
        exact ⟨k + 1, hu, hSu, v, hwk, by rw [adj_symm]; exact hadj⟩
    have hu' : u < n ∧ S u := ⟨hu, hSu⟩
    have hv' : v < n ∧ S v := ⟨hv, hSv⟩
    simp only [rep, hu', hv', ↓reduceDIte]
    apply le_antisymm
    · exact Nat.find_min' (hrep_ex u hu') ((hiff _).mpr (Nat.find_spec (hrep_ex v hv')))
    · exact Nat.find_min' (hrep_ex v hv') ((hiff _).mp (Nat.find_spec (hrep_ex u hu')))
  have hdu := hdist_walk u ⟨hu, hSu⟩
  have hdv := hdist_walk v ⟨hv, hSv⟩
  rw [← hru] at hdv
  have hdu_lt := hdist_lt u ⟨hu, hSu⟩
  have hdv_lt := hdist_lt v ⟨hv, hSv⟩
  have hpar : dist u % 2 = dist v % 2 := by
    dsimp only at heq
    by_cases h1 : dist u % 2 = 1
    · have h2 : decide (dist v % 2 = 1) = true := by rw [← heq]; exact decide_eq_true h1
      have h3 : dist v % 2 = 1 := of_decide_eq_true h2
      omega
    · have h2 : decide (dist v % 2 = 1) = false := by rw [← heq]; exact decide_eq_false h1
      have h3 : ¬ (dist v % 2 = 1) := of_decide_eq_false h2
      omega
  have hw1 : WalkIn n m S (dist u + 1) (rep u) v := ⟨hv, hSv, u, hdu, hadj⟩
  have hclosed : WalkIn n m S (dist u + 1 + dist v) (rep u) (rep u) :=
    walkIn_trans hw1 (walkIn_rev hdv)
  exact hno (dist u + 1 + dist v) (rep u) (by omega) (by omega) hclosed

def thirdCol (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

lemma thirdCol_ne_left {a b : Fin 3} (h : a ≠ b) : thirdCol a b ≠ a := by
  fin_cases a <;> fin_cases b <;> simp_all [thirdCol]

lemma thirdCol_ne_right {a b : Fin 3} (h : a ≠ b) : thirdCol a b ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all [thirdCol]

lemma thirdCol_comm (a b : Fin 3) : thirdCol a b = thirdCol b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma thirdCol_cases {a b : Fin 3} (h : a ≠ b) (c : Fin 3) :
    c = a ∨ c = b ∨ c = thirdCol a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [thirdCol]

lemma thirdCol_of_distinct {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    thirdCol a b = c := by
  rcases thirdCol_cases hab c with rfl | rfl | rfl
  · exact absurd rfl hac
  · exact absurd rfl hbc
  · rfl

def StepRel (n m : ℕ) (forb : Fin 3 → ℕ → Prop) (u : ℕ) (a : Fin 3) (v : ℕ) (b : Fin 3) : Prop :=
  u < n ∧ v < n ∧ a ≠ b ∧ ((u = v ∧ forb a u) ∨ (adj m u v = true ∧ forb (thirdCol a b) v))

def ImpPath (n m : ℕ) (forb : Fin 3 → ℕ → Prop) : ℕ → ℕ → Fin 3 → ℕ → Fin 3 → Prop
  | 0, u, a, v, b => u < n ∧ u = v ∧ a = b
  | k + 1, u, a, v, b => ∃ w c, ImpPath n m forb k u a w c ∧ StepRel n m forb w c v b

lemma impPath_bounds {n m : ℕ} {forb : Fin 3 → ℕ → Prop} {k u v : ℕ} {a b : Fin 3}
    (hp : ImpPath n m forb k u a v b) : u < n ∧ v < n := by
  induction k generalizing v b with
  | zero => exact ⟨hp.1, hp.2.1 ▸ hp.1⟩
  | succ k ih =>
    rcases hp with ⟨w, c, hpk, hs⟩
    exact ⟨(ih hpk).1, hs.2.1⟩

lemma impPath_trans {n m : ℕ} {forb : Fin 3 → ℕ → Prop} {k1 k2 u v w : ℕ} {a b c : Fin 3}
    (h1 : ImpPath n m forb k1 u a v b) (h2 : ImpPath n m forb k2 v b w c) :
    ImpPath n m forb (k1 + k2) u a w c := by
  induction k2 generalizing w c with
  | zero =>
    rcases h2 with ⟨_, rfl, rfl⟩
    simpa using h1
  | succ k2 ih =>
    rcases h2 with ⟨x, d, hx, hs⟩
    exact ⟨x, d, ih hx, hs⟩

lemma impPath_split {n m : ℕ} {forb : Fin 3 → ℕ → Prop} {k u v : ℕ} {a b : Fin 3}
    (hp : ImpPath n m forb k u a v b) :
    ∃ g : Fin (k + 1) → Fin n × Fin 3,
      ∀ i : Fin (k + 1),
        ImpPath n m forb i.val u a (g i).1.val (g i).2 ∧
        ImpPath n m forb (k - i.val) (g i).1.val (g i).2 v b := by
  induction k generalizing v b with
  | zero =>
    rcases hp with ⟨hu, rfl, rfl⟩
    refine ⟨fun _ => (⟨u, hu⟩, a), fun i => ?_⟩
    have hi : i.val = 0 := by omega
    simp [hi, ImpPath, hu]
  | succ k ih =>
    rcases hp with ⟨w, c, hpk, hs⟩
    obtain ⟨g, hg⟩ := ih hpk
    refine ⟨fun i => if hi : i.val ≤ k then g ⟨i.val, by omega⟩ else (⟨v, hs.2.1⟩, b), fun i => ?_⟩
    by_cases hi : i.val ≤ k
    · simp only [hi, ↓reduceDIte]
      have hgi := hg ⟨i.val, by omega⟩
      refine ⟨hgi.1, ?_⟩
      have hsub : k + 1 - i.val = (k - i.val) + 1 := by omega
      rw [hsub]
      exact ⟨w, c, hgi.2, hs⟩
    · have hieq : i.val = k + 1 := by omega
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [hieq, hnot, ↓reduceDIte, Nat.sub_self]
      exact ⟨⟨w, c, hpk, hs⟩, ⟨hs.2.1, rfl, rfl⟩⟩

lemma impPath_short {n m : ℕ} {forb : Fin 3 → ℕ → Prop} {k u v : ℕ} {a b : Fin 3}
    (hp : ImpPath n m forb k u a v b) :
    ∃ k' < 3 * n, ImpPath n m forb k' u a v b := by
  induction k using Nat.strong_induction_on generalizing v b with
  | _ k ih =>
    by_cases hkn : k < 3 * n
    · exact ⟨k, hkn, hp⟩
    · obtain ⟨g, hg⟩ := impPath_split hp
      have hcard : Fintype.card (Fin n × Fin 3) < Fintype.card (Fin (k + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
      have hlt : i.val < j.val ∨ j.val < i.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      rcases hlt with h1 | h1
      · have h2 := (hg j).2
        rw [← heq] at h2
        have hcomp := impPath_trans (hg i).1 h2
        exact ih (i.val + (k - j.val)) (by omega) hcomp
      · have h2 := (hg i).2
        rw [heq] at h2
        have hcomp := impPath_trans (hg j).1 h2
        exact ih (j.val + (k - i.val)) (by omega) hcomp

lemma impPath_sound {n m : ℕ} {forb : Fin 3 → ℕ → Prop} {f : ℕ → Fin 3}
    (hf_forb : ∀ u < n, ¬ forb (f u) u)
    (hf_adj : ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v)
    {k u v : ℕ} {a b : Fin 3} (hp : ImpPath n m forb k u a v b) :
    f u = a → f v = b := by
  induction k generalizing v b with
  | zero =>
    rcases hp with ⟨_, rfl, rfl⟩
    exact id
  | succ k ih =>
    rintro hfu
    rcases hp with ⟨w, c, hpk, huw, hvv, hcb, hstep⟩
    have hfw : f w = c := ih hpk hfu
    rcases hstep with ⟨rfl, hfc⟩ | ⟨hadj, hf3⟩
    · exact absurd (hfw ▸ hfc) (hf_forb w huw)
    · have hne1 : f v ≠ c := fun h => hf_adj w v huw hvv hadj (hfw.trans h.symm)
      have hne2 : f v ≠ thirdCol c b := fun h => hf_forb v hvv (h ▸ hf3)
      rcases thirdCol_cases hcb (f v) with h1 | h2 | h3
      · exact absurd h1 hne1
      · exact h2
      · exact absurd h3 hne2

def HPath (n : ℕ) (Hedge : ℕ → Bool → ℕ → Bool → Prop) : ℕ → ℕ → Bool → ℕ → Bool → Prop
  | 0, u, s, v, t => u < n ∧ u = v ∧ s = t
  | k + 1, u, s, v, t => ∃ w r, HPath n Hedge k u s w r ∧ Hedge w r v t

lemma hpath_trans {n : ℕ} {Hedge : ℕ → Bool → ℕ → Bool → Prop} {k1 k2 u v w : ℕ} {s t r : Bool}
    (h1 : HPath n Hedge k1 u s v t) (h2 : HPath n Hedge k2 v t w r) :
    HPath n Hedge (k1 + k2) u s w r := by
  induction k2 generalizing w r with
  | zero =>
    rcases h2 with ⟨_, rfl, rfl⟩
    simpa using h1
  | succ k2 ih =>
    rcases h2 with ⟨x, b, hx, he⟩
    exact ⟨x, b, ih hx, he⟩

lemma hpath_contra {n : ℕ} {Hedge : ℕ → Bool → ℕ → Bool → Prop}
    (hcontra : ∀ u s v t, Hedge u s v t → Hedge v (!t) u (!s))
    (hbd : ∀ u s v t, Hedge u s v t → u < n ∧ v < n)
    {k u v : ℕ} {s t : Bool} (hp : HPath n Hedge k u s v t) :
    HPath n Hedge k v (!t) u (!s) := by
  induction k generalizing v t with
  | zero =>
    rcases hp with ⟨hu, rfl, rfl⟩
    exact ⟨hu, rfl, rfl⟩
  | succ k ih =>
    rcases hp with ⟨w, r, hpk, he⟩
    have hv := (hbd w r v t he).2
    have h1 : HPath n Hedge 1 v (!t) w (!r) := ⟨v, !t, ⟨hv, rfl, rfl⟩, hcontra w r v t he⟩
    have hcomp := hpath_trans h1 (ih hpk)
    rwa [Nat.add_comm] at hcomp

lemma twoSat_complete {n m : ℕ} {forb : Fin 3 → ℕ → Prop}
    (hcov : ∀ u < n, ∃ r : Fin 3, forb r u)
    (hcons : ∀ u < n, ∃ a : Fin 3, ∀ b : Fin 3, b ≠ a → ∀ k ≤ 3 * n, ¬ ImpPath n m forb k u a u b) :
    ∃ f : ℕ → Fin 3, (∀ u < n, ¬ forb (f u) u) ∧
      ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  let rOf (u : ℕ) : Fin 3 := if h : u < n then Classical.choose (hcov u h) else 0
  have hrOf : ∀ u < n, forb (rOf u) u := fun u h => by
    simp only [rOf, h, ↓reduceDIte]
    exact Classical.choose_spec (hcov u h)
  let p0 (u : ℕ) : Fin 3 := if rOf u = 0 then 1 else 0
  let p1 (u : ℕ) : Fin 3 := if rOf u = 2 then 1 else 2
  have hp_ne : ∀ u, p0 u ≠ p1 u ∧ p0 u ≠ rOf u ∧ p1 u ≠ rOf u := by
    intro u
    dsimp only [p0, p1]
    generalize rOf u = r
    fin_cases r <;> decide
  let colOf (u : ℕ) (s : Bool) : Fin 3 := if s then p1 u else p0 u
  have hcol_ne : ∀ u s, colOf u s ≠ colOf u (!s) := by
    intro u s
    cases s <;> simp only [colOf, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · exact (hp_ne u).1
    · exact (hp_ne u).1.symm
  have hcol_third : ∀ u s, thirdCol (colOf u s) (colOf u (!s)) = rOf u := by
    intro u s
    apply thirdCol_of_distinct (hcol_ne u s)
    · cases s
      · exact (hp_ne u).2.1
      · exact (hp_ne u).2.2
    · cases s
      · exact (hp_ne u).2.2
      · exact (hp_ne u).2.1
  let Hedge (u : ℕ) (s : Bool) (v : ℕ) (t : Bool) : Prop :=
    u < n ∧ v < n ∧
      ((u = v ∧ t = !s ∧ forb (colOf u s) u) ∨
       (adj m u v = true ∧ colOf u s = colOf v (!t)))
  have hH_contra : ∀ u s v t, Hedge u s v t → Hedge v (!t) u (!s) := by
    intro u s v t ⟨hu, hv, h⟩
    refine ⟨hv, hu, ?_⟩
    rcases h with ⟨rfl, rfl, hf⟩ | ⟨hadj, hceq⟩
    · left; simp [hf]
    · right; refine ⟨by rw [adj_symm]; exact hadj, ?_⟩; simp [hceq.symm]
  have hH_step : ∀ u s v t, Hedge u s v t → StepRel n m forb u (colOf u s) v (colOf v t) := by
    intro u s v t ⟨hu, hv, h⟩
    rcases h with ⟨rfl, rfl, hf⟩ | ⟨hadj, hceq⟩
    · exact ⟨hu, hv, hcol_ne u s, Or.inl ⟨rfl, hf⟩⟩
    · refine ⟨hu, hv, ?_, Or.inr ⟨hadj, ?_⟩⟩
      · rw [hceq]; simpa using hcol_ne v (!t)
      · rw [hceq]
        have ht : thirdCol (colOf v (!t)) (colOf v t) = rOf v := by
          have := hcol_third v (!t)
          simpa using this
        rw [ht]
        exact hrOf v hv
  have hH_imp : ∀ k u s v t, HPath n Hedge k u s v t →
      ImpPath n m forb k u (colOf u s) v (colOf v t) := by
    intro k u s v t hp
    induction k generalizing v t with
    | zero =>
      rcases hp with ⟨hu, rfl, rfl⟩
      exact ⟨hu, rfl, rfl⟩
    | succ k ih =>
      rcases hp with ⟨w, b, hpk, he⟩
      exact ⟨w, colOf w b, ih w b hpk, hH_step w b v t he⟩
  let HReach (u : ℕ) (s : Bool) (v : ℕ) (t : Bool) : Prop := ∃ k, HPath n Hedge k u s v t
  have hHReach_trans : ∀ u s v t w r, HReach u s v t → HReach v t w r → HReach u s w r := by
    rintro u s v t w r ⟨k1, h1⟩ ⟨k2, h2⟩
    exact ⟨k1 + k2, hpath_trans h1 h2⟩
  have hHReach_contra : ∀ u s v t, HReach u s v t → HReach v (!t) u (!s) := by
    rintro u s v t ⟨k, h⟩
    exact ⟨k, hpath_contra hH_contra (fun _ _ _ _ he => ⟨he.1, he.2.1⟩) h⟩
  have hno_both : ∀ u < n, ¬ (HReach u false u true ∧ HReach u true u false) := by
    intro u hu ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
    obtain ⟨a, ha⟩ := hcons u hu
    have hnot_r : a ≠ rOf u := by
      intro heq
      subst heq
      have hs : ImpPath n m forb 1 u (rOf u) u (p0 u) :=
        ⟨u, rOf u, ⟨hu, rfl, rfl⟩, ⟨hu, hu, (hp_ne u).2.1.symm, Or.inl ⟨rfl, hrOf u hu⟩⟩⟩
      exact ha (p0 u) (hp_ne u).2.1 1 (by omega) hs
    have hor : a = p0 u ∨ a = p1 u := by
      rcases thirdCol_cases (hp_ne u).1 a with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have h3 : thirdCol (p0 u) (p1 u) = rOf u := hcol_third u false
        rw [h3] at h
        exact absurd h hnot_r
    rcases hor with rfl | rfl
    · obtain ⟨k', hk', hp'⟩ := impPath_short (hH_imp k1 u false u true h1)
      exact ha (p1 u) (hp_ne u).1.symm k' (by omega) hp'
    · obtain ⟨k', hk', hp'⟩ := impPath_short (hH_imp k2 u true u false h2)
      exact ha (p0 u) (hp_ne u).1 k' (by omega) hp'
  have hbuild : ∀ k ≤ n, ∃ A : ℕ → Bool → Prop,
      (∀ u s v t, A u s → HReach u s v t → A v t) ∧
      (∀ v, ¬ (A v false ∧ A v true)) ∧
      (∀ u < k, A u false ∨ A u true) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ _ => False, fun _ _ _ _ h => False.elim h, fun _ h => h.1, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨A, hcl, hco, htot⟩ := ih (by omega)
      have hkn : k < n := by omega
      by_cases hdone : A k false ∨ A k true
      · refine ⟨A, hcl, hco, fun u hu => ?_⟩
        by_cases huk : u < k
        · exact htot u huk
        · have : u = k := by omega
          subst this; exact hdone
      · have hnotf : ¬ A k false := fun h => hdone (Or.inl h)
        have hnott : ¬ A k true := fun h => hdone (Or.inr h)
        by_cases hbadf : HReach k false k true
        · have hnot_t : ¬ HReach k true k false := fun ht => hno_both k hkn ⟨hbadf, ht⟩
          refine ⟨fun v t => A v t ∨ HReach k true v t, ?_, ?_, ?_⟩
          · intro u s v t hu hhr
            rcases hu with huA | huR
            · exact Or.inl (hcl u s v t huA hhr)
            · exact Or.inr (hHReach_trans k true u s v t huR hhr)
          · intro v ⟨hf, ht⟩
            rcases hf with hfA | hfR <;> rcases ht with htA | htR
            · exact hco v ⟨hfA, htA⟩
            · have h1 := hHReach_contra k true v true htR
              exact hnotf (hcl v false k false hfA (by simpa using h1))
            · have h1 := hHReach_contra k true v false hfR
              exact hnotf (hcl v true k false htA (by simpa using h1))
            · have h1 := hHReach_contra k true v true htR
              exact hnot_t (hHReach_trans k true v false k false hfR (by simpa using h1))
          · intro u hu
            by_cases huk : u < k
            · rcases htot u huk with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
            · have : u = k := by omega
              subst this
              exact Or.inr (Or.inr ⟨0, hkn, rfl, rfl⟩)
        · refine ⟨fun v t => A v t ∨ HReach k false v t, ?_, ?_, ?_⟩
          · intro u s v t hu hhr
            rcases hu with huA | huR
            · exact Or.inl (hcl u s v t huA hhr)
            · exact Or.inr (hHReach_trans k false u s v t huR hhr)
          · intro v ⟨hf, ht⟩
            rcases hf with hfA | hfR <;> rcases ht with htA | htR
            · exact hco v ⟨hfA, htA⟩
            · have h1 := hHReach_contra k false v true htR
              exact hnott (hcl v false k true hfA (by simpa using h1))
            · have h1 := hHReach_contra k false v false hfR
              exact hnott (hcl v true k true htA (by simpa using h1))
            · have h1 := hHReach_contra k false v true htR
              exact hbadf (hHReach_trans k false v false k true hfR (by simpa using h1))
          · intro u hu
            by_cases huk : u < k
            · rcases htot u huk with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
            · have : u = k := by omega
              subst this
              exact Or.inl (Or.inr ⟨0, hkn, rfl, rfl⟩)
  obtain ⟨A, hcl, hco, htot⟩ := hbuild n le_rfl
  let assign (u : ℕ) : Bool := decide (A u true)
  have hA_assign : ∀ u < n, A u (assign u) := by
    intro u hu
    by_cases ht : A u true
    · simp only [assign, ht, decide_true]
    · simp only [assign, ht, decide_false]
      rcases htot u hu with hf | ht'
      · exact hf
      · exact absurd ht' ht
  refine ⟨fun u => colOf u (assign u), ?_, ?_⟩
  · intro u hu hforb
    have hAu := hA_assign u hu
    have he : Hedge u (assign u) u (!(assign u)) := ⟨hu, hu, Or.inl ⟨rfl, rfl, hforb⟩⟩
    have hAn := hcl u (assign u) u (!(assign u)) hAu ⟨1, u, assign u, ⟨hu, rfl, rfl⟩, he⟩
    cases ha : assign u
    · rw [ha] at hAu hAn; exact hco u ⟨hAu, by simpa using hAn⟩
    · rw [ha] at hAu hAn; exact hco u ⟨by simpa using hAn, hAu⟩
  · intro u v hu hv hadj hceq
    have hAu := hA_assign u hu
    have hAv := hA_assign v hv
    have he : Hedge u (assign u) v (!(assign v)) := ⟨hu, hv, Or.inr ⟨hadj, by simpa using hceq⟩⟩
    have hAn := hcl u (assign u) v (!(assign v)) hAu ⟨1, u, assign u, ⟨hu, rfl, rfl⟩, he⟩
    cases ha : assign v
    · rw [ha] at hAv hAn; exact hco v ⟨hAv, by simpa using hAn⟩
    · rw [ha] at hAv hAn; exact hco v ⟨by simpa using hAn, hAv⟩

lemma exists_three_of_card_ge_three {α : Type} [DecidableEq α] {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := h1
  have h2 : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := h2
  have h3 : ((S.erase a).erase b).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c, hc⟩ := h3
  simp only [Finset.mem_erase] at hb hc
  exact ⟨a, ha, b, hb.2, c, hc.2.2, hb.1.symm, hc.2.1.symm, hc.1.symm⟩

lemma exists_free_col {α : Type} [DecidableEq α] (S : Finset α) (f : α → Fin 3) (hcard : S.card ≤ 2) :
    ∃ col : Fin 3, ∀ u ∈ S, f u ≠ col := by
  have himg : (S.image f).card ≤ 2 := le_trans Finset.card_image_le hcard
  have hlt : (S.image f).card < (Finset.univ : Finset (Fin 3)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨col, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨col, fun u hu heq => hnot (Finset.mem_image.mpr ⟨u, hu, heq⟩)⟩

lemma threeCol_extend_twoDegen {n m : ℕ} (c : ℕ → Bool) (p : ℕ → ℕ)
    (hdeg : ∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
      u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
      (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False)
    (hcore : ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → c u = true → c v = true → adj m u v = true → f u ≠ f v) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  have hstep : ∀ k (D : Finset (Fin n)),
      (Finset.univ \ D).card = k →
      (∀ v : Fin n, c v.val = true → v ∈ D) →
      (∀ u v : Fin n, u ∈ D → c u.val = false → v ∉ D → p v.val ≤ p u.val) →
      (∃ f : ℕ → Fin 3, ∀ u v : Fin n, u ∈ D → v ∈ D → adj m u.val v.val = true → f u.val ≠ f v.val) →
      ∃ f : ℕ → Fin 3, ∀ u v : Fin n, adj m u.val v.val = true → f u.val ≠ f v.val := by
    intro k
    induction k with
    | zero =>
      intro D hk _ _ ⟨f, hf⟩
      have hfull : ∀ u : Fin n, u ∈ D := by
        intro u
        by_contra hu
        have hmem : u ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hpos : 0 < (Finset.univ \ D).card := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      exact ⟨f, fun u v hadj => hf u v (hfull u) (hfull v) hadj⟩
    | succ k ih =>
      intro D hk hcoreD hord ⟨f, hf⟩
      have hne : (Finset.univ \ D).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (Finset.univ \ D) (fun x : Fin n => p x.val) hne
      have hv_notD : v ∉ D := (Finset.mem_sdiff.mp hv_mem).2
      have hcv : c v.val = false := by
        cases h : c v.val
        · rfl
        · exact absurd (hcoreD v h) hv_notD
      let Nv := D.filter (fun u : Fin n => adj m v.val u.val = true)
      have hNv_le : Nv.card ≤ 2 := by
        by_contra hgt
        obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ Nv.card)
        simp only [Nv, Finset.mem_filter] at hu1 hu2 hu3
        have hp_ok : ∀ u : Fin n, u ∈ D → c u.val = true ∨ p v.val ≤ p u.val := by
          intro u huD
          cases hcu : c u.val
          · right; exact hord u v huD hcu hv_notD
          · left; rfl
        exact hdeg v.val u1.val u2.val u3.val v.isLt u1.isLt u2.isLt u3.isLt hcv
          (fun h => h12 (Fin.ext h)) (fun h => h13 (Fin.ext h)) (fun h => h23 (Fin.ext h))
          hu1.2 hu2.2 hu3.2 (hp_ok u1 hu1.1) (hp_ok u2 hu2.1) (hp_ok u3 hu3.1)
      obtain ⟨col, hcol⟩ := exists_free_col Nv (fun u => f u.val) hNv_le
      apply ih (insert v D)
      · have hsdiff : Finset.univ \ insert v D = (Finset.univ \ D).erase v := by
          ext x; simp [and_comm, and_left_comm]
        rw [hsdiff, Finset.card_erase_of_mem hv_mem, hk]; omega
      · intro w hcw; exact Finset.mem_insert_of_mem (hcoreD w hcw)
      · intro u w huD' hcu hw_not
        have hw_notD : w ∉ D := fun h => hw_not (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp huD' with rfl | huD
        · exact hv_max w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notD⟩)
        · exact hord u w huD hcu hw_notD
      · refine ⟨fun x => if x = v.val then col else f x, ?_⟩
        intro u w huD' hwD' hadj
        rcases Finset.mem_insert.mp huD' with rfl | huD <;> rcases Finset.mem_insert.mp hwD' with rfl | hwD
        · rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
        · have hne : w.val ≠ u.val := fun h => hv_notD (Fin.ext h ▸ hwD)
          simp only [↓reduceIte, hne]
          exact (hcol w (Finset.mem_filter.mpr ⟨hwD, hadj⟩)).symm
        · have hne : u.val ≠ w.val := fun h => hv_notD (Fin.ext h ▸ huD)
          simp only [hne, ↓reduceIte]
          exact hcol u (Finset.mem_filter.mpr ⟨huD, by rw [adj_symm]; exact hadj⟩)
        · have hne1 : u.val ≠ v.val := fun h => hv_notD (Fin.ext h ▸ huD)
          have hne2 : w.val ≠ v.val := fun h => hv_notD (Fin.ext h ▸ hwD)
          simp only [hne1, hne2, ↓reduceIte]
          exact hf u w huD hwD hadj
  obtain ⟨f, hf⟩ := hcore
  let D0 : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => c u.val = true)
  obtain ⟨f', hf'⟩ := hstep (Finset.univ \ D0).card D0 rfl
    (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    (fun u _ huD hcu => by simp [D0, hcu] at huD)
    ⟨f, fun u v hu hv hadj => hf u.val v.val u.isLt v.isLt (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hadj⟩
  exact ⟨f', fun u v hu hv hadj => hf' ⟨u, hu⟩ ⟨v, hv⟩ hadj⟩

lemma k4_free_of_nb_bip {n m : ℕ}
    (hnb : ∀ v < n, ∃ f : ℕ → Bool, ∀ x y, x < n → y < n →
      adj m v x = true → adj m v y = true → adj m x y = true → f x ≠ f y) :
    ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False := by
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd
  obtain ⟨f, hf⟩ := hnb a ha
  have h1 := hf b c hb hc hab hac hbc
  have h2 := hf b d hb hd hab had hbd
  have h3 := hf c d hc hd hac had hcd
  cases hfb : f b <;> cases hfc : f c <;> cases hfd : f d <;> simp_all

lemma threeCol_class1 {n m : ℕ}
    (hk4 : ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False)
    (hcls : ∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
      adj m u v = true → adj m v w = true → adj m u w = true) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  let prevNb (u : ℕ) : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => w.val < u ∧ adj m w.val u = true)
  have hlt3 : ∀ u < n, (prevNb u).card < 3 := by
    intro u hu
    by_contra hge
    obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ (prevNb u).card)
    simp only [prevNb, Finset.mem_filter] at hw1 hw2 hw3
    have ha12 : adj m w1.val w2.val = true :=
      hcls w1.val u w2.val w1.isLt hu w2.isLt (fun h => h12 (Fin.ext h)) hw1.2.2 (by rw [adj_symm]; exact hw2.2.2)
    have ha13 : adj m w1.val w3.val = true :=
      hcls w1.val u w3.val w1.isLt hu w3.isLt (fun h => h13 (Fin.ext h)) hw1.2.2 (by rw [adj_symm]; exact hw3.2.2)
    have ha23 : adj m w2.val w3.val = true :=
      hcls w2.val u w3.val w2.isLt hu w3.isLt (fun h => h23 (Fin.ext h)) hw2.2.2 (by rw [adj_symm]; exact hw3.2.2)
    exact hk4 u w1.val w2.val w3.val hu w1.isLt w2.isLt w3.isLt
      (by rw [adj_symm]; exact hw1.2.2) (by rw [adj_symm]; exact hw2.2.2) (by rw [adj_symm]; exact hw3.2.2)
      ha12 ha13 ha23
  refine ⟨fun u => if h : u < n then ⟨(prevNb u).card, hlt3 u h⟩ else 0, ?_⟩
  intro u v hu hv hadj
  have hne_uv : u ≠ v := fun h => by subst h; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
  have hstrict : ∀ a b, a < n → b < n → a < b → adj m a b = true → (prevNb a).card < (prevNb b).card := by
    intro a b ha hb hab habE
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [prevNb, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨by omega, hcls w.val a b w.isLt ha hb (by omega) hw.2 habE⟩
    · intro heq
      have hmem : (⟨a, ha⟩ : Fin n) ∈ prevNb b := by simp [prevNb, hab, habE]
      rw [← heq] at hmem
      simp [prevNb] at hmem
  simp only [hu, hv, ↓reduceDIte]
  rcases Nat.lt_or_gt_of_ne hne_uv with hlt | hgt
  · have := hstrict u v hu hv hlt hadj
    intro heq; simp only [Fin.mk.injEq] at heq; omega
  · have := hstrict v u hv hu hgt (by rw [adj_symm]; exact hadj)
    intro heq; simp only [Fin.mk.injEq] at heq; omega

lemma threeCol_multipartite_subset {n m : ℕ} (C : ℕ → Bool)
    (hk4 : ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False)
    (hcls : ∀ u v w : ℕ, u < n → v < n → w < n → C u = true → C v = true → C w = true →
      u ≠ v → v ≠ w → u ≠ w → adj m u v = false → adj m v w = false → adj m u w = false) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → C u = true → C v = true → adj m u v = true → f u ≠ f v := by
  classical
  have hex : ∀ u, u < n ∧ C u = true → ∃ w, w < n ∧ C w = true ∧ adj m w u = false :=
    fun u hu => ⟨u, hu.1, hu.2, adj_irrefl m u⟩
  let rep (u : ℕ) : ℕ := if h : u < n ∧ C u = true then Nat.find (hex u h) else 0
  have hrep_spec : ∀ u (h : u < n ∧ C u = true), rep u < n ∧ C (rep u) = true ∧ adj m (rep u) u = false :=
    fun u h => by simp only [rep, h, ↓reduceDIte]; exact Nat.find_spec (hex u h)
  have hrep_min : ∀ u (h : u < n ∧ C u = true) w, w < n → C w = true → adj m w u = false → rep u ≤ w :=
    fun u h w hw hCw hno => by simp only [rep, h, ↓reduceDIte]; exact Nat.find_min' (hex u h) ⟨hw, hCw, hno⟩
  have hrep_le : ∀ u (h : u < n ∧ C u = true), rep u ≤ u :=
    fun u h => hrep_min u h u h.1 h.2 (adj_irrefl m u)
  have hrep_idem : ∀ u (h : u < n ∧ C u = true), rep (rep u) = rep u := by
    intro u h
    have hs := hrep_spec u h
    have hr : rep u < n ∧ C (rep u) = true := ⟨hs.1, hs.2.1⟩
    apply le_antisymm (hrep_le (rep u) hr)
    have hs2 := hrep_spec (rep u) hr
    apply hrep_min u h (rep (rep u)) hs2.1 hs2.2.1
    by_cases h1 : rep (rep u) = rep u
    · rw [h1]; exact hs.2.2
    · by_cases h2 : rep u = u
      · have hcongr : adj m (rep (rep u)) (rep u) = adj m (rep (rep u)) u := congrArg (adj m (rep (rep u))) h2
        exact hcongr ▸ hs2.2.2
      · by_cases h3 : rep (rep u) = u
        · rw [h3]; exact adj_irrefl m u
        · exact hcls (rep (rep u)) (rep u) u hs2.1 hs.1 h.1 hs2.2.1 hs.2.1 h.2 h1 h2 h3 hs2.2.2 hs.2.2
  let R : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => C w.val = true ∧ rep w.val = w.val)
  have hR_clique : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → adj m a.val b.val = true := by
    intro a ha b hb hab
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hnot
    have hfalse : adj m a.val b.val = false := Bool.eq_false_iff.mpr hnot
    have h1 := hrep_min b.val ⟨b.isLt, hb.1⟩ a.val a.isLt ha.1 hfalse
    have h2 := hrep_min a.val ⟨a.isLt, ha.1⟩ b.val b.isLt hb.1 (by rw [adj_symm]; exact hfalse)
    rw [hb.2] at h1; rw [ha.2] at h2
    exact hab (Fin.ext (le_antisymm h2 h1))
  have hR_le : R.card ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ R.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have h3 : 3 ≤ (R.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := exists_three_of_card_ge_three h3
    simp only [Finset.mem_erase] at hb hc hd
    exact hk4 a.val b.val c.val d.val a.isLt b.isLt c.isLt d.isLt
      (hR_clique a ha b hb.2 hb.1.symm) (hR_clique a ha c hc.2 hc.1.symm)
      (hR_clique a ha d hd.2 hd.1.symm) (hR_clique b hb.2 c hc.2 hbc)
      (hR_clique b hb.2 d hd.2 hbd) (hR_clique c hc.2 d hd.2 hcd)
  have hcol_lt : ∀ u (h : u < n ∧ C u = true), (R.filter (fun r : Fin n => r.val < rep u)).card < 3 := by
    intro u h
    have hs := hrep_spec u h
    have hrmem : (⟨rep u, hs.1⟩ : Fin n) ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hs.2.1, hrep_idem u h⟩
    have hss : R.filter (fun r : Fin n => r.val < rep u) ⊂ R := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have := hrmem; rw [← heq] at this; simp at this
    have := Finset.card_lt_card hss
    omega
  refine ⟨fun u => if h : u < n ∧ C u = true then ⟨(R.filter (fun r : Fin n => r.val < rep u)).card, hcol_lt u h⟩ else 0, ?_⟩
  intro u v hu hv hCu hCv hadj
  have hu' : u < n ∧ C u = true := ⟨hu, hCu⟩
  have hv' : v < n ∧ C v = true := ⟨hv, hCv⟩
  have hne_rep : rep u ≠ rep v := by
    intro heq
    have hsu := hrep_spec u hu'
    have hsv := hrep_spec v hv'
    rw [heq] at hsu
    by_cases h1 : u = rep v
    · subst h1; rw [hsv.2.2] at hadj; exact Bool.noConfusion hadj
    · by_cases h2 : rep v = v
      · rw [h2, adj_symm] at hsu; rw [hsu.2.2] at hadj; exact Bool.noConfusion hadj
      · by_cases h3 : u = v
        · subst h3; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
        · have hno := hcls u (rep v) v hu hsv.1 hv hCu hsv.2.1 hCv h1 h2 h3 (by rw [adj_symm]; exact hsu.2.2) hsv.2.2
          rw [hno] at hadj; exact Bool.noConfusion hadj
  dsimp only
  rw [dif_pos hu', dif_pos hv']
  have hstrict : ∀ a b, (ha : a < n ∧ C a = true) → (hb : b < n ∧ C b = true) → rep a < rep b →
      (R.filter (fun r : Fin n => r.val < rep a)).card < (R.filter (fun r : Fin n => r.val < rep b)).card := by
    intro a b ha hb hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, by omega⟩
    · have hsa := hrep_spec a ha
      have hmem : (⟨rep a, hsa.1⟩ : Fin n) ∈ R.filter (fun r : Fin n => r.val < rep b) := by
        simp only [Finset.mem_filter, R, Finset.mem_univ, true_and]
        exact ⟨⟨hsa.2.1, hrep_idem a ha⟩, hlt⟩
      rw [← heq] at hmem; simp at hmem
  rcases Nat.lt_or_gt_of_ne hne_rep with hlt | hgt
  · have := hstrict u v hu' hv' hlt
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · have := hstrict v u hv' hu' hgt
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega

lemma threeCol_class4 {n m : ℕ}
    (hk4 : ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False)
    (k : ℕ → Bool)
    (hsplit : ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → adj m u v = true) ∧
      (k u = false → k v = false → adj m u v = false)) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  let K : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => k u.val = true)
  have hK_le : K.card ≤ 3 := by
    by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have h3 : 3 ≤ (K.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := exists_three_of_card_ge_three h3
    simp only [Finset.mem_erase, K, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc hd
    have he : ∀ x y : Fin n, x ≠ y → k x.val = true → k y.val = true → adj m x.val y.val = true :=
      fun x y hne hx hy => (hsplit x.val y.val x.isLt y.isLt (fun h => hne (Fin.ext h))).1 hx hy
    exact hk4 a.val b.val c.val d.val a.isLt b.isLt c.isLt d.isLt
      (he a b hb.1.symm ha hb.2) (he a c hc.1.symm ha hc.2) (he a d hd.1.symm ha hd.2)
      (he b c hbc hb.2 hc.2) (he b d hbd hb.2 hd.2) (he c d hcd hc.2 hd.2)
  have hKcol_lt : ∀ u : Fin n, u ∈ K → (K.filter (fun w : Fin n => w.val < u.val)).card < 3 := by
    intro u hu
    have hss : K.filter (fun w : Fin n => w.val < u.val) ⊂ K := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have := hu; rw [← heq] at this; simp at this
    have := Finset.card_lt_card hss; omega
  let fK (u : Fin n) : Fin 3 :=
    if h : u ∈ K then ⟨(K.filter (fun w : Fin n => w.val < u.val)).card, hKcol_lt u h⟩ else 0
  have hfK_inj : ∀ u v : Fin n, u ∈ K → v ∈ K → u ≠ v → fK u ≠ fK v := by
    intro u v hu hv huv
    simp only [fK, hu, hv, ↓reduceDIte]
    have hstrict : ∀ a b : Fin n, a ∈ K → b ∈ K → a.val < b.val →
        (K.filter (fun w : Fin n => w.val < a.val)).card < (K.filter (fun w : Fin n => w.val < b.val)).card := by
      intro a b ha _ hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
      · have hmem : a ∈ K.filter (fun w : Fin n => w.val < b.val) := Finset.mem_filter.mpr ⟨ha, hlt⟩
        rw [← heq] at hmem; simp at hmem
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hstrict u v hu hv hlt
      intro heq; simp only [Fin.mk.injEq] at heq; omega
    · have := hstrict v u hv hu hgt
      intro heq; simp only [Fin.mk.injEq] at heq; omega
  have hI_free : ∀ u : Fin n, k u.val = false → ∃ col : Fin 3, ∀ w ∈ K, adj m u.val w.val = true → fK w ≠ col := by
    intro u hu
    let Ku := K.filter (fun w : Fin n => adj m u.val w.val = true)
    have hKu_le : Ku.card ≤ 2 := by
      by_contra hgt
      obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ Ku.card)
      simp only [Ku, K, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc hd
      have he : ∀ x y : Fin n, x ≠ y → k x.val = true → k y.val = true → adj m x.val y.val = true :=
        fun x y hne hx hy => (hsplit x.val y.val x.isLt y.isLt (fun h => hne (Fin.ext h))).1 hx hy
      exact hk4 u.val b.val c.val d.val u.isLt b.isLt c.isLt d.isLt
        hb.2 hc.2 hd.2 (he b c hbc hb.1 hc.1) (he b d hbd hb.1 hd.1) (he c d hcd hc.1 hd.1)
    obtain ⟨col, hcol⟩ := exists_free_col Ku fK hKu_le
    exact ⟨col, fun w hw hadj => hcol w (Finset.mem_filter.mpr ⟨hw, hadj⟩)⟩
  refine ⟨fun u => if hu : u < n then
      if hk : k u = true then fK ⟨u, hu⟩
      else Classical.choose (hI_free ⟨u, hu⟩ (Bool.eq_false_iff.mpr hk))
    else 0, ?_⟩
  intro u v hu hv hadj
  have huv : u ≠ v := fun h => by subst h; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
  simp only [hu, hv, ↓reduceDIte]
  by_cases hku : k u = true <;> by_cases hkv : k v = true
  · simp only [hku, hkv, ↓reduceDIte]
    exact hfK_inj ⟨u, hu⟩ ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv⟩) (fun h => huv (congrArg Fin.val h))
  · simp only [hku, hkv, ↓reduceDIte]
    have hsp := Classical.choose_spec (hI_free ⟨v, hv⟩ (Bool.eq_false_iff.mpr hkv))
    exact hsp ⟨u, hu⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩) (by rw [adj_symm]; exact hadj)
  · simp only [hku, hkv, ↓reduceDIte]
    have hsp := Classical.choose_spec (hI_free ⟨u, hu⟩ (Bool.eq_false_iff.mpr hku))
    exact (hsp ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv⟩) hadj).symm
  · have hno := (hsplit u v hu hv huv).2 (Bool.eq_false_iff.mpr hku) (Bool.eq_false_iff.mpr hkv)
    rw [hno] at hadj; exact Bool.noConfusion hadj

lemma seinsche {n m : ℕ}
    (hp4 : ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
      adj m a b = true → adj m b c = true → adj m c d = true →
      (adj m a c = true ∨ adj m b d = true ∨ adj m a d = true)) :
    ∀ k (S : Finset (Fin n)), S.card = k → 2 ≤ k →
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ((∀ a ∈ A, ∀ b ∈ B, adj m a.val b.val = false) ∨
         (∀ a ∈ A, ∀ b ∈ B, adj m a.val b.val = true)) := by
  classical
  have hcore : ∀ (E : Fin n → Fin n → Bool),
      (∀ x, E x x = false) → (∀ x y, E x y = E y x) →
      (∀ a b c d, a ≠ c → b ≠ d → a ≠ d → E a b = true → E b c = true → E c d = true →
        E a c = true ∨ E b d = true ∨ E a d = true) →
      ∀ k (S : Finset (Fin n)), S.card = k → 2 ≤ k →
        ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
          ((∀ a ∈ A, ∀ b ∈ B, E a b = false) ∨ (∀ a ∈ A, ∀ b ∈ B, E a b = true)) := by
    intro E hE_irrefl hE_symm hE_p4 k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro S hSk hk2
      by_cases hk2_eq : k = 2
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
        have hS_eq : ({a} : Finset (Fin n)) ∪ {b} = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp only [Finset.mem_union, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hba.symm)]; simp; omega
        refine ⟨{a}, {b}, Finset.singleton_nonempty a, Finset.singleton_nonempty b,
          Finset.disjoint_singleton.mpr hba.symm, hS_eq, ?_⟩
        cases hab : E a b
        · left; intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact hab
        · right; intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact hab
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase v
        have hS'card : S'.card = k - 1 := by rw [Finset.card_erase_of_mem hvS, hSk]
        obtain ⟨A, B, hAne, hBne, hABdisj, hABun, hABedge⟩ := ih (k - 1) (by omega) S' hS'card (by omega)
        have hv_notA : v ∉ A := fun h => (Finset.mem_erase.mp (hABun ▸ Finset.mem_union_left B h)).1 rfl
        have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (hABun ▸ Finset.mem_union_right A h)).1 rfl
        have hstep_disj : ∀ (F : Fin n → Fin n → Bool),
            (∀ x, F x x = false) → (∀ x y, F x y = F y x) →
            (∀ a b c d, a ≠ c → b ≠ d → a ≠ d → F a b = true → F b c = true → F c d = true →
              F a c = true ∨ F b d = true ∨ F a d = true) →
            (∀ a ∈ A, ∀ b ∈ B, F a b = false) →
            ∃ X Y : Finset (Fin n), X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = S ∧
              ((∀ a ∈ X, ∀ b ∈ Y, F a b = false) ∨ (∀ a ∈ X, ∀ b ∈ Y, F a b = true)) := by
          intro F hFir hFsy hFp4 hnoAB
          by_cases hvA_none : ∀ a ∈ A, F v a = false
          · refine ⟨A, insert v B, hAne, Finset.insert_nonempty v B, ?_, ?_, Or.inl ?_⟩
            · exact Finset.disjoint_insert_right.mpr ⟨hv_notA, hABdisj⟩
            · rw [Finset.union_insert, hABun, Finset.insert_erase hvS]
            · intro a ha b hb
              rcases Finset.mem_insert.mp hb with rfl | hbB
              · rw [hFsy]; exact hvA_none a ha
              · exact hnoAB a ha b hbB
          · by_cases hvB_none : ∀ b ∈ B, F v b = false
            · refine ⟨insert v A, B, Finset.insert_nonempty v A, hBne, ?_, ?_, Or.inl ?_⟩
              · exact Finset.disjoint_insert_left.mpr ⟨hv_notB, hABdisj⟩
              · rw [Finset.insert_union, hABun, Finset.insert_erase hvS]
              · intro a ha b hb
                rcases Finset.mem_insert.mp ha with rfl | haA
                · exact hvB_none b hb
                · exact hnoAB a haA b hb
            · push_neg at hvA_none hvB_none
              obtain ⟨a0, ha0A, hFva0⟩ := hvA_none
              obtain ⟨b0, hb0B, hFvb0⟩ := hvB_none
              have hFva0' : F v a0 = true := Bool.eq_true_of_not_eq_false hFva0
              have hFvb0' : F v b0 = true := Bool.eq_true_of_not_eq_false hFvb0

              let M := S'.filter (fun x => F v x = true)
              let U := S'.filter (fun x => F v x = false)
              by_cases hU : U.Nonempty
              · refine ⟨U, insert v M, hU, Finset.insert_nonempty v M, ?_, ?_, Or.inl ?_⟩
                · rw [Finset.disjoint_insert_right]
                  refine ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl, ?_⟩
                  rw [Finset.disjoint_left]
                  intro x hxU hxM
                  simp only [U, M, Finset.mem_filter] at hxU hxM
                  rw [hxU.2] at hxM; exact Bool.noConfusion hxM.2
                · ext x
                  simp only [Finset.mem_union, Finset.mem_insert, U, M, Finset.mem_filter, S', Finset.mem_erase]
                  constructor
                  · rintro (⟨⟨_, hxS⟩, _⟩ | rfl | ⟨⟨_, hxS⟩, _⟩) <;> assumption
                  · intro hxS
                    by_cases hxv : x = v
                    · exact Or.inr (Or.inl hxv)
                    · cases hFx : F v x
                      · exact Or.inl ⟨⟨hxv, hxS⟩, rfl⟩
                      · exact Or.inr (Or.inr ⟨⟨hxv, hxS⟩, rfl⟩)
                · intro y hyU x hxM'
                  have hyS' := (Finset.mem_filter.mp hyU).1
                  have hFvy : F v y = false := (Finset.mem_filter.mp hyU).2
                  rcases Finset.mem_insert.mp hxM' with rfl | hxM
                  · rw [hFsy]; exact hFvy
                  · have hxS' := (Finset.mem_filter.mp hxM).1
                    have hFvx : F v x = true := (Finset.mem_filter.mp hxM).2
                    by_contra hnot
                    have hFyx : F y x = true := Bool.eq_true_of_not_eq_false hnot
                    have hxAB : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hABun.symm ▸ hxS')
                    have hyAB : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (hABun.symm ▸ hyS')
                    rcases hxAB with hxA | hxB <;> rcases hyAB with hyA | hyB
                    ·
                      have hne_b0x : b0 ≠ x := fun h => Finset.disjoint_left.mp hABdisj hxA (h ▸ hb0B)
                      have hne_vy : v ≠ y := fun h => (Finset.mem_erase.mp hyS').1 h.symm
                      have hne_b0y : b0 ≠ y := fun h => Finset.disjoint_left.mp hABdisj hyA (h ▸ hb0B)
                      have hor := hFp4 b0 v x y hne_b0x hne_vy hne_b0y
                        (by rw [hFsy]; exact hFvb0') hFvx (by rw [hFsy]; exact hFyx)
                      rcases hor with h1 | h2 | h3
                      · rw [hFsy, hnoAB x hxA b0 hb0B] at h1; exact Bool.noConfusion h1
                      · rw [hFvy] at h2; exact Bool.noConfusion h2
                      · rw [hFsy, hnoAB y hyA b0 hb0B] at h3; exact Bool.noConfusion h3
                    · rw [hFsy, hnoAB x hxA y hyB] at hFyx; exact Bool.noConfusion hFyx
                    · rw [hnoAB y hyA x hxB] at hFyx; exact Bool.noConfusion hFyx
                    ·
                      have hne_a0x : a0 ≠ x := fun h => Finset.disjoint_left.mp hABdisj ha0A (h ▸ hxB)
                      have hne_vy : v ≠ y := fun h => (Finset.mem_erase.mp hyS').1 h.symm
                      have hne_a0y : a0 ≠ y := fun h => Finset.disjoint_left.mp hABdisj ha0A (h ▸ hyB)
                      have hor := hFp4 a0 v x y hne_a0x hne_vy hne_a0y
                        (by rw [hFsy]; exact hFva0') hFvx (by rw [hFsy]; exact hFyx)
                      rcases hor with h1 | h2 | h3
                      · rw [hnoAB a0 ha0A x hxB] at h1; exact Bool.noConfusion h1
                      · rw [hFvy] at h2; exact Bool.noConfusion h2
                      · rw [hnoAB a0 ha0A y hyB] at h3; exact Bool.noConfusion h3
              ·
                refine ⟨{v}, S', Finset.singleton_nonempty v, Finset.card_pos.mp (by omega), ?_, ?_, Or.inr ?_⟩
                · simp [S']
                · rw [Finset.singleton_union, Finset.insert_erase hvS]
                · intro x hx y hy
                  simp only [Finset.mem_singleton] at hx; subst hx
                  cases hFxy : F x y
                  · exact absurd ⟨y, Finset.mem_filter.mpr ⟨hy, hFxy⟩⟩ hU
                  · rfl
        rcases hABedge with hno | hyes
        · exact hstep_disj E hE_irrefl hE_symm hE_p4 hno
        ·
          let Ebar (x y : Fin n) : Bool := decide (x ≠ y) && !(E x y)
          have hEb_ir : ∀ x, Ebar x x = false := fun x => by simp [Ebar]
          have hEb_sy : ∀ x y, Ebar x y = Ebar y x := by
            intro x y
            by_cases h : x = y
            · subst h; simp [Ebar]
            · simp [Ebar, h, Ne.symm h, hE_symm x y]
          have hEb_p4 : ∀ a b c d, a ≠ c → b ≠ d → a ≠ d → Ebar a b = true → Ebar b c = true → Ebar c d = true →
              Ebar a c = true ∨ Ebar b d = true ∨ Ebar a d = true := by
            intro a b c d hac hbd had hab hbc hcd
            simp only [Ebar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hab hbc hcd ⊢
            by_contra hnone
            have h1 : E a c = true := Bool.eq_true_of_not_eq_false (fun hf => hnone (Or.inl ⟨hac, hf⟩))
            have h2 : E b d = true := Bool.eq_true_of_not_eq_false (fun hf => hnone (Or.inr (Or.inl ⟨hbd, hf⟩)))
            have h3 : E a d = true := Bool.eq_true_of_not_eq_false (fun hf => hnone (Or.inr (Or.inr ⟨had, hf⟩)))
            have hor := hE_p4 c a d b hcd.1 hab.1 hbc.1.symm
              (by rw [hE_symm]; exact h1) h3 (by rw [hE_symm]; exact h2)
            rcases hor with h | h | h
            · rw [hcd.2] at h; exact Bool.noConfusion h
            · rw [hab.2] at h; exact Bool.noConfusion h
            · rw [hE_symm, hbc.2] at h; exact Bool.noConfusion h
          have hnoAB_bar : ∀ a ∈ A, ∀ b ∈ B, Ebar a b = false := by
            intro a ha b hb; simp [Ebar, hyes a ha b hb]
          obtain ⟨X, Y, hX, hY, hXYd, hXYu, hXYe⟩ := hstep_disj Ebar hEb_ir hEb_sy hEb_p4 hnoAB_bar
          refine ⟨X, Y, hX, hY, hXYd, hXYu, ?_⟩
          rcases hXYe with hbar_no | hbar_yes
          · right
            intro a ha b hb
            have hne : a ≠ b := fun h => Finset.disjoint_left.mp hXYd ha (h ▸ hb)
            have h0 := hbar_no a ha b hb
            simp [Ebar, hne] at h0
            exact h0
          · left
            intro a ha b hb
            have h0 := hbar_yes a ha b hb
            simp [Ebar] at h0
            exact h0.2
  exact hcore (fun x y => adj m x.val y.val) (fun x => adj_irrefl m x.val)
    (fun x y => adj_symm m x.val y.val)
    (fun a b c d hac hbd had hab hbc hcd =>
      hp4 a.val b.val c.val d.val a.isLt b.isLt c.isLt d.isLt
        (fun h => hac (Fin.ext h)) (fun h => hbd (Fin.ext h)) (fun h => had (Fin.ext h)) hab hbc hcd)

lemma threeCol_class5 {n m : ℕ}
    (hk4 : ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False)
    (hp4 : ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
      adj m a b = true → adj m b c = true → adj m c d = true →
      (adj m a c = true ∨ adj m b d = true ∨ adj m a d = true)) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  let IsClique (T : Finset (Fin n)) : Prop := ∀ a ∈ T, ∀ b ∈ T, a ≠ b → adj m a.val b.val = true
  have hcol : ∀ sz (S : Finset (Fin n)), S.card = sz → ∀ k : ℕ, 1 ≤ k →
      (∀ T : Finset (Fin n), T ⊆ S → IsClique T → T.card ≤ k) →
      ∃ f : Fin n → Fin k, ∀ u ∈ S, ∀ v ∈ S, adj m u.val v.val = true → f u ≠ f v := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | _ sz ih =>
      intro S hSsz k hk1 hclq
      by_cases hle1 : sz ≤ 1
      · refine ⟨fun _ => ⟨0, by omega⟩, fun u hu v hv hadj => ?_⟩
        have huv : u = v := by
          by_contra hne
          have hsub : ({u, v} : Finset (Fin n)) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have h2 : 2 ≤ S.card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at this; exact this
          omega
        subst huv; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
      · obtain ⟨A, B, hAne, hBne, hABd, hABu, hABe⟩ := seinsche hp4 sz S hSsz (by omega)
        have hAsz : A.card < sz := by
          have := Finset.card_union_of_disjoint hABd; rw [hABu, hSsz] at this
          have := Finset.card_pos.mpr hBne; omega
        have hBsz : B.card < sz := by
          have := Finset.card_union_of_disjoint hABd; rw [hABu, hSsz] at this
          have := Finset.card_pos.mpr hAne; omega
        have hAsub : A ⊆ S := hABu ▸ Finset.subset_union_left
        have hBsub : B ⊆ S := hABu ▸ Finset.subset_union_right
        rcases hABe with hno | hyes
        · obtain ⟨fA, hfA⟩ := ih A.card hAsz A rfl k hk1 (fun T hT => hclq T (hT.trans hAsub))
          obtain ⟨fB, hfB⟩ := ih B.card hBsz B rfl k hk1 (fun T hT => hclq T (hT.trans hBsub))
          refine ⟨fun u => if u ∈ A then fA u else fB u, ?_⟩
          intro u hu v hv hadj
          have hu' : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hABu.symm ▸ hu)
          have hv' : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (hABu.symm ▸ hv)
          rcases hu' with huA | huB <;> rcases hv' with hvA | hvB
          · simp only [huA, hvA, ↓reduceIte]; exact hfA u huA v hvA hadj
          · rw [hno u huA v hvB] at hadj; exact Bool.noConfusion hadj
          · rw [adj_symm, hno v hvA u huB] at hadj; exact Bool.noConfusion hadj
          · have huNA : u ∉ A := fun h => Finset.disjoint_left.mp hABd h huB
            have hvNA : v ∉ A := fun h => Finset.disjoint_left.mp hABd h hvB
            simp only [huNA, hvNA, ↓reduceIte]; exact hfB u huB v hvB hadj
        ·
          have hexA : ∃ c, ∀ T : Finset (Fin n), T ⊆ A → IsClique T → T.card ≤ c :=
            ⟨k, fun T hT => hclq T (hT.trans hAsub)⟩
          let wA := Nat.find hexA
          have hwA_ub : ∀ T : Finset (Fin n), T ⊆ A → IsClique T → T.card ≤ wA := Nat.find_spec hexA
          have hwA_ge1 : 1 ≤ wA := by
            obtain ⟨a, ha⟩ := hAne
            have h1 := hwA_ub {a} (Finset.singleton_subset_iff.mpr ha) (fun x hx y hy hxy => by simp at hx hy; subst hx; subst hy; exact absurd rfl hxy)
            simpa using h1
          have hwA_ex : ∃ TA : Finset (Fin n), TA ⊆ A ∧ IsClique TA ∧ TA.card = wA := by
            by_contra hnone
            have hlt : ∀ T : Finset (Fin n), T ⊆ A → IsClique T → T.card ≤ wA - 1 := by
              intro T hT hcl
              have hle := hwA_ub T hT hcl
              have hne : T.card ≠ wA := fun heq => hnone ⟨T, hT, hcl, heq⟩
              omega
            have hmin := Nat.find_min' hexA hlt
            omega
          obtain ⟨TA, hTAsub, hTAclq, hTAcard⟩ := hwA_ex
          have hwA_lt : wA < k := by
            obtain ⟨b, hb⟩ := hBne
            have hclq' : IsClique (insert b TA) := by
              intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxA <;> rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact absurd rfl hxy
              · rw [adj_symm]; exact hyes y (hTAsub hyA) x hb
              · exact hyes x (hTAsub hxA) y hb
              · exact hTAclq x hxA y hyA hxy
            have hb_notTA : b ∉ TA := fun h => Finset.disjoint_left.mp hABd (hTAsub h) hb
            have hsub' : insert b TA ⊆ S := Finset.insert_subset (hBsub hb) (hTAsub.trans hAsub)
            have hle := hclq (insert b TA) hsub' hclq'
            rw [Finset.card_insert_of_notMem hb_notTA, hTAcard] at hle
            omega
          have hB_ub : ∀ TB : Finset (Fin n), TB ⊆ B → IsClique TB → TB.card ≤ k - wA := by
            intro TB hTBsub hTBclq
            have hdisjT : Disjoint TA TB := Disjoint.mono hTAsub hTBsub hABd
            have hclqU : IsClique (TA ∪ TB) := by
              intro x hx y hy hxy
              rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
              · exact hTAclq x hxA y hyA hxy
              · exact hyes x (hTAsub hxA) y (hTBsub hyB)
              · rw [adj_symm]; exact hyes y (hTAsub hyA) x (hTBsub hxB)
              · exact hTBclq x hxB y hyB hxy
            have hle := hclq (TA ∪ TB) (Finset.union_subset (hTAsub.trans hAsub) (hTBsub.trans hBsub)) hclqU
            rw [Finset.card_union_of_disjoint hdisjT, hTAcard] at hle
            omega
          obtain ⟨fA, hfA⟩ := ih A.card hAsz A rfl wA hwA_ge1 hwA_ub
          obtain ⟨fB, hfB⟩ := ih B.card hBsz B rfl (k - wA) (by omega) hB_ub
          refine ⟨fun u => if u ∈ A then ⟨(fA u).val, by omega⟩ else ⟨wA + (fB u).val, by omega⟩, ?_⟩
          intro u hu v hv hadj
          have hu' : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hABu.symm ▸ hu)
          have hv' : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (hABu.symm ▸ hv)
          rcases hu' with huA | huB <;> rcases hv' with hvA | hvB
          · simp only [huA, hvA, ↓reduceIte]
            intro heq; simp only [Fin.mk.injEq] at heq; exact hfA u huA v hvA hadj (Fin.ext heq)
          · have hvNA : v ∉ A := fun h => Finset.disjoint_left.mp hABd h hvB
            simp only [huA, hvNA, ↓reduceIte]
            intro heq; simp only [Fin.mk.injEq] at heq; have := (fA u).isLt; omega
          · have huNA : u ∉ A := fun h => Finset.disjoint_left.mp hABd h huB
            simp only [huNA, hvA, ↓reduceIte]
            intro heq; simp only [Fin.mk.injEq] at heq; have := (fA v).isLt; omega
          · have huNA : u ∉ A := fun h => Finset.disjoint_left.mp hABd h huB
            have hvNA : v ∉ A := fun h => Finset.disjoint_left.mp hABd h hvB
            simp only [huNA, hvNA, ↓reduceIte]
            intro heq; simp only [Fin.mk.injEq] at heq
            exact hfB u huB v hvB hadj (Fin.ext (by omega))
  have hclq3 : ∀ T : Finset (Fin n), T ⊆ Finset.univ → IsClique T → T.card ≤ 3 := by
    intro T _ hT
    by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have h3 : 3 ≤ (T.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := exists_three_of_card_ge_three h3
    simp only [Finset.mem_erase] at hb hc hd
    exact hk4 a.val b.val c.val d.val a.isLt b.isLt c.isLt d.isLt
      (hT a ha b hb.2 hb.1.symm) (hT a ha c hc.2 hc.1.symm) (hT a ha d hd.2 hd.1.symm)
      (hT b hb.2 c hc.2 hbc) (hT b hb.2 d hd.2 hbd) (hT c hc.2 d hd.2 hcd)
  obtain ⟨f, hf⟩ := hcol (Finset.univ : Finset (Fin n)).card Finset.univ rfl 3 (by omega) hclq3
  exact ⟨fun u => if h : u < n then f ⟨u, h⟩ else 0, fun u v hu hv hadj => by
    simp only [hu, hv, ↓reduceDIte]; exact hf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _) hadj⟩

lemma threeCol_class6 {n m : ℕ}
    (hnb : ∀ v < n, ∃ f : ℕ → Bool, ∀ x y, x < n → y < n →
      adj m v x = true → adj m v y = true → adj m x y = true → f x ≠ f y)
    (s : ℕ → Bool) (hu : ∃ u < n, s u = true) (hv : ∃ v < n, s v = false)
    (hjoin : ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  have hk4 := k4_free_of_nb_bip hnb
  by_cases hA_ind : ∀ a1 a2, a1 < n → a2 < n → s a1 = true → s a2 = true → adj m a1 a2 = false
  · obtain ⟨a, ha, hsa⟩ := hu
    obtain ⟨g, hg⟩ := hnb a ha
    refine ⟨fun u => if s u = true then 0 else if g u then 1 else 2, ?_⟩
    intro x y hx hy hadj
    cases hsx : s x <;> cases hsy : s y
    · simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]
      have hne := hg x y hx hy (hjoin a x ha hx hsa hsx) (hjoin a y ha hy hsa hsy) hadj
      cases hgx : g x <;> cases hgy : g y <;> simp_all
    · simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]; cases g x <;> simp
    · simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]; cases g y <;> simp
    · rw [hA_ind x y hx hy hsx hsy] at hadj; exact Bool.noConfusion hadj
  · push Not at hA_ind
    obtain ⟨a1, a2, ha1, ha2, hsa1, hsa2, ha12⟩ := hA_ind
    have ha12' : adj m a1 a2 = true := Bool.eq_true_of_not_eq_false ha12
    have hB_ind : ∀ b1 b2, b1 < n → b2 < n → s b1 = false → s b2 = false → adj m b1 b2 = false := by
      intro b1 b2 hb1 hb2 hsb1 hsb2
      by_contra hnot
      have hb12 : adj m b1 b2 = true := Bool.eq_true_of_not_eq_false hnot
      exact hk4 a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12'
        (hjoin a1 b1 ha1 hb1 hsa1 hsb1) (hjoin a1 b2 ha1 hb2 hsa1 hsb2)
        (hjoin a2 b1 ha2 hb1 hsa2 hsb1) (hjoin a2 b2 ha2 hb2 hsa2 hsb2) hb12
    obtain ⟨b, hb, hsb⟩ := hv
    obtain ⟨g, hg⟩ := hnb b hb
    refine ⟨fun u => if s u = false then 0 else if g u then 1 else 2, ?_⟩
    intro x y hx hy hadj
    cases hsx : s x <;> cases hsy : s y
    · rw [hB_ind x y hx hy hsx hsy] at hadj; exact Bool.noConfusion hadj
    · simp only [hsx, hsy, ↓reduceIte, Bool.true_eq_false]; cases g y <;> simp
    · simp only [hsx, hsy, ↓reduceIte, Bool.true_eq_false]; cases g x <;> simp
    · simp only [hsx, hsy, Bool.true_eq_false, ↓reduceIte]
      have hne := hg x y hx hy (by rw [adj_symm]; exact hjoin x b hx hb hsx hsb)
        (by rw [adj_symm]; exact hjoin y b hy hb hsy hsb) hadj
      cases hgx : g x <;> cases hgy : g y <;> simp_all

lemma threeCol_class7 {n m : ℕ}
    (hnb : ∀ v < n, ∃ f : ℕ → Bool, ∀ x y, x < n → y < n →
      adj m v x = true → adj m v y = true → adj m x y = true → f x ≠ f y)
    (c : ℕ → Bool) (p : ℕ → ℕ)
    (hdeg : ∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
      u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
      (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False)
    (a : ℕ) (ha : a < n) (hca : c a = true)
    (huniv : ∀ v : ℕ, v < n → c v = true → v ≠ a → adj m a v = true) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  apply threeCol_extend_twoDegen c p hdeg
  obtain ⟨g, hg⟩ := hnb a ha
  refine ⟨fun u => if u = a then 0 else if g u then 1 else 2, ?_⟩
  intro u v hu hv hcu hcv hadj
  by_cases hua : u = a <;> by_cases hva : v = a
  · subst hua; subst hva; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
  · simp only [hua, hva, ↓reduceIte]; cases g v <;> decide
  · simp only [hua, hva, ↓reduceIte]; cases g u <;> decide
  · simp only [hua, hva, ↓reduceIte]
    have hne := hg u v hu hv (huniv u hu hcu hua) (huniv v hv hcv hva) hadj
    cases hgu : g u <;> cases hgv : g v <;> simp_all

lemma threeCol_class9 {n m : ℕ}
    (hk4 : ∀ a b c d, a < n → b < n → c < n → d < n →
      adj m a b = true → adj m a c = true → adj m a d = true →
      adj m b c = true → adj m b d = true → adj m c d = true → False)
    (p : ℕ → ℕ) (hinj : ∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v)
    (hpeo : ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
      adj m v u = true → adj m v w = true → p v < p u → p v < p w → adj m u w = true) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  classical
  have hstep : ∀ k (D : Finset (Fin n)),
      (Finset.univ \ D).card = k →
      (∀ u v : Fin n, u ∈ D → v ∉ D → p v.val < p u.val) →
      (∃ f : ℕ → Fin 3, ∀ u v : Fin n, u ∈ D → v ∈ D → adj m u.val v.val = true → f u.val ≠ f v.val) →
      ∃ f : ℕ → Fin 3, ∀ u v : Fin n, adj m u.val v.val = true → f u.val ≠ f v.val := by
    intro k
    induction k with
    | zero =>
      intro D hk _ ⟨f, hf⟩
      have hfull : ∀ u : Fin n, u ∈ D := by
        intro u; by_contra hu
        have hpos := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        omega
      exact ⟨f, fun u v hadj => hf u v (hfull u) (hfull v) hadj⟩
    | succ k ih =>
      intro D hk hord ⟨f, hf⟩
      have hne : (Finset.univ \ D).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (Finset.univ \ D) (fun x : Fin n => p x.val) hne
      have hv_notD : v ∉ D := (Finset.mem_sdiff.mp hv_mem).2
      let Nv := D.filter (fun u : Fin n => adj m v.val u.val = true)
      have hNv_le : Nv.card ≤ 2 := by
        by_contra hgt
        obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ Nv.card)
        simp only [Nv, Finset.mem_filter] at hu1 hu2 hu3
        have hp1 := hord u1 v hu1.1 hv_notD
        have hp2 := hord u2 v hu2.1 hv_notD
        have hp3 := hord u3 v hu3.1 hv_notD
        exact hk4 v.val u1.val u2.val u3.val v.isLt u1.isLt u2.isLt u3.isLt
          hu1.2 hu2.2 hu3.2
          (hpeo v.val u1.val u2.val v.isLt u1.isLt u2.isLt (fun h => h12 (Fin.ext h)) hu1.2 hu2.2 hp1 hp2)
          (hpeo v.val u1.val u3.val v.isLt u1.isLt u3.isLt (fun h => h13 (Fin.ext h)) hu1.2 hu3.2 hp1 hp3)
          (hpeo v.val u2.val u3.val v.isLt u2.isLt u3.isLt (fun h => h23 (Fin.ext h)) hu2.2 hu3.2 hp2 hp3)
      obtain ⟨col, hcol⟩ := exists_free_col Nv (fun u => f u.val) hNv_le
      apply ih (insert v D)
      · have hsdiff : Finset.univ \ insert v D = (Finset.univ \ D).erase v := by
          ext x; simp [and_comm, and_left_comm]
        rw [hsdiff, Finset.card_erase_of_mem hv_mem, hk]; omega
      · intro u w huD' hw_not
        have hw_notD : w ∉ D := fun h => hw_not (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp huD' with rfl | huD
        · have hle := hv_max w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notD⟩)
          have hne : w.val ≠ u.val := fun h => hw_not (Fin.ext h ▸ Finset.mem_insert_self u D)
          have hne_p := hinj w.val u.val w.isLt u.isLt hne
          omega
        · exact hord u w huD hw_notD
      · refine ⟨fun x => if x = v.val then col else f x, ?_⟩
        intro u w huD' hwD' hadj
        rcases Finset.mem_insert.mp huD' with rfl | huD <;> rcases Finset.mem_insert.mp hwD' with rfl | hwD
        · rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
        · have hne : w.val ≠ u.val := fun h => hv_notD (Fin.ext h ▸ hwD)
          simp only [↓reduceIte, hne]; exact (hcol w (Finset.mem_filter.mpr ⟨hwD, hadj⟩)).symm
        · have hne : u.val ≠ w.val := fun h => hv_notD (Fin.ext h ▸ huD)
          simp only [hne, ↓reduceIte]; exact hcol u (Finset.mem_filter.mpr ⟨huD, by rw [adj_symm]; exact hadj⟩)
        · have hne1 : u.val ≠ v.val := fun h => hv_notD (Fin.ext h ▸ huD)
          have hne2 : w.val ≠ v.val := fun h => hv_notD (Fin.ext h ▸ hwD)
          simp only [hne1, hne2, ↓reduceIte]; exact hf u w huD hwD hadj
  obtain ⟨f, hf⟩ := hstep (Finset.univ \ (∅ : Finset (Fin n))).card ∅ rfl
    (fun _ _ hu => by simp at hu) ⟨fun _ => 0, fun _ _ hu => by simp at hu⟩
  exact ⟨f, fun u v hu hv hadj => hf ⟨u, hu⟩ ⟨v, hv⟩ hadj⟩

lemma threeCol_class12 {n m : ℕ}
    (hnb : ∀ v < n, ∃ f : ℕ → Bool, ∀ x y, x < n → y < n →
      adj m v x = true → adj m v y = true → adj m x y = true → f x ≠ f y)
    (a : ℕ) (ha : a < n)
    (hnonnb : ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
      adj m a u = false → adj m a v = false → adj m u v = false) :
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  obtain ⟨g, hg⟩ := hnb a ha
  refine ⟨fun u => if adj m a u = true then (if g u then 1 else 2) else 0, ?_⟩
  intro u v hu hv hadj
  by_cases hau : adj m a u = true <;> by_cases hav : adj m a v = true
  · simp only [hau, hav, ↓reduceIte]
    have hne := hg u v hu hv hau hav hadj
    cases hgu : g u <;> cases hgv : g v <;> simp_all
  · simp only [hau, hav, ↓reduceIte]; cases g u <;> simp
  · simp only [hau, hav, ↓reduceIte]; cases g v <;> simp
  · have hauf : adj m a u = false := Bool.eq_false_iff.mpr hau
    have havf : adj m a v = false := Bool.eq_false_iff.mpr hav
    by_cases hua : u = a
    · subst hua; rw [hadj] at havf; exact Bool.noConfusion havf
    · by_cases hva : v = a
      · subst hva; rw [adj_symm, hadj] at hauf; exact Bool.noConfusion hauf
      · rw [hnonnb u v hu hv hua hva hauf havf] at hadj; exact Bool.noConfusion hadj

lemma engA_sound {n m : ℕ} :
    ∀ k (x1 x2 x3 x4 : Fin n),
      (M n m k 29 x1 x2 x3 x4 →
        ∃ len, len % 2 = 1 ∧ WalkIn n m (fun u => adj m x1.val u = true) len x2.val x3.val) ∧
      (M n m k 32 x1 x2 x3 x4 →
        ∃ len, 1 ≤ len ∧ len % 2 = 0 ∧ WalkIn n m (fun u => adj m x1.val u = true) len x2.val x4.val) := by
  intro k
  induction k with
  | zero =>
    intro x1 x2 x3 x4
    exact ⟨fun h => absurd h (B_zero n m myRules 29 x1 x2 x3 x4),
           fun h => absurd h (B_zero n m myRules 32 x1 x2 x3 x4)⟩
  | succ k ih =>
    intro x1 x2 x3 x4
    constructor
    · intro h
      rw [spec_oddN] at h
      rcases h with (hprev | ⟨⟨h12, h13⟩, h23⟩) | ⟨w, hev, ⟨h1w, h13⟩, h3w⟩
      · exact (ih x1 x2 x3 x4).1 hprev
      · exact ⟨1, rfl, x3.isLt, h13, x2.val, ⟨x2.isLt, h12, rfl⟩, h23⟩
      · obtain ⟨len, _, hpar, hw⟩ := (ih x1 x2 x3 w).2 hev
        exact ⟨len + 1, by omega, x3.isLt, h13, w.val, hw, by rw [adj_symm]; exact h3w⟩
    · intro h
      rw [spec_evenN] at h
      rcases h with hprev | ⟨w, hodd, ⟨h14, h1w⟩, hw4⟩
      · exact (ih x1 x2 x3 x4).2 hprev
      · obtain ⟨len, hpar, hw⟩ := (ih x1 x2 w x4).1 hodd
        exact ⟨len + 1, by omega, by omega, x4.isLt, h14, w.val, hw, hw4⟩

lemma engA_mono {n m : ℕ} (k : ℕ) (x1 x2 x3 x4 : Fin n) :
    (M n m k 29 x1 x2 x3 x4 → M n m (k + 1) 29 x1 x2 x3 x4) ∧
    (M n m k 32 x1 x2 x3 x4 → M n m (k + 1) 32 x1 x2 x3 x4) :=
  ⟨fun h => (spec_oddN n m k x1 x2 x3 x4).mpr (Or.inl (Or.inl h)),
   fun h => (spec_evenN n m k x1 x2 x3 x4).mpr (Or.inl h)⟩

lemma engA_complete {n m : ℕ} :
    ∀ len, 1 ≤ len → ∀ k, len ≤ k → ∀ x1 x2 x3 x4 : Fin n,
      (len % 2 = 1 → WalkIn n m (fun u => adj m x1.val u = true) len x2.val x3.val → M n m k 29 x1 x2 x3 x4) ∧
      (len % 2 = 0 → WalkIn n m (fun u => adj m x1.val u = true) len x2.val x4.val → M n m k 32 x1 x2 x3 x4) := by
  intro len
  induction len with
  | zero => intro h; omega
  | succ l ih =>
    intro _ k hlk x1 x2 x3 x4
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases l with
    | zero =>
      constructor
      · intro _ hw
        rcases hw with ⟨_, h13, w, ⟨_, h12, hEq⟩, hw3⟩
        subst hEq
        exact (spec_oddN n m k' x1 x2 x3 x4).mpr (Or.inl (Or.inr ⟨⟨h12, h13⟩, hw3⟩))
      · intro hpar; omega
    | succ l' =>
      constructor
      · intro hodd hw
        rcases hw with ⟨_, h13, w, hwl, hw3⟩
        have hbw := walkIn_bounds hwl
        have hev := (ih (by omega) k' (by omega) x1 x2 x3 ⟨w, hbw.2.2.1⟩).2 (by omega) hwl
        exact (spec_oddN n m k' x1 x2 x3 x4).mpr
          (Or.inr ⟨⟨w, hbw.2.2.1⟩, hev, ⟨hbw.2.2.2, h13⟩, by rw [adj_symm]; exact hw3⟩)
      · intro heven hw
        rcases hw with ⟨_, h14, w, hwl, hw4⟩
        have hbw := walkIn_bounds hwl
        have hodd := (ih (by omega) k' (by omega) x1 x2 ⟨w, hbw.2.2.1⟩ x4).1 (by omega) hwl
        exact (spec_evenN n m k' x1 x2 x3 x4).mpr
          (Or.inr ⟨⟨w, hbw.2.2.1⟩, hodd, ⟨h14, hbw.2.2.2⟩, hw4⟩)

lemma engA_iff {n m k : ℕ} (hk : 2 * n ≤ k + 1) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 37 x1 x2 x3 x4 ↔
      ∀ v < n, ∃ f : ℕ → Bool, ∀ u w, u < n → w < n →
        adj m v u = true → adj m v w = true → adj m u w = true → f u ≠ f w := by
  rw [spec_ans_A]
  constructor
  · intro hno v hv
    apply twoCol_of_no_odd_walk
    intro len u hlen hodd hw
    have hbu := walkIn_bounds hw
    have h1 : 1 ≤ len := by omega
    have hm := (engA_complete len h1 (k + 1) (by omega) ⟨v, hv⟩ ⟨u, hbu.1⟩ ⟨u, hbu.1⟩ x4).1 hodd hw
    exact hno ⟨⟨v, hv⟩, ⟨u, hbu.1⟩, ⟨u, hbu.1⟩, rfl, hm⟩
  · intro hall ⟨w1, w2, w3, heq, hm⟩
    have hw23 : w2 = w3 := Fin.ext heq
    subst hw23
    obtain ⟨len, hodd, hw⟩ := (engA_sound (k + 1) w1 w2 w2 x4).1 hm
    obtain ⟨f, hf⟩ := hall w1.val w1.isLt
    exact (walkIn_twoCol_sound hf hw).2 hodd rfl

lemma B_succ12 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 41 x1 x2 x3 x4 ↔ x2.val = x1.val + 1 := by
  rw [spec_succ12]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hgt : x1.val + 1 < x2.val := by omega
    exact hno ⟨⟨x1.val + 1, by omega⟩, by dsimp; omega, hgt⟩
  · intro heq
    refine ⟨by omega, fun ⟨w, h1, h2⟩ => by omega⟩

lemma B_succ21 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 45 x1 x2 x3 x4 ↔ x1.val = x2.val + 1 := by
  rw [spec_succ21]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hgt : x2.val + 1 < x1.val := by omega
    exact hno ⟨⟨x2.val + 1, by omega⟩, by dsimp; omega, hgt⟩
  · intro heq
    refine ⟨by omega, fun ⟨w, h1, h2⟩ => by omega⟩

lemma B_succ13 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 47 x1 x2 x3 x4 ↔ x3.val = x1.val + 1 := by
  rw [spec_succ13]
  constructor
  · rintro ⟨w, hwx, hs⟩
    rw [B_succ12] at hs; omega
  · intro heq
    exact ⟨x3, rfl, (B_succ12 x1 x3 x3 x4).mpr heq⟩

lemma B_succ32 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 49 x1 x2 x3 x4 ↔ x2.val = x3.val + 1 := by
  rw [spec_succ32]
  constructor
  · rintro ⟨w, hwx, hs⟩
    rw [B_succ12] at hs; omega
  · intro heq
    exact ⟨x3, rfl, (B_succ12 x3 x2 x3 x4).mpr heq⟩

lemma B_step2_12 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 51 x1 x2 x3 x4 ↔ x2.val = x1.val + 2 := by
  rw [spec_step2_12]
  constructor
  · rintro ⟨w, h1, h2⟩
    rw [B_succ13] at h1; rw [B_succ32] at h2; omega
  · intro heq
    refine ⟨⟨x1.val + 1, by omega⟩, (B_succ13 _ _ _ _).mpr rfl, (B_succ32 _ _ _ _).mpr (by omega)⟩

lemma B_step2_13 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 53 x1 x2 x3 x4 ↔ x3.val = x1.val + 2 := by
  rw [spec_step2_13]
  constructor
  · rintro ⟨w, hwx, hs⟩
    rw [B_step2_12] at hs; omega
  · intro heq
    exact ⟨x3, rfl, (B_step2_12 x1 x3 x3 x4).mpr heq⟩

lemma B_step3_12 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 55 x1 x2 x3 x4 ↔ x2.val = x1.val + 3 := by
  rw [spec_step3_12]
  constructor
  · rintro ⟨w, h1, h2⟩
    rw [B_step2_13] at h1; rw [B_succ32] at h2; omega
  · intro heq
    refine ⟨⟨x1.val + 2, by omega⟩, (B_step2_13 _ _ _ _).mpr rfl, (B_succ32 _ _ _ _).mpr (by omega)⟩

lemma B_G_B {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 63 x1 x2 x3 x4 ↔
      ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3 := by
  rw [spec_G_B]
  constructor
  · intro hno u v hu hv hadj
    by_contra hgt
    have hlt : v < u := by omega
    apply hno
    refine ⟨⟨v, hv⟩, ⟨u, hu⟩, ⟨by rw [adj_symm]; exact hadj, hlt⟩, ?_⟩
    rw [B_succ12, B_step2_12, B_step3_12]
    dsimp; omega
  · intro hbw ⟨w1, w2, ⟨hadj, hlt⟩, hnot⟩
    have hle := hbw w2.val w1.val w2.isLt w1.isLt (by rw [adj_symm]; exact hadj)
    rw [B_succ12, B_step2_12, B_step3_12] at hnot
    omega

lemma B_hasE1 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 67 x1 x2 x3 x4 ↔ 1 ≤ x1.val ∧ adj m (x1.val - 1) x1.val = true := by
  rw [spec_hasE1]
  constructor
  · rintro ⟨w1, hx1, w2, hs, hadj⟩
    rw [B_succ12] at hs
    have h1 : 1 ≤ x1.val := by omega
    have hw2 : w2.val = x1.val - 1 := by omega
    rw [hw2, ← hx1] at hadj
    exact ⟨h1, hadj⟩
  · rintro ⟨h1, hadj⟩
    refine ⟨x1, rfl, ⟨x1.val - 1, by omega⟩, (B_succ12 _ _ _ _).mpr (by dsimp; omega), hadj⟩

lemma B_hasE2 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 71 x1 x2 x3 x4 ↔ 2 ≤ x1.val ∧ adj m (x1.val - 2) x1.val = true := by
  rw [spec_hasE2]
  constructor
  · rintro ⟨w1, hx1, w2, hs, hadj⟩
    rw [B_step2_12] at hs
    have h2 : 2 ≤ x1.val := by omega
    have hw2 : w2.val = x1.val - 2 := by omega
    rw [hw2, ← hx1] at hadj
    exact ⟨h2, hadj⟩
  · rintro ⟨h2, hadj⟩
    refine ⟨x1, rfl, ⟨x1.val - 2, by omega⟩, (B_step2_12 _ _ _ _).mpr (by dsimp; omega), hadj⟩

lemma B_hasE3 {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 75 x1 x2 x3 x4 ↔ 3 ≤ x1.val ∧ adj m (x1.val - 3) x1.val = true := by
  rw [spec_hasE3]
  constructor
  · rintro ⟨w1, hx1, w2, hs, hadj⟩
    rw [B_step3_12] at hs
    have h3 : 3 ≤ x1.val := by omega
    have hw2 : w2.val = x1.val - 3 := by omega
    rw [hw2, ← hx1] at hadj
    exact ⟨h3, hadj⟩
  · rintro ⟨h3, hadj⟩
    refine ⟨x1, rfl, ⟨x1.val - 3, by omega⟩, (B_step3_12 _ _ _ _).mpr (by dsimp; omega), hadj⟩

lemma B_isFirst {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 80 x1 x2 x3 x4 ↔ x1.val = 0 := by
  rw [spec_isFirst]
  constructor
  · intro hno; by_contra hne; exact hno ⟨⟨0, by omega⟩, by dsimp; omega⟩
  · intro h0 ⟨w, hw⟩; omega

lemma B_isLast {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 82 x1 x2 x3 x4 ↔ x1.val + 1 = n := by
  rw [spec_isLast]
  constructor
  · intro hno; by_contra hne; exact hno ⟨⟨x1.val + 1, by omega⟩, by dsimp; omega⟩
  · intro hl ⟨w, hw⟩; omega

def Sidx : Fin 5 → ℕ
  | 0 => 116
  | 1 => 118
  | 2 => 124
  | 3 => 130
  | 4 => 134

def repB : Fin 5 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 1)
  | 2 => (0, 1, 0)
  | 3 => (0, 1, 1)
  | 4 => (0, 1, 2)

def canonB (a b c : Fin 3) : Fin 5 :=
  if a = b then (if b = c then 0 else 1)
  else if a = c then 2
  else if b = c then 3
  else 4

lemma canonB_recolor (a b c : Fin 3) :
    ∃ π : Fin 3 → Fin 3, Function.Injective π ∧
      π a = (repB (canonB a b c)).1 ∧
      π b = (repB (canonB a b c)).2.1 ∧
      π c = (repB (canonB a b c)).2.2 := by
  have hex : ∀ x y z : Fin 3,
      ∃ π : Fin 3 → Fin 3, (∀ u v, π u = π v → u = v) ∧
        π x = (repB (canonB x y z)).1 ∧
        π y = (repB (canonB x y z)).2.1 ∧
        π z = (repB (canonB x y z)).2.2 := by
    intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact ⟨id, fun _ _ h => h, rfl, rfl, rfl⟩
    · exact ⟨id, fun _ _ h => h, rfl, rfl, rfl⟩
    · exact ⟨![0, 2, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨id, fun _ _ h => h, rfl, rfl, rfl⟩
    · exact ⟨id, fun _ _ h => h, rfl, rfl, rfl⟩
    · exact ⟨id, fun _ _ h => h, rfl, rfl, rfl⟩
    · exact ⟨![0, 2, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![0, 2, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![0, 2, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 0, 2], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 0, 2], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 0, 2], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 0, 2], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 0, 2], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 0, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 0, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 0, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 0, 1], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 2, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 2, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 2, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 1, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 1, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 1, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![1, 2, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 1, 0], by decide, rfl, rfl, rfl⟩
    · exact ⟨![2, 1, 0], by decide, rfl, rfl, rfl⟩
  exact hex a b c

def MatchesB (n m : ℕ) (x : ℕ) (s : Fin 5) : Prop :=
  ∃ f : ℕ → Fin 3,
    (∀ u v, u ≤ x → v ≤ x → adj m u v = true → f u ≠ f v) ∧
    f x = (repB s).2.2 ∧
    (1 ≤ x → f (x - 1) = (repB s).2.1) ∧
    (2 ≤ x → f (x - 2) = (repB s).1)

lemma matchesB_step {n m : ℕ}
    (hbw : ∀ u v, u < n → v < n → adj m u v = true → u ≤ v + 3)
    {x : ℕ} (hx : x < n) (hx1 : 1 ≤ x) {j : Fin 5} (hprev : MatchesB n m (x - 1) j)
    (d : Fin 3)
    (he1 : adj m (x - 1) x = true → d ≠ (repB j).2.2)
    (he2 : 2 ≤ x → adj m (x - 2) x = true → d ≠ (repB j).2.1)
    (he3 : 3 ≤ x → adj m (x - 3) x = true → d ≠ (repB j).1) :
    MatchesB n m x (canonB (repB j).2.1 (repB j).2.2 d) := by
  obtain ⟨f, hf, hfc, hfb, hfa⟩ := hprev
  obtain ⟨π, hπinj, hπ1, hπ2, hπ3⟩ := canonB_recolor (repB j).2.1 (repB j).2.2 d
  let g (u : ℕ) : Fin 3 := if u = x then d else f u
  have hg : ∀ u v, u ≤ x → v ≤ x → adj m u v = true → g u ≠ g v := by
    intro u v hu hv hadj
    have huv : u ≠ v := fun h => by subst h; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
    by_cases hux : u = x
    · subst hux
      have hvlt : v < u := by omega
      have hvne : v ≠ u := by omega
      simp only [g, ↓reduceIte, hvne]
      have hle := hbw u v hx (by omega) hadj
      have hcases : v = u - 1 ∨ (2 ≤ u ∧ v = u - 2) ∨ (3 ≤ u ∧ v = u - 3) := by omega
      rcases hcases with rfl | ⟨hu2, rfl⟩ | ⟨hu3, rfl⟩
      · rw [hfc]; exact he1 (by rw [adj_symm]; exact hadj)
      · have : u - 2 = (u - 1) - 1 := by omega
        rw [this, hfb (by omega)]; exact he2 hu2 (by rw [adj_symm]; exact hadj)
      · have : u - 3 = (u - 1) - 2 := by omega
        rw [this, hfa (by omega)]; exact he3 hu3 (by rw [adj_symm]; exact hadj)
    · by_cases hvx : v = x
      · subst hvx
        simp only [g, hux, ↓reduceIte]
        have hle := hbw v u hx (by omega) (by rw [adj_symm]; exact hadj)
        have hcases : u = v - 1 ∨ (2 ≤ v ∧ u = v - 2) ∨ (3 ≤ v ∧ u = v - 3) := by omega
        rcases hcases with rfl | ⟨hv2, rfl⟩ | ⟨hv3, rfl⟩
        · rw [hfc]; exact (he1 hadj).symm
        · have : v - 2 = (v - 1) - 1 := by omega
          rw [this, hfb (by omega)]; exact (he2 hv2 hadj).symm
        · have : v - 3 = (v - 1) - 2 := by omega
          rw [this, hfa (by omega)]; exact (he3 hv3 hadj).symm
      · simp only [g, hux, hvx, ↓reduceIte]
        exact hf u v (by omega) (by omega) hadj
  refine ⟨fun u => π (g u), ?_, ?_, ?_, ?_⟩
  · intro u v hu hv hadj heq
    exact hg u v hu hv hadj (hπinj heq)
  · simp [g, hπ3]
  · intro _; simp only [g, show x - 1 ≠ x by omega, ↓reduceIte, hfc, hπ2]
  · intro hx2
    simp only [g, show x - 2 ≠ x by omega, ↓reduceIte]
    have : x - 2 = (x - 1) - 1 := by omega
    rw [this, hfb (by omega), hπ1]

lemma engB_sound {n m : ℕ}
    (hbw : ∀ u v, u < n → v < n → adj m u v = true → u ≤ v + 3) :
    ∀ k (x1 x2 x3 x4 : Fin n) (s : Fin 5),
      M n m k (Sidx s) x1 x2 x3 x4 → MatchesB n m x1.val s := by
  intro k
  induction k with
  | zero =>
    intro x1 x2 x3 x4 s h
    exact absurd h (B_zero n m myRules (Sidx s) x1 x2 x3 x4)
  | succ k ih =>
    have hprevS : ∀ (x1 x2 x3 x4 : Fin n) (j : Fin 5) (ridx : ℕ),
        (M n m (k + 1) ridx x1 x2 x3 x4 ↔
          ∃ w1 : Fin n, M n m (k + 1) 45 x1 w1 x3 x4 ∧ ∃ w2 : Fin n, w2.val = w1.val ∧ M n m k (Sidx j) w2 w1 x3 x4) →
        M n m (k + 1) ridx x1 x2 x3 x4 → 1 ≤ x1.val ∧ MatchesB n m (x1.val - 1) j := by
      intro x1 x2 x3 x4 j ridx hiff hr
      rw [hiff] at hr
      obtain ⟨w1, hs, w2, hw21, hmk⟩ := hr
      rw [B_succ21] at hs
      have hm := ih w2 w1 x3 x4 j hmk
      have hval : w2.val = x1.val - 1 := by omega
      rw [hval] at hm
      exact ⟨by omega, hm⟩
    intro x1 x2 x3 x4 s h
    fin_cases s
    ·
      dsimp only [Sidx] at h; rw [spec_S0] at h
      rcases h with ((hprev | hf0) | ⟨hp0, ⟨hn1, hn2⟩, hn3⟩) | ⟨hp3, hn1, hn2⟩
      · exact ih x1 x2 x3 x4 0 hprev
      · rw [B_isFirst] at hf0
        refine ⟨fun _ => 0, fun u v hu hv hadj => ?_, rfl, fun h => by omega, fun h => by omega⟩
        have : u = v := by omega
        subst this; rw [adj_irrefl] at hadj; exact Bool.noConfusion hadj
      · obtain ⟨hx1, hm0⟩ := hprevS x1 x2 x3 x4 0 91 (spec_prevS0 n m k x1 x2 x3 x4) hp0
        rw [B_hasE1] at hn1; rw [B_hasE2] at hn2; rw [B_hasE3] at hn3
        exact matchesB_step hbw x1.isLt hx1 hm0 0
          (fun he => absurd ⟨hx1, he⟩ hn1) (fun h2 he => absurd ⟨h2, he⟩ hn2) (fun h3 he => absurd ⟨h3, he⟩ hn3)
      · obtain ⟨hx1, hm3⟩ := hprevS x1 x2 x3 x4 3 103 (spec_prevS3 n m k x1 x2 x3 x4) hp3
        rw [B_hasE1] at hn1; rw [B_hasE2] at hn2
        exact matchesB_step hbw x1.isLt hx1 hm3 1
          (fun he => absurd ⟨hx1, he⟩ hn1) (fun h2 he => absurd ⟨h2, he⟩ hn2) (fun _ _ => by decide)
    ·
      dsimp only [Sidx] at h; rw [spec_S1] at h
      rcases h with (hprev | hp0) | hp3
      · exact ih x1 x2 x3 x4 1 hprev
      · obtain ⟨hx1, hm0⟩ := hprevS x1 x2 x3 x4 0 91 (spec_prevS0 n m k x1 x2 x3 x4) hp0
        exact matchesB_step hbw x1.isLt hx1 hm0 1 (fun _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
      · obtain ⟨hx1, hm3⟩ := hprevS x1 x2 x3 x4 3 103 (spec_prevS3 n m k x1 x2 x3 x4) hp3
        exact matchesB_step hbw x1.isLt hx1 hm3 2 (fun _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    ·
      dsimp only [Sidx] at h; rw [spec_S2] at h
      rcases h with ((hprev | ⟨hp1, hn2, hn3⟩) | ⟨hp2, hn2⟩) | ⟨hp4, hn2⟩
      · exact ih x1 x2 x3 x4 2 hprev
      · obtain ⟨hx1, hm1⟩ := hprevS x1 x2 x3 x4 1 95 (spec_prevS1 n m k x1 x2 x3 x4) hp1
        rw [B_hasE2] at hn2; rw [B_hasE3] at hn3
        exact matchesB_step hbw x1.isLt hx1 hm1 0
          (fun _ => by decide) (fun h2 he => absurd ⟨h2, he⟩ hn2) (fun h3 he => absurd ⟨h3, he⟩ hn3)
      · obtain ⟨hx1, hm2⟩ := hprevS x1 x2 x3 x4 2 99 (spec_prevS2 n m k x1 x2 x3 x4) hp2
        rw [B_hasE2] at hn2
        exact matchesB_step hbw x1.isLt hx1 hm2 1
          (fun _ => by decide) (fun h2 he => absurd ⟨h2, he⟩ hn2) (fun _ _ => by decide)
      · obtain ⟨hx1, hm4⟩ := hprevS x1 x2 x3 x4 4 107 (spec_prevS4 n m k x1 x2 x3 x4) hp4
        rw [B_hasE2] at hn2
        exact matchesB_step hbw x1.isLt hx1 hm4 1
          (fun _ => by decide) (fun h2 he => absurd ⟨h2, he⟩ hn2) (fun _ _ => by decide)
    ·
      dsimp only [Sidx] at h; rw [spec_S3] at h
      rcases h with ((hprev | ⟨hp1, hn1⟩) | ⟨hp2, hn1, hn3⟩) | ⟨hp4, hn1⟩
      · exact ih x1 x2 x3 x4 3 hprev
      · obtain ⟨hx1, hm1⟩ := hprevS x1 x2 x3 x4 1 95 (spec_prevS1 n m k x1 x2 x3 x4) hp1
        rw [B_hasE1] at hn1
        exact matchesB_step hbw x1.isLt hx1 hm1 1
          (fun he => absurd ⟨hx1, he⟩ hn1) (fun _ _ => by decide) (fun _ _ => by decide)
      · obtain ⟨hx1, hm2⟩ := hprevS x1 x2 x3 x4 2 99 (spec_prevS2 n m k x1 x2 x3 x4) hp2
        rw [B_hasE1] at hn1; rw [B_hasE3] at hn3
        exact matchesB_step hbw x1.isLt hx1 hm2 0
          (fun he => absurd ⟨hx1, he⟩ hn1) (fun _ _ => by decide) (fun h3 he => absurd ⟨h3, he⟩ hn3)
      · obtain ⟨hx1, hm4⟩ := hprevS x1 x2 x3 x4 4 107 (spec_prevS4 n m k x1 x2 x3 x4) hp4
        rw [B_hasE1] at hn1
        exact matchesB_step hbw x1.isLt hx1 hm4 2
          (fun he => absurd ⟨hx1, he⟩ hn1) (fun _ _ => by decide) (fun _ _ => by decide)
    ·
      dsimp only [Sidx] at h; rw [spec_S4] at h
      rcases h with ((hprev | hp1) | hp2) | ⟨hp4, hn3⟩
      · exact ih x1 x2 x3 x4 4 hprev
      · obtain ⟨hx1, hm1⟩ := hprevS x1 x2 x3 x4 1 95 (spec_prevS1 n m k x1 x2 x3 x4) hp1
        exact matchesB_step hbw x1.isLt hx1 hm1 2 (fun _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
      · obtain ⟨hx1, hm2⟩ := hprevS x1 x2 x3 x4 2 99 (spec_prevS2 n m k x1 x2 x3 x4) hp2
        exact matchesB_step hbw x1.isLt hx1 hm2 2 (fun _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
      · obtain ⟨hx1, hm4⟩ := hprevS x1 x2 x3 x4 4 107 (spec_prevS4 n m k x1 x2 x3 x4) hp4
        rw [B_hasE3] at hn3
        exact matchesB_step hbw x1.isLt hx1 hm4 0
          (fun _ => by decide) (fun _ _ => by decide) (fun h3 he => absurd ⟨h3, he⟩ hn3)

def stateOf (f : ℕ → Fin 3) : ℕ → Fin 5
  | 0 => 0
  | 1 => canonB (f 0) (f 0) (f 1)
  | x + 2 => canonB (f x) (f (x + 1)) (f (x + 2))

lemma engB_complete {n m : ℕ} {f : ℕ → Fin 3}
    (hf : ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v) :
    ∀ x (hx : x < n) k, x + 1 ≤ k → ∀ x2 x3 x4 : Fin n,
      M n m k (Sidx (stateOf f x)) ⟨x, hx⟩ x2 x3 x4 := by
  intro x
  induction x with
  | zero =>
    intro hx k hk x2 x3 x4
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    dsimp only [stateOf, Sidx]
    rw [spec_S0]
    exact Or.inl (Or.inl (Or.inr ((B_isFirst ⟨0, hx⟩ x2 x3 x4).mpr rfl)))
  | succ x ih =>
    intro hx k hk x2 x3 x4
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx' : x < n := by omega
    have hprev := ih hx' k' (by omega)
    let xcur : Fin n := ⟨x + 1, hx⟩
    let xprv : Fin n := ⟨x, hx'⟩
    have hmk_prev : ∀ (j : Fin 5) (ridx : ℕ),
        (M n m (k' + 1) ridx xcur x2 x3 x4 ↔
          ∃ w1 : Fin n, M n m (k' + 1) 45 xcur w1 x3 x4 ∧ ∃ w2 : Fin n, w2.val = w1.val ∧ M n m k' (Sidx j) w2 w1 x3 x4) →
        stateOf f x = j → M n m (k' + 1) ridx xcur x2 x3 x4 := by
      intro j ridx hiff hst
      rw [hiff]
      refine ⟨xprv, (B_succ21 xcur xprv x3 x4).mpr rfl, xprv, rfl, ?_⟩
      rw [← hst]; exact hprev xprv x3 x4
    have hE1_ne : M n m (k' + 1) 67 xcur x2 x3 x4 → f x ≠ f (x + 1) := by
      rw [B_hasE1]; rintro ⟨_, he⟩; exact hf x (x + 1) hx' hx he
    have hE2_ne : ∀ (h2 : 1 ≤ x), M n m (k' + 1) 71 xcur x2 x3 x4 → f (x - 1) ≠ f (x + 1) := by
      intro h2; rw [B_hasE2]; rintro ⟨_, he⟩
      have : x + 1 - 2 = x - 1 := by omega
      rw [this] at he; exact hf (x - 1) (x + 1) (by omega) hx he
    have hE3_ne : ∀ (h3 : 2 ≤ x), M n m (k' + 1) 75 xcur x2 x3 x4 → f (x - 2) ≠ f (x + 1) := by
      intro h3; rw [B_hasE3]; rintro ⟨_, he⟩
      have : x + 1 - 3 = x - 2 := by omega
      rw [this] at he; exact hf (x - 2) (x + 1) (by omega) hx he
    have hnoE2_zero : x = 0 → ¬ M n m (k' + 1) 71 xcur x2 x3 x4 := by
      intro hx0; rw [B_hasE2]; intro h; dsimp [xcur] at h; omega
    have hnoE3_lt2 : x < 2 → ¬ M n m (k' + 1) 75 xcur x2 x3 x4 := by
      intro hx2; rw [B_hasE3]; intro h; dsimp [xcur] at h; omega
    cases x with
    | zero =>

      have hp0 := hmk_prev 0 91 (spec_prevS0 n m k' xcur x2 x3 x4) rfl
      have hne2 := hnoE2_zero rfl
      have hne3 := hnoE3_lt2 (by omega)
      dsimp only [stateOf, canonB]
      by_cases h01 : f 0 = f 1
      · simp only [↓reduceIte, h01, Sidx]
        rw [spec_S0]
        exact Or.inl (Or.inr ⟨hp0, ⟨fun he1 => hE1_ne he1 h01, hne2⟩, hne3⟩)
      · simp only [↓reduceIte, h01, Sidx]
        rw [spec_S1]
        exact Or.inl (Or.inr hp0)
    | succ x1 =>
      cases x1 with
      | zero =>

        have hne3 := hnoE3_lt2 (by omega)
        have hE2' : M n m (k' + 1) 71 xcur x2 x3 x4 → f 0 ≠ f 2 := hE2_ne (by omega)
        have hE1' : M n m (k' + 1) 67 xcur x2 x3 x4 → f 1 ≠ f 2 := hE1_ne
        have hp0' : f 0 = f 1 → M n m (k' + 1) 91 xcur x2 x3 x4 := fun h =>
          hmk_prev 0 91 (spec_prevS0 n m k' xcur x2 x3 x4) (by simp [stateOf, canonB, h])
        have hp1' : f 0 ≠ f 1 → M n m (k' + 1) 95 xcur x2 x3 x4 := fun h =>
          hmk_prev 1 95 (spec_prevS1 n m k' xcur x2 x3 x4) (by simp [stateOf, canonB, h])
        dsimp only [stateOf, canonB]
        by_cases h01 : f 0 = f 1
        · by_cases h12 : f 1 = f 2
          · simp only [h01, h12, ↓reduceIte, Sidx]; rw [spec_S0]
            exact Or.inl (Or.inr ⟨hp0' h01, ⟨fun he => hE1' he h12, fun he => hE2' he (h01.trans h12)⟩, hne3⟩)
          · simp only [h01, h12, ↓reduceIte, Sidx]; rw [spec_S1]
            exact Or.inl (Or.inr (hp0' h01))
        · by_cases h02 : f 0 = f 2
          · have h21 : f 2 ≠ f 1 := h02 ▸ h01
            simp only [h01, h02, h21, ↓reduceIte, Sidx]; rw [spec_S2]
            exact Or.inl (Or.inl (Or.inr ⟨hp1' h01, fun he => hE2' he h02, hne3⟩))
          · by_cases h12 : f 1 = f 2
            · simp only [h01, h02, h12, ↓reduceIte, Sidx]; rw [spec_S3]
              exact Or.inl (Or.inl (Or.inr ⟨hp1' h01, fun he => hE1' he h12⟩))
            · simp only [h01, h02, h12, ↓reduceIte, Sidx]; rw [spec_S4]
              exact Or.inl (Or.inl (Or.inr (hp1' h01)))
      | succ y =>

        have hE1' : M n m (k' + 1) 67 xcur x2 x3 x4 → f (y + 2) ≠ f (y + 3) := hE1_ne
        have hE2' : M n m (k' + 1) 71 xcur x2 x3 x4 → f (y + 1) ≠ f (y + 3) := by
          have := hE2_ne (by omega); simpa using this
        have hE3' : M n m (k' + 1) 75 xcur x2 x3 x4 → f y ≠ f (y + 3) := by
          have := hE3_ne (by omega); simpa using this
        have hst_eq : stateOf f (y + 2) = canonB (f y) (f (y + 1)) (f (y + 2)) := rfl
        have hgoal_eq : stateOf f (y + 3) = canonB (f (y + 1)) (f (y + 2)) (f (y + 3)) := rfl
        rw [hgoal_eq]

        have h0 : f y = f (y + 1) → f (y + 1) = f (y + 2) → M n m (k' + 1) 91 xcur x2 x3 x4 := fun a b =>
          hmk_prev 0 91 (spec_prevS0 n m k' xcur x2 x3 x4) (by simp [hst_eq, canonB, a, b])
        have h1 : f y = f (y + 1) → f (y + 1) ≠ f (y + 2) → M n m (k' + 1) 95 xcur x2 x3 x4 := fun a b =>
          hmk_prev 1 95 (spec_prevS1 n m k' xcur x2 x3 x4) (by simp [hst_eq, canonB, a, b])
        have h2 : f y ≠ f (y + 1) → f y = f (y + 2) → M n m (k' + 1) 99 xcur x2 x3 x4 := fun a b =>
          hmk_prev 2 99 (spec_prevS2 n m k' xcur x2 x3 x4) (by
            have hc : f (y + 2) ≠ f (y + 1) := b ▸ a
            simp [hst_eq, canonB, b, hc])
        have h3 : f y ≠ f (y + 1) → f y ≠ f (y + 2) → f (y + 1) = f (y + 2) → M n m (k' + 1) 103 xcur x2 x3 x4 := fun a b c =>
          hmk_prev 3 103 (spec_prevS3 n m k' xcur x2 x3 x4) (by simp [hst_eq, canonB, a, b, c])
        have h4 : f y ≠ f (y + 1) → f y ≠ f (y + 2) → f (y + 1) ≠ f (y + 2) → M n m (k' + 1) 107 xcur x2 x3 x4 := fun a b c =>
          hmk_prev 4 107 (spec_prevS4 n m k' xcur x2 x3 x4) (by simp [hst_eq, canonB, a, b, c])
        by_cases h12 : f (y + 1) = f (y + 2)
        · by_cases h23 : f (y + 2) = f (y + 3)
          · simp only [canonB, h12, h23, ↓reduceIte, Sidx]; rw [spec_S0]
            by_cases h01 : f y = f (y + 1)
            · exact Or.inl (Or.inr ⟨h0 h01 h12,
                ⟨fun he => hE1' he h23, fun he => hE2' he (h12.trans h23)⟩,
                fun he => hE3' he (h01.trans (h12.trans h23))⟩)
            · exact Or.inr ⟨h3 h01 (by rw [← h12]; exact h01) h12,
                fun he => hE1' he h23, fun he => hE2' he (h12.trans h23)⟩
          · simp only [canonB, h12, h23, ↓reduceIte, Sidx]; rw [spec_S1]
            by_cases h01 : f y = f (y + 1)
            · exact Or.inl (Or.inr (h0 h01 h12))
            · exact Or.inr (h3 h01 (by rw [← h12]; exact h01) h12)
        · by_cases h13 : f (y + 1) = f (y + 3)
          · have h32 : f (y + 3) ≠ f (y + 2) := h13 ▸ h12
            simp only [canonB, h12, h13, h32, ↓reduceIte, Sidx]; rw [spec_S2]
            by_cases h01 : f y = f (y + 1)
            · exact Or.inl (Or.inl (Or.inr ⟨h1 h01 h12,
                fun he => hE2' he h13, fun he => hE3' he (h01.trans h13)⟩))
            · by_cases h02 : f y = f (y + 2)
              · exact Or.inl (Or.inr ⟨h2 h01 h02, fun he => hE2' he h13⟩)
              · exact Or.inr ⟨h4 h01 h02 h12, fun he => hE2' he h13⟩
          · by_cases h23 : f (y + 2) = f (y + 3)
            · simp only [canonB, h12, h13, h23, ↓reduceIte, Sidx]; rw [spec_S3]
              by_cases h01 : f y = f (y + 1)
              · exact Or.inl (Or.inl (Or.inr ⟨h1 h01 h12, fun he => hE1' he h23⟩))
              · by_cases h02 : f y = f (y + 2)
                · exact Or.inl (Or.inr ⟨h2 h01 h02, fun he => hE1' he h23, fun he => hE3' he (h02.trans h23)⟩)
                · exact Or.inr ⟨h4 h01 h02 h12, fun he => hE1' he h23⟩
            · simp only [canonB, h12, h13, h23, ↓reduceIte, Sidx]; rw [spec_S4]
              by_cases h01 : f y = f (y + 1)
              · exact Or.inl (Or.inl (Or.inr (h1 h01 h12)))
              · by_cases h02 : f y = f (y + 2)
                · exact Or.inl (Or.inr (h2 h01 h02))
                · have h03 : f y = f (y + 3) := by
                    have := thirdCol_cases h12 (f y)
                    have := thirdCol_cases h12 (f (y + 3))
                    rcases thirdCol_cases h12 (f y) with h | h | h
                    · exact absurd h h01
                    · exact absurd h h02
                    · rcases thirdCol_cases h12 (f (y + 3)) with h' | h' | h'
                      · exact absurd h'.symm h13
                      · exact absurd h'.symm h23
                      · exact h.trans h'.symm
                  exact Or.inr ⟨h4 h01 h02 h12, fun he => hE3' he h03⟩

lemma engB_iff {n m k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 1)
    (hbw : ∀ u v, u < n → v < n → adj m u v = true → u ≤ v + 3)
    (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 140 x1 x2 x3 x4 ↔ threeCol n m = true := by
  rw [spec_ans_B, threeCol_iff]
  constructor
  · rintro ⟨w1, hlast, hstates⟩
    rw [B_isLast] at hlast
    have hmatch : ∃ s : Fin 5, MatchesB n m w1.val s := by
      rcases hstates with (((h0 | h1) | h2) | h3) | h4
      · exact ⟨0, engB_sound hbw (k + 1) w1 x2 x3 x4 0 h0⟩
      · exact ⟨1, engB_sound hbw (k + 1) w1 x2 x3 x4 1 h1⟩
      · exact ⟨2, engB_sound hbw (k + 1) w1 x2 x3 x4 2 h2⟩
      · exact ⟨3, engB_sound hbw (k + 1) w1 x2 x3 x4 3 h3⟩
      · exact ⟨4, engB_sound hbw (k + 1) w1 x2 x3 x4 4 h4⟩
    obtain ⟨s, f, hf, _⟩ := hmatch
    exact ⟨f, fun u v hu hv hadj => hf u v (by omega) (by omega) hadj⟩
  · rintro ⟨f, hf⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    refine ⟨last, (B_isLast last x2 x3 x4).mpr (by dsimp [last]; omega), ?_⟩
    have hm := engB_complete hf (n - 1) (by omega) (k + 1) (by omega) x2 x3 x4
    generalize hst : stateOf f (n - 1) = s at hm
    fin_cases s
    · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
    · exact Or.inl (Or.inl (Or.inr hm))
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm

lemma B_isDomEdge {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 150 x1 x2 x3 x4 ↔
      adj m x1.val x2.val = true ∧ x1.val < x2.val ∧
      ∀ v : Fin n, v ≠ x1 → v ≠ x2 → adj m x1.val v.val = true ∨ adj m x2.val v.val = true := by
  rw [spec_isDomEdge]
  constructor
  · rintro ⟨⟨hadj, hlt⟩, hno⟩
    refine ⟨hadj, hlt, fun v hv1 hv2 => ?_⟩
    by_contra hneither
    exact hno ⟨v, ⟨⟨⟨fun h => hv1 (Fin.ext h.symm), fun h => hv2 (Fin.ext h.symm)⟩,
      fun h => hneither (Or.inl h)⟩, fun h => hneither (Or.inr h)⟩⟩
  · rintro ⟨hadj, hlt, hdom⟩
    refine ⟨⟨hadj, hlt⟩, fun ⟨v, ⟨⟨⟨h1, h2⟩, he1⟩, he2⟩⟩ => ?_⟩
    rcases hdom v (fun h => h1 (congrArg Fin.val h.symm)) (fun h => h2 (congrArg Fin.val h.symm)) with h | h
    · exact he1 h
    · exact he2 h

lemma B_hasDomEdge {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 152 x1 x2 x3 x4 ↔
      ∃ a b : ℕ, a < n ∧ b < n ∧ adj m a b = true ∧
        ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (adj m a v = true ∨ adj m b v = true) := by
  rw [spec_hasDomEdge]
  constructor
  · rintro ⟨a, b, h⟩
    rw [B_isDomEdge] at h
    exact ⟨a.val, b.val, a.isLt, b.isLt, h.1, fun v hv hva hvb =>
      h.2.2 ⟨v, hv⟩ (fun he => hva (congrArg Fin.val he)) (fun he => hvb (congrArg Fin.val he))⟩
  · rintro ⟨a, b, ha, hb, hab, hdom⟩
    have hne : a ≠ b := fun h => by subst h; rw [adj_irrefl] at hab; exact Bool.noConfusion hab
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨a, ha⟩, ⟨b, hb⟩, (B_isDomEdge _ _ _ _).mpr ⟨hab, hlt, fun v hv1 hv2 =>
        hdom v.val v.isLt (fun h => hv1 (Fin.ext h)) (fun h => hv2 (Fin.ext h))⟩⟩
    · refine ⟨⟨b, hb⟩, ⟨a, ha⟩, (B_isDomEdge _ _ _ _).mpr ⟨by rw [adj_symm]; exact hab, hgt, fun v hv1 hv2 =>
        (hdom v.val v.isLt (fun h => hv2 (Fin.ext h)) (fun h => hv1 (Fin.ext h))).symm⟩⟩

lemma B_isDomTri {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 168 x1 x2 x3 x4 ↔
      adj m x1.val x2.val = true ∧ adj m x1.val x3.val = true ∧ adj m x2.val x3.val = true ∧
      x1.val < x2.val ∧ x2.val < x3.val ∧
      ∀ v : Fin n, v ≠ x1 → v ≠ x2 → v ≠ x3 →
        adj m x1.val v.val = true ∨ adj m x2.val v.val = true ∨ adj m x3.val v.val = true := by
  rw [spec_isDomTri]
  constructor
  · rintro ⟨⟨⟨⟨⟨h12, h13⟩, h23⟩, l12⟩, l23⟩, hno⟩
    refine ⟨h12, h13, h23, l12, l23, fun v hv1 hv2 hv3 => ?_⟩
    by_contra hnone
    exact hno ⟨v, ⟨⟨⟨⟨⟨fun h => hv1 (Fin.ext h.symm), fun h => hv2 (Fin.ext h.symm)⟩,
      fun h => hv3 (Fin.ext h.symm)⟩, fun h => hnone (Or.inl h)⟩,
      fun h => hnone (Or.inr (Or.inl h))⟩, fun h => hnone (Or.inr (Or.inr h))⟩⟩
  · rintro ⟨h12, h13, h23, l12, l23, hdom⟩
    refine ⟨⟨⟨⟨⟨h12, h13⟩, h23⟩, l12⟩, l23⟩, fun ⟨v, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, e1⟩, e2⟩, e3⟩⟩ => ?_⟩
    rcases hdom v (fun h => h1 (congrArg Fin.val h.symm)) (fun h => h2 (congrArg Fin.val h.symm))
      (fun h => h3 (congrArg Fin.val h.symm)) with h | h | h
    · exact e1 h
    · exact e2 h
    · exact e3 h

lemma B_hasDomTri {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 171 x1 x2 x3 x4 ↔
      ∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧
        adj m a b = true ∧ adj m a c = true ∧ adj m b c = true ∧
        ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c →
          (adj m a v = true ∨ adj m b v = true ∨ adj m c v = true) := by
  rw [spec_hasDomTri]
  constructor
  · rintro ⟨a, b, c, h⟩
    rw [B_isDomTri] at h
    exact ⟨a.val, b.val, c.val, a.isLt, b.isLt, c.isLt, h.1, h.2.1, h.2.2.1,
      fun v hv hva hvb hvc =>
        h.2.2.2.2.2 ⟨v, hv⟩ (fun he => hva (congrArg Fin.val he))
          (fun he => hvb (congrArg Fin.val he)) (fun he => hvc (congrArg Fin.val he))⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hdom⟩
    have hsort : ∀ x y z : ℕ, x < n → y < n → z < n → x < y → y < z →
        adj m x y = true → adj m x z = true → adj m y z = true →
        (∀ v < n, v ≠ x → v ≠ y → v ≠ z → adj m x v = true ∨ adj m y v = true ∨ adj m z v = true) →
        ∃ w1 w2 w3 : Fin n, M n m (k + 1) 168 w1 w2 w3 x4 := by
      intro x y z hx hy hz l1 l2 e1 e2 e3 hd
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, (B_isDomTri _ _ _ _).mpr ⟨e1, e2, e3, l1, l2,
        fun v h1 h2 h3 => hd v.val v.isLt (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)) (fun h => h3 (Fin.ext h))⟩⟩
    have hne_ab : a ≠ b := fun h => by subst h; rw [adj_irrefl] at hab; exact Bool.noConfusion hab
    have hne_ac : a ≠ c := fun h => by subst h; rw [adj_irrefl] at hac; exact Bool.noConfusion hac
    have hne_bc : b ≠ c := fun h => by subst h; rw [adj_irrefl] at hbc; exact Bool.noConfusion hbc
    rcases Nat.lt_or_gt_of_ne hne_ab with lab | lba <;>
    rcases Nat.lt_or_gt_of_ne hne_ac with lac | lca <;>
    rcases Nat.lt_or_gt_of_ne hne_bc with lbc | lcb
    · exact hsort a b c ha hb hc lab lbc hab hac hbc hdom
    · exact hsort a c b ha hc hb lac lcb hac hab (by rw [adj_symm]; exact hbc)
        (fun v hv h1 h2 h3 => by rcases hdom v hv h1 h3 h2 with h | h | h <;> tauto)
    · omega
    · exact hsort c a b hc ha hb lca lab (by rw [adj_symm]; exact hac) (by rw [adj_symm]; exact hbc) hab
        (fun v hv h1 h2 h3 => by rcases hdom v hv h2 h3 h1 with h | h | h <;> tauto)
    · exact hsort b a c hb ha hc lba lac (by rw [adj_symm]; exact hab) hbc hac
        (fun v hv h1 h2 h3 => by rcases hdom v hv h2 h1 h3 with h | h | h <;> tauto)
    · omega
    · exact hsort b c a hb hc ha lbc lca hbc (by rw [adj_symm]; exact hab) (by rw [adj_symm]; exact hac)
        (fun v hv h1 h2 h3 => by rcases hdom v hv h3 h1 h2 with h | h | h <;> tauto)
    · exact hsort c b a hc hb ha lcb lba (by rw [adj_symm]; exact hbc) (by rw [adj_symm]; exact hac) (by rw [adj_symm]; exact hab)
        (fun v hv h1 h2 h3 => by rcases hdom v hv h3 h2 h1 with h | h | h <;> tauto)

lemma exists_unique_min_fin {n : ℕ} (P : Fin n → Prop) (hex : ∃ x : Fin n, P x) :
    ∃ x0 : Fin n, P x0 ∧ (∀ y : Fin n, y.val < x0.val → ¬ P y) ∧
      ∀ y : Fin n, (P y ∧ ¬ ∃ z : Fin n, z.val < y.val ∧ P z) ↔ y = x0 := by
  classical
  have hnat : ∃ t : ℕ, ∃ ht : t < n, P ⟨t, ht⟩ := by
    obtain ⟨x, hx⟩ := hex; exact ⟨x.val, x.isLt, hx⟩
  let t0 := Nat.find hnat
  obtain ⟨ht0, hPt0⟩ := Nat.find_spec hnat
  let x0 : Fin n := ⟨t0, ht0⟩
  have hmin : ∀ y : Fin n, y.val < x0.val → ¬ P y := fun y hlt hPy =>
    Nat.find_min hnat hlt ⟨y.isLt, hPy⟩
  refine ⟨x0, hPt0, hmin, fun y => ?_⟩
  constructor
  · rintro ⟨hPy, hno⟩
    by_contra hne
    have hval : y.val ≠ x0.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact hmin y hlt hPy
    · exact hno ⟨x0, hgt, hPt0⟩
  · rintro rfl
    exact ⟨hPt0, fun ⟨z, hz, hPz⟩ => hmin z hz hPz⟩

lemma exists_unique_max_fin {n : ℕ} (P : Fin n → Prop) (hex : ∃ x : Fin n, P x) :
    ∃ x0 : Fin n, P x0 ∧ (∀ y : Fin n, x0.val < y.val → ¬ P y) ∧
      ∀ y : Fin n, (P y ∧ ¬ ∃ z : Fin n, y.val < z.val ∧ P z) ↔ y = x0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hex; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x0, hx0S, hmax⟩ := Finset.exists_max_image S (fun x : Fin n => x.val) hSne
  have hPx0 : P x0 := (Finset.mem_filter.mp hx0S).2
  have hgt : ∀ y : Fin n, x0.val < y.val → ¬ P y := by
    intro y hlt hPy
    have hle := hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hPy⟩)
    omega
  refine ⟨x0, hPx0, hgt, fun y => ?_⟩
  constructor
  · rintro ⟨hPy, hno⟩
    by_contra hne
    have hval : y.val ≠ x0.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · exact hno ⟨x0, hlt, hPx0⟩
    · exact hgt y hlt hPy
  · rintro rfl
    exact ⟨hPx0, fun ⟨z, hz, hPz⟩ => hgt z hz hPz⟩

def ImpIdx (a b : Fin 3) : ℕ :=
  match a.val, b.val with
  | 0, 0 => 300 | 0, 1 => 305 | 0, 2 => 310
  | 1, 0 => 315 | 1, 1 => 321 | 1, 2 => 326
  | 2, 0 => 331 | 2, 1 => 336 | _, _ => 342

def forbIdx (c : Fin 3) : ℕ :=
  match c.val with
  | 0 => 239 | 1 => 241 | _ => 243

lemma engC_canonical {n m : ℕ} (hn : 1 ≤ n)
    (hGC : ∃ x1 x2 x3 x4 : Fin n, M n m 1 172 x1 x2 x3 x4) :
    ∃ (forb : Fin 3 → ℕ → Prop),
      (∀ k c (x1 x2 x3 x4 : Fin n), M n m (k + 1) (forbIdx c) x1 x2 x3 x4 ↔ forb c x1.val) ∧
      (∀ u < n, ∃ r : Fin 3, forb r u) ∧
      (threeCol n m = true ↔
        ∃ f : ℕ → Fin 3, (∀ u < n, ¬ forb (f u) u) ∧
          ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v) := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hGC0 : M n m 1 172 z0 z0 z0 z0 := by
    obtain ⟨x1, x2, x3, x4, h⟩ := hGC
    rw [spec_G_C, B_hasDomEdge, B_hasDomTri] at h ⊢
    exact h
  rw [spec_G_C] at hGC0
  by_cases hDE : M n m 1 152 z0 z0 z0 z0
  ·
    have hDE_all : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 152 x1 x2 x3 x4 := by
      intro k x1 x2 x3 x4
      rw [B_hasDomEdge]; exact (B_hasDomEdge z0 z0 z0 z0).mp hDE
    have hexA : ∃ a : Fin n, ∃ b : Fin n, M n m 1 150 a b z0 z0 := by
      rw [spec_hasDomEdge] at hDE; exact hDE
    obtain ⟨a0, ⟨b1, hab1⟩, _, ha0_iff⟩ := exists_unique_min_fin (fun a : Fin n => ∃ b : Fin n, M n m 1 150 a b z0 z0) hexA
    obtain ⟨b0, hab0, _, hb0_iff⟩ := exists_unique_min_fin (fun b : Fin n => M n m 1 150 a0 b z0 z0) ⟨b1, hab1⟩
    have hdom0 := (B_isDomEdge a0 b0 z0 z0).mp hab0
    have hisEA : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 178 x1 x2 x3 x4 ↔ x1 = a0 := by
      intro k x1 x2 x3 x4
      rw [spec_isEA, ← ha0_iff x1]
      constructor
      · rintro ⟨⟨w1, hw1⟩, hno⟩
        refine ⟨⟨w1, (B_isDomEdge x1 w1 z0 z0).mpr ((B_isDomEdge x1 w1 x3 x4).mp hw1)⟩, ?_⟩
        rintro ⟨z, hz, w, hw⟩
        exact hno ⟨z, hz, z, rfl, w, (B_isDomEdge z w x3 x4).mpr ((B_isDomEdge z w z0 z0).mp hw)⟩
      · rintro ⟨⟨w1, hw1⟩, hno⟩
        refine ⟨⟨w1, (B_isDomEdge x1 w1 x3 x4).mpr ((B_isDomEdge x1 w1 z0 z0).mp hw1)⟩, ?_⟩
        rintro ⟨w2, hlt, w3, h32, w4, hw4⟩
        have h32' : w3 = w2 := Fin.ext h32; subst h32'
        exact hno ⟨w3, hlt, w4, (B_isDomEdge w3 w4 z0 z0).mpr ((B_isDomEdge w3 w4 x3 x4).mp hw4)⟩
    have hisEB2 : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 186 x1 x2 x3 x4 ↔ x2 = b0 := by
      intro k x1 x2 x3 x4
      rw [spec_isEB2, ← hb0_iff x2]
      constructor
      · rintro ⟨⟨w1, hw1a, hw1e⟩, hno⟩
        rw [hisEA] at hw1a; subst hw1a
        refine ⟨(B_isDomEdge w1 x2 z0 z0).mpr ((B_isDomEdge w1 x2 x3 x4).mp hw1e), ?_⟩
        rintro ⟨z, hz, hze⟩
        exact hno ⟨z, hz, z, rfl, w1, (hisEA k w1 z x3 x4).mpr rfl, (B_isDomEdge w1 z x3 x4).mpr ((B_isDomEdge w1 z z0 z0).mp hze)⟩
      · rintro ⟨h1, hno⟩
        refine ⟨⟨a0, (hisEA k a0 x2 x3 x4).mpr rfl, (B_isDomEdge a0 x2 x3 x4).mpr ((B_isDomEdge a0 x2 z0 z0).mp h1)⟩, ?_⟩
        rintro ⟨w2, hlt, w3, h23, w4, hw4a, hw4e⟩
        have h23' : w2 = w3 := Fin.ext h23; subst h23'
        rw [hisEA] at hw4a; subst hw4a
        exact hno ⟨w2, hlt, (B_isDomEdge w4 w2 z0 z0).mpr ((B_isDomEdge w4 w2 x3 x4).mp hw4e)⟩
    have hisA : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 221 x1 x2 x3 x4 ↔ x1 = a0 := by
      intro k x1 x2 x3 x4; rw [spec_isA]; simp [hDE_all k x1 x2 x3 x4, hisEA]
    have hisB : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 224 x1 x2 x3 x4 ↔ x1 = b0 := by
      intro k x1 x2 x3 x4; rw [spec_isB, spec_isEB1]
      simp only [hDE_all k x1 x2 x3 x4, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨w, hwx, hwb⟩; rw [hisEB2] at hwb; subst hwb; exact Fin.ext hwx
      · rintro rfl; exact ⟨x1, rfl, (hisEB2 k x1 x1 x3 x4).mpr rfl⟩
    have hisC : ∀ k (x1 x2 x3 x4 : Fin n), ¬ M n m (k + 1) 225 x1 x2 x3 x4 := by
      intro k x1 x2 x3 x4; rw [spec_isC]; intro h; exact h.1 (hDE_all k x1 x2 x3 x4)
    let forb (c : Fin 3) (u : ℕ) : Prop :=
      match c.val with
      | 0 => u = b0.val ∨ adj m u a0.val = true
      | 1 => u = a0.val ∨ adj m u b0.val = true
      | _ => u = a0.val ∨ u = b0.val
    refine ⟨forb, ?_, ?_, ?_⟩
    · intro k c x1 x2 x3 x4
      fin_cases c
      · change M n m (k + 1) 239 x1 x2 x3 x4 ↔ (x1.val = b0.val ∨ adj m x1.val a0.val = true)
        rw [spec_forb0, spec_adjA, hisB]
        constructor
        · rintro ((rfl | hc) | ⟨w1, ⟨w2, h21, ha2⟩, hadj⟩)
          · exact Or.inl rfl
          · exact absurd hc (hisC k x1 x2 x3 x4)
          · rw [hisA] at ha2; subst ha2; have : w1 = w2 := Fin.ext h21.symm; subst this; exact Or.inr hadj
        · rintro (heq | hadj)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inr ⟨a0, ⟨a0, rfl, (hisA k a0 a0 x3 x4).mpr rfl⟩, hadj⟩
      · change M n m (k + 1) 241 x1 x2 x3 x4 ↔ (x1.val = a0.val ∨ adj m x1.val b0.val = true)
        rw [spec_forb1, spec_adjB, hisA]
        constructor
        · rintro ((rfl | hc) | ⟨w1, ⟨w2, h21, hb2⟩, hadj⟩)
          · exact Or.inl rfl
          · exact absurd hc (hisC k x1 x2 x3 x4)
          · rw [hisB] at hb2; subst hb2; have : w1 = w2 := Fin.ext h21.symm; subst this; exact Or.inr hadj
        · rintro (heq | hadj)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inr ⟨b0, ⟨b0, rfl, (hisB k b0 b0 x3 x4).mpr rfl⟩, hadj⟩
      · change M n m (k + 1) 243 x1 x2 x3 x4 ↔ (x1.val = a0.val ∨ x1.val = b0.val)
        rw [spec_forb2, spec_adjC, hisA, hisB]
        constructor
        · rintro ((rfl | rfl) | ⟨w1, ⟨w2, _, hc2⟩, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hc2 (hisC k w2 w1 x3 x4)
        · rintro (heq | heq)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inl (Or.inr (Fin.ext heq))
    · intro u hu
      by_cases h1 : u = a0.val
      · exact ⟨2, Or.inl h1⟩
      · by_cases h2 : u = b0.val
        · exact ⟨2, Or.inr h2⟩
        · rcases hdom0.2.2 ⟨u, hu⟩ (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h)) with he | he
          · exact ⟨0, Or.inr (by rw [adj_symm]; exact he)⟩
          · exact ⟨1, Or.inr (by rw [adj_symm]; exact he)⟩
    · rw [threeCol_iff]
      constructor
      · rintro ⟨f, hf⟩
        have hne : f a0.val ≠ f b0.val := hf a0.val b0.val a0.isLt b0.isLt hdom0.1
        obtain ⟨π, hπinj, hπa, hπb, _⟩ := canonB_recolor (f a0.val) (f b0.val) (thirdCol (f a0.val) (f b0.val))
        have hcb : canonB (f a0.val) (f b0.val) (thirdCol (f a0.val) (f b0.val)) = 4 := by
          simp [canonB, hne, (thirdCol_ne_left hne).symm, (thirdCol_ne_right hne).symm]
        rw [hcb] at hπa hπb
        dsimp only [repB] at hπa hπb
        refine ⟨fun u => π (f u), ?_, fun u v hu hv hadj heq => hf u v hu hv hadj (hπinj heq)⟩
        intro u hu
        cases hc : (π (f u)).val with
        | zero =>
          dsimp only [forb]; rw [hc]
          rintro (rfl | hadj)
          · rw [hπb] at hc; exact absurd hc (by decide)
          · have hneq : f u ≠ f a0.val := hf u a0.val hu a0.isLt hadj
            exact hneq (hπinj (Fin.ext (hc.trans (congrArg Fin.val hπa).symm)))
        | succ c' =>
          cases c' with
          | zero =>
            dsimp only [forb]; rw [hc]
            rintro (rfl | hadj)
            · rw [hπa] at hc; exact absurd hc (by decide)
            · have hneq : f u ≠ f b0.val := hf u b0.val hu b0.isLt hadj
              exact hneq (hπinj (Fin.ext (hc.trans (congrArg Fin.val hπb).symm)))
          | succ c'' =>
            dsimp only [forb]; rw [hc]
            rintro (rfl | rfl)
            · rw [hπa] at hc; simp at hc
            · rw [hπb] at hc; simp at hc
      · rintro ⟨f, _, hf⟩; exact ⟨f, hf⟩
  ·
    have hDT : M n m 1 171 z0 z0 z0 z0 := Or.resolve_left hGC0 hDE
    have hnoDE_all : ∀ k (x1 x2 x3 x4 : Fin n), ¬ M n m (k + 1) 152 x1 x2 x3 x4 := by
      intro k x1 x2 x3 x4 h
      exact hDE ((B_hasDomEdge z0 z0 z0 z0).mpr ((B_hasDomEdge x1 x2 x3 x4).mp h))
    have hexA : ∃ a : Fin n, ∃ b c : Fin n, M n m 1 168 a b c z0 := by
      rw [spec_hasDomTri] at hDT; exact hDT
    obtain ⟨a0, ⟨b1, c1, habc1⟩, _, ha0_iff⟩ :=
      exists_unique_min_fin (fun a : Fin n => ∃ b c : Fin n, M n m 1 168 a b c z0) hexA
    obtain ⟨b0, ⟨c2, habc2⟩, _, hb0_iff⟩ :=
      exists_unique_min_fin (fun b : Fin n => ∃ c : Fin n, M n m 1 168 a0 b c z0) ⟨b1, c1, habc1⟩
    obtain ⟨c0, habc0, _, hc0_iff⟩ :=
      exists_unique_min_fin (fun c : Fin n => M n m 1 168 a0 b0 c z0) ⟨c2, habc2⟩
    have hdom0 := (B_isDomTri a0 b0 c0 z0).mp habc0
    have hisTA : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 194 x1 x2 x3 x4 ↔ x1 = a0 := by
      intro k x1 x2 x3 x4
      rw [spec_isTA, ← ha0_iff x1]
      constructor
      · rintro ⟨⟨w1, w2, hw⟩, hno⟩
        refine ⟨⟨w1, w2, (B_isDomTri x1 w1 w2 z0).mpr ((B_isDomTri x1 w1 w2 x4).mp hw)⟩, ?_⟩
        rintro ⟨z, hz, u, v, huv⟩
        exact hno ⟨z, hz, z, rfl, u, v, (B_isDomTri z u v x4).mpr ((B_isDomTri z u v z0).mp huv)⟩
      · rintro ⟨⟨w1, w2, hw⟩, hno⟩
        refine ⟨⟨w1, w2, (B_isDomTri x1 w1 w2 x4).mpr ((B_isDomTri x1 w1 w2 z0).mp hw)⟩, ?_⟩
        rintro ⟨w3, hlt, w4, h43, w5, w6, hw56⟩
        have : w4 = w3 := Fin.ext h43; subst this
        exact hno ⟨w4, hlt, w5, w6, (B_isDomTri w4 w5 w6 z0).mpr ((B_isDomTri w4 w5 w6 x4).mp hw56)⟩
    have hisTB2 : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 203 x1 x2 x3 x4 ↔ x2 = b0 := by
      intro k x1 x2 x3 x4
      rw [spec_isTB2, ← hb0_iff x2]
      constructor
      · rintro ⟨⟨w1, w2, hw1a, hwt⟩, hno⟩
        rw [hisTA] at hw1a; subst hw1a
        refine ⟨⟨w2, (B_isDomTri w1 x2 w2 z0).mpr ((B_isDomTri w1 x2 w2 x4).mp hwt)⟩, ?_⟩
        rintro ⟨z, hz, u, hu⟩
        exact hno ⟨z, hz, z, rfl, w1, u, (hisTA k w1 z u x4).mpr rfl, (B_isDomTri w1 z u x4).mpr ((B_isDomTri w1 z u z0).mp hu)⟩
      · rintro ⟨⟨w2, hw2⟩, hno⟩
        refine ⟨⟨a0, w2, (hisTA k a0 x2 w2 x4).mpr rfl, (B_isDomTri a0 x2 w2 x4).mpr ((B_isDomTri a0 x2 w2 z0).mp hw2)⟩, ?_⟩
        rintro ⟨w3, hlt, w4, h34, w5, w6, hw5a, hwt⟩
        have : w3 = w4 := Fin.ext h34; subst this
        rw [hisTA] at hw5a; subst hw5a
        exact hno ⟨w3, hlt, w6, (B_isDomTri w5 w3 w6 z0).mpr ((B_isDomTri w5 w3 w6 x4).mp hwt)⟩
    have hisTC3 : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 213 x1 x2 x3 x4 ↔ x3 = c0 := by
      intro k x1 x2 x3 x4
      rw [spec_isTC3, ← hc0_iff x3]
      constructor
      · rintro ⟨⟨w1, w2, ⟨hw1a, hw2b⟩, hwt⟩, hno⟩
        rw [hisTA] at hw1a; rw [hisTB2] at hw2b; subst hw1a; subst hw2b
        refine ⟨(B_isDomTri w1 w2 x3 z0).mpr ((B_isDomTri w1 w2 x3 x4).mp hwt), ?_⟩
        rintro ⟨z, hz, hzt⟩
        exact hno ⟨z, hz, z, rfl, w1, w2, ⟨(hisTA k w1 w2 z x4).mpr rfl, (hisTB2 k w1 w2 z x4).mpr rfl⟩,
          (B_isDomTri w1 w2 z x4).mpr ((B_isDomTri w1 w2 z z0).mp hzt)⟩
      · rintro ⟨h1, hno⟩
        refine ⟨⟨a0, b0, ⟨(hisTA k a0 b0 x3 x4).mpr rfl, (hisTB2 k a0 b0 x3 x4).mpr rfl⟩,
          (B_isDomTri a0 b0 x3 x4).mpr ((B_isDomTri a0 b0 x3 z0).mp h1)⟩, ?_⟩
        rintro ⟨w3, hlt, w4, h34, w5, w6, ⟨hw5a, hw6b⟩, hwt⟩
        have : w3 = w4 := Fin.ext h34; subst this
        rw [hisTA] at hw5a; rw [hisTB2] at hw6b; subst hw5a; subst hw6b
        exact hno ⟨w3, hlt, (B_isDomTri w5 w6 w3 z0).mpr ((B_isDomTri w5 w6 w3 x4).mp hwt)⟩
    have hisA : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 221 x1 x2 x3 x4 ↔ x1 = a0 := by
      intro k x1 x2 x3 x4; rw [spec_isA]; simp [hnoDE_all k x1 x2 x3 x4, hisTA]
    have hisB : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 224 x1 x2 x3 x4 ↔ x1 = b0 := by
      intro k x1 x2 x3 x4; rw [spec_isB, spec_isTB1]
      simp only [hnoDE_all k x1 x2 x3 x4, false_and, not_false_eq_true, true_and, false_or]
      constructor
      · rintro ⟨w, hwx, hwb⟩; rw [hisTB2] at hwb; subst hwb; exact Fin.ext hwx
      · rintro rfl; exact ⟨x1, rfl, (hisTB2 k x1 x1 x3 x4).mpr rfl⟩
    have hisC : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) 225 x1 x2 x3 x4 ↔ x1 = c0 := by
      intro k x1 x2 x3 x4; rw [spec_isC, spec_isTC1]
      simp only [hnoDE_all k x1 x2 x3 x4, not_false_eq_true, true_and]
      constructor
      · rintro ⟨w, hwx, hwc⟩; rw [hisTC3] at hwc; subst hwc; exact Fin.ext hwx
      · rintro rfl; exact ⟨x1, rfl, (hisTC3 k x1 x2 x1 x4).mpr rfl⟩
    let forb (c : Fin 3) (u : ℕ) : Prop :=
      match c.val with
      | 0 => u = b0.val ∨ u = c0.val ∨ adj m u a0.val = true
      | 1 => u = a0.val ∨ u = c0.val ∨ adj m u b0.val = true
      | _ => u = a0.val ∨ u = b0.val ∨ adj m u c0.val = true
    refine ⟨forb, ?_, ?_, ?_⟩
    · intro k c x1 x2 x3 x4
      fin_cases c
      · change M n m (k + 1) 239 x1 x2 x3 x4 ↔ (x1.val = b0.val ∨ x1.val = c0.val ∨ adj m x1.val a0.val = true)
        rw [spec_forb0, spec_adjA, hisB, hisC]
        constructor
        · rintro ((rfl | rfl) | ⟨w1, ⟨w2, h21, ha2⟩, hadj⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [hisA] at ha2; subst ha2; have : w1 = w2 := Fin.ext h21.symm; subst this; exact Or.inr (Or.inr hadj)
        · rintro (heq | heq | hadj)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inl (Or.inr (Fin.ext heq))
          · exact Or.inr ⟨a0, ⟨a0, rfl, (hisA k a0 a0 x3 x4).mpr rfl⟩, hadj⟩
      · change M n m (k + 1) 241 x1 x2 x3 x4 ↔ (x1.val = a0.val ∨ x1.val = c0.val ∨ adj m x1.val b0.val = true)
        rw [spec_forb1, spec_adjB, hisA, hisC]
        constructor
        · rintro ((rfl | rfl) | ⟨w1, ⟨w2, h21, hb2⟩, hadj⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [hisB] at hb2; subst hb2; have : w1 = w2 := Fin.ext h21.symm; subst this; exact Or.inr (Or.inr hadj)
        · rintro (heq | heq | hadj)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inl (Or.inr (Fin.ext heq))
          · exact Or.inr ⟨b0, ⟨b0, rfl, (hisB k b0 b0 x3 x4).mpr rfl⟩, hadj⟩
      · change M n m (k + 1) 243 x1 x2 x3 x4 ↔ (x1.val = a0.val ∨ x1.val = b0.val ∨ adj m x1.val c0.val = true)
        rw [spec_forb2, spec_adjC, hisA, hisB]
        constructor
        · rintro ((rfl | rfl) | ⟨w1, ⟨w2, h21, hc2⟩, hadj⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [hisC] at hc2; subst hc2; have : w1 = w2 := Fin.ext h21.symm; subst this; exact Or.inr (Or.inr hadj)
        · rintro (heq | heq | hadj)
          · exact Or.inl (Or.inl (Fin.ext heq))
          · exact Or.inl (Or.inr (Fin.ext heq))
          · exact Or.inr ⟨c0, ⟨c0, rfl, (hisC k c0 c0 x3 x4).mpr rfl⟩, hadj⟩
    · intro u hu
      by_cases h1 : u = a0.val
      · exact ⟨1, Or.inl h1⟩
      · by_cases h2 : u = b0.val
        · exact ⟨0, Or.inl h2⟩
        · by_cases h3 : u = c0.val
          · exact ⟨0, Or.inr (Or.inl h3)⟩
          · rcases hdom0.2.2.2.2.2 ⟨u, hu⟩ (fun h => h1 (congrArg Fin.val h))
              (fun h => h2 (congrArg Fin.val h)) (fun h => h3 (congrArg Fin.val h)) with he | he | he
            · exact ⟨0, Or.inr (Or.inr (by rw [adj_symm]; exact he))⟩
            · exact ⟨1, Or.inr (Or.inr (by rw [adj_symm]; exact he))⟩
            · exact ⟨2, Or.inr (Or.inr (by rw [adj_symm]; exact he))⟩
    · rw [threeCol_iff]
      constructor
      · rintro ⟨f, hf⟩
        have hab : f a0.val ≠ f b0.val := hf a0.val b0.val a0.isLt b0.isLt hdom0.1
        have hac : f a0.val ≠ f c0.val := hf a0.val c0.val a0.isLt c0.isLt hdom0.2.1
        have hbc : f b0.val ≠ f c0.val := hf b0.val c0.val b0.isLt c0.isLt hdom0.2.2.1
        obtain ⟨π, hπinj, hπa, hπb, hπc⟩ := canonB_recolor (f a0.val) (f b0.val) (f c0.val)
        have hcb : canonB (f a0.val) (f b0.val) (f c0.val) = 4 := by simp [canonB, hab, hac, hbc]
        rw [hcb] at hπa hπb hπc
        dsimp only [repB] at hπa hπb hπc
        refine ⟨fun u => π (f u), ?_, fun u v hu hv hadj heq => hf u v hu hv hadj (hπinj heq)⟩
        intro u hu
        cases hc : (π (f u)).val with
        | zero =>
          dsimp only [forb]; rw [hc]
          rintro (rfl | rfl | hadj)
          · rw [hπb] at hc; simp at hc
          · rw [hπc] at hc; simp at hc
          · exact hf u a0.val hu a0.isLt hadj (hπinj (Fin.ext (hc.trans (congrArg Fin.val hπa).symm)))
        | succ c' =>
          cases c' with
          | zero =>
            dsimp only [forb]; rw [hc]
            rintro (rfl | rfl | hadj)
            · rw [hπa] at hc; simp at hc
            · rw [hπc] at hc; simp at hc
            · exact hf u b0.val hu b0.isLt hadj (hπinj (Fin.ext (hc.trans (congrArg Fin.val hπb).symm)))
          | succ c'' =>
            have hc2 : (π (f u)).val = 2 := by have := (π (f u)).isLt; omega
            dsimp only [forb]; rw [hc]
            rintro (rfl | rfl | hadj)
            · rw [hπa] at hc2; simp at hc2
            · rw [hπb] at hc2; simp at hc2
            · exact hf u c0.val hu c0.isLt hadj (hπinj (Fin.ext (hc2.trans (congrArg Fin.val hπc).symm)))
      · rintro ⟨f, _, hf⟩; exact ⟨f, hf⟩

lemma engC_step_iff {n m : ℕ} {forb : Fin 3 → ℕ → Prop}
    (hforb : ∀ k c (x1 x2 x3 x4 : Fin n), M n m (k + 1) (forbIdx c) x1 x2 x3 x4 ↔ forb c x1.val)
    (k : ℕ) (x1 x2 x3 x4 : Fin n) :
    (M n m (k + 1) 258 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 0 x2.val 1) ∧
    (M n m (k + 1) 260 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 0 x2.val 2) ∧
    (M n m (k + 1) 262 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 1 x2.val 0) ∧
    (M n m (k + 1) 264 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 1 x2.val 2) ∧
    (M n m (k + 1) 266 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 2 x2.val 0) ∧
    (M n m (k + 1) 267 x1 x2 x3 x4 ↔ StepRel n m forb x3.val 2 x2.val 1) := by
  have hf2 : ∀ c : Fin 3, ∀ idx2, (M n m (k + 1) idx2 x1 x2 x3 x4 ↔ ∃ w1 : Fin n, w1.val = x2.val ∧ M n m (k + 1) (forbIdx c) w1 x2 x3 x4) →
      (M n m (k + 1) idx2 x1 x2 x3 x4 ↔ forb c x2.val) := by
    intro c idx2 hiff; rw [hiff]
    exact ⟨fun ⟨w, hw, hm⟩ => hw ▸ (hforb k c w x2 x3 x4).mp hm,
           fun hf => ⟨x2, rfl, (hforb k c x2 x2 x3 x4).mpr hf⟩⟩
  have hf3 : ∀ c : Fin 3, ∀ idx3, (M n m (k + 1) idx3 x1 x2 x3 x4 ↔ ∃ w1 : Fin n, w1.val = x3.val ∧ M n m (k + 1) (forbIdx c) w1 x2 x3 x4) →
      (M n m (k + 1) idx3 x1 x2 x3 x4 ↔ forb c x3.val) := by
    intro c idx3 hiff; rw [hiff]
    exact ⟨fun ⟨w, hw, hm⟩ => hw ▸ (hforb k c w x2 x3 x4).mp hm,
           fun hf => ⟨x3, rfl, (hforb k c x3 x2 x3 x4).mpr hf⟩⟩
  have f02 := hf2 0 245 (spec_forb0_2 n m k x1 x2 x3 x4)
  have f12 := hf2 1 247 (spec_forb1_2 n m k x1 x2 x3 x4)
  have f22 := hf2 2 249 (spec_forb2_2 n m k x1 x2 x3 x4)
  have f03 := hf3 0 251 (spec_forb0_3 n m k x1 x2 x3 x4)
  have f13 := hf3 1 253 (spec_forb1_3 n m k x1 x2 x3 x4)
  have f23 := hf3 2 255 (spec_forb2_3 n m k x1 x2 x3 x4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spec_Step_0_1, f03, f22]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 0 1 = 2 by decide, show ((0 : Fin 3) ≠ 1) ↔ True by decide, eq_comm]
  · rw [spec_Step_0_2, f03, f12]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 0 2 = 1 by decide, show ((0 : Fin 3) ≠ 2) ↔ True by decide, eq_comm]
  · rw [spec_Step_1_0, f13, f22]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 1 0 = 2 by decide, show ((1 : Fin 3) ≠ 0) ↔ True by decide, eq_comm]
  · rw [spec_Step_1_2, f13, f02]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 1 2 = 0 by decide, show ((1 : Fin 3) ≠ 2) ↔ True by decide, eq_comm]
  · rw [spec_Step_2_0, f23, f12]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 2 0 = 1 by decide, show ((2 : Fin 3) ≠ 0) ↔ True by decide, eq_comm]
  · rw [spec_Step_2_1, f23, f02]
    simp only [StepRel, x3.isLt, x2.isLt, true_and, adj_symm m x2.val x3.val,
      show thirdCol 2 1 = 0 by decide, show ((2 : Fin 3) ≠ 1) ↔ True by decide, eq_comm]

lemma engC_imp_sound {n m : ℕ} {forb : Fin 3 → ℕ → Prop}
    (hforb : ∀ k c (x1 x2 x3 x4 : Fin n), M n m (k + 1) (forbIdx c) x1 x2 x3 x4 ↔ forb c x1.val) :
    ∀ k (a b : Fin 3) (x1 x2 x3 x4 : Fin n),
      M n m k (ImpIdx a b) x1 x2 x3 x4 → ∃ len, ImpPath n m forb len x1.val a x2.val b := by
  intro k
  induction k with
  | zero =>
    intro a b x1 x2 x3 x4 h
    exact absurd h (B_zero n m myRules (ImpIdx a b) x1 x2 x3 x4)
  | succ k ih =>
    have hp13 : ∀ (a c : Fin 3) (idx13 : ℕ) (x1 x2 w x4 : Fin n),
        (M n m (k + 1) idx13 x1 x2 w x4 ↔ ∃ u : Fin n, u.val = w.val ∧ M n m k (ImpIdx a c) x1 u w x4) →
        M n m (k + 1) idx13 x1 x2 w x4 → ∃ len, ImpPath n m forb len x1.val a w.val c := by
      intro a c idx13 x1 x2 w x4 hiff hm
      rw [hiff] at hm
      obtain ⟨u, huw, hmk⟩ := hm
      obtain ⟨len, hp⟩ := ih a c x1 u w x4 hmk
      rw [huw] at hp
      exact ⟨len, hp⟩
    intro a b x1 x2 x3 x4 h
    have hs := fun w => engC_step_iff hforb k x1 x2 w x4
    fin_cases a <;> fin_cases b
    · change M n m (k + 1) 300 x1 x2 x3 x4 at h; rw [spec_Imp_0_0] at h
      rcases h with (hp | heq) | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 0 0 x1 x2 x3 x4 hp
      · exact ⟨0, x1.isLt, heq, rfl⟩
      · obtain ⟨l, hl⟩ := hp13 0 1 280 x1 x2 w x4 (spec_pImp13_0_1 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 0 2 282 x1 x2 w x4 (spec_pImp13_0_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.1.mp s2⟩
    · change M n m (k + 1) 305 x1 x2 x3 x4 at h; rw [spec_Imp_0_1] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 0 1 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 0 0 278 x1 x2 w x4 (spec_pImp13_0_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 0 2 282 x1 x2 w x4 (spec_pImp13_0_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.2.mp s2⟩
    · change M n m (k + 1) 310 x1 x2 x3 x4 at h; rw [spec_Imp_0_2] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 0 2 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 0 0 278 x1 x2 w x4 (spec_pImp13_0_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 0 1 280 x1 x2 w x4 (spec_pImp13_0_1 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.2.1.mp s2⟩
    · change M n m (k + 1) 315 x1 x2 x3 x4 at h; rw [spec_Imp_1_0] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 1 0 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 1 1 286 x1 x2 w x4 (spec_pImp13_1_1 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 1 2 288 x1 x2 w x4 (spec_pImp13_1_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.1.mp s2⟩
    · change M n m (k + 1) 321 x1 x2 x3 x4 at h; rw [spec_Imp_1_1] at h
      rcases h with (hp | heq) | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 1 1 x1 x2 x3 x4 hp
      · exact ⟨0, x1.isLt, heq, rfl⟩
      · obtain ⟨l, hl⟩ := hp13 1 0 284 x1 x2 w x4 (spec_pImp13_1_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 1 2 288 x1 x2 w x4 (spec_pImp13_1_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.2.mp s2⟩
    · change M n m (k + 1) 326 x1 x2 x3 x4 at h; rw [spec_Imp_1_2] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 1 2 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 1 0 284 x1 x2 w x4 (spec_pImp13_1_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 1 1 286 x1 x2 w x4 (spec_pImp13_1_1 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.2.1.mp s2⟩
    · change M n m (k + 1) 331 x1 x2 x3 x4 at h; rw [spec_Imp_2_0] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 2 0 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 2 1 292 x1 x2 w x4 (spec_pImp13_2_1 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 2 2 294 x1 x2 w x4 (spec_pImp13_2_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.1.mp s2⟩
    · change M n m (k + 1) 336 x1 x2 x3 x4 at h; rw [spec_Imp_2_1] at h
      rcases h with hp | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 2 1 x1 x2 x3 x4 hp
      · obtain ⟨l, hl⟩ := hp13 2 0 290 x1 x2 w x4 (spec_pImp13_2_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 2 2 294 x1 x2 w x4 (spec_pImp13_2_2 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 2, hl, (hs w).2.2.2.2.2.mp s2⟩
    · change M n m (k + 1) 342 x1 x2 x3 x4 at h; rw [spec_Imp_2_2] at h
      rcases h with (hp | heq) | ⟨w, ⟨h1, s1⟩ | ⟨h2, s2⟩⟩
      · exact ih 2 2 x1 x2 x3 x4 hp
      · exact ⟨0, x1.isLt, heq, rfl⟩
      · obtain ⟨l, hl⟩ := hp13 2 0 290 x1 x2 w x4 (spec_pImp13_2_0 n m k x1 x2 w x4) h1
        exact ⟨l + 1, w.val, 0, hl, (hs w).2.1.mp s1⟩
      · obtain ⟨l, hl⟩ := hp13 2 1 292 x1 x2 w x4 (spec_pImp13_2_1 n m k x1 x2 w x4) h2
        exact ⟨l + 1, w.val, 1, hl, (hs w).2.2.2.1.mp s2⟩

lemma engC_imp_complete {n m : ℕ} {forb : Fin 3 → ℕ → Prop}
    (hforb : ∀ k c (x1 x2 x3 x4 : Fin n), M n m (k + 1) (forbIdx c) x1 x2 x3 x4 ↔ forb c x1.val) :
    ∀ len k, len + 1 ≤ k → ∀ (a b : Fin 3) (x1 x2 x3 x4 : Fin n),
      ImpPath n m forb len x1.val a x2.val b → M n m k (ImpIdx a b) x1 x2 x3 x4 := by
  intro len
  induction len with
  | zero =>
    intro k hk a b x1 x2 x3 x4 hp
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hp with ⟨_, heq, rfl⟩
    fin_cases a
    · exact (spec_Imp_0_0 n m k' x1 x2 x3 x4).mpr (Or.inl (Or.inr heq))
    · exact (spec_Imp_1_1 n m k' x1 x2 x3 x4).mpr (Or.inl (Or.inr heq))
    · exact (spec_Imp_2_2 n m k' x1 x2 x3 x4).mpr (Or.inl (Or.inr heq))
  | succ l ih =>
    intro k hk a b x1 x2 x3 x4 hp
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hp with ⟨w, c, hpl, hstep⟩
    have hw : w < n := hstep.1
    let wf : Fin n := ⟨w, hw⟩
    have hprev := ih k' (by omega) a c x1 wf wf x4 hpl
    have hs := engC_step_iff hforb k' x1 x2 wf x4
    have hcb : c ≠ b := hstep.2.2.1
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals try exact absurd rfl hcb
    · exact (spec_Imp_0_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_0_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_0_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_0_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_0_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_0_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.1.mpr hstep⟩⟩)
    · exact (spec_Imp_0_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_0_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.2.mpr hstep⟩⟩)
    · exact (spec_Imp_0_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_0_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_0_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_0_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_1_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_1_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_1_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_1_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_1_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_1_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.1.mpr hstep⟩⟩)
    · exact (spec_Imp_1_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_1_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.2.mpr hstep⟩⟩)
    · exact (spec_Imp_1_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_1_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_1_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_1_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_2_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_2_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_2_0 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_2_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_2_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_2_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.1.mpr hstep⟩⟩)
    · exact (spec_Imp_2_1 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_2_2 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.2.2.mpr hstep⟩⟩)
    · exact (spec_Imp_2_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inl ⟨(spec_pImp13_2_0 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.1.mpr hstep⟩⟩)
    · exact (spec_Imp_2_2 n m k' x1 x2 x3 x4).mpr (Or.inr ⟨wf, Or.inr ⟨(spec_pImp13_2_1 n m k' x1 x2 wf x4).mpr ⟨wf, rfl, hprev⟩, hs.2.2.2.1.mpr hstep⟩⟩)

lemma engC_iff {n m k : ℕ} (hn : 1 ≤ n) (hk : 3 * n + 1 ≤ k + 1)
    (x1 x2 x3 x4 : Fin n) (hGC : M n m (k + 1) 172 x1 x2 x3 x4) :
    M n m (k + 1) 355 x1 x2 x3 x4 ↔ threeCol n m = true := by
  have hGC1 : ∃ a b c d : Fin n, M n m 1 172 a b c d := by
    rw [spec_G_C, B_hasDomEdge, B_hasDomTri] at hGC
    refine ⟨x1, x2, x3, x4, ?_⟩
    rw [spec_G_C, B_hasDomEdge, B_hasDomTri]; exact hGC
  obtain ⟨forb, hforb, hcov, h3c⟩ := engC_canonical hn hGC1
  rw [h3c, spec_ans_C]
  constructor
  · intro hno
    apply twoSat_complete hcov
    intro u hu
    let uf : Fin n := ⟨u, hu⟩
    have hnotall : ¬ ((M n m (k + 1) 345 uf x2 x3 x4 ∧ M n m (k + 1) 348 uf x2 x3 x4) ∧ M n m (k + 1) 351 uf x2 x3 x4) :=
      fun h => hno ⟨uf, h⟩
    by_cases h0 : M n m (k + 1) 345 uf x2 x3 x4
    · by_cases h1 : M n m (k + 1) 348 uf x2 x3 x4
      · have h2 : ¬ M n m (k + 1) 351 uf x2 x3 x4 := fun h => hnotall ⟨⟨h0, h1⟩, h⟩
        refine ⟨2, fun b hb len hlen hp => h2 ?_⟩
        rw [spec_badC2]
        refine ⟨uf, rfl, ?_⟩
        fin_cases b
        · exact Or.inl (engC_imp_complete hforb len (k + 1) (by omega) 2 0 uf uf x3 x4 hp)
        · exact Or.inr (engC_imp_complete hforb len (k + 1) (by omega) 2 1 uf uf x3 x4 hp)
        · exact absurd rfl hb
      · refine ⟨1, fun b hb len hlen hp => h1 ?_⟩
        rw [spec_badC1]
        refine ⟨uf, rfl, ?_⟩
        fin_cases b
        · exact Or.inl (engC_imp_complete hforb len (k + 1) (by omega) 1 0 uf uf x3 x4 hp)
        · exact absurd rfl hb
        · exact Or.inr (engC_imp_complete hforb len (k + 1) (by omega) 1 2 uf uf x3 x4 hp)
    · refine ⟨0, fun b hb len hlen hp => h0 ?_⟩
      rw [spec_badC0]
      refine ⟨uf, rfl, ?_⟩
      fin_cases b
      · exact absurd rfl hb
      · exact Or.inl (engC_imp_complete hforb len (k + 1) (by omega) 0 1 uf uf x3 x4 hp)
      · exact Or.inr (engC_imp_complete hforb len (k + 1) (by omega) 0 2 uf uf x3 x4 hp)
  · rintro ⟨f, hf_forb, hf_adj⟩ ⟨uf, ⟨hb0, hb1⟩, hb2⟩
    cases hfu : f uf.val using Fin.cases with
    | zero =>
      rw [spec_badC0] at hb0
      obtain ⟨w, hwu, h1 | h2⟩ := hb0
      · have : uf = w := Fin.ext hwu; subst this
        obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 0 1 uf uf x3 x4 h1
        have hbad := impPath_sound hf_forb hf_adj hp hfu; rw [hfu] at hbad; exact absurd hbad (by decide)
      · have : uf = w := Fin.ext hwu; subst this
        obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 0 2 uf uf x3 x4 h2
        have hbad := impPath_sound hf_forb hf_adj hp hfu; rw [hfu] at hbad; exact absurd hbad (by decide)
    | succ c' =>
      cases c' using Fin.cases with
      | zero =>
        rw [spec_badC1] at hb1
        obtain ⟨w, hwu, h1 | h2⟩ := hb1
        · have : uf = w := Fin.ext hwu; subst this
          obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 1 0 uf uf x3 x4 h1
          have hbad := impPath_sound hf_forb hf_adj hp hfu; rw [hfu] at hbad; exact absurd hbad (by decide)
        · have : uf = w := Fin.ext hwu; subst this
          obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 1 2 uf uf x3 x4 h2
          have hbad := impPath_sound hf_forb hf_adj hp hfu; rw [hfu] at hbad; exact absurd hbad (by decide)
      | succ c'' =>
        have hc2 : f uf.val = 2 := by
          have := c''.isLt; fin_cases c''; exact hfu
        rw [spec_badC2] at hb2
        obtain ⟨w, hwu, h1 | h2⟩ := hb2
        · have : uf = w := Fin.ext hwu; subst this
          obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 2 0 uf uf x3 x4 h1
          have hbad := impPath_sound hf_forb hf_adj hp hc2; rw [hc2] at hbad; exact absurd hbad (by decide)
        · have : uf = w := Fin.ext hwu; subst this
          obtain ⟨len, hp⟩ := engC_imp_sound hforb (k + 1) 2 1 uf uf x3 x4 h2
          have hbad := impPath_sound hf_forb hf_adj hp hc2; rw [hc2] at hbad; exact absurd hbad (by decide)

lemma B_isAlmostUniv {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 368 x1 x2 x3 x4 ↔
      ∃ b c : ℕ, ∀ v : ℕ, v < n → v ≠ x1.val → v ≠ b → v ≠ c → adj m x1.val v = true := by
  classical
  rw [spec_isAlmostUniv]
  let NonNb : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v ≠ x1 ∧ adj m x1.val v.val = false)
  constructor
  · intro hno
    have hcard : NonNb.card ≤ 2 := by
      by_contra hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := exists_three_of_card_ge_three (by omega : 3 ≤ NonNb.card)
      simp only [NonNb, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
      have hord : ∀ p q r : Fin n, p ≠ x1 → q ≠ x1 → r ≠ x1 →
          p.val < q.val → q.val < r.val →
          adj m x1.val p.val = false → adj m x1.val q.val = false → adj m x1.val r.val = false → False := by
        intro p q r hp hq hr l1 l2 e1 e2 e3
        exact hno ⟨p, q, r, ⟨⟨⟨⟨⟨⟨⟨fun h => hp (Fin.ext h.symm), fun h => hq (Fin.ext h.symm)⟩,
          fun h => hr (Fin.ext h.symm)⟩, l1⟩, l2⟩,
          fun h => by rw [e1] at h; exact Bool.noConfusion h⟩,
          fun h => by rw [e2] at h; exact Bool.noConfusion h⟩,
          fun h => by rw [e3] at h; exact Bool.noConfusion h⟩⟩
      have h1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have h2 : u.val ≠ w.val := fun h => huw (Fin.ext h)
      have h3 : v.val ≠ w.val := fun h => hvw (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne h1 with l1 | l1 <;>
      rcases Nat.lt_or_gt_of_ne h2 with l2 | l2 <;>
      rcases Nat.lt_or_gt_of_ne h3 with l3 | l3
      · exact hord u v w hu.1 hv.1 hw.1 l1 l3 hu.2 hv.2 hw.2
      · exact hord u w v hu.1 hw.1 hv.1 l2 l3 hu.2 hw.2 hv.2
      · omega
      · exact hord w u v hw.1 hu.1 hv.1 l2 l1 hw.2 hu.2 hv.2
      · exact hord v u w hv.1 hu.1 hw.1 l1 l2 hv.2 hu.2 hw.2
      · omega
      · exact hord v w u hv.1 hw.1 hu.1 l3 l2 hv.2 hw.2 hu.2
      · exact hord w v u hw.1 hv.1 hu.1 l3 l1 hw.2 hv.2 hu.2
    by_cases h0 : NonNb.card = 0
    · refine ⟨x1.val, x1.val, fun v hv hne _ _ => ?_⟩
      by_contra hnot
      have hmem : (⟨v, hv⟩ : Fin n) ∈ NonNb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h), Bool.eq_false_iff.mpr hnot⟩
      have hne0 : NonNb.Nonempty := ⟨⟨v, hv⟩, hmem⟩
      have := Finset.card_pos.mpr hne0; omega
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < NonNb.card)
      by_cases h1 : (NonNb.erase b).card = 0
      · refine ⟨b.val, b.val, fun v hv hne hnb _ => ?_⟩
        by_contra hnot
        have hmem : (⟨v, hv⟩ : Fin n) ∈ NonNb.erase b :=
          Finset.mem_erase.mpr ⟨fun h => hnb (congrArg Fin.val h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h), Bool.eq_false_iff.mpr hnot⟩⟩
        have hne1 : (NonNb.erase b).Nonempty := ⟨⟨v, hv⟩, hmem⟩
        have := Finset.card_pos.mpr hne1; omega
      · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (NonNb.erase b).card)
        have h2 : ((NonNb.erase b).erase c).card = 0 := by
          rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb]; omega
        refine ⟨b.val, c.val, fun v hv hne hnb hnc => ?_⟩
        by_contra hnot
        have hmem : (⟨v, hv⟩ : Fin n) ∈ (NonNb.erase b).erase c :=
          Finset.mem_erase.mpr ⟨fun h => hnc (congrArg Fin.val h),
            Finset.mem_erase.mpr ⟨fun h => hnb (congrArg Fin.val h),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h), Bool.eq_false_iff.mpr hnot⟩⟩⟩
        have hne2 : ((NonNb.erase b).erase c).Nonempty := ⟨⟨v, hv⟩, hmem⟩
        have := Finset.card_pos.mpr hne2; omega
  · rintro ⟨b, c, hdom⟩ ⟨w1, w2, w3, ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, l12⟩, l23⟩, e1⟩, e2⟩, e3⟩⟩
    have hw1 : w1.val = b ∨ w1.val = c := by
      by_contra h; exact e1 (hdom w1.val w1.isLt (Ne.symm h1) (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))
    have hw2 : w2.val = b ∨ w2.val = c := by
      by_contra h; exact e2 (hdom w2.val w2.isLt (Ne.symm h2) (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))
    have hw3 : w3.val = b ∨ w3.val = c := by
      by_contra h; exact e3 (hdom w3.val w3.isLt (Ne.symm h3) (fun e => h (Or.inl e)) (fun e => h (Or.inr e)))
    omega

lemma B_G_D {n m k : ℕ} (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) 369 x1 x2 x3 x4 ↔
      ∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true := by
  rw [spec_G_D]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, c, hdom⟩ := (B_isAlmostUniv a x2 x3 x4).mp ha
    exact ⟨a.val, b, c, a.isLt, hdom⟩
  · rintro ⟨a, b, c, ha, hdom⟩
    exact ⟨⟨a, ha⟩, (B_isAlmostUniv ⟨a, ha⟩ x2 x3 x4).mpr ⟨b, c, hdom⟩⟩

lemma engD_bip_iff {n m : ℕ} {S : ℕ → Prop} {inSIdx e12Idx e32Idx oddIdx evenIdx bipIdx : ℕ}
    (hinS : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) inSIdx x1 x2 x3 x4 ↔ S x1.val)
    (he12 : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) e12Idx x1 x2 x3 x4 ↔
      (((¬ M n m (k + 1) inSIdx x1 x2 x3 x4) ∧ (∃ w1 : Fin n, w1.val = x2.val ∧ (¬ M n m (k + 1) inSIdx w1 x2 x3 x4))) ∧ adj m x1.val x2.val = true))
    (he32 : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) e32Idx x1 x2 x3 x4 ↔
      (((∃ w1 : Fin n, w1.val = x3.val ∧ (¬ M n m (k + 1) inSIdx w1 x2 x3 x4)) ∧ (∃ w2 : Fin n, w2.val = x2.val ∧ (¬ M n m (k + 1) inSIdx w2 x2 x3 x4))) ∧ adj m x2.val x3.val = true))
    (hodd : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) oddIdx x1 x2 x3 x4 ↔
      ((M n m k oddIdx x1 x2 x3 x4 ∨ M n m (k + 1) e12Idx x1 x2 x3 x4) ∨ (∃ w1 : Fin n, M n m k evenIdx x1 x2 w1 x4 ∧ M n m (k + 1) e32Idx x1 x2 w1 x4)))
    (heven : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) evenIdx x1 x2 x3 x4 ↔
      (M n m k evenIdx x1 x2 x3 x4 ∨ (∃ w1 : Fin n, M n m k oddIdx x1 w1 x3 x4 ∧ M n m (k + 1) e32Idx x1 w1 x3 x4)))
    (hbip : ∀ k (x1 x2 x3 x4 : Fin n), M n m (k + 1) bipIdx x1 x2 x3 x4 ↔
      ¬ ∃ w1 : Fin n, ∃ w2 : Fin n, w1.val = w2.val ∧ M n m (k + 1) oddIdx w1 w2 x3 x4)
    {k : ℕ} (hk : 2 * n ≤ k + 1) (x1 x2 x3 x4 : Fin n) :
    M n m (k + 1) bipIdx x1 x2 x3 x4 ↔
      ∃ f : ℕ → Bool, ∀ u v, u < n → v < n → ¬ S u → ¬ S v → adj m u v = true → f u ≠ f v := by
  have he12' : ∀ j (a b c d : Fin n), M n m (j + 1) e12Idx a b c d ↔ ¬ S a.val ∧ ¬ S b.val ∧ adj m a.val b.val = true := by
    intro j a b c d; rw [he12, hinS]
    constructor
    · rintro ⟨⟨ha, w, hwb, hw⟩, hadj⟩
      rw [hinS] at hw; rw [hwb] at hw; exact ⟨ha, hw, hadj⟩
    · rintro ⟨ha, hb, hadj⟩
      exact ⟨⟨ha, b, rfl, fun h => hb ((hinS j b b c d).mp h)⟩, hadj⟩
  have he32' : ∀ j (a b c d : Fin n), M n m (j + 1) e32Idx a b c d ↔ ¬ S c.val ∧ ¬ S b.val ∧ adj m c.val b.val = true := by
    intro j a b c d; rw [he32]
    constructor
    · rintro ⟨⟨⟨w1, h1, hw1⟩, ⟨w2, h2, hw2⟩⟩, hadj⟩
      rw [hinS] at hw1 hw2; rw [h1] at hw1; rw [h2] at hw2
      exact ⟨hw1, hw2, by rw [adj_symm]; exact hadj⟩
    · rintro ⟨hc, hb, hadj⟩
      exact ⟨⟨⟨c, rfl, fun h => hc ((hinS j c b c d).mp h)⟩, ⟨b, rfl, fun h => hb ((hinS j b b c d).mp h)⟩⟩,
        by rw [adj_symm]; exact hadj⟩
  have hsound : ∀ j (a b c d : Fin n),
      (M n m j oddIdx a b c d → ∃ len, len % 2 = 1 ∧ WalkIn n m (fun u => ¬ S u) len a.val b.val) ∧
      (M n m j evenIdx a b c d → ∃ len, 1 ≤ len ∧ len % 2 = 0 ∧ WalkIn n m (fun u => ¬ S u) len a.val c.val) := by
    intro j
    induction j with
    | zero =>
      intro a b c d
      exact ⟨fun h => absurd h (B_zero n m myRules oddIdx a b c d),
             fun h => absurd h (B_zero n m myRules evenIdx a b c d)⟩
    | succ j ih =>
      intro a b c d
      constructor
      · intro h; rw [hodd] at h
        rcases h with (hp | h1) | ⟨w, hev, h3⟩
        · exact (ih a b c d).1 hp
        · obtain ⟨ha, hb, hadj⟩ := (he12' j a b c d).mp h1
          exact ⟨1, rfl, b.isLt, hb, a.val, ⟨a.isLt, ha, rfl⟩, hadj⟩
        · obtain ⟨len, _, hpar, hw⟩ := (ih a b w d).2 hev
          obtain ⟨_, hb, hadj⟩ := (he32' j a b w d).mp h3
          exact ⟨len + 1, by omega, b.isLt, hb, w.val, hw, hadj⟩
      · intro h; rw [heven] at h
        rcases h with hp | ⟨w, hod, h3⟩
        · exact (ih a b c d).2 hp
        · obtain ⟨len, hpar, hw⟩ := (ih a w c d).1 hod
          obtain ⟨hc, _, hadj⟩ := (he32' j a w c d).mp h3
          exact ⟨len + 1, by omega, by omega, c.isLt, hc, w.val, hw, by rw [adj_symm]; exact hadj⟩
  have hcomp : ∀ len, 1 ≤ len → ∀ j, len ≤ j → ∀ a b c d : Fin n,
      (len % 2 = 1 → WalkIn n m (fun u => ¬ S u) len a.val b.val → M n m j oddIdx a b c d) ∧
      (len % 2 = 0 → WalkIn n m (fun u => ¬ S u) len a.val c.val → M n m j evenIdx a b c d) := by
    intro len
    induction len with
    | zero => intro h; omega
    | succ l ih =>
      intro _ j hlj a b c d
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      cases l with
      | zero =>
        constructor
        · intro _ hw
          rcases hw with ⟨_, hb, w, ⟨_, ha, rfl⟩, hadj⟩
          exact (hodd j' a b c d).mpr (Or.inl (Or.inr ((he12' j' a b c d).mpr ⟨ha, hb, hadj⟩)))
        · intro h; omega
      | succ l' =>
        constructor
        · intro hpar hw
          rcases hw with ⟨_, hb, w, hwl, hadj⟩
          have hbw := walkIn_bounds hwl
          have hev := (ih (by omega) j' (by omega) a b ⟨w, hbw.2.2.1⟩ d).2 (by omega) hwl
          exact (hodd j' a b c d).mpr (Or.inr ⟨⟨w, hbw.2.2.1⟩, hev, (he32' j' a b ⟨w, hbw.2.2.1⟩ d).mpr ⟨hbw.2.2.2, hb, hadj⟩⟩)
        · intro hpar hw
          rcases hw with ⟨_, hc, w, hwl, hadj⟩
          have hbw := walkIn_bounds hwl
          have hod := (ih (by omega) j' (by omega) a ⟨w, hbw.2.2.1⟩ c d).1 (by omega) hwl
          exact (heven j' a b c d).mpr (Or.inr ⟨⟨w, hbw.2.2.1⟩, hod, (he32' j' a ⟨w, hbw.2.2.1⟩ c d).mpr ⟨hc, hbw.2.2.2, by rw [adj_symm]; exact hadj⟩⟩)
  rw [hbip]
  constructor
  · intro hno
    apply twoCol_of_no_odd_walk
    intro len u hlen hoddw hw
    have hbu := walkIn_bounds hw
    have hm := (hcomp len (by omega) (k + 1) (by omega) ⟨u, hbu.1⟩ ⟨u, hbu.1⟩ x3 x4).1 hoddw hw
    exact hno ⟨⟨u, hbu.1⟩, ⟨u, hbu.1⟩, rfl, hm⟩
  · rintro ⟨f, hf⟩ ⟨w1, w2, h12, hm⟩
    have : w1 = w2 := Fin.ext h12; subst this
    obtain ⟨len, hoddw, hw⟩ := (hsound (k + 1) w1 w1 x3 x4).1 hm
    exact (walkIn_twoCol_sound hf hw).2 hoddw rfl

lemma fin3_twoCol_of_ne (cA fu fv : Fin 3)
    (h1 : fu ≠ cA) (h2 : fv ≠ cA) (h3 : fu ≠ fv) :
    decide (fu = if cA = 0 then 1 else 0) ≠ decide (fv = if cA = 0 then 1 else 0) := by
  revert h1 h2 h3
  fin_cases cA <;> fin_cases fu <;> fin_cases fv <;> decide

lemma engD_iff {n m k : ℕ} (hn : 1 ≤ n) (hk : 2 * n ≤ k + 1)
    (x1 x2 x3 x4 : Fin n) (hGD : M n m (k + 1) 369 x1 x2 x3 x4) :
    M n m (k + 1) 446 x1 x2 x3 x4 ↔ threeCol n m = true := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hexA : ∃ a : Fin n, M n m 1 368 a z0 z0 z0 := by
    obtain ⟨a, b, c, ha, hdom⟩ := (B_G_D x1 x2 x3 x4).mp hGD
    exact ⟨⟨a, ha⟩, (B_isAlmostUniv ⟨a, ha⟩ z0 z0 z0).mpr ⟨b, c, hdom⟩⟩
  obtain ⟨a0, ha0_au, _, ha0_iff⟩ := exists_unique_min_fin (fun a : Fin n => M n m 1 368 a z0 z0 z0) hexA
  obtain ⟨b_au, c_au, ha0_dom⟩ := (B_isAlmostUniv a0 z0 z0 z0).mp ha0_au
  have hisA10 : ∀ j (a b c d : Fin n), M n m (j + 1) 375 a b c d ↔ a = a0 := by
    intro j a b c d
    rw [spec_isA10, ← ha0_iff a]
    constructor
    · rintro ⟨h1, hno⟩
      refine ⟨(B_isAlmostUniv a z0 z0 z0).mpr ((B_isAlmostUniv a b c d).mp h1), ?_⟩
      rintro ⟨z, hz, hza⟩
      exact hno ⟨z, hz, z, rfl, (B_isAlmostUniv z z c d).mpr ((B_isAlmostUniv z z0 z0 z0).mp hza)⟩
    · rintro ⟨h1, hno⟩
      refine ⟨(B_isAlmostUniv a b c d).mpr ((B_isAlmostUniv a z0 z0 z0).mp h1), ?_⟩
      rintro ⟨w1, hlt, w2, h21, hw2⟩
      have : w2 = w1 := Fin.ext h21; subst this
      exact hno ⟨w2, hlt, (B_isAlmostUniv w2 z0 z0 z0).mpr ((B_isAlmostUniv w2 w2 c d).mp hw2)⟩
  let NonNbP (v : Fin n) : Prop := v ≠ a0 ∧ adj m a0.val v.val = false
  have hisNonNb : ∀ j (a b c d : Fin n), M n m (j + 1) 380 a b c d ↔ NonNbP a := by
    intro j a b c d
    rw [spec_isNonNb]
    constructor
    · rintro ⟨w1, ⟨⟨w2, h21, ha2⟩, hne⟩, hna⟩
      rw [hisA10] at ha2; subst ha2
      have : w1 = w2 := Fin.ext h21.symm; subst this
      exact ⟨fun h => hne (congrArg Fin.val h), Bool.eq_false_iff.mpr (by rw [adj_symm]; exact hna)⟩
    · rintro ⟨hne, hna⟩
      refine ⟨a0, ⟨⟨a0, rfl, (hisA10 j a0 a0 c d).mpr rfl⟩, fun h => hne (Fin.ext h)⟩, ?_⟩
      rw [adj_symm, hna]; exact Bool.noConfusion

  let S1 (u : ℕ) : Prop := ∃ hu : u < n, M n m 1 400 ⟨u, hu⟩ z0 z0 z0
  let S2 (u : ℕ) : Prop := ∃ hu : u < n, M n m 1 401 ⟨u, hu⟩ z0 z0 z0
  have hisU10_eq : ∀ j (a b c d : Fin n), M n m (j + 1) 386 a b c d ↔ NonNbP a ∧ ¬ ∃ z : Fin n, z.val < a.val ∧ NonNbP z := by
    intro j a b c d; rw [spec_isU10, hisNonNb]
    constructor
    · rintro ⟨h1, hno⟩; exact ⟨h1, fun ⟨z, hz, hPz⟩ => hno ⟨z, hz, z, rfl, (hisNonNb j z z c d).mpr hPz⟩⟩
    · rintro ⟨h1, hno⟩; exact ⟨h1, fun ⟨w1, hlt, w2, h21, hw2⟩ => by
        have : w2 = w1 := Fin.ext h21; subst this; exact hno ⟨w2, hlt, (hisNonNb j w2 w2 c d).mp hw2⟩⟩
  have hisW10_eq : ∀ j (a b c d : Fin n), M n m (j + 1) 390 a b c d ↔ NonNbP a ∧ ¬ ∃ z : Fin n, a.val < z.val ∧ NonNbP z := by
    intro j a b c d; rw [spec_isW10, hisNonNb]
    constructor
    · rintro ⟨h1, hno⟩; exact ⟨h1, fun ⟨z, hz, hPz⟩ => hno ⟨z, hz, z, rfl, (hisNonNb j z z c d).mpr hPz⟩⟩
    · rintro ⟨h1, hno⟩; exact ⟨h1, fun ⟨w1, hlt, w2, h21, hw2⟩ => by
        have : w2 = w1 := Fin.ext h21; subst this; exact hno ⟨w2, hlt, (hisNonNb j w2 w2 c d).mp hw2⟩⟩
  have huwEdge_eq : ∀ j (a b c d : Fin n), M n m (j + 1) 396 a b c d ↔
      ∃ u w : Fin n, (NonNbP u ∧ ¬ ∃ z : Fin n, z.val < u.val ∧ NonNbP z) ∧
        (NonNbP w ∧ ¬ ∃ z : Fin n, w.val < z.val ∧ NonNbP z) ∧ adj m u.val w.val = true := by
    intro j a b c d; rw [spec_uwEdge]
    constructor
    · rintro ⟨w1, w2, ⟨hu, w3, h32, hw⟩, hadj⟩
      have : w3 = w2 := Fin.ext h32; subst this
      exact ⟨w1, w3, (hisU10_eq j w1 w3 c d).mp hu, (hisW10_eq j w3 w3 c d).mp hw, hadj⟩
    · rintro ⟨u, w, hu, hw, hadj⟩
      exact ⟨u, w, ⟨(hisU10_eq j u w c d).mpr hu, w, rfl, (hisW10_eq j w w c d).mpr hw⟩, hadj⟩
  have hinS1_static : ∀ j (a b c d : Fin n), M n m (j + 1) 400 a b c d ↔ S1 a.val := by
    intro j a b c d
    simp only [S1, a.isLt, exists_true_left]
    rw [spec_inS1, spec_inS1, hisA10, hisA10, hisU10_eq, hisU10_eq, huwEdge_eq, huwEdge_eq, hisW10_eq, hisW10_eq]
  have hinS2_static : ∀ j (a b c d : Fin n), M n m (j + 1) 401 a b c d ↔ S2 a.val := by
    intro j a b c d
    simp only [S2, a.isLt, exists_true_left]
    rw [spec_inS2, spec_inS2, hisA10, hisA10, hisW10_eq, hisW10_eq]
  have hbip1 := engD_bip_iff hinS1_static (fun j => spec_eD1_12 n m j) (fun j => spec_eD1_32 n m j)
    (fun j => spec_oddD1 n m j) (fun j => spec_evenD1 n m j) (fun j => spec_bipD1 n m j) hk x1 x2 x3 x4
  have hbip2 := engD_bip_iff hinS2_static (fun j => spec_eD2_12 n m j) (fun j => spec_eD2_32 n m j)
    (fun j => spec_oddD2 n m j) (fun j => spec_evenD2 n m j) (fun j => spec_bipD2 n m j) hk x1 x2 x3 x4

  have hS1_ind : ∀ u v : Fin n, S1 u.val → S1 v.val → adj m u.val v.val = false := by
    intro u v hu hv
    have hu' := (hinS1_static 0 u z0 z0 z0).mpr hu
    have hv' := (hinS1_static 0 v z0 z0 z0).mpr hv
    rw [spec_inS1, hisA10, hisU10_eq, huwEdge_eq, hisW10_eq] at hu' hv'
    rcases hu' with (rfl | huU) | ⟨hnoUW, huW⟩ <;> rcases hv' with (rfl | hvU) | ⟨hnoUW', hvW⟩
    · exact adj_irrefl m _
    · exact hvU.1.2
    · exact hvW.1.2
    · rw [adj_symm]; exact huU.1.2
    · have : u = v := by
        obtain ⟨u0, _, _, hu0⟩ := exists_unique_min_fin NonNbP ⟨u, huU.1⟩
        exact ((hu0 u).mp huU).trans ((hu0 v).mp hvU).symm
      subst this; exact adj_irrefl m u.val
    · by_contra hnot
      exact hnoUW' ⟨u, v, huU, hvW, Bool.eq_true_of_not_eq_false hnot⟩
    · rw [adj_symm]; exact huW.1.2
    · by_contra hnot
      exact hnoUW ⟨v, u, hvU, huW, by rw [adj_symm]; exact Bool.eq_true_of_not_eq_false hnot⟩
    · have : u = v := by
        obtain ⟨w0, _, _, hw0⟩ := exists_unique_max_fin NonNbP ⟨u, huW.1⟩
        exact ((hw0 u).mp huW).trans ((hw0 v).mp hvW).symm
      subst this; exact adj_irrefl m u.val
  have hS2_ind : ∀ u v : Fin n, S2 u.val → S2 v.val → adj m u.val v.val = false := by
    intro u v hu hv
    have hu' := (hinS2_static 0 u z0 z0 z0).mpr hu
    have hv' := (hinS2_static 0 v z0 z0 z0).mpr hv
    rw [spec_inS2, hisA10, hisW10_eq] at hu' hv'
    rcases hu' with rfl | huW <;> rcases hv' with rfl | hvW
    · exact adj_irrefl m _
    · exact hvW.1.2
    · rw [adj_symm]; exact huW.1.2
    · have : u = v := by
        obtain ⟨w0, _, _, hw0⟩ := exists_unique_max_fin NonNbP ⟨u, huW.1⟩
        exact ((hw0 u).mp huW).trans ((hw0 v).mp hvW).symm
      subst this; exact adj_irrefl m u.val
  rw [spec_ans_D, hbip1, hbip2, threeCol_iff]
  constructor
  · rintro (⟨g, hg⟩ | ⟨g, hg⟩)
    · classical
      refine ⟨fun u => if S1 u then 0 else if g u then 1 else 2, ?_⟩
      intro u v hu hv hadj
      by_cases h1 : S1 u <;> by_cases h2 : S1 v
      · rw [hS1_ind ⟨u, hu⟩ ⟨v, hv⟩ h1 h2] at hadj; exact Bool.noConfusion hadj
      · simp only [h1, h2, ↓reduceIte]; cases g v <;> simp
      · simp only [h1, h2, ↓reduceIte]; cases g u <;> simp
      · simp only [h1, h2, ↓reduceIte]
        have hne := hg u v hu hv h1 h2 hadj
        cases hgu : g u <;> cases hgv : g v <;> simp_all
    · classical
      refine ⟨fun u => if S2 u then 0 else if g u then 1 else 2, ?_⟩
      intro u v hu hv hadj
      by_cases h1 : S2 u <;> by_cases h2 : S2 v
      · rw [hS2_ind ⟨u, hu⟩ ⟨v, hv⟩ h1 h2] at hadj; exact Bool.noConfusion hadj
      · simp only [h1, h2, ↓reduceIte]; cases g v <;> simp
      · simp only [h1, h2, ↓reduceIte]; cases g u <;> simp
      · simp only [h1, h2, ↓reduceIte]
        have hne := hg u v hu hv h1 h2 hadj
        cases hgu : g u <;> cases hgv : g v <;> simp_all
  · rintro ⟨f, hf⟩
    have hsub : (∀ u : Fin n, f u.val = f a0.val → S1 u.val) ∨
                (∀ u : Fin n, f u.val = f a0.val → S2 u.val) := by
      by_cases hexN : ∃ x : Fin n, NonNbP x
      · obtain ⟨u0, hu0P, hu0_min, hu0_iff⟩ := exists_unique_min_fin NonNbP hexN
        obtain ⟨w0, hw0P, hw0_max, hw0_iff⟩ := exists_unique_max_fin NonNbP hexN
        have hNonNb_mem : ∀ v : Fin n, NonNbP v → v = u0 ∨ v = w0 := by
          intro v hvP
          by_contra hneither
          have hne_u : v.val ≠ u0.val := fun h => hneither (Or.inl (Fin.ext h))
          have hne_w : v.val ≠ w0.val := fun h => hneither (Or.inr (Fin.ext h))
          have hlt1 : u0.val < v.val := by
            rcases Nat.lt_or_gt_of_ne hne_u with h | h
            · exact absurd hvP (hu0_min v h)
            · exact h
          have hlt2 : v.val < w0.val := by
            rcases Nat.lt_or_gt_of_ne hne_w with h | h
            · exact h
            · exact absurd hvP (hw0_max v h)
          have hu_bc : u0.val = b_au ∨ u0.val = c_au := by
            by_contra h; have := ha0_dom u0.val u0.isLt (fun e => hu0P.1 (Fin.ext e)) (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
            rw [hu0P.2] at this; exact Bool.noConfusion this
          have hv_bc : v.val = b_au ∨ v.val = c_au := by
            by_contra h; have := ha0_dom v.val v.isLt (fun e => hvP.1 (Fin.ext e)) (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
            rw [hvP.2] at this; exact Bool.noConfusion this
          have hw_bc : w0.val = b_au ∨ w0.val = c_au := by
            by_contra h; have := ha0_dom w0.val w0.isLt (fun e => hw0P.1 (Fin.ext e)) (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
            rw [hw0P.2] at this; exact Bool.noConfusion this
          omega
        by_cases huw : adj m u0.val w0.val = true
        · by_cases hfw : f w0.val = f a0.val
          · right
            intro v hfv
            rw [← hinS2_static 0 v z0 z0 z0, spec_inS2, hisA10, hisW10_eq]
            by_cases hva : v = a0
            · exact Or.inl hva
            · have hvN : NonNbP v := ⟨hva, by
                cases h : adj m a0.val v.val
                · rfl
                · exact absurd hfv.symm (hf a0.val v.val a0.isLt v.isLt h)⟩
              rcases hNonNb_mem v hvN with rfl | rfl
              · exact absurd (hfv.trans hfw.symm) (hf v.val w0.val v.isLt w0.isLt huw)
              · exact Or.inr ((hw0_iff v).mpr rfl)
          · left
            intro v hfv
            rw [← hinS1_static 0 v z0 z0 z0, spec_inS1, hisA10, hisU10_eq]
            by_cases hva : v = a0
            · exact Or.inl (Or.inl hva)
            · have hvN : NonNbP v := ⟨hva, by
                cases h : adj m a0.val v.val
                · rfl
                · exact absurd hfv.symm (hf a0.val v.val a0.isLt v.isLt h)⟩
              rcases hNonNb_mem v hvN with rfl | rfl
              · exact Or.inl (Or.inr ((hu0_iff v).mpr rfl))
              · exact absurd hfv hfw
        · left
          intro v hfv
          rw [← hinS1_static 0 v z0 z0 z0, spec_inS1, hisA10, hisU10_eq, huwEdge_eq, hisW10_eq]
          by_cases hva : v = a0
          · exact Or.inl (Or.inl hva)
          · have hvN : NonNbP v := ⟨hva, by
              cases h : adj m a0.val v.val
              · rfl
              · exact absurd hfv.symm (hf a0.val v.val a0.isLt v.isLt h)⟩
            rcases hNonNb_mem v hvN with rfl | rfl
            · exact Or.inl (Or.inr ((hu0_iff v).mpr rfl))
            · right
              refine ⟨?_, (hw0_iff v).mpr rfl⟩
              rintro ⟨u', w', hu', hw', hadj⟩
              have hu'eq : u' = u0 := (hu0_iff u').mp hu'
              have hw'eq : w' = v := (hw0_iff w').mp hw'
              subst hu'eq; subst hw'eq; exact huw hadj
      · left
        intro v hfv
        rw [← hinS1_static 0 v z0 z0 z0, spec_inS1, hisA10]
        by_cases hva : v = a0
        · exact Or.inl (Or.inl hva)
        · exfalso
          exact hexN ⟨v, hva, by
            cases h : adj m a0.val v.val
            · rfl
            · exact absurd hfv.symm (hf a0.val v.val a0.isLt v.isLt h)⟩
    have h2col : ∀ (S : ℕ → Prop), (∀ u : Fin n, f u.val = f a0.val → S u.val) →
        ∃ g : ℕ → Bool, ∀ u v, u < n → v < n → ¬ S u → ¬ S v → adj m u v = true → g u ≠ g v := by
      intro S hS
      refine ⟨fun u => decide (f u = if f a0.val = 0 then 1 else 0), ?_⟩
      intro u v hu hv hnu hnv hadj
      exact fin3_twoCol_of_ne (f a0.val) (f u) (f v)
        (fun h => hnu (hS ⟨u, hu⟩ h)) (fun h => hnv (hS ⟨v, hv⟩ h)) (hf u v hu hv hadj)
    rcases hsub with h1 | h2
    · exact Or.inl (h2col S1 h1)
    · exact Or.inr (h2col S2 h2)

lemma main_proof (n m : ℕ) (hn : 1 ≤ n)
    (hcls :
      (((∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w → adj m u v = true → adj m v w = true → adj m u w = true)) ∨
        ((∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w → adj m u v = false → adj m v w = false → adj m u w = false)) ∨
        ((∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3)) ∨
        ((∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v → (k u = true → k v = true → adj m u v = true) ∧ (k u = false → k v = false → adj m u v = false))) ∨
        ((∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d → adj m a b = true → adj m b c = true → adj m c d = true → (adj m a c = true ∨ adj m b d = true ∨ adj m a d = true))) ∨
        ((∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧ ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true)) ∨
        ((∃ (c : ℕ → Bool) (p : ℕ → ℕ), (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → adj m v u1 = true → adj m v u2 = true → adj m v u3 = true → (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧ (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧ adj m v u1 = true ∧ adj m v u2 = true ∧ adj m v u3 = true) ∧ (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → adj m a v = true))) ∨
        ((∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧ adj m a b = true ∧ adj m a c = true ∧ adj m b c = true ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → (adj m a v = true ∨ adj m b v = true ∨ adj m c v = true))) ∨
        ((∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → adj m v u = true → adj m v w = true → p v < p u → p v < p w → adj m u w = true)) ∨
        ((∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true)) ∨
        ((∃ (c : ℕ → Bool) (p : ℕ → ℕ), (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → adj m v u1 = true → adj m v u2 = true → adj m v u3 = true → (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧ (∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true → u ≠ v → v ≠ w → u ≠ w → adj m u v = false → adj m v w = false → adj m u w = false))) ∨
        ((∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a → adj m a u = false → adj m a v = false → adj m u v = false)) ∨
        ((∃ a b : ℕ, a < n ∧ b < n ∧ adj m a b = true ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (adj m a v = true ∨ adj m b v = true))))) :
    answer n 4 m myRules = threeCol n m := by
  apply Bool.eq_iff_iff.mpr
  rw [answer_iff_B n m myRules hn, myRules_len_eq]
  have hsteps : 3 * n + 1 ≤ 460 * n ^ 4 := by
    have h1 : n ≤ n ^ 4 := by
      have : n * 1 ≤ n * (n * n * n) := Nat.mul_le_mul_left n (by nlinarith)
      have hpow : n ^ 4 = n * (n * n * n) := by ring
      omega
    omega
  obtain ⟨K, hK⟩ : ∃ K, 460 * n ^ 4 = K + 1 := ⟨460 * n ^ 4 - 1, by omega⟩
  rw [hK]
  have hK3 : 3 * n + 1 ≤ K + 1 := by omega
  have hK2 : 2 * n ≤ K + 1 := by omega
  have hK1 : n ≤ K + 1 := by omega
  let z0 : Fin n := ⟨0, by omega⟩
  have hpt : ∀ x1 x2 x3 x4 : Fin n, M n m (K + 1) 460 x1 x2 x3 x4 ↔ threeCol n m = true := by
    intro x1 x2 x3 x4
    rw [spec_final]
    by_cases hGB : M n m (K + 1) 63 x1 x2 x3 x4
    · simp only [hGB, true_and, not_true_eq_false, false_and, or_false]
      exact engB_iff hn hK1 ((B_G_B x1 x2 x3 x4).mp hGB) x1 x2 x3 x4
    · by_cases hGC : M n m (K + 1) 172 x1 x2 x3 x4
      · simp only [hGB, hGC, false_and, not_false_eq_true, true_and, not_true_eq_false, false_or, or_false]
        exact engC_iff hn hK3 x1 x2 x3 x4 hGC
      · by_cases hGD : M n m (K + 1) 369 x1 x2 x3 x4
        · simp only [hGB, hGC, hGD, false_and, not_false_eq_true, true_and, not_true_eq_false, false_or, or_false]
          exact engD_iff hn hK2 x1 x2 x3 x4 hGD
        · simp only [hGB, hGC, hGD, false_and, not_false_eq_true, true_and, false_or]
          rw [engA_iff hK2 x1 x2 x3 x4, threeCol_iff]
          constructor
          · intro hnb
            have hk4 := k4_free_of_nb_bip hnb
            rcases hcls with c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13
            · exact threeCol_class1 hk4 c1
            · obtain ⟨f, hf⟩ := threeCol_multipartite_subset (fun _ => true) hk4
                (fun u v w hu hv hw _ _ _ => c2 u v w hu hv hw)
              exact ⟨f, fun u v hu hv hadj => hf u v hu hv rfl rfl hadj⟩
            · exact absurd ((B_G_B x1 x2 x3 x4).mpr c3) hGB
            · obtain ⟨k, hk⟩ := c4; exact threeCol_class4 hk4 k hk
            · exact threeCol_class5 hk4 c5
            · obtain ⟨s, hu, hv, hj⟩ := c6; exact threeCol_class6 hnb s hu hv hj
            · obtain ⟨c, p, hdeg, _, a, ha, hca, huniv⟩ := c7
              exact threeCol_class7 hnb c p hdeg a ha hca huniv
            · exact absurd ((spec_G_C n m K x1 x2 x3 x4).mpr (Or.inr ((B_hasDomTri x1 x2 x3 x4).mpr c8))) hGC
            · obtain ⟨p, hinj, hpeo⟩ := c9; exact threeCol_class9 hk4 p hinj hpeo
            · exact absurd ((B_G_D x1 x2 x3 x4).mpr c10) hGD
            · obtain ⟨c, p, hdeg, hcm⟩ := c11
              exact threeCol_extend_twoDegen c p hdeg (threeCol_multipartite_subset c hk4 hcm)
            · obtain ⟨a, ha, hnn⟩ := c12; exact threeCol_class12 hnb a ha hnn
            · exact absurd ((spec_G_C n m K x1 x2 x3 x4).mpr (Or.inl ((B_hasDomEdge x1 x2 x3 x4).mpr c13))) hGC
          · rintro ⟨f, hf⟩ v hv
            refine ⟨fun u => decide (f u = if f v = 0 then 1 else 0), ?_⟩
            intro u w hu hw hvu hvw huw
            exact fin3_twoCol_of_ne (f v) (f u) (f w)
              (hf v u hv hu hvu).symm (hf v w hv hw hvw).symm (hf u w hu hw huw)
  exact ⟨fun hall => (hpt z0 z0 z0 z0).mp (hall z0 z0 z0 z0), fun htc x1 x2 x3 x4 => (hpt x1 x2 x3 x4).mpr htc⟩

end PEqualNP.Outside.L_lib_24725

theorem PEqualNP.Outside.L_lib_24725 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 4 true rules = true ∧ rules.length ≤ 2048 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (((∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true)) ∨
        ((∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w → PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false)) ∨
        ((∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → u ≤ v + 3)) ∨
        ((∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v → (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧ (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false))) ∨
        ((∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d → PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m c d = true → (PEqualNP.UniformTemplate.adj m a c = true ∨ PEqualNP.UniformTemplate.adj m b d = true ∨ PEqualNP.UniformTemplate.adj m a d = true))) ∨
        ((∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧ ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true)) ∨
        ((∃ (c : ℕ → Bool) (p : ℕ → ℕ), (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true → (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧ (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧ PEqualNP.UniformTemplate.adj m v u1 = true ∧ PEqualNP.UniformTemplate.adj m v u2 = true ∧ PEqualNP.UniformTemplate.adj m v u3 = true) ∧ (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → PEqualNP.UniformTemplate.adj m a v = true))) ∨
        ((∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true ∨ PEqualNP.UniformTemplate.adj m c v = true))) ∨
        ((∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true)) ∨
        ((∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → PEqualNP.UniformTemplate.adj m a v = true)) ∨
        ((∃ (c : ℕ → Bool) (p : ℕ → ℕ), (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true → (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧ (∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true → u ≠ v → v ≠ w → u ≠ w → PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false))) ∨
        ((∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a → PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false → PEqualNP.UniformTemplate.adj m u v = false)) ∨
        ((∃ a b : ℕ, a < n ∧ b < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true)))) →
      PEqualNP.UniformTemplate.answer n 4 m rules = PEqualNP.UniformTemplate.threeCol n m
  ) := by
  exact ⟨PEqualNP.Outside.L_lib_24725.myRules,
    PEqualNP.Outside.L_lib_24725.myRules_wf,
    PEqualNP.Outside.L_lib_24725.myRules_len,
    PEqualNP.Outside.L_lib_24725.main_proof⟩
