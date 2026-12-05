import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24759_aux

open PEqualNP.UniformTemplate

theorem fold_bit (p : ℕ → Bool) (t : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) acc).testBit t
      = (acc.testBit t || (decide (t ∈ l) && p t)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hx : t = x
    · subst hx
      cases hp : p t <;> simp [hp, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hx' : x ≠ t := Ne.symm hx
      cases hp : p x <;> simp [hp, hx, hx', Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf; rw [fold_bit]; simp

theorem maskOf_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; rw [testBit_maskOf]; simp

theorem maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> simp

theorem maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> simp

theorem maskOf_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_full (N : ℕ) (p : ℕ → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]; constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [testBit_maskOf, Nat.testBit_two_pow_sub_one] at this
    simpa [ht] using this
  · intro h; apply Nat.eq_of_testBit_eq; intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def gp (cur : List (ℕ → Bool)) (i : ℕ) : ℕ → Bool := cur.getD (i - 1) (fun _ => false)

def semRule (n r m : ℕ) (cur : List (ℕ → Bool)) : Rule → (ℕ → Bool)
  | .E a b => fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => fun t => dig n t a == dig n t b
  | .lt a b => fun t => decide (dig n t a < dig n t b)
  | .and i k => fun t => gp cur i t && gp cur k t
  | .or i k => fun t => gp cur i t || gp cur k t
  | .not i => fun t => !gp cur i t
  | .ex a i => fun t => (List.range n).any fun v => decide (setDig n t a v < n ^ r) && gp cur i (setDig n t a v)
  | .prev _ => fun _ => false

def semRound (n r m : ℕ) (rules : List Rule) : List (ℕ → Bool) :=
  rules.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) []

def NoPrev (rules : List Rule) : Prop := ∀ i, Rule.prev i ∉ rules

theorem getRel_map (n r : ℕ) (cur : List (ℕ → Bool)) (i : ℕ) :
    getRel (cur.map (maskOf (n ^ r))) i = maskOf (n ^ r) (gp cur i) := by
  unfold getRel gp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cur[i - 1]? <;> simp [maskOf_false]

theorem evalRule_sem (n r m : ℕ) (prv : List ℕ) (cur : List (ℕ → Bool)) (rl : Rule)
    (h : ∀ i, rl ≠ Rule.prev i) :
    evalRule n r m prv (cur.map (maskOf (n ^ r))) rl = maskOf (n ^ r) (semRule n r m cur rl) := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k => simp only [evalRule, semRule, getRel_map, maskOf_and]
  | or i k => simp only [evalRule, semRule, getRel_map, maskOf_or]
  | not i => simp only [evalRule, semRule, getRel_map, maskOf_not]
  | ex a i => simp only [evalRule, semRule, getRel_map, testBit_maskOf]
  | prev i => exact absurd rfl (h i)

theorem round_sem (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List (ℕ → Bool)), NoPrev rules →
    rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) (cur.map (maskOf (n ^ r))) =
      (rules.foldl (fun c rl => c ++ [semRule n r m c rl]) cur).map (maskOf (n ^ r))
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    rw [List.foldl_cons, List.foldl_cons,
      evalRule_sem n r m prv cur rl (fun i hi => h i (by simp [hi]))]
    have e : cur.map (maskOf (n ^ r)) ++ [maskOf (n ^ r) (semRule n r m cur rl)] =
        (cur ++ [semRule n r m cur rl]).map (maskOf (n ^ r)) := by simp
    rw [e]
    exact round_sem n r m prv rest _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem round_eq (n r m : ℕ) (prv : List ℕ) (rules : List Rule) (h : NoPrev rules) :
    PEqualNP.UniformTemplate.round n r m rules prv = (semRound n r m rules).map (maskOf (n ^ r)) := by
  unfold PEqualNP.UniformTemplate.round semRound
  have := round_sem n r m prv rules [] h
  simpa using this

theorem iter_eq (n r m : ℕ) (rules : List Rule) (h : NoPrev rules) :
    ∀ k s, iter n r m rules (k + 1) s = (semRound n r m rules).map (maskOf (n ^ r))
  | 0, s => round_eq n r m s rules h
  | k + 1, s => iter_eq n r m rules h k (PEqualNP.UniformTemplate.round n r m rules s)

theorem clock_pos (n r : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) :
    ∃ k, rules.length * n ^ r = k + 1 := by
  have h1 : 0 < rules.length := List.length_pos_of_ne_nil hne
  have h2 : 0 < n ^ r := pow_pos hn r
  exact ⟨rules.length * n ^ r - 1, by have := Nat.mul_pos h1 h2; omega⟩

theorem answer_iff (n r m : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) (h : NoPrev rules) :
    answer n r m rules = true ↔ ∀ t, t < n ^ r → gp (semRound n r m rules) rules.length t = true := by
  obtain ⟨k, hk⟩ := clock_pos n r rules hn hne
  simp only [answer]
  rw [hk, iter_eq n r m rules h, getRel_map, maskOf_full]

theorem steady (n r m : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) (h : NoPrev rules) :
    ∀ k : ℕ, rules.length * n ^ r ≤ k →
      (getRel (iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) =
        answer n r m rules := by
  intro k hk
  obtain ⟨j, hj⟩ := clock_pos n r rules hn hne
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [answer]
  rw [hj, iter_eq n r m rules h, iter_eq n r m rules h]

theorem dig_decomp (n t a : ℕ) :
    t = t % n ^ (a - 1) + n ^ (a - 1) * (dig n t a + n * (t / (n ^ (a - 1) * n))) := by
  unfold dig
  have h1 := Nat.mod_add_div t (n ^ (a - 1))
  have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
  rw [Nat.div_div_eq_div_mul] at h2
  rw [h2]; exact h1.symm

theorem setDig_eq (n t a v : ℕ) :
    setDig n t a v = t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / (n ^ (a - 1) * n))) := by
  have hd := dig_decomp n t a
  unfold setDig
  generalize t % n ^ (a - 1) = lo at hd ⊢
  generalize t / (n ^ (a - 1) * n) = hi at hd ⊢
  generalize dig n t a = d at hd ⊢
  generalize n ^ (a - 1) = p at hd ⊢
  have e1 : p * (d + n * hi) = d * p + p * (n * hi) := by ring
  have e2 : p * (v + n * hi) = v * p + p * (n * hi) := by ring
  rw [e2]; rw [e1] at hd; omega

theorem dig_split_self (n a lo v hi : ℕ) (hn : 1 ≤ n) (hlo : lo < n ^ (a - 1)) (hv : v < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) a = v := by
  unfold dig
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hv]

theorem dig_split_ne (n a b lo v v' hi : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a)
    (hlo : lo < n ^ (a - 1)) (hv : v < n) (hv' : v' < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) b = dig n (lo + n ^ (a - 1) * (v' + n * hi)) b := by
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have ep : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp : 0 < n ^ (b - 1) := pow_pos hn _
    have e : ∀ w, lo + n ^ (a - 1) * (w + n * hi) = lo + n ^ (b - 1) * (n * (n ^ (a - 1 - b) * (w + n * hi))) := by
      intro w; rw [ep]; ring
    rw [e v, e v', Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  · have ep : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - 1 - a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have key : ∀ w, w < n → (lo + n ^ (a - 1) * (w + n * hi)) / (n ^ (a - 1) * n) = hi := by
      intro w hw
      have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos (pow_pos hn _) hn
      have e : lo + n ^ (a - 1) * (w + n * hi) = (lo + n ^ (a - 1) * w) + (n ^ (a - 1) * n) * hi := by ring
      rw [e, Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt, zero_add]
      calc lo + n ^ (a - 1) * w < n ^ (a - 1) + n ^ (a - 1) * w := by omega
        _ = n ^ (a - 1) * (w + 1) := by ring
        _ ≤ n ^ (a - 1) * n := Nat.mul_le_mul_left _ hw
    rw [ep, ← Nat.div_div_eq_div_mul, key v hv, ← Nat.div_div_eq_div_mul, key v' hv']

theorem dig_setDig_self (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [setDig_eq n t a v]
  exact dig_split_self n a _ v _ hn (Nat.mod_lt _ (pow_pos hn _)) hv

theorem dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

theorem dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rw [setDig_eq n t a v]
  conv_rhs => rw [dig_decomp n t a]
  exact dig_split_ne n a b _ v _ _ hn ha hb hab (Nat.mod_lt _ (pow_pos hn _)) hv (dig_lt n t a hn)

theorem setDig_lt (n t a v r : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) (ht : t < n ^ r) :
    setDig n t a v < n ^ r := by
  rw [setDig_eq n t a v]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hr : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos hp hn
  have hhi : t / (n ^ (a - 1) * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul hpn]; rw [hr] at ht; simpa [Nat.mul_comm] using ht
  have hmod := Nat.mod_lt t hp
  generalize t / (n ^ (a - 1) * n) = hi at hhi ⊢
  generalize t % n ^ (a - 1) = lo at hmod ⊢
  rw [hr]
  generalize n ^ (a - 1) = p at hp hpn hmod ⊢
  calc lo + p * (v + n * hi) < p + p * (v + n * hi) := by omega
    _ = p * (v + 1) + p * n * hi := by ring
    _ ≤ p * n + p * n * hi := by
      have : p * (v + 1) ≤ p * n := Nat.mul_le_mul_left p hv
      omega
    _ = p * n * (hi + 1) := by ring
    _ ≤ p * n * n ^ (r - a) := Nat.mul_le_mul_left _ hhi


theorem round_app (n r m : ℕ) (A C : List Rule) (prv : List ℕ) :
    PEqualNP.UniformTemplate.round n r m (A ++ C) prv =
      C.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl])
        (PEqualNP.UniformTemplate.round n r m A prv) := by
  unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append]

theorem fold_ext (n r m : ℕ) (prv : List ℕ) : ∀ (B : List Rule) (cur : List ℕ),
    ∃ ext, B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ ext ∧
      ext.length = B.length
  | [], cur => ⟨[], by simp, rfl⟩
  | b :: B, cur => by
    obtain ⟨ext, h1, h2⟩ := fold_ext n r m prv B (cur ++ [evalRule n r m prv cur b])
    refine ⟨[evalRule n r m prv cur b] ++ ext, ?_, by simp [h2]⟩
    rw [List.foldl_cons, h1, List.append_assoc]

theorem round_length (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length := by
  obtain ⟨ext, h1, h2⟩ := fold_ext n r m prv rules []
  unfold PEqualNP.UniformTemplate.round
  rw [h1, List.nil_append, h2]

theorem round_split (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    ∃ ext, PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv =
      PEqualNP.UniformTemplate.round n r m A prv ++
        (evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl :: ext) := by
  obtain ⟨ext, h1, -⟩ := fold_ext n r m prv B (PEqualNP.UniformTemplate.round n r m A prv ++
    [evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl])
  refine ⟨ext, ?_⟩
  rw [round_app, List.foldl_cons, h1]
  simp

theorem getRel_app_left (l l' : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ l.length) :
    getRel (l ++ l') i = getRel l i := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem getRel_mid (l l' : List ℕ) (e : ℕ) : getRel (l ++ e :: l') (l.length + 1) = e := by
  simp [getRel, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getRel_round_mid (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv) (A.length + 1) =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h]
  have := getRel_mid (PEqualNP.UniformTemplate.round n r m A prv) ext
    (evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl)
  rwa [round_length] at this

theorem round_take (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv).take A.length =
      PEqualNP.UniformTemplate.round n r m A prv := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h, ← round_length n r m A prv]
  simp

theorem getRel_round_left (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) (i : ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ A.length) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv) i =
      getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h, getRel_app_left _ _ i hi1 (by rw [round_length]; exact hi)]

theorem getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => (0 : ℕ)) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i - 1]? <;> rfl

theorem iter_succ' (n r m : ℕ) (rules : List Rule) : ∀ k s,
    iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_succ' n r m rules k (PEqualNP.UniformTemplate.round n r m rules s)

theorem evalRule_prv (n r m : ℕ) (prv prv' cur : List ℕ) (rl : Rule)
    (h : ∀ i, rl = Rule.prev i → getRel prv i = getRel prv' i) :
    evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
  cases rl <;> first | rfl | exact h _ rfl

theorem fold_prv (n r m : ℕ) (prv prv' : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    (∀ i, Rule.prev i ∈ rules → getRel prv i = getRel prv' i) →
    rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur =
      rules.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    simp only [List.foldl_cons]
    rw [evalRule_prv n r m prv prv' cur rl (fun i hi => h i (by subst hi; simp))]
    exact fold_prv n r m prv prv' rest _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < N := by omega
  simp [this]

theorem getRel_lt (l : List ℕ) (B i : ℕ) (hB : 0 < B) (h : ∀ x ∈ l, x < B) : getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) (hc : ∀ i, getRel cur i < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (hc k)
  | or i k => exact Nat.or_lt_two_pow (hc i) (hc k)
  | not i => exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n ^ r); omega) (hc i)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact hp i

theorem fold_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur, x < 2 ^ (n ^ r)
  | [], _, hc => hc
  | rl :: rest, cur, hc => by
    simp only [List.foldl_cons]
    apply fold_lt n r m prv hp rest
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact evalRule_lt n r m prv cur rl hp (fun i => getRel_lt cur _ i (Nat.two_pow_pos _) hc)

theorem round_lt (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) :
    ∀ i, getRel (PEqualNP.UniformTemplate.round n r m rules prv) i < 2 ^ (n ^ r) :=
  fun i => getRel_lt _ _ i (Nat.two_pow_pos _) (fold_lt n r m prv hp rules [] (by simp))

theorem iter_lt (n r m : ℕ) (rules : List Rule) : ∀ k s, (∀ i, getRel s i < 2 ^ (n ^ r)) →
    ∀ i, getRel (iter n r m rules k s) i < 2 ^ (n ^ r)
  | 0, _, h => h
  | k + 1, s, h => iter_lt n r m rules k _ (round_lt n r m rules s h)

theorem full_iff (N w : ℕ) (hw : w < 2 ^ N) : w = 2 ^ N - 1 ↔ ∀ t, t < N → Nat.testBit w t = true := by
  constructor
  · rintro rfl t ht
    rw [Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · rw [h i hi]; simp [hi]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [hi]

theorem getRel_snoc (l : List ℕ) (e i : ℕ) :
    getRel (l ++ [e]) i = if i - 1 < l.length then getRel l i else if i - 1 = l.length then e else 0 := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), h2, Nat.sub_self]
    try rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)]
    try rfl

theorem evalRule_mono (n r m : ℕ) (prv prv' cur cur' : List ℕ) (rl : Rule)
    (hnot : ∀ i, rl ≠ Rule.not i)
    (hp : ∀ i t, (getRel prv i).testBit t = true → (getRel prv' i).testBit t = true)
    (hc : ∀ i t, (getRel cur i).testBit t = true → (getRel cur' i).testBit t = true) :
    ∀ t, (evalRule n r m prv cur rl).testBit t = true → (evalRule n r m prv' cur' rl).testBit t = true := by
  intro t
  cases rl with
  | E a b => exact id
  | eq a b => exact id
  | lt a b => exact id
  | and i k =>
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨hc i t h.1, hc k t h.2⟩
  | or i k =>
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (hc i t h)) (fun h => Or.inr (hc k t h))
  | not i => exact absurd rfl (hnot i)
  | ex a i =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, List.any_eq_true]
    rintro ⟨h1, v, hv, h2⟩
    exact ⟨h1, v, hv, hc i _ h2⟩
  | prev i => exact hp i t

theorem snoc_mono (l l' : List ℕ) (e e' : ℕ) (hlen : l.length = l'.length)
    (hl : ∀ i t, (getRel l i).testBit t = true → (getRel l' i).testBit t = true)
    (he : ∀ t, e.testBit t = true → e'.testBit t = true) :
    ∀ i t, (getRel (l ++ [e]) i).testBit t = true → (getRel (l' ++ [e']) i).testBit t = true := by
  intro i t
  rw [getRel_snoc, getRel_snoc, ← hlen]
  split_ifs
  · exact hl i t
  · exact he t
  · exact id

theorem fold_mono (n r m : ℕ) (prv prv' : List ℕ)
    (hp : ∀ i t, (getRel prv i).testBit t = true → (getRel prv' i).testBit t = true) :
    ∀ (rules : List Rule) (cur cur' : List ℕ), (∀ i, Rule.not i ∉ rules) → cur.length = cur'.length →
      (∀ i t, (getRel cur i).testBit t = true → (getRel cur' i).testBit t = true) →
      ∀ i t, (getRel (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur) i).testBit t = true →
        (getRel (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur') i).testBit t = true
  | [], _, _, _, _, hc => hc
  | rl :: rest, cur, cur', hn, hlen, hc => by
    simp only [List.foldl_cons]
    apply fold_mono n r m prv prv' hp rest
    · intro i hi; exact hn i (List.mem_cons_of_mem _ hi)
    · simp [hlen]
    · apply snoc_mono _ _ _ _ hlen hc
      apply evalRule_mono n r m prv prv' cur cur' rl _ hp hc
      intro i he; subst he; exact hn i (by simp)

theorem iter_mono (n r m : ℕ) (rules : List Rule) (hn : ∀ j, Rule.not j ∉ rules) :
    ∀ k i t, (getRel (iter n r m rules k (rules.map fun _ => 0)) i).testBit t = true →
      (getRel (iter n r m rules (k + 1) (rules.map fun _ => 0)) i).testBit t = true
  | 0, i, t, h => by
    have h0 : getRel (iter n r m rules 0 (rules.map fun _ => 0)) i = 0 := getRel_zeros rules i
    rw [h0] at h; simp at h
  | k + 1, i, t, h => by
    rw [iter_succ'] at h ⊢
    exact fold_mono n r m _ _ (iter_mono n r m rules hn k) rules [] [] hn rfl (fun i t h => h) i t h

theorem pairIdx_lt (n u v : ℕ) (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    pairIdx u v < n * (n - 1) / 2 := by
  have key : ∀ lo hi, lo < hi → hi < n → hi * (hi - 1) / 2 + lo < n * (n - 1) / 2 := by
    intro lo hi h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, hi = k + 1 := ⟨hi - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
      have : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    have e2 : (k + 2) * (k + 1) / 2 ≤ (j + 1) * j / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  exact key (min u v) (max u v) (by omega) (by omega)

theorem wf_app (r d : ℕ) (o : Bool) : ∀ (A rest : List Rule) (j : ℕ),
    wfAux r d o j (A ++ rest) = (wfAux r d o j A && wfAux r d o (j + A.length) rest)
  | [], rest, j => by simp [wfAux]
  | a :: A, rest, j => by
    rw [List.cons_append]
    simp only [wfAux]
    rw [wf_app r d o A rest (j + 1), Bool.and_assoc, List.length_cons,
      show j + 1 + A.length = j + (A.length + 1) by omega]

theorem wf_at (r : ℕ) (o : Bool) (A B : List Rule) (rl : Rule)
    (h : WellFormed r o (A ++ rl :: B) = true) :
    wfAux r (A ++ rl :: B).length o A.length (rl :: B) = true := by
  unfold WellFormed at h
  rw [Bool.and_eq_true, wf_app, Bool.and_eq_true, zero_add] at h
  exact h.2.2

def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc col k + col k * 3 ^ k

theorem enc_succ (col : ℕ → ℕ) (k : ℕ) : enc col (k + 1) = enc col k + col k * 3 ^ k := rfl

theorem enc_spec (col : ℕ → ℕ) (hc : ∀ u, col u < 3) :
    ∀ k, enc col k < 3 ^ k ∧ ∀ u, u < k → (enc col k / 3 ^ u) % 3 = col u := by
  intro k
  induction k with
  | zero => exact ⟨by simp [enc], fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hk : 0 < 3 ^ k := pow_pos (by norm_num) k
    rw [enc_succ]
    refine ⟨?_, ?_⟩
    · have h2 : col k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hc k; omega)
      rw [pow_succ]; omega
    · intro u hu
      rcases Nat.lt_or_ge u k with hlt | hge
      · have e : col k * 3 ^ k = 3 ^ u * (3 * (col k * 3 ^ (k - u - 1))) := by
          have h3 : 3 ^ k = 3 ^ u * (3 * 3 ^ (k - u - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h3]; ring
        rw [e, Nat.add_mul_div_left _ _ (pow_pos (by norm_num : (0:ℕ) < 3) u), Nat.add_mul_mod_self_left]
        exact ih2 u hlt
      · have heq : u = k := by omega
        subst heq
        rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ih1, zero_add, Nat.mod_eq_of_lt (hc _)]

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ col : ℕ → ℕ, (∀ u, u < n → col u < 3) ∧
      ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, -, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => dig_lt 3 c (u + 1) (by norm_num),
      fun u v hu hv huv heq => ?_⟩
    have heq' : dig 3 c (u + 1) = dig 3 c (v + 1) := heq
    have h2 := hc u hu v hv
    simp [huv, heq'] at h2
  · rintro ⟨col, hcol, hadj⟩
    obtain ⟨h1, h2⟩ := enc_spec (fun u => col u % 3) (fun u => Nat.mod_lt _ (by norm_num)) n
    refine ⟨enc (fun u => col u % 3) n, h1, ?_⟩
    have dg : ∀ u, u < n → dig 3 (enc (fun u => col u % 3) n) (u + 1) = col u := by
      intro u hu
      unfold dig
      rw [Nat.add_sub_cancel, h2 u hu]
      exact Nat.mod_eq_of_lt (hcol u hu)
    intro u hu v hv
    rw [dg u hu, dg v hv]
    cases h : adj m u v
    · simp
    · have := hadj u v hu hv h
      simp [this]

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  have h1 : pairIdx u v = pairIdx v u := by simp only [pairIdx, min_comm u v, max_comm u v]
  unfold adj
  rw [h1, bne_comm]

theorem adj_ne {m u v : ℕ} (h : adj m u v = true) : u ≠ v := by
  intro he; subst he; simp [adj] at h

theorem g11 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 1 = v :=
  dig_setDig_self n t 1 v hn hv
theorem g12 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 2 = dig n t 2 :=
  dig_setDig_ne n t 1 2 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g13 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 3 = dig n t 3 :=
  dig_setDig_ne n t 1 3 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g21 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 1 = dig n t 1 :=
  dig_setDig_ne n t 2 1 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g22 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 2 = v :=
  dig_setDig_self n t 2 v hn hv
theorem g23 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 3 = dig n t 3 :=
  dig_setDig_ne n t 2 3 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g31 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 1 = dig n t 1 :=
  dig_setDig_ne n t 3 1 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g32 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 2 = dig n t 2 :=
  dig_setDig_ne n t 3 2 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g33 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 3 = v :=
  dig_setDig_self n t 3 v hn hv

theorem any_ex3 (n t a : ℕ) (f : ℕ → Bool) (hn : 1 ≤ n) (ha : 1 ≤ a) (ha3 : a ≤ 3) (ht : t < n ^ 3) :
    ((List.range n).any fun v => decide (setDig n t a v < n ^ 3) && f (setDig n t a v)) = true ↔
      ∃ v, v < n ∧ f (setDig n t a v) = true := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, -, h⟩; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, setDig_lt n t a v 3 hn ha ha3 hv ht, h⟩

def refsOK (i : ℕ) : Rule → Bool
  | .and a b => decide (1 ≤ a ∧ a < i ∧ 1 ≤ b ∧ b < i)
  | .or a b => decide (1 ≤ a ∧ a < i ∧ 1 ≤ b ∧ b < i)
  | .not a => decide (1 ≤ a ∧ a < i)
  | .ex _ a => decide (1 ≤ a ∧ a < i)
  | _ => true

theorem semFold_ext (n r m : ℕ) : ∀ (l : List Rule) (c : List (ℕ → Bool)),
    ∃ ext, l.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) c = c ++ ext
  | [], c => ⟨[], by simp⟩
  | x :: xs, c => by
    obtain ⟨e, he⟩ := semFold_ext n r m xs (c ++ [semRule n r m c x])
    exact ⟨[semRule n r m c x] ++ e, by rw [List.foldl_cons, he, List.append_assoc]⟩

theorem semFold_length (n r m : ℕ) : ∀ (l : List Rule) (c : List (ℕ → Bool)),
    (l.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) c).length = c.length + l.length
  | [], c => by simp
  | x :: xs, c => by
    rw [List.foldl_cons, semFold_length n r m xs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem semRule_congr (n r m i : ℕ) (c1 c2 : List (ℕ → Bool))
    (hc : ∀ j, 1 ≤ j → j < i → gp c1 j = gp c2 j) (rl : Rule) (hr : refsOK i rl = true) :
    semRule n r m c1 rl = semRule n r m c2 rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | or a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | not a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2]
  | ex d a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2]
  | prev a => rfl

theorem semRound_mid (n r m : ℕ) (A B : List Rule) (rl : Rule) :
    ∃ e, semRound n r m (A ++ rl :: B) = semRound n r m A ++ [semRule n r m (semRound n r m A) rl] ++ e := by
  obtain ⟨e, he⟩ := semFold_ext n r m B (semRound n r m A ++ [semRule n r m (semRound n r m A) rl])
  refine ⟨e, ?_⟩
  rw [← he]
  unfold semRound
  simp only [List.foldl_append, List.foldl_cons]

theorem gp_step (n r m : ℕ) (rules : List Rule) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ rules.length)
    (rl : Rule) (hrl : rules.getD (i - 1) (Rule.prev 0) = rl) (hr : refsOK i rl = true) :
    gp (semRound n r m rules) i = semRule n r m (semRound n r m rules) rl := by
  have hlt : i - 1 < rules.length := by omega
  have hsplit : rules = rules.take (i - 1) ++ rl :: rules.drop i := by
    have h1 := List.take_append_drop (i - 1) rules
    have h2 : rules.drop (i - 1) = rules[i - 1] :: rules.drop (i - 1 + 1) := List.drop_eq_getElem_cons hlt
    have h3 : rules[i - 1] = rl := by
      rw [← hrl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have h4 : i - 1 + 1 = i := by omega
    rw [h2, h3, h4] at h1
    exact h1.symm
  obtain ⟨e, he⟩ := semRound_mid n r m (rules.take (i - 1)) (rules.drop i) rl
  rw [← hsplit] at he
  have hPlen : (semRound n r m (rules.take (i - 1))).length = i - 1 := by
    unfold semRound
    rw [semFold_length]; simp; omega
  have hagree : ∀ j, 1 ≤ j → j < i →
      gp (semRound n r m (rules.take (i - 1))) j = gp (semRound n r m rules) j := by
    intro j hj1 hj
    have hj' : j - 1 < (semRound n r m (rules.take (i - 1))).length := by omega
    rw [he]
    unfold gp
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left hj']
  have hcong := semRule_congr n r m i _ _ hagree rl hr
  rw [← hcong, he]
  have hle : (semRound n r m (rules.take (i - 1))).length ≤ i - 1 := by omega
  unfold gp
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle, hPlen]
  simp

theorem evalRule_congr (n r m i : ℕ) (prv c1 c2 : List ℕ)
    (hc : ∀ j, 1 ≤ j → j < i → getRel c1 j = getRel c2 j) (rl : Rule) (hr : refsOK i rl = true) :
    evalRule n r m prv c1 rl = evalRule n r m prv c2 rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | or a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | not a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2]
  | ex d a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2]
  | prev a => rfl

theorem getRel_step (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ rules.length) (rl : Rule) (hrl : rules.getD (i - 1) (Rule.prev 0) = rl)
    (hr : refsOK i rl = true) :
    getRel (PEqualNP.UniformTemplate.round n r m rules prv) i =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m rules prv) rl := by
  have hlt : i - 1 < rules.length := by omega
  have hsplit : rules = rules.take (i - 1) ++ rl :: rules.drop i := by
    have h1 := List.take_append_drop (i - 1) rules
    have h2 : rules.drop (i - 1) = rules[i - 1] :: rules.drop (i - 1 + 1) := List.drop_eq_getElem_cons hlt
    have h3 : rules[i - 1] = rl := by
      rw [← hrl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have h4 : i - 1 + 1 = i := by omega
    rw [h2, h3, h4] at h1
    exact h1.symm
  have hAlen : (rules.take (i - 1)).length = i - 1 := by simp; omega
  have hagree : ∀ j, 1 ≤ j → j < i →
      getRel (PEqualNP.UniformTemplate.round n r m (rules.take (i - 1)) prv) j =
        getRel (PEqualNP.UniformTemplate.round n r m rules prv) j := by
    intro j hj1 hj
    conv_rhs => rw [hsplit]
    rw [getRel_round_left n r m (rules.take (i - 1)) (rules.drop i) rl prv j hj1 (by rw [hAlen]; omega)]
  rw [← evalRule_congr n r m i prv _ _ hagree rl hr]
  conv_lhs => rw [hsplit]
  have := getRel_round_mid n r m (rules.take (i - 1)) (rules.drop i) rl prv
  rw [hAlen, Nat.sub_add_cancel hi1] at this
  exact this

theorem getRel_round_prefix (n r m : ℕ) (A C : List Rule) (prv : List ℕ) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ A.length) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ C) prv) i =
      getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
  rw [round_app]
  obtain ⟨ext, h1, _⟩ := fold_ext n r m prv C (PEqualNP.UniformTemplate.round n r m A prv)
  rw [h1, getRel_app_left (PEqualNP.UniformTemplate.round n r m A prv) ext i hi1 (by rw [round_length]; exact hi)]

section tbits
variable (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (j : ℕ)

theorem tb_and (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.and a b) (hr : refsOK j (Rule.and a b) = true) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      ((getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t &&
        (getRel (PEqualNP.UniformTemplate.round n r m rules prv) b).testBit t) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, Nat.testBit_and]

theorem tb_or (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.or a b) (hr : refsOK j (Rule.or a b) = true) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      ((getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t ||
        (getRel (PEqualNP.UniformTemplate.round n r m rules prv) b).testBit t) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, Nat.testBit_or]

theorem tb_not (a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.not a) (hr : refsOK j (Rule.not a) = true) (t : ℕ)
    (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      !(getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht]

theorem tb_prev (a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.prev a) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = (getRel prv a).testBit t := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  rfl

theorem tb_E (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.E a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = adj m (dig n t a) (dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_eq (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.eq a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = (dig n t a == dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_lt (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.lt a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = decide (dig n t a < dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_ex (d a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.ex d a) (hr : refsOK j (Rule.ex d a) = true) (t : ℕ)
    (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = true ↔
      ∃ v, v < n ∧ (getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit (setDig n t d v) = true := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]

end tbits

theorem bnot_iff (x : Bool) : ((!x) = true) ↔ ¬ (x = true) := by cases x <;> simp


def numD (n d : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range d).foldl (fun acc j => acc * n + (n - 1 - f (j + 1))) 0

theorem numD_zero (n : ℕ) (f : ℕ → ℕ) : numD n 0 f = 0 := rfl

theorem numD_succ (n d : ℕ) (f : ℕ → ℕ) : numD n (d + 1) f = numD n d f * n + (n - 1 - f (d + 1)) := by
  unfold numD
  rw [List.range_succ, List.foldl_append]
  rfl

theorem numD_one (n : ℕ) (f : ℕ → ℕ) : numD n 1 f = n - 1 - f 1 := by
  have h := numD_succ n 0 f
  simp only [numD_zero, Nat.zero_mul, Nat.zero_add] at h
  exact h

theorem numD_congr (n : ℕ) : ∀ d (f g : ℕ → ℕ), (∀ j, 1 ≤ j → j ≤ d → f j = g j) → numD n d f = numD n d g := by
  intro d
  induction d with
  | zero => intro f g _; rfl
  | succ d ih =>
    intro f g h
    rw [numD_succ, numD_succ, ih f g (fun j h1 h2 => h j h1 (by omega)), h (d + 1) (by omega) le_rfl]

theorem numD_lt (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ) : ∀ d, numD n d f < n ^ d := by
  intro d
  induction d with
  | zero => rw [numD_zero, pow_zero]; omega
  | succ d ih =>
    rw [numD_succ, pow_succ]
    have h1 : numD n d f * n + (n - 1 - f (d + 1)) < (numD n d f + 1) * n := by
      rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ih))

theorem numD_surj (n : ℕ) (hn : 1 ≤ n) : ∀ d v, v < n ^ d → ∃ f : ℕ → ℕ, (∀ j, f j < n) ∧ numD n d f = v := by
  intro d
  induction d with
  | zero =>
    intro v hv
    rw [pow_zero] at hv
    exact ⟨fun _ => 0, fun _ => hn, by rw [numD_zero]; omega⟩
  | succ d ih =>
    intro v hv
    have hq : v / n < n ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hv
    obtain ⟨g, hg, hgv⟩ := ih (v / n) hq
    have hm := Nat.mod_lt v (by omega : n > 0)
    refine ⟨fun j => if j = d + 1 then n - 1 - v % n else g j, fun j => ?_, ?_⟩
    · show (if j = d + 1 then n - 1 - v % n else g j) < n
      split_ifs
      · omega
      · exact hg j
    · rw [numD_succ]
      rw [if_pos rfl, numD_congr n d _ g (fun j _ hjd => if_neg (by omega)), hgv,
        show n - 1 - (n - 1 - v % n) = v % n by omega]
      have := Nat.div_add_mod v n
      rw [Nat.mul_comm] at this
      exact this

theorem divmod (n Z W a c : ℕ) (ha : a < n) (hc : c < n) : Z * n + a = W * n + c ↔ Z = W ∧ a = c := by
  constructor
  · intro h
    have hn : 0 < n := by omega
    have e1 : (a + Z * n) / n = Z := by rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]
    have e2 : (c + W * n) / n = W := by rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]
    have e3 : (a + Z * n) % n = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have e4 : (c + W * n) % n = c := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have h' : a + Z * n = c + W * n := by rw [Nat.add_comm a, Nat.add_comm c]; exact h
    exact ⟨by rw [← e1, ← e2, h'], by rw [← e3, ← e4, h']⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem step_E (n X Y z y : ℕ) (hz : z < n) (hy : y < n) :
    X * n + (n - 1 - z) = Y * n + (n - 1 - y) ↔ X = Y ∧ z = y := by
  rw [divmod n X Y _ _ (by omega) (by omega)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

theorem step_S (n X Y z y : ℕ) (hz : z < n) (hy : y < n) :
    X * n + (n - 1 - z) = Y * n + (n - 1 - y) + 1 ↔
      (X = Y ∧ y = z + 1) ∨ (X = Y + 1 ∧ z = n - 1 ∧ y = 0) := by
  by_cases h0 : y = 0
  · subst h0
    have e : Y * n + (n - 1 - 0) + 1 = (Y + 1) * n + 0 := by
      rw [Nat.add_mul, one_mul]; omega
    rw [e, divmod n X (Y + 1) _ 0 (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩; right; exact ⟨h1, by omega, rfl⟩
    · rintro (⟨_, h⟩ | ⟨h1, h2, _⟩)
      · omega
      · exact ⟨h1, by omega⟩
  · rw [Nat.add_assoc (Y * n), divmod n X Y _ _ (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩; left; exact ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨_, _, h⟩)
      · exact ⟨h1, by omega⟩
      · omega

theorem dig_one (n s : ℕ) : dig n s 1 = s % n := by simp [dig]

theorem dig_succ (n s b : ℕ) (hb : 1 ≤ b) : dig n s (b + 1) = dig n (s / n) b := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.add_sub_cancel, Nat.sub_add_cancel hb]

theorem dig_ext (n : ℕ) (hn : 1 ≤ n) : ∀ r s s', s < n ^ r → s' < n ^ r →
    (∀ b, 1 ≤ b → b ≤ r → dig n s b = dig n s' b) → s = s' := by
  intro r
  induction r with
  | zero => intro s s' hs hs' _; rw [pow_zero] at hs hs'; omega
  | succ r ih =>
    intro s s' hs hs' h
    have h1 := h 1 le_rfl (by omega)
    rw [dig_one, dig_one] at h1
    have hdiv : ∀ x, x < n ^ (r + 1) → x / n < n ^ r := fun x hx => by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hx
    have h2 : s / n = s' / n := ih _ _ (hdiv s hs) (hdiv s' hs') (fun b hb1 hbr => by
      rw [← dig_succ n s b hb1, ← dig_succ n s' b hb1]; exact h (b + 1) (by omega) (by omega))
    rw [← Nat.mod_add_div s n, ← Nat.mod_add_div s' n, h1, h2]

theorem setBlock (n r : ℕ) (hn : 1 ≤ n) (c : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < n) :
    ∀ k, c + k ≤ r → ∀ t, t < n ^ r → ∃ t', t' < n ^ r ∧ (∀ j, 1 ≤ j → j ≤ k → dig n t' (c + j) = g j) ∧
      (∀ b, 1 ≤ b → (b ≤ c ∨ c + k < b) → dig n t' b = dig n t b) := by
  intro k
  induction k with
  | zero => intro _ t ht; exact ⟨t, ht, fun j hj1 hj => by omega, fun b _ _ => rfl⟩
  | succ k ih =>
    intro hk t ht
    obtain ⟨s, hs, h1, h2⟩ := ih (by omega) t ht
    refine ⟨setDig n s (c + (k + 1)) (g (k + 1)), setDig_lt n s _ _ r hn (by omega) hk (hg _) hs, ?_, ?_⟩
    · intro j hj1 hj
      by_cases hjk : j = k + 1
      · subst hjk; exact dig_setDig_self n s _ _ hn (hg _)
      · rw [dig_setDig_ne n s (c + (k + 1)) (c + j) _ hn (by omega) (by omega) (by omega) (hg _)]
        exact h1 j hj1 (by omega)
    · intro b hb1 hb
      rw [dig_setDig_ne n s (c + (k + 1)) b _ hn (by omega) hb1 (by omega) (hg _)]
      exact h2 b hb1 (by omega)

theorem atoms_sem (n r m d j q : ℕ) (RS : List Rule) (prv : List ℕ) (hn : 1 ≤ n)
    (hj1 : 1 ≤ j) (hjd : j ≤ d) (hr : 2 * d + 1 ≤ r) (hq : 1 ≤ q) (hlen : q + 7 ≤ RS.length)
    (h0 : RS.getD (q + 0 - 1) (Rule.prev 0) = Rule.eq j (d + j))
    (h1 : RS.getD (q + 1 - 1) (Rule.prev 0) = Rule.lt j (d + j))
    (h2 : RS.getD (q + 2 - 1) (Rule.prev 0) = Rule.lt j (2 * d + 1))
    (h3 : RS.getD (q + 3 - 1) (Rule.prev 0) = Rule.lt (2 * d + 1) (d + j))
    (h4 : RS.getD (q + 4 - 1) (Rule.prev 0) = Rule.and (q + 2) (q + 3))
    (h5 : RS.getD (q + 5 - 1) (Rule.prev 0) = Rule.ex (2 * d + 1) (q + 4))
    (h6 : RS.getD (q + 6 - 1) (Rule.prev 0) = Rule.not (q + 5))
    (h7 : RS.getD (q + 7 - 1) (Rule.prev 0) = Rule.and (q + 1) (q + 6))
    (t : ℕ) (ht : t < n ^ r) :
    ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) q).testBit t = true ↔ dig n t j = dig n t (d + j)) ∧
    ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 7)).testBit t = true ↔
      dig n t (d + j) = dig n t j + 1) := by
  rw [Nat.add_zero] at h0
  have hw1 : 1 ≤ 2 * d + 1 := by omega
  have hjw : j ≠ 2 * d + 1 := by omega
  have hdjw : d + j ≠ 2 * d + 1 := by omega
  have b4 : ∀ s, s < n ^ r → (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 4)).testBit s =
      (decide (dig n s j < dig n s (2 * d + 1)) && decide (dig n s (2 * d + 1) < dig n s (d + j))) := by
    intro s hs
    rw [tb_and n r m RS prv (q + 4) (q + 2) (q + 3) (by omega) (by omega) h4
        (by simp only [refsOK, decide_eq_true_eq]; omega) s,
      tb_lt n r m RS prv (q + 2) j (2 * d + 1) (by omega) (by omega) h2 s hs,
      tb_lt n r m RS prv (q + 3) (2 * d + 1) (d + j) (by omega) (by omega) h3 s hs]
  have b5 : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 5)).testBit t = true ↔
      ∃ v, v < n ∧ (dig n t j < v ∧ v < dig n t (d + j)) := by
    rw [tb_ex n r m RS prv (q + 5) (2 * d + 1) (q + 4) (by omega) (by omega) h5
      (by simp only [refsOK, decide_eq_true_eq]; omega) t ht]
    apply exists_congr; intro v
    apply and_congr_right; intro hv
    rw [b4 _ (setDig_lt n t (2 * d + 1) v r hn hw1 hr hv ht), dig_setDig_self n t _ v hn hv,
      dig_setDig_ne n t (2 * d + 1) j v hn hw1 hj1 hjw hv,
      dig_setDig_ne n t (2 * d + 1) (d + j) v hn hw1 (by omega) hdjw hv]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  have b6 := tb_not n r m RS prv (q + 6) (q + 5) (by omega) (by omega) h6
    (by simp only [refsOK, decide_eq_true_eq]; omega) t ht
  have b1 := tb_lt n r m RS prv (q + 1) j (d + j) (by omega) (by omega) h1 t ht
  have b7 := tb_and n r m RS prv (q + 7) (q + 1) (q + 6) (by omega) (by omega) h7
    (by simp only [refsOK, decide_eq_true_eq]; omega) t
  have hzl := dig_lt n t j hn
  have hyl := dig_lt n t (d + j) hn
  refine ⟨?_, ?_⟩
  · rw [tb_eq n r m RS prv q j (d + j) hq (by omega) h0 t ht, beq_iff_eq]
  · rw [b7, Bool.and_eq_true, b1, b6, bnot_iff, b5, decide_eq_true_eq]
    constructor
    · rintro ⟨h1', h2'⟩
      by_contra hne
      exact h2' ⟨dig n t j + 1, by omega, by omega, by omega⟩
    · intro h
      refine ⟨by omega, ?_⟩
      rintro ⟨v, _, hv1, hv2⟩
      omega

theorem tail_sem (n r m d j q : ℕ) (RS : List Rule) (prv : List ℕ) (hn : 1 ≤ n)
    (hj1 : 1 ≤ j) (hjd : j ≤ d) (hr : 2 * d + 1 ≤ r) (hq : 1 ≤ q) (hlen : q + 10 ≤ RS.length)
    (h2 : RS.getD (q + 2 - 1) (Rule.prev 0) = Rule.lt j (2 * d + 1))
    (h3 : RS.getD (q + 3 - 1) (Rule.prev 0) = Rule.lt (2 * d + 1) (d + j))
    (h8 : RS.getD (q + 8 - 1) (Rule.prev 0) = Rule.or (q + 2) (q + 3))
    (h9 : RS.getD (q + 9 - 1) (Rule.prev 0) = Rule.ex (2 * d + 1) (q + 8))
    (h10 : RS.getD (q + 10 - 1) (Rule.prev 0) = Rule.not (q + 9))
    (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 10)).testBit t = true ↔
      dig n t j = n - 1 ∧ dig n t (d + j) = 0 := by
  have hw1 : 1 ≤ 2 * d + 1 := by omega
  have hjw : j ≠ 2 * d + 1 := by omega
  have hdjw : d + j ≠ 2 * d + 1 := by omega
  have b8 : ∀ s, s < n ^ r → (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 8)).testBit s =
      (decide (dig n s j < dig n s (2 * d + 1)) || decide (dig n s (2 * d + 1) < dig n s (d + j))) := by
    intro s hs
    rw [tb_or n r m RS prv (q + 8) (q + 2) (q + 3) (by omega) (by omega) h8
        (by simp only [refsOK, decide_eq_true_eq]; omega) s,
      tb_lt n r m RS prv (q + 2) j (2 * d + 1) (by omega) (by omega) h2 s hs,
      tb_lt n r m RS prv (q + 3) (2 * d + 1) (d + j) (by omega) (by omega) h3 s hs]
  have b9 : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 9)).testBit t = true ↔
      ∃ v, v < n ∧ (dig n t j < v ∨ v < dig n t (d + j)) := by
    rw [tb_ex n r m RS prv (q + 9) (2 * d + 1) (q + 8) (by omega) (by omega) h9
      (by simp only [refsOK, decide_eq_true_eq]; omega) t ht]
    apply exists_congr; intro v
    apply and_congr_right; intro hv
    rw [b8 _ (setDig_lt n t (2 * d + 1) v r hn hw1 hr hv ht), dig_setDig_self n t _ v hn hv,
      dig_setDig_ne n t (2 * d + 1) j v hn hw1 hj1 hjw hv,
      dig_setDig_ne n t (2 * d + 1) (d + j) v hn hw1 (by omega) hdjw hv]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [tb_not n r m RS prv (q + 10) (q + 9) (by omega) (by omega) h10
    (by simp only [refsOK, decide_eq_true_eq]; omega) t ht, bnot_iff, b9]
  have hzl := dig_lt n t j hn
  have hyl := dig_lt n t (d + j) hn
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hne
      exact h ⟨n - 1, by omega, Or.inl (by omega)⟩
    · by_contra hne
      exact h ⟨0, by omega, Or.inr (by omega)⟩
  · rintro ⟨h1, h2⟩ ⟨v, hv, hv'⟩
    omega

theorem chain_step (n r m q eP sP : ℕ) (RS : List Rule) (prv : List ℕ)
    (he1 : 1 ≤ eP) (heq : eP < q) (hs1 : 1 ≤ sP) (hsq : sP < q) (hq : 1 ≤ q) (hlen : q + 14 ≤ RS.length)
    (h11 : RS.getD (q + 11 - 1) (Rule.prev 0) = Rule.and eP q)
    (h12 : RS.getD (q + 12 - 1) (Rule.prev 0) = Rule.and eP (q + 7))
    (h13 : RS.getD (q + 13 - 1) (Rule.prev 0) = Rule.and sP (q + 10))
    (h14 : RS.getD (q + 14 - 1) (Rule.prev 0) = Rule.or (q + 12) (q + 13))
    (t : ℕ) (Pe Ps Pz Psu Pt : Prop)
    (he : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) eP).testBit t = true ↔ Pe)
    (hs : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) sP).testBit t = true ↔ Ps)
    (hz : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) q).testBit t = true ↔ Pz)
    (h7 : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 7)).testBit t = true ↔ Psu)
    (h10 : (getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 10)).testBit t = true ↔ Pt) :
    ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 11)).testBit t = true ↔ Pe ∧ Pz) ∧
    ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) (q + 14)).testBit t = true ↔
      (Pe ∧ Psu) ∨ (Ps ∧ Pt)) := by
  have r12 := tb_and n r m RS prv (q + 12) eP (q + 7) (by omega) (by omega) h12
    (by simp only [refsOK, decide_eq_true_eq]; omega) t
  have r13 := tb_and n r m RS prv (q + 13) sP (q + 10) (by omega) (by omega) h13
    (by simp only [refsOK, decide_eq_true_eq]; omega) t
  refine ⟨?_, ?_⟩
  · rw [tb_and n r m RS prv (q + 11) eP q (by omega) (by omega) h11
      (by simp only [refsOK, decide_eq_true_eq]; omega) t, Bool.and_eq_true, he, hz]
  · rw [tb_or n r m RS prv (q + 14) (q + 12) (q + 13) (by omega) (by omega) h14
      (by simp only [refsOK, decide_eq_true_eq]; omega) t, Bool.or_eq_true, r12, r13,
      Bool.and_eq_true, Bool.and_eq_true, he, h7, hs, h10]

theorem exchain (n r m : ℕ) (RS : List Rule) (prv : List ℕ) (hn : 1 ≤ n) (F0 c K : ℕ) (hF : 1 ≤ F0)
    (hlen : F0 + K ≤ RS.length) (hcK : c + K ≤ r)
    (hrl : ∀ k, 1 ≤ k → k ≤ K → RS.getD (F0 + k - 1) (Rule.prev 0) = Rule.ex (c + k) (F0 + k - 1))
    (Q : ℕ → Prop)
    (hQ : ∀ s, s < n ^ r → ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) F0).testBit s = true ↔ Q s)) :
    ∀ k, k ≤ K → ∀ t, t < n ^ r →
      ((getRel (PEqualNP.UniformTemplate.round n r m RS prv) (F0 + k)).testBit t = true ↔
        ∃ t', t' < n ^ r ∧ (∀ b, 1 ≤ b → b ≤ r → (b ≤ c ∨ c + k < b) → dig n t' b = dig n t b) ∧ Q t') := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    rw [Nat.add_zero, hQ t ht]
    constructor
    · intro h; exact ⟨t, ht, fun _ _ _ _ => rfl, h⟩
    · rintro ⟨t', ht', hag, hQ'⟩
      have e : t' = t := dig_ext n hn r t' t ht' ht (fun b hb1 hbr => hag b hb1 hbr (by omega))
      rw [← e]; exact hQ'
  | succ k ih =>
    intro hk t ht
    have hr1 : RS.getD (F0 + (k + 1) - 1) (Rule.prev 0) = Rule.ex (c + (k + 1)) (F0 + k) := by
      rw [hrl (k + 1) (by omega) hk]; congr 1
    rw [tb_ex n r m RS prv (F0 + (k + 1)) (c + (k + 1)) (F0 + k) (by omega) (by omega) hr1
      (by simp only [refsOK, decide_eq_true_eq]; omega) t ht]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [ih (by omega) _ (setDig_lt n t _ v r hn (by omega) (by omega) hv ht)] at h
      obtain ⟨t', ht', hag, hQ'⟩ := h
      refine ⟨t', ht', fun b hb1 hbr hb => ?_, hQ'⟩
      rw [hag b hb1 hbr (by omega), dig_setDig_ne n t (c + (k + 1)) b v hn (by omega) hb1 (by omega) hv]
    · rintro ⟨t', ht', hag, hQ'⟩
      refine ⟨dig n t' (c + (k + 1)), dig_lt n t' _ hn, ?_⟩
      rw [ih (by omega) _ (setDig_lt n t _ _ r hn (by omega) (by omega) (dig_lt n t' _ hn) ht)]
      refine ⟨t', ht', fun b hb1 hbr hb => ?_, hQ'⟩
      by_cases hbe : b = c + (k + 1)
      · rw [hbe, dig_setDig_self n t _ _ hn (dig_lt n t' _ hn)]
      · rw [dig_setDig_ne n t (c + (k + 1)) b _ hn (by omega) hb1 hbe (dig_lt n t' _ hn)]
        exact hag b hb1 hbr (by omega)

def baseOf (j : ℕ) : ℕ := if j = 1 then 0 else 8 + 15 * (j - 2)
def posE (L j : ℕ) : ℕ := if j = 1 then L + 1 else L + 1 + (8 + 15 * (j - 2)) + 11
def posS (L j : ℕ) : ℕ := if j = 1 then L + 8 else L + 1 + (8 + 15 * (j - 2)) + 14

def atomR (L d j q o : ℕ) : Rule :=
  match o with
  | 0 => Rule.eq j (d + j)
  | 1 => Rule.lt j (d + j)
  | 2 => Rule.lt j (2 * d + 1)
  | 3 => Rule.lt (2 * d + 1) (d + j)
  | 4 => Rule.and (q + 2) (q + 3)
  | 5 => Rule.ex (2 * d + 1) (q + 4)
  | 6 => Rule.not (q + 5)
  | 7 => Rule.and (q + 1) (q + 6)
  | 8 => Rule.or (q + 2) (q + 3)
  | 9 => Rule.ex (2 * d + 1) (q + 8)
  | 10 => Rule.not (q + 9)
  | 11 => Rule.and (posE L (j - 1)) q
  | 12 => Rule.and (posE L (j - 1)) (q + 7)
  | 13 => Rule.and (posS L (j - 1)) (q + 10)
  | _ => Rule.or (q + 12) (q + 13)

def finR (L d i k : ℕ) : Rule :=
  if k = 0 then Rule.and (posS L d) i
  else if k ≤ d then Rule.ex k (L + 1 + (15 * d - 7) + k - 1)
  else if k = d + 1 then Rule.and (posE L d) (L + 1 + (15 * d - 7) + d)
  else Rule.ex (k - 1) (L + 1 + (15 * d - 7) + k - 1)

def rule_at (L d i k : ℕ) : Rule :=
  if k < 8 then atomR L d 1 (L + 1) k
  else if k < 15 * d - 7 then
    atomR L d ((k - 8) / 15 + 2) (L + 1 + (8 + 15 * ((k - 8) / 15))) ((k - 8) % 15)
  else finR L d i (k - (15 * d - 7))

def blkR (L d i : ℕ) : List Rule := (List.range (17 * d - 5)).map (rule_at L d i)

theorem blk_length (L d i : ℕ) : (blkR L d i).length = 17 * d - 5 := by simp [blkR]

theorem rule_at_lvl1 (L d i o : ℕ) (ho : o < 8) : rule_at L d i o = atomR L d 1 (L + 1) o := by
  unfold rule_at; rw [if_pos ho]

theorem rule_at_blk (L d i q o : ℕ) (hq : q + 2 ≤ d) (ho : o < 15) :
    rule_at L d i (8 + 15 * q + o) = atomR L d (q + 2) (L + 1 + (8 + 15 * q)) o := by
  unfold rule_at
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : (8 + 15 * q + o - 8) / 15 = q := by omega
  have e2 : (8 + 15 * q + o - 8) % 15 = o := by omega
  rw [e1, e2]

theorem rule_at_fin (L d i k : ℕ) (hd : 1 ≤ d) : rule_at L d i (15 * d - 7 + k) = finR L d i k := by
  unfold rule_at
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem getD_blk (A : List Rule) (L d i k : ℕ) (hL : A.length = L) (hk : k < 17 * d - 5) :
    (A ++ blkR L d i).getD (L + k) (Rule.prev 0) = rule_at L d i k := by
  subst hL
  unfold blkR
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_range hk]
  rfl

theorem posE_one (L : ℕ) : posE L 1 = L + 1 + baseOf 1 := by unfold posE baseOf; split_ifs <;> omega
theorem posS_one (L : ℕ) : posS L 1 = L + 1 + baseOf 1 + 7 := by unfold posS baseOf; split_ifs <;> omega
theorem posE_succ (L j : ℕ) (hj : 1 ≤ j) : posE L (j + 1) = L + 1 + baseOf (j + 1) + 11 := by
  unfold posE baseOf; split_ifs <;> omega
theorem posS_succ (L j : ℕ) (hj : 1 ≤ j) : posS L (j + 1) = L + 1 + baseOf (j + 1) + 14 := by
  unfold posS baseOf; split_ifs <;> omega
theorem pos_bounds (L j : ℕ) (hj : 1 ≤ j) : 1 ≤ posE L j ∧ posE L j < L + 1 + baseOf (j + 1) ∧
    1 ≤ posS L j ∧ posS L j < L + 1 + baseOf (j + 1) := by
  unfold posE posS baseOf; split_ifs <;> omega
theorem posS_d (L d : ℕ) (hd : 1 ≤ d) : posS L d = L + (15 * d - 7) := by unfold posS; split_ifs <;> omega
theorem posE_le (L d : ℕ) (hd : 1 ≤ d) : 1 ≤ posE L d ∧ posE L d ≤ L + (15 * d - 7) := by
  unfold posE; split_ifs <;> omega

theorem wf_map (r D : ℕ) (o : Bool) (f : ℕ → Rule) (L : ℕ) :
    ∀ N, (∀ k, k < N → wfAux r D o (L + k) [f k] = true) →
      wfAux r D o L ((List.range N).map f) = true := by
  intro N
  induction N with
  | zero => intro _; simp [wfAux]
  | succ N ih =>
    intro h
    rw [List.range_succ, List.map_append, wf_app, Bool.and_eq_true]
    refine ⟨ih (fun k hk => h k (by omega)), ?_⟩
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil]
    exact h N (by omega)

theorem wf_one (r D d L i k : ℕ) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (hi1 : 1 ≤ i) (hiL : i ≤ L)
    (hk : k < 17 * d - 5) : wfAux r D true (L + k) [rule_at L d i k] = true := by
  by_cases h1 : k < 8
  · rw [rule_at_lvl1 L d i k h1]
    interval_cases k <;>
      simp only [wfAux, atomR, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · by_cases h2 : k < 15 * d - 7
    · obtain ⟨q, o, ho, rfl⟩ : ∃ q o, o < 15 ∧ k = 8 + 15 * q + o :=
        ⟨(k - 8) / 15, (k - 8) % 15, Nat.mod_lt _ (by norm_num), by omega⟩
      rw [rule_at_blk L d i q o (by omega) ho]
      interval_cases o <;>
        simp only [wfAux, atomR, posE, posS, Bool.and_true, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq] <;> (try split_ifs) <;> omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = 15 * d - 7 + k' := ⟨k - (15 * d - 7), by omega⟩
      rw [rule_at_fin L d i k' hd]
      unfold finR posE posS
      split_ifs <;>
        simp only [wfAux, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] <;> omega

abbrev QG (n d : ℕ) (p : ℕ → Bool) (s : ℕ) : Prop :=
  numD n d (dig n s) = numD n d (fun k => dig n s (d + k)) + 1 ∧ p (numD n d (dig n s)) = true

abbrev QF (n r d : ℕ) (p : ℕ → Bool) (s : ℕ) : Prop :=
  numD n d (dig n s) = numD n d (fun k => dig n s (d + k)) ∧
    ∃ t', t' < n ^ r ∧ (∀ b, 1 ≤ b → b ≤ r → (b ≤ 0 ∨ 0 + d < b) → dig n t' b = dig n s b) ∧ QG n d p t'

theorem final_iff (n r d : ℕ) (p : ℕ → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (t : ℕ)
    (ht : t < n ^ r) :
    (∃ t2, t2 < n ^ r ∧ (∀ b, 1 ≤ b → b ≤ r → (b ≤ d ∨ d + d < b) → dig n t2 b = dig n t b) ∧ QF n r d p t2) ↔
      (numD n d (dig n t) + 1 < n ^ d ∧ p (numD n d (dig n t) + 1) = true) := by
  constructor
  · rintro ⟨t2, ht2, hag2, hE, t1, ht1, hag1, hS, hp⟩
    have e1 : numD n d (dig n t2) = numD n d (dig n t) :=
      numD_congr n d _ _ (fun j hj1 hjd => hag2 j hj1 (by omega) (Or.inl hjd))
    have e2 : numD n d (fun k => dig n t1 (d + k)) = numD n d (fun k => dig n t2 (d + k)) :=
      numD_congr n d _ _ (fun j hj1 hjd => hag1 (d + j) (by omega) (by omega) (Or.inr (by omega)))
    have hv : numD n d (dig n t1) = numD n d (dig n t) + 1 := by rw [hS, e2, ← hE, e1]
    have hlt := numD_lt n hn (dig n t1) d
    rw [hv] at hlt hp
    exact ⟨hlt, hp⟩
  · rintro ⟨hlt, hp⟩
    obtain ⟨f, hf, hfv⟩ := numD_surj n hn d _ hlt
    obtain ⟨t2, ht2, h2a, h2b⟩ := setBlock n r hn d (dig n t) (fun j => dig_lt n t j hn) d (by omega) t ht
    obtain ⟨t1, ht1, h1a, h1b⟩ := setBlock n r hn 0 f hf d (by omega) t2 ht2
    have eZ2 : numD n d (dig n t2) = numD n d (dig n t) :=
      numD_congr n d _ _ (fun j hj1 hjd => h2b j hj1 (Or.inl hjd))
    have eY2 : numD n d (fun k => dig n t2 (d + k)) = numD n d (dig n t) :=
      numD_congr n d _ _ (fun j hj1 hjd => h2a j hj1 hjd)
    have eZ1 : numD n d (dig n t1) = numD n d f :=
      numD_congr n d _ _ (fun j hj1 hjd => by have h := h1a j hj1 hjd; rwa [Nat.zero_add] at h)
    have eY1 : numD n d (fun k => dig n t1 (d + k)) = numD n d (fun k => dig n t2 (d + k)) :=
      numD_congr n d _ _ (fun j hj1 hjd => h1b (d + j) (by omega) (Or.inr (by omega)))
    refine ⟨t2, ht2, fun b hb1 _ hb => h2b b hb1 hb, ?_, t1, ht1, fun b hb1 _ hb => h1b b hb1 hb, ?_, ?_⟩
    · rw [eZ2, eY2]
    · rw [eZ1, hfv, eY1, eY2]
    · rw [eZ1, hfv]; exact hp

theorem main :
  ∀ (d r : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (i : ℕ), 1 ≤ d → 2 * d + 1 ≤ r → 1 ≤ i → i ≤ A.length →
    ∃ Bk : List PEqualNP.UniformTemplate.Rule, Bk ≠ [] ∧ Bk.length ≤ 5 * d * d + 7 * d ∧
      PEqualNP.UniformTemplate.wfAux r (A ++ Bk).length true A.length Bk = true ∧
      ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) i = PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0)) →
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (A ++ Bk).length =
          PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1 < n ^ d) && p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1)) := by
  intro d r A i hd hr hi1 hiL
  obtain ⟨L, hL⟩ : ∃ L, A.length = L := ⟨_, rfl⟩
  rw [hL] at hiL
  have hlenAB : (A ++ blkR L d i).length = L + (17 * d - 5) := by
    rw [List.length_append, hL, blk_length]
  refine ⟨blkR L d i, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg List.length h
    rw [blk_length, List.length_nil] at h'
    omega
  · rw [blk_length]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h' : 17 * (e + 1) - 5 = 17 * e + 12 := by omega
    rw [h']
    nlinarith [Nat.zero_le (e * e)]
  · rw [hL]
    exact wf_map r _ true (rule_at L d i) L (17 * d - 5) (fun k hk => wf_one r _ d L i k hd hr hi1 hiL hk)
  · intro n m prv p hn hI
    have hR : ∀ k, k < 17 * d - 5 → (A ++ blkR L d i).getD (L + k) (Rule.prev 0) = rule_at L d i k :=
      fun k hk => getD_blk A L d i k hL hk
    have hA : ∀ j o, 1 ≤ j → j ≤ d → (o < 8 ∨ (2 ≤ j ∧ o < 15)) →
        (A ++ blkR L d i).getD (L + 1 + baseOf j + o - 1) (Rule.prev 0) = atomR L d j (L + 1 + baseOf j) o := by
      intro j o hj1 hjd ho
      rcases Nat.lt_or_ge j 2 with hj | hj
      · have hj' : j = 1 := by omega
        subst hj'
        have hb : baseOf 1 = 0 := rfl
        rw [hb, Nat.add_zero, show L + 1 + o - 1 = L + o by omega, hR o (by omega),
          rule_at_lvl1 L d i o (by omega)]
      · have hb : baseOf j = 8 + 15 * (j - 2) := by unfold baseOf; rw [if_neg (by omega)]
        rw [hb, show L + 1 + (8 + 15 * (j - 2)) + o - 1 = L + (8 + 15 * (j - 2) + o) by omega,
          hR _ (by omega), rule_at_blk L d i (j - 2) o (by omega) (by omega), Nat.sub_add_cancel hj]
    have AS : ∀ j, 1 ≤ j → j ≤ d → ∀ t, t < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (L + 1 + baseOf j)).testBit t = true ↔
          dig n t j = dig n t (d + j)) ∧
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (L + 1 + baseOf j + 7)).testBit t = true ↔
          dig n t (d + j) = dig n t j + 1) := by
      intro j hj1 hjd t ht
      exact atoms_sem n r m d j (L + 1 + baseOf j) (A ++ blkR L d i) prv hn hj1 hjd hr (by omega)
        (by rw [hlenAB]; unfold baseOf; split_ifs <;> omega)
        (hA j 0 hj1 hjd (by omega)) (hA j 1 hj1 hjd (by omega)) (hA j 2 hj1 hjd (by omega))
        (hA j 3 hj1 hjd (by omega)) (hA j 4 hj1 hjd (by omega)) (hA j 5 hj1 hjd (by omega))
        (hA j 6 hj1 hjd (by omega)) (hA j 7 hj1 hjd (by omega)) t ht
    have TS : ∀ j, 2 ≤ j → j ≤ d → ∀ t, t < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (L + 1 + baseOf j + 10)).testBit t = true ↔
          dig n t j = n - 1 ∧ dig n t (d + j) = 0) := by
      intro j hj2 hjd t ht
      exact tail_sem n r m d j (L + 1 + baseOf j) (A ++ blkR L d i) prv hn (by omega) hjd hr (by omega)
        (by rw [hlenAB]; unfold baseOf; split_ifs <;> omega)
        (hA j 2 (by omega) hjd (by omega)) (hA j 3 (by omega) hjd (by omega)) (hA j 8 (by omega) hjd (by omega))
        (hA j 9 (by omega) hjd (by omega)) (hA j 10 (by omega) hjd (by omega)) t ht
    have CH : ∀ j, 1 ≤ j → j ≤ d → ∀ t, t < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (posE L j)).testBit t = true ↔
          numD n j (dig n t) = numD n j (fun k => dig n t (d + k))) ∧
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (posS L j)).testBit t = true ↔
          numD n j (dig n t) = numD n j (fun k => dig n t (d + k)) + 1) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base =>
        intro hjd t ht
        obtain ⟨a1, a2⟩ := AS 1 le_rfl hjd t ht
        rw [posE_one, posS_one, a1, a2, numD_one, numD_one]
        have := dig_lt n t 1 hn
        have := dig_lt n t (d + 1) hn
        constructor <;> constructor <;> intro h <;> omega
      | succ j hj ih =>
        intro hjd t ht
        obtain ⟨ihE, ihS⟩ := ih (by omega) t ht
        have hb := pos_bounds L j hj
        obtain ⟨a0, a7⟩ := AS (j + 1) (by omega) hjd t ht
        have a10 := TS (j + 1) (by omega) hjd t ht
        have r11 : (A ++ blkR L d i).getD (L + 1 + baseOf (j + 1) + 11 - 1) (Rule.prev 0) =
            Rule.and (posE L j) (L + 1 + baseOf (j + 1)) := by
          rw [hA (j + 1) 11 (by omega) hjd (by omega)]; rfl
        have r12 : (A ++ blkR L d i).getD (L + 1 + baseOf (j + 1) + 12 - 1) (Rule.prev 0) =
            Rule.and (posE L j) (L + 1 + baseOf (j + 1) + 7) := by
          rw [hA (j + 1) 12 (by omega) hjd (by omega)]; rfl
        have r13 : (A ++ blkR L d i).getD (L + 1 + baseOf (j + 1) + 13 - 1) (Rule.prev 0) =
            Rule.and (posS L j) (L + 1 + baseOf (j + 1) + 10) := by
          rw [hA (j + 1) 13 (by omega) hjd (by omega)]; rfl
        have r14 : (A ++ blkR L d i).getD (L + 1 + baseOf (j + 1) + 14 - 1) (Rule.prev 0) =
            Rule.or (L + 1 + baseOf (j + 1) + 12) (L + 1 + baseOf (j + 1) + 13) := by
          rw [hA (j + 1) 14 (by omega) hjd (by omega)]; rfl
        obtain ⟨c1, c2⟩ := chain_step n r m (L + 1 + baseOf (j + 1)) (posE L j) (posS L j) (A ++ blkR L d i) prv
          hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (by omega) (by rw [hlenAB]; unfold baseOf; split_ifs <;> omega)
          r11 r12 r13 r14 t _ _ _ _ _ ihE ihS a0 a7 a10
        rw [posE_succ L j hj, posS_succ L j hj, c1, c2, numD_succ, numD_succ,
          step_E n _ _ _ _ (dig_lt n t _ hn) (dig_lt n t _ hn), step_S n _ _ _ _ (dig_lt n t _ hn) (dig_lt n t _ hn)]
        exact ⟨Iff.rfl, Iff.rfl⟩
    have hF0 : ∀ k, k < 2 * d + 2 →
        (A ++ blkR L d i).getD (L + (15 * d - 7 + k)) (Rule.prev 0) = finR L d i k := by
      intro k hk
      rw [hR _ (by omega), rule_at_fin L d i k hd]
    have hIb : ∀ t, t < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) i).testBit t = true ↔
          p (numD n d (dig n t)) = true) := by
      intro t ht
      rw [hI, testBit_maskOf, decide_eq_true ht, Bool.true_and]
      exact Iff.rfl
    have G : ∀ s, s < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (L + 1 + (15 * d - 7))).testBit s = true ↔
          QG n d p s) := by
      intro t ht
      have h0 : (A ++ blkR L d i).getD (L + 1 + (15 * d - 7) - 1) (Rule.prev 0) = Rule.and (posS L d) i := by
        rw [show L + 1 + (15 * d - 7) - 1 = L + (15 * d - 7 + 0) by omega, hF0 0 (by omega)]; rfl
      have hpS := posS_d L d hd
      rw [tb_and n r m (A ++ blkR L d i) prv _ (posS L d) i (by omega) (by rw [hlenAB]; omega) h0
        (by simp only [refsOK, decide_eq_true_eq]; omega) t, Bool.and_eq_true, (CH d hd le_rfl t ht).2, hIb t ht]
    have H := exchain n r m (A ++ blkR L d i) prv hn (L + 1 + (15 * d - 7)) 0 d (by omega)
      (by rw [hlenAB]; omega) (by omega)
      (fun k hk1 hkd => by
        rw [show L + 1 + (15 * d - 7) + k - 1 = L + (15 * d - 7 + k) by omega, hF0 k (by omega)]
        unfold finR
        rw [if_neg (by omega), if_pos hkd, Nat.zero_add]
        congr 1; omega)
      (QG n d p) G
    have FF : ∀ s, s < n ^ r →
        ((getRel (PEqualNP.UniformTemplate.round n r m (A ++ blkR L d i) prv) (L + 1 + (15 * d - 7) + d + 1)).testBit s = true ↔
          QF n r d p s) := by
      intro t ht
      have h0 : (A ++ blkR L d i).getD (L + 1 + (15 * d - 7) + d + 1 - 1) (Rule.prev 0) =
          Rule.and (posE L d) (L + 1 + (15 * d - 7) + d) := by
        rw [show L + 1 + (15 * d - 7) + d + 1 - 1 = L + (15 * d - 7 + (d + 1)) by omega, hF0 (d + 1) (by omega)]
        unfold finR
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hpE := posE_le L d hd
      rw [tb_and n r m (A ++ blkR L d i) prv _ (posE L d) (L + 1 + (15 * d - 7) + d) (by omega)
        (by rw [hlenAB]; omega) h0 (by simp only [refsOK, decide_eq_true_eq]; omega) t, Bool.and_eq_true,
        (CH d hd le_rfl t ht).1, H d le_rfl t ht]
    have EX := exchain n r m (A ++ blkR L d i) prv hn (L + 1 + (15 * d - 7) + d + 1) d d (by omega)
      (by rw [hlenAB]; omega) (by omega)
      (fun k hk1 hkd => by
        rw [show L + 1 + (15 * d - 7) + d + 1 + k - 1 = L + (15 * d - 7 + (d + 1 + k)) by omega,
          hF0 (d + 1 + k) (by omega)]
        unfold finR
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        congr 1 <;> omega)
      (QF n r d p) FF
    have hlast : (A ++ blkR L d i).length = L + 1 + (15 * d - 7) + d + 1 + d := by rw [hlenAB]; omega
    rw [hlast]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf]
    by_cases ht : t < n ^ r
    · rw [decide_eq_true ht, Bool.true_and]
      apply Bool.eq_iff_iff.2
      rw [EX d le_rfl t ht]
      change _ ↔ (decide (numD n d (dig n t) + 1 < n ^ d) && p (numD n d (dig n t) + 1)) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact final_iff n r d p hn hd hr t ht
    · rw [decide_eq_false ht, Bool.false_and]
      have hrl : (A ++ blkR L d i).getD (L + 1 + (15 * d - 7) + d + 1 + d - 1) (Rule.prev 0) =
          Rule.ex (2 * d + 1 - 1) (L + 1 + (15 * d - 7) + (2 * d + 1) - 1) := by
        rw [show L + 1 + (15 * d - 7) + d + 1 + d - 1 = L + (15 * d - 7 + (2 * d + 1)) by omega,
          hF0 _ (by omega)]
        unfold finR
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [getRel_step n r m (A ++ blkR L d i) prv _ (by omega) (by rw [hlenAB]; omega) _ hrl
        (by simp only [refsOK, decide_eq_true_eq]; omega)]
      simp only [evalRule, testBit_maskOf, ht, decide_false, Bool.false_and]

end PEqualNP.Outside.L_lib_24759_aux

theorem PEqualNP.Outside.L_lib_24759 :
  ∀ (d r : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (i : ℕ), 1 ≤ d → 2 * d + 1 ≤ r → 1 ≤ i → i ≤ A.length →
    ∃ Bk : List PEqualNP.UniformTemplate.Rule, Bk ≠ [] ∧ Bk.length ≤ 5 * d * d + 7 * d ∧
      PEqualNP.UniformTemplate.wfAux r (A ++ Bk).length true A.length Bk = true ∧
      ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) i = PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0)) →
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (A ++ Bk).length =
          PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1 < n ^ d) && p ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1)) := by
  exact PEqualNP.Outside.L_lib_24759_aux.main
