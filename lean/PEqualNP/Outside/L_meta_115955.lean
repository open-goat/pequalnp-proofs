import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

/-
  L-meta-115955: an unordered width-three template of 91 rules whose answer is three-colourability on
  every graph with one to six vertices.

  Credit: the method, and much of the text, come from aenkod's merged proof L_meta_115715 (five
  vertices, 23 rules): the split into rules without PREV, evaluated once, and the rest (noPrev,
  eval_static, fold_static, sv, fr, fi, round_split, iter_eq); the adjacent-swap simulation (sw, pt,
  pc, rel, Sim, Inv, sim_mask, sim_step, inv_snoc, inv_fold, inv_iter, full_iff, same_answer, col_imp,
  col_eq), here stated for any number of vertices; testBit_maskOf, getD_snoc, getD_zeros, allRange;
  and certificates over ranges of masks (certRange, joinCert) checked block by block through
  noncomputable definitions.

  New here: the template (78 static rules with 8 EXISTS rules, then a counter of period 5 that selects
  the test of each size); the counter is settled once by a lemma (fr_eq, fi_eq, cnt_period, answer_eq),
  so no graph runs the dynamic rules; bit-parallel EXISTS and edge relations proven equal to the
  defining ones (exF_eq, eF_eq); the finite facts of the simulation decided for four, five and six
  vertices (facts4, facts5, facts6); a bit-parallel swap of the 15 pair bits (tmF, tm_adj); and swap
  paths for the masks that no single swap makes smaller (hint5, hint6, path_same), so that one graph
  per isomorphism class is evaluated: 11, 34 and 156 graphs for four, five and six vertices.
-/

namespace PEqualNP.Outside.L_meta_115955

open PEqualNP.UniformTemplate

def rulesS : List Rule :=
  [.E 1 3, .not 1, .eq 1 2, .and 2 3, .E 1 2, .E 2 3, .and 5 6, .not 3, .eq 1 3, .not 9, .and 8 10, .and 2 5,
    .not 5, .and 1 13, .or 12 14, .and 11 15, .ex 1 16, .and 7 17, .ex 2 18, .not 19, .and 4 20, .eq 2 3,
    .not 22, .and 10 23, .and 2 24, .ex 3 25, .not 26, .and 21 27, .not 28, .and 2 10, .and 27 30, .and 1 5,
    .and 26 32, .ex 1 33, .not 34, .and 31 35, .and 11 13, .and 2 37, .and 26 38, .and 17 30, .ex 3 40,
    .and 39 41, .ex 1 42, .not 43, .and 36 44, .or 28 45, .not 46, .and 6 32, .not 17, .and 48 49,
    .and 19 50, .not 6, .and 12 52, .and 34 53, .and 19 32, .and 27 55, .ex 1 56, .and 7 57, .ex 2 58,
    .and 54 59, .or 51 60, .and 8 9, .and 20 62, .and 27 63, .or 61 64, .and 2 13, .and 6 66, .and 35 67,
    .and 44 68, .or 65 69, .and 8 13, .and 49 71, .and 20 72, .and 41 73, .and 44 74, .or 70 75, .not 76,
    .and 1 1]

def rulesD : List Rule :=
  [.prev 83, .prev 79, .prev 80, .or 80 81, .not 82, .and 80 29, .not 80, .and 85 47, .or 84 86, .and 81 87,
    .and 83 77, .or 88 89, .or 79 90]

def rules : List Rule := rulesS ++ rulesD

theorem formed : WellFormed 3 false rules = true := by decide +kernel

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

theorem eval_static (n r m : Nat) (p q cur : List Nat) (rl : Rule) (h : noPrev rl = true) :
    evalRule n r m p cur rl = evalRule n r m q cur rl := by
  cases rl <;> first | rfl | exact Bool.noConfusion h

theorem fold_static (n r m : Nat) (p q : List Nat) : ∀ (rs : List Rule), rs.all noPrev = true →
    ∀ cur : List Nat, rs.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons x rest ih =>
    intro h cur
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, eval_static n r m p q cur x h.1]
    exact ih h.2 _

theorem quiet : rulesS.all noPrev = true := by decide

def sv (n m : Nat) : List Nat := rulesS.foldl (fun cur rl => cur ++ [evalRule n 3 m [] cur rl]) []

def fr (n m : Nat) (v s : List Nat) : List Nat :=
  rulesD.foldl (fun cur rl => cur ++ [evalRule n 3 m s cur rl]) v

theorem round_split (n m : Nat) (s : List Nat) :
    PEqualNP.UniformTemplate.round n 3 m rules s = fr n m (sv n m) s := by
  unfold PEqualNP.UniformTemplate.round rules fr sv
  rw [List.foldl_append, fold_static n 3 m s [] rulesS quiet []]

def fi (n m : Nat) (v : List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fi n m v k (fr n m v s)

theorem iter_eq (n m : Nat) : ∀ (k : Nat) (s : List Nat),
    iter n 3 m rules k s = fi n m (sv n m) k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n 3 m rules k (PEqualNP.UniformTemplate.round n 3 m rules s) =
      fi n m (sv n m) k (fr n m (sv n m) s)
    rw [round_split, ih]

theorem fold_len (g : List Nat → Rule → Nat) : ∀ (rs : List Rule) (cur : List Nat),
    (rs.foldl (fun cur rl => cur ++ [g cur rl]) cur).length = cur.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro cur; rfl
  | cons x rest ih =>
    intro cur
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_cons]
    simp
    omega

theorem sv_len (n m : Nat) : (sv n m).length = 78 := by
  unfold sv
  rw [fold_len]
  rfl

theorem getRel_hi (v l : List Nat) (i : Nat) (hv : v.length = 78) (hi : 79 ≤ i) :
    getRel (v ++ l) i = l.getD (i - 79) 0 := by
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hv]
  congr 1

theorem getRel_lo (v l : List Nat) (i : Nat) (hv : v.length = 78) (hi : i ≤ 78) :
    getRel (v ++ l) i = getRel v i := by
  unfold getRel
  by_cases h0 : i = 0
  · subst h0
    show (v ++ l).getD (0 - 1) 0 = v.getD (0 - 1) 0
    rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append _ _ _ _ (by omega)]

def dyn (n : Nat) (v : List Nat) (st : Nat × Nat × Nat) : List Nat :=
  [st.1, st.2.1, st.2.2, st.2.1 ||| st.2.2, (2 ^ (n ^ 3) - 1) ^^^ (st.2.1 ||| st.2.2),
    st.2.1 &&& getRel v 29, (2 ^ (n ^ 3) - 1) ^^^ st.2.1, ((2 ^ (n ^ 3) - 1) ^^^ st.2.1) &&& getRel v 47,
    (st.2.1 &&& getRel v 29) ||| (((2 ^ (n ^ 3) - 1) ^^^ st.2.1) &&& getRel v 47),
    st.2.2 &&& ((st.2.1 &&& getRel v 29) ||| (((2 ^ (n ^ 3) - 1) ^^^ st.2.1) &&& getRel v 47)),
    ((2 ^ (n ^ 3) - 1) ^^^ (st.2.1 ||| st.2.2)) &&& getRel v 77,
    (st.2.2 &&& ((st.2.1 &&& getRel v 29) ||| (((2 ^ (n ^ 3) - 1) ^^^ st.2.1) &&& getRel v 47))) |||
      (((2 ^ (n ^ 3) - 1) ^^^ (st.2.1 ||| st.2.2)) &&& getRel v 77),
    st.1 ||| ((st.2.2 &&& ((st.2.1 &&& getRel v 29) ||| (((2 ^ (n ^ 3) - 1) ^^^ st.2.1) &&& getRel v 47))) |||
      (((2 ^ (n ^ 3) - 1) ^^^ (st.2.1 ||| st.2.2)) &&& getRel v 77))]

theorem fr_eq (n m : Nat) (v s : List Nat) (hv : v.length = 78) :
    fr n m v s = v ++ dyn n v (getRel s 83, getRel s 79, getRel s 80) := by
  simp only [fr, rulesD, List.foldl_cons, List.foldl_nil, List.append_assoc,
    List.cons_append, List.nil_append, evalRule]
  simp only [getRel_hi _ _ _ hv (by decide : 79 ≤ 80), getRel_hi _ _ _ hv (by decide : 79 ≤ 81),
    getRel_hi _ _ _ hv (by decide : 79 ≤ 82), getRel_hi _ _ _ hv (by decide : 79 ≤ 83),
    getRel_hi _ _ _ hv (by decide : 79 ≤ 84), getRel_hi _ _ _ hv (by decide : 79 ≤ 85),
    getRel_hi _ _ _ hv (by decide : 79 ≤ 86), getRel_hi _ _ _ hv (by decide : 79 ≤ 87),
    getRel_hi _ _ _ hv (by decide : 79 ≤ 88), getRel_hi _ _ _ hv (by decide : 79 ≤ 89),
    getRel_hi _ _ _ hv (by decide : 79 ≤ 90), getRel_hi _ _ _ hv (by decide : 79 ≤ 79),
    getRel_lo _ _ _ hv (by decide : 29 ≤ 78), getRel_lo _ _ _ hv (by decide : 47 ≤ 78),
    getRel_lo _ _ _ hv (by decide : 77 ≤ 78)]
  simp only [dyn, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceSub]

def nxt (f : Nat) (st : Nat × Nat × Nat) : Nat × Nat × Nat := (f ^^^ (st.2.1 ||| st.2.2), st.1, st.2.1)

def cntF (f : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, st => st
  | k + 1, st => cntF f k (nxt f st)

theorem dyn_next (n : Nat) (v : List Nat) (st : Nat × Nat × Nat) (hv : v.length = 78) :
    (getRel (v ++ dyn n v st) 83, getRel (v ++ dyn n v st) 79, getRel (v ++ dyn n v st) 80) =
      nxt (2 ^ (n ^ 3) - 1) st := by
  rw [getRel_hi _ _ _ hv (by decide), getRel_hi _ _ _ hv (by decide), getRel_hi _ _ _ hv (by decide)]
  rfl

theorem fi_eq (n m : Nat) (v : List Nat) (hv : v.length = 78) : ∀ (k : Nat) (s : List Nat),
    fi n m v (k + 1) s = v ++ dyn n v (cntF (2 ^ (n ^ 3) - 1) k (getRel s 83, getRel s 79, getRel s 80)) := by
  intro k
  induction k with
  | zero => intro s; show fr n m v s = _; rw [fr_eq n m v s hv]; rfl
  | succ k ih =>
    intro s
    show fi n m v (k + 1) (fr n m v s) = _
    rw [ih, fr_eq n m v s hv, dyn_next n v _ hv]
    rfl

theorem cnt_add (f : Nat) : ∀ (a b : Nat) (st : Nat × Nat × Nat), cntF f (a + b) st = cntF f b (cntF f a st) := by
  intro a
  induction a with
  | zero => intro b st; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b st
    rw [Nat.add_right_comm]
    exact ih b (nxt f st)

theorem cnt_five (f : Nat) : cntF f 5 (0, 0, 0) = (0, 0, 0) := by
  simp [cntF, nxt]

theorem cnt_period (f : Nat) : ∀ q : Nat, cntF f (q * 5) (0, 0, 0) = (0, 0, 0) := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.succ_mul, cnt_add, ih, cnt_five]

theorem getD_zeros (l : List Rule) (i : Nat) : ((l.map fun _ => 0).getD i 0) = 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

def ans (n : Nat) (v : List Nat) (j : Nat) : Bool :=
  (dyn n v (cntF (2 ^ (n ^ 3) - 1) j (0, 0, 0))).getD 12 0 == 2 ^ (n ^ 3) - 1

theorem answer_eq (n m q j : Nat) (hlen : rules.length * n ^ 3 = q * 5 + j + 1) :
    answer n 3 m rules = ans n (sv n m) j := by
  unfold answer ans
  rw [iter_eq, hlen, fi_eq n m (sv n m) (sv_len n m)]
  have h0 : ∀ i, getRel (rules.map fun _ => 0) i = 0 := fun i => getD_zeros rules (i - 1)
  rw [h0, h0, h0, cnt_add, cnt_period]
  show (getRel (sv n m ++ dyn n (sv n m) (cntF (2 ^ (n ^ 3) - 1) j (0, 0, 0))) 91 == 2 ^ (n ^ 3) - 1) = _
  rw [getRel_hi _ _ _ (sv_len n m) (by decide)]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def orL (L : List Nat) (f : Nat → Nat) : Nat := L.foldl (fun acc u => acc ||| f u) 0

theorem testBit_orL_aux (f : Nat → Nat) (t : Nat) : ∀ (L : List Nat) (acc : Nat),
    (L.foldl (fun acc u => acc ||| f u) acc).testBit t = (acc.testBit t || L.any fun u => (f u).testBit t) := by
  intro L
  induction L with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem testBit_orL (L : List Nat) (f : Nat → Nat) (t : Nat) :
    (orL L f).testBit t = L.any fun u => (f u).testBit t := by
  unfold orL
  rw [testBit_orL_aux]
  simp

def Dm (n a x : Nat) : Nat := maskOf (n ^ 3) fun t => dig n t a == x

theorem testBit_Dm (n a x t : Nat) : (Dm n a x).testBit t = (decide (t < n ^ 3) && (dig n t a == x)) := by
  unfold Dm
  rw [testBit_maskOf]

def eF (n m a b : Nat) : Nat :=
  orL (List.range n) fun x => orL (List.range n) fun y => if adj m x y then Dm n a x &&& Dm n b y else 0

theorem testBit_ite (c : Bool) (x t : Nat) : (if c then x else 0).testBit t = (c && x.testBit t) := by
  cases c <;> simp

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem eF_eq (n m a b : Nat) (hn : 0 < n) :
    eF n m a b = maskOf (n ^ 3) fun t => adj m (dig n t a) (dig n t b) := by
  apply Nat.eq_of_testBit_eq
  intro t
  unfold eF
  rw [testBit_orL, testBit_maskOf]
  simp only [testBit_orL, testBit_ite, Nat.testBit_and, testBit_Dm]
  by_cases ht : t < n ^ 3
  · simp only [ht, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨x, _, hx⟩
      rw [List.any_eq_true] at hx
      obtain ⟨y, _, hy⟩ := hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      rw [h2, h3]
      exact h1
    · intro h
      refine ⟨dig n t a, List.mem_range.mpr (dig_lt n t a hn), ?_⟩
      rw [List.any_eq_true]
      refine ⟨dig n t b, List.mem_range.mpr (dig_lt n t b hn), ?_⟩
      simp [h]
  · simp [ht]

def CondE (n a : Nat) : Prop :=
  ∀ t, t < n ^ 3 → ∀ v, v < n →
    (decide (t ≥ v * n ^ (a - 1)) && (decide (t - v * n ^ (a - 1) < n ^ 3) &&
      (dig n (t - v * n ^ (a - 1)) a == 0))) = (v == dig n t a)

def gat (n a B : Nat) : Nat := orL (List.range n) fun u => (B >>> (u * n ^ (a - 1))) &&& Dm n a 0

def exF (n a B : Nat) : Nat :=
  (orL (List.range n) fun v => gat n a B <<< (v * n ^ (a - 1))) &&& (2 ^ (n ^ 3) - 1)

theorem exF_eq (n a B : Nat) (hn : 0 < n) (hc : CondE n a) :
    exF n a B = maskOf (n ^ 3) fun t => (List.range n).any fun v => B.testBit (setDig n t a v) := by
  apply Nat.eq_of_testBit_eq
  intro t
  unfold exF gat
  rw [Nat.testBit_and, testBit_orL, testBit_maskOf, Nat.testBit_two_pow_sub_one]
  simp only [Nat.testBit_shiftLeft, testBit_orL, Nat.testBit_and, Nat.testBit_shiftRight, testBit_Dm]
  by_cases ht : t < n ^ 3
  · simp only [ht, decide_true, Bool.true_and, Bool.and_true]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      have hv' := List.mem_range.mp hv
      have hcv := hc t ht v hv'
      rw [Bool.and_eq_true, List.any_eq_true] at hb
      obtain ⟨hge, u, hu, hb⟩ := hb
      rw [Bool.and_eq_true] at hb
      have hcond : (decide (t ≥ v * n ^ (a - 1)) && (decide (t - v * n ^ (a - 1) < n ^ 3) &&
          (dig n (t - v * n ^ (a - 1)) a == 0))) = true := by
        rw [hge, hb.2]
        rfl
      rw [hcv, beq_iff_eq] at hcond
      refine ⟨u, hu, ?_⟩
      have he : setDig n t a u = u * n ^ (a - 1) + (t - v * n ^ (a - 1)) := by
        unfold setDig
        rw [← hcond]
        omega
      rw [he]
      exact hb.1
    · rintro ⟨u, hu, hb⟩
      have hd := dig_lt n t a hn
      have hcv := hc t ht (dig n t a) hd
      simp only [beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcv
      refine ⟨dig n t a, List.mem_range.mpr hd, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨hcv.1, u, hu, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      have he : setDig n t a u = u * n ^ (a - 1) + (t - dig n t a * n ^ (a - 1)) := by
        unfold setDig
        omega
      rw [he] at hb
      exact ⟨hb, hcv.2.1, hcv.2.2⟩
  · simp [ht]

def evalF (n m : Nat) (cur : List Nat) : Rule → Nat
  | .E a b => eF n m a b
  | .ex a i => exF n a (getRel cur i)
  | rl => evalRule n 3 m [] cur rl

def okE : Rule → Bool
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem evalF_eq (n m : Nat) (cur : List Nat) (rl : Rule) (hn : 0 < n)
    (hc : ∀ a, a < 3 → CondE n (a + 1)) (hok : okE rl = true) :
    evalF n m cur rl = evalRule n 3 m [] cur rl := by
  cases rl with
  | E a b => exact eF_eq n m a b hn
  | ex a i =>
    simp only [okE, decide_eq_true_eq] at hok
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact exF_eq n (a' + 1) (getRel cur i) hn (hc a' (by omega))
  | eq a b => rfl
  | lt a b => rfl
  | and i k => rfl
  | or i k => rfl
  | not i => rfl
  | prev i => rfl

theorem fold_fast (n m : Nat) (hn : 0 < n) (hc : ∀ a, a < 3 → CondE n (a + 1)) :
    ∀ (rs : List Rule), rs.all okE = true → ∀ cur : List Nat,
    rs.foldl (fun cur rl => cur ++ [evalF n m cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [evalRule n 3 m [] cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons x rest ih =>
    intro h cur
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, evalF_eq n m cur x hn hc h.1]
    exact ih h.2 _

theorem okS : rulesS.all okE = true := by decide

def svF (n m : Nat) : List Nat := rulesS.foldl (fun cur rl => cur ++ [evalF n m cur rl]) []

theorem svF_eq (n m : Nat) (hn : 0 < n) (hc : ∀ a, a < 3 → CondE n (a + 1)) : svF n m = sv n m := by
  unfold svF sv
  exact fold_fast n m hn hc rulesS okS []

theorem cond1 : ∀ a, a < 3 → CondE 1 (a + 1) := by unfold CondE; decide +kernel
theorem cond2 : ∀ a, a < 3 → CondE 2 (a + 1) := by unfold CondE; decide +kernel
theorem cond3 : ∀ a, a < 3 → CondE 3 (a + 1) := by unfold CondE; decide +kernel
theorem cond4 : ∀ a, a < 3 → CondE 4 (a + 1) := by unfold CondE; decide +kernel
theorem cond5 : ∀ a, a < 3 → CondE 5 (a + 1) := by unfold CondE; decide +kernel
theorem cond6 : ∀ a, a < 3 → CondE 6 (a + 1) := by unfold CondE; decide +kernel

def ok (n j m : Nat) : Bool := ans n (svF n m) j == threeCol n m

theorem ok_answer (n m q j : Nat) (hn : 0 < n) (hc : ∀ a, a < 3 → CondE n (a + 1))
    (hlen : rules.length * n ^ 3 = q * 5 + j + 1) (h : ok n j m = true) :
    (answer n 3 m rules == threeCol n m) = true := by
  unfold ok at h
  rw [answer_eq n m q j hlen, ← svF_eq n m hn hc]
  exact h

def sw (k u : Nat) : Nat := if u = k then k + 1 else if u = k + 1 then k else u

def pt (n k t : Nat) : Nat := sw k (t % n) + n * sw k (t / n % n) + n * n * sw k (t / (n * n))

def pc (n k c : Nat) : Nat := (List.range n).foldl (fun acc w => acc + dig 3 c (sw k w + 1) * 3 ^ w) 0

structure Facts (n : Nat) : Prop where
  sw1 : ∀ k, k < n - 1 → ∀ u, u < n → sw k u < n ∧ sw k (sw k u) = u
  swInj : ∀ k, k < n - 1 → ∀ u, u < n → ∀ v, v < n → (sw k u == sw k v) = (u == v)
  dig1 : ∀ k, k < n - 1 → ∀ t, t < n ^ 3 → ∀ a, a < 3 →
    dig n (pt n k t) (a + 1) = sw k (dig n t (a + 1)) ∧ dig n t (a + 1) < n
  pt1 : ∀ k, k < n - 1 → ∀ t, t < n ^ 3 → pt n k t < n ^ 3 ∧ pt n k (pt n k t) = t
  set1 : ∀ k, k < n - 1 → ∀ t, t < n ^ 3 → ∀ a, a < 3 → ∀ v, v < n →
    setDig n t (a + 1) v < n ^ 3 ∧ pt n k (setDig n t (a + 1) v) = setDig n (pt n k t) (a + 1) (sw k v)
  pc1 : ∀ k, k < n - 1 → ∀ c, c < 3 ^ n → pc n k c < 3 ^ n ∧
    ∀ u, u < n → dig 3 (pc n k c) (sw k u + 1) = dig 3 c (u + 1)

def rel (n k t t' : Nat) : Bool := decide (t < n ^ 3) && (t' == pt n k t)

theorem rel_spec (n k t t' : Nat) (h : rel n k t t' = true) : t < n ^ 3 ∧ t' = pt n k t := by
  unfold rel at h
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem rel_mk (n k t : Nat) (h : t < n ^ 3) : rel n k t (pt n k t) = true := by
  unfold rel
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h, rfl⟩

def Sim (n k x y : Nat) : Prop :=
  (∀ t t', rel n k t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, n ^ 3 ≤ t → x.testBit t = false) ∧ (∀ t, n ^ 3 ≤ t → y.testBit t = false)

def Inv (n k : Nat) (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim n k (s1.getD i 0) (s2.getD i 0)

theorem sim_zero (n k : Nat) : Sim n k 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem okAll : ∀ rl ∈ rules, okRule rl = true := by decide

theorem sim_mask (n k : Nat) (hF : Facts n) (hk : k < n - 1) (p q : Nat → Bool)
    (h : ∀ t t', rel n k t t' = true → p t = q t') : Sim n k (maskOf (n ^ 3) p) (maskOf (n ^ 3) q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_spec n k t t' hr
    have h2 : t' < n ^ 3 := by rw [hl.2]; exact (hF.pt1 k hk t hl.1).1
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, h2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < n ^ 3 := Nat.not_lt.mpr ht
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < n ^ 3 := Nat.not_lt.mpr ht
    simp [h1]

theorem sim_step (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 c1 c2 : List Nat) (hp : Inv n k p1 p2) (hc : Inv n k c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim n k (evalRule n 3 m1 p1 c1 rl) (evalRule n 3 m2 p2 c2 rl) := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask n k hF hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec n k t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ha := hF.dig1 k hk t ht a' (by omega)
    have hb := hF.dig1 k hk t ht b' (by omega)
    rw [ha.1, hb.1]
    exact (hiso _ ha.2 _ hb.2).symm
  | eq a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask n k hF hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec n k t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ha := hF.dig1 k hk t ht a' (by omega)
    have hb := hF.dig1 k hk t ht b' (by omega)
    rw [ha.1, hb.1]
    exact (hF.swInj k hk _ ha.2 _ hb.2).symm
  | lt a b => simp [okRule] at hok
  | and i j =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hj := hc.2 (j - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_and, Nat.testBit_and, hi.1 t t' hr, hj.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_and, hi.2.1 t ht, hj.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_and, hi.2.2 t ht, hj.2.2 t ht]
      rfl
  | or i j =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hj := hc.2 (j - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_or, Nat.testBit_or, hi.1 t t' hr, hj.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_or, hi.2.1 t ht, hj.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_or, hi.2.2 t ht, hj.2.2 t ht]
      rfl
  | not i =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      have hl := rel_spec n k t t' hr
      have h2 : t' < n ^ 3 := by rw [hl.2]; exact (hF.pt1 k hk t hl.1).1
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, h2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < n ^ 3 := Nat.not_lt.mpr ht
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < n ^ 3 := Nat.not_lt.mpr ht
      simp [h1]
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at hok
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    apply sim_mask n k hF hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec n k t t' hr
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      have hs := hF.set1 k hk t ht a' (by omega) v (List.mem_range.mp hv)
      have hr' := rel_mk n k _ hs.1
      rw [hs.2] at hr'
      exact ⟨sw k v, List.mem_range.mpr (hF.sw1 k hk v (List.mem_range.mp hv)).1, by
        rw [← hi.1 _ _ hr']; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      have hw := hF.sw1 k hk v' (List.mem_range.mp hv')
      have hs := hF.set1 k hk t ht a' (by omega) (sw k v') hw.1
      have hr' := rel_mk n k _ hs.1
      rw [hs.2, hw.2] at hr'
      exact ⟨sw k v', List.mem_range.mpr hw.1, by rw [hi.1 _ _ hr']; exact hb⟩
  | prev i =>
    unfold evalRule getRel
    exact hp.2 (i - 1)

theorem getD_snoc (l : List Nat) (x : Nat) (i : Nat) :
    (l ++ [x]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then x else 0 := by
  by_cases h1 : i < l.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ h1]
  · simp only [h1, ↓reduceIte]
    have h2 : l.length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ h2]
    by_cases h3 : i = l.length
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      have h4 : [x].length ≤ i - l.length := by
        simp
        omega
      exact List.getD_eq_default _ _ h4

theorem inv_snoc (n k : Nat) (c1 c2 : List Nat) (x y : Nat) (hc : Inv n k c1 c2) (hxy : Sim n k x y) :
    Inv n k (c1 ++ [x]) (c2 ++ [y]) := by
  refine ⟨by simp [hc.1], ?_⟩
  intro i
  rw [getD_snoc, getD_snoc, ← hc.1]
  by_cases h1 : i < c1.length
  · simp only [h1, ↓reduceIte]
    exact hc.2 i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = c1.length
    · simp only [h2, ↓reduceIte]
      exact hxy
    · simp only [h2, ↓reduceIte]
      exact sim_zero n k

theorem inv_fold (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 : List Nat) (hp : Inv n k p1 p2) : ∀ (rs : List Rule),
    (∀ rl ∈ rs, okRule rl = true) → ∀ c1 c2 : List Nat, Inv n k c1 c2 →
    Inv n k (rs.foldl (fun cur rl => cur ++ [evalRule n 3 m1 p1 cur rl]) c1)
      (rs.foldl (fun cur rl => cur ++ [evalRule n 3 m2 p2 cur rl]) c2) := by
  intro rs
  induction rs with
  | nil => intro _ c1 c2 hc; exact hc
  | cons r rest ih =>
    intro hok c1 c2 hc
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact inv_snoc n k c1 c2 _ _ hc
      (sim_step n k hF hk m1 m2 hiso p1 p2 c1 c2 hp hc r (hok r (List.mem_cons_self ..)))

theorem inv_nil (n k : Nat) : Inv n k [] [] := ⟨rfl, fun i => by simpa using sim_zero n k⟩

theorem inv_iter (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) : ∀ (j : Nat)
    (s1 s2 : List Nat), Inv n k s1 s2 → Inv n k (iter n 3 m1 rs j s1) (iter n 3 m2 rs j s2) := by
  intro j
  induction j with
  | zero => intro s1 s2 h; exact h
  | succ j ih =>
    intro s1 s2 h
    unfold iter
    apply ih
    unfold PEqualNP.UniformTemplate.round
    exact inv_fold n k hF hk m1 m2 hiso s1 s2 h rs hok [] [] (inv_nil n k)

theorem full_iff (n x : Nat) (hx : ∀ t, n ^ 3 ≤ t → x.testBit t = false) :
    (x == 2 ^ n ^ 3 - 1) = true ↔ ∀ t, t < n ^ 3 → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < n ^ 3
    · rw [h t h1]
      simp [h1]
    · rw [hx t (Nat.not_lt.mp h1)]
      simp [h1]

theorem same_answer (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) :
    answer n 3 m1 rs = answer n 3 m2 rs := by
  unfold answer
  have hz : Inv n k (rs.map fun _ => 0) (rs.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero n k⟩
  have hI := inv_iter n k hF hk m1 m2 hiso rs hok (rs.length * n ^ 3) _ _ hz
  have hs := hI.2 (rs.length - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff n _ hs.2.1, full_iff n _ hs.2.2]
  constructor
  · intro h t' ht'
    have hp := hF.pt1 k hk t' ht'
    have hr := rel_mk n k (pt n k t') hp.1
    rw [hp.2] at hr
    rw [← hs.1 _ _ hr]
    exact h _ hp.1
  · intro h t ht
    rw [hs.1 t (pt n k t) (rel_mk n k t ht)]
    exact h _ (hF.pt1 k hk t ht).1

theorem col_imp (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol n m1 = true → threeCol n m2 = true := by
  unfold threeCol
  rw [List.any_eq_true, List.any_eq_true]
  rintro ⟨c, hc, hall⟩
  have hc' : c < 3 ^ n := List.mem_range.mp hc
  have hp := hF.pc1 k hk c hc'
  refine ⟨pc n k c, List.mem_range.mpr hp.1, ?_⟩
  rw [List.all_eq_true]
  intro u' hu'
  rw [List.all_eq_true]
  intro v' hv'
  have su := hF.sw1 k hk u' (List.mem_range.mp hu')
  have sv' := hF.sw1 k hk v' (List.mem_range.mp hv')
  rw [List.all_eq_true] at hall
  have h1 := hall (sw k u') (List.mem_range.mpr su.1)
  rw [List.all_eq_true] at h1
  have h2 := h1 (sw k v') (List.mem_range.mpr sv'.1)
  have e1 := hiso (sw k u') su.1 (sw k v') sv'.1
  rw [su.2, sv'.2] at e1
  have d1 := hp.2 (sw k u') su.1
  have d2 := hp.2 (sw k v') sv'.1
  rw [su.2] at d1
  rw [sv'.2] at d2
  rw [e1, d1, d2]
  exact h2

theorem col_eq (n k : Nat) (hF : Facts n) (hk : k < n - 1) (m1 m2 : Nat)
    (hiso : ∀ u, u < n → ∀ v, v < n → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol n m1 = threeCol n m2 := by
  rw [Bool.eq_iff_iff]
  refine ⟨col_imp n k hF hk m1 m2 hiso, col_imp n k hF hk m2 m1 ?_⟩
  intro u hu v hv
  have hu' := hF.sw1 k hk u hu
  have hv' := hF.sw1 k hk v hv
  have h := hiso (sw k u) hu'.1 (sw k v) hv'.1
  rw [hu'.2, hv'.2] at h
  exact h.symm

def Fk : Nat → Nat
  | 0 => 29473
  | 1 => 26188
  | 2 => 19681
  | 3 => 7687
  | _ => 16447

def Ak : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 56
  | _ => 960

def Bk : Nat → Nat
  | 0 => 1098
  | 1 => 2192
  | 2 => 4352
  | 3 => 8192
  | _ => 0

def tmF (k m : Nat) : Nat :=
  (m &&& Fk k) ||| ((m &&& Ak k) <<< k) ||| ((m >>> k) &&& Ak k) ||| ((m &&& Bk k) <<< 1) |||
    ((m >>> 1) &&& Bk k)

def posL (k p : Nat) : List Nat :=
  (if (Fk k).testBit p then [p] else []) ++
  (if decide (p ≥ k) && (Ak k).testBit (p - k) then [p - k] else []) ++
  (if (Ak k).testBit p then [k + p] else []) ++
  (if decide (p ≥ 1) && (Bk k).testBit (p - 1) then [p - 1] else []) ++
  (if (Bk k).testBit p then [1 + p] else [])

theorem any_ite (c : Bool) (x : Nat) (f : Nat → Bool) : (if c then [x] else []).any f = (c && f x) := by
  cases c <;> simp

theorem tmF_bit (k m p : Nat) : (tmF k m).testBit p = (posL k p).any m.testBit := by
  unfold tmF posL
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, List.any_append,
    any_ite]
  cases (Fk k).testBit p <;> cases decide (p ≥ k) <;> cases (Ak k).testBit (p - k) <;>
    cases (Ak k).testBit p <;> cases decide (p ≥ 1) <;> cases (Bk k).testBit (p - 1) <;>
    cases (Bk k).testBit p <;> simp [Bool.or_comm, Bool.or_left_comm]

theorem posL_pair : ∀ k, k < 5 → ∀ u, u < 6 → ∀ v, v < 6 → u ≠ v →
    posL k (pairIdx u v) = [pairIdx (sw k u) (sw k v)] := by decide +kernel

theorem sw_inj6 : ∀ k, k < 5 → ∀ u, u < 6 → ∀ v, v < 6 → (sw k u != sw k v) = (u != v) := by decide +kernel

theorem tm_adj (k m u v : Nat) (hk : k < 5) (hu : u < 6) (hv : v < 6) :
    adj (tmF k m) u v = adj m (sw k u) (sw k v) := by
  unfold adj
  rw [sw_inj6 k hk u hu v hv]
  by_cases h : u = v
  · subst h
    simp
  · have hne : (u != v) = true := by simp [h]
    rw [hne, Bool.true_and, Bool.true_and, tmF_bit, posL_pair k hk u hu v hv h]
    simp

def hint5 : List (Nat × List Nat) :=
  [(84, [0, 3]), (85, [0, 3]), (224, [1, 3]), (225, [1, 3]), (226, [1, 3]), (227, [1, 3]), (230, [1, 3]),
    (231, [1, 3]), (234, [1, 3]), (238, [1, 3]), (504, [2, 1, 3, 2]), (505, [2, 1, 3, 2])]

def hint6 : List (Nat × List Nat) :=
  [(84, [0, 3]), (85, [0, 3]), (224, [1, 3]), (225, [1, 3]), (226, [1, 3]), (227, [1, 3]), (230, [1, 3]),
    (231, [1, 3]), (234, [1, 3]), (238, [1, 3]), (504, [2, 1, 3, 2]), (505, [2, 1, 3, 2]), (1172, [0, 4]),
    (1173, [0, 4]), (1174, [0, 4]), (1175, [0, 4]), (1186, [1, 3]), (1188, [0, 4]), (1189, [0, 4]),
    (1190, [1, 3]), (1204, [0, 4]), (1205, [0, 4]), (1206, [0, 4]), (1207, [0, 4]), (1248, [1, 3]),
    (1249, [1, 3]), (1250, [1, 3]), (1251, [1, 3]), (1252, [1, 3]), (1253, [1, 3]), (1254, [1, 3]),
    (1255, [1, 3]), (1258, [1, 3]), (1262, [1, 3]), (1464, [2, 1, 3, 2]), (1528, [2, 1, 3, 2]),
    (1529, [2, 1, 3, 2]), (3296, [1, 3, 4]), (3297, [1, 3, 4]), (3298, [1, 3, 4]), (3299, [1, 3, 4]),
    (3302, [1, 3, 4]), (3303, [1, 3, 4]), (3360, [1, 4]), (3361, [1, 4]), (3362, [1, 4]), (3363, [1, 4]),
    (3366, [1, 4]), (3367, [1, 4]), (3368, [1, 4]), (3369, [1, 4]), (3370, [1, 4]), (3371, [1, 4]),
    (3372, [1, 4]), (3373, [1, 4]), (3374, [1, 4]), (3375, [1, 4]), (3384, [1, 4]), (3385, [1, 4]),
    (3386, [1, 4]), (3387, [1, 4]), (3390, [1, 4]), (3391, [1, 4]), (3432, [1, 4]), (3433, [1, 4]),
    (3434, [1, 4]), (3435, [1, 4]), (3436, [1, 4]), (3437, [1, 4]), (3438, [1, 4]), (3439, [1, 4]),
    (3442, [1, 4]), (3444, [0, 3]), (3445, [0, 3]), (3446, [1, 4]), (3450, [1, 4]), (3454, [1, 4]),
    (3872, [1, 0, 2, 1, 4]), (3874, [1, 0, 2, 1, 4]), (3878, [1, 0, 2, 1, 4]), (3882, [1, 0, 2, 1, 4]),
    (3883, [1, 0, 2, 1, 4]), (3884, [1, 0, 2, 1, 4]), (3886, [1, 0, 2, 1, 4]), (3902, [1, 0, 2, 1, 4]),
    (3946, [1, 2, 3, 4, 3, 2, 1]), (3956, [0, 3]), (3957, [0, 3]), (7680, [2, 4]), (7681, [2, 4]),
    (7683, [2, 4]), (7687, [2, 4]), (7688, [2, 4]), (7689, [2, 4]), (7691, [2, 4]), (7692, [2, 4]),
    (7693, [2, 4]), (7695, [2, 4]), (7704, [2, 4]), (7705, [2, 4]), (7706, [2, 4]), (7707, [2, 4]),
    (7710, [2, 4]), (7711, [2, 4]), (7736, [2, 4]), (7737, [2, 4]), (7739, [2, 4]), (7743, [2, 4]),
    (7752, [2, 4]), (7753, [2, 4]), (7755, [2, 4]), (7756, [2, 4]), (7757, [2, 4]), (7759, [2, 4]),
    (7760, [2, 4]), (7761, [2, 4]), (7762, [2, 4]), (7763, [2, 4]), (7764, [0, 3]), (7765, [0, 3]),
    (7766, [2, 4]), (7767, [2, 4]), (7768, [2, 4]), (7769, [2, 4]), (7770, [2, 4]), (7771, [2, 4]),
    (7772, [2, 4]), (7773, [2, 4]), (7774, [2, 4]), (7775, [2, 4]), (7792, [2, 4]), (7793, [2, 4]),
    (7795, [2, 4]), (7796, [2, 4]), (7797, [2, 4]), (7799, [2, 4]), (7800, [2, 4]), (7801, [2, 4]),
    (7803, [2, 4]), (7804, [2, 4]), (7805, [2, 4]), (7807, [2, 4]), (7896, [2, 4]), (7897, [2, 4]),
    (7898, [2, 4]), (7899, [2, 4]), (7904, [1, 3]), (7905, [1, 3]), (7906, [1, 3]), (7907, [1, 3]),
    (7910, [1, 3]), (7911, [1, 3]), (7912, [2, 4]), (7913, [2, 4]), (7914, [1, 3]), (7918, [1, 3]),
    (7928, [2, 4]), (7929, [2, 4]), (7930, [2, 4]), (7931, [2, 4]), (8184, [2, 1, 0, 3, 2, 1, 4, 3, 2]),
    (16320, [3, 2, 4, 3]), (16321, [3, 2, 4, 3]), (16323, [3, 2, 4, 3]), (16327, [3, 2, 4, 3]),
    (16331, [3, 2, 4, 3]), (16332, [3, 2, 4, 3]), (16333, [3, 2, 4, 3]), (16335, [3, 2, 4, 3])]

def hints (n : Nat) : List (Nat × List Nat) := if n = 6 then hint6 else if n = 5 then hint5 else []

def apP (p : List Nat) (m : Nat) : Nat := p.foldl (fun x k => tmF k x) m

theorem path_same (n : Nat) (hF : Facts n) (hn : n ≤ 6) : ∀ (p : List Nat) (m : Nat),
    p.all (fun k => decide (k < n - 1)) = true →
    answer n 3 (apP p m) rules = answer n 3 m rules ∧ threeCol n (apP p m) = threeCol n m := by
  intro p
  induction p with
  | nil => intro m _; exact ⟨rfl, rfl⟩
  | cons k rest ih =>
    intro m h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hiso : ∀ u, u < n → ∀ v, v < n → adj m (sw k u) (sw k v) = adj (tmF k m) u v :=
      fun u hu v hv => (tm_adj k m u v (by omega) (by omega) (by omega)).symm
    have e1 := same_answer n k hF h.1 (tmF k m) m hiso rules okAll
    have e2 := col_eq n k hF h.1 (tmF k m) m hiso
    have ih' := ih (tmF k m) h.2
    show answer n 3 (apP rest (tmF k m)) rules = answer n 3 m rules ∧
      threeCol n (apP rest (tmF k m)) = threeCol n m
    rw [ih'.1, ih'.2, e1, e2]
    exact ⟨rfl, rfl⟩

def os : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, m => decide (tmF k m < m) || os k m

theorem os_spec : ∀ (K m : Nat), os K m = true → ∃ k, k < K ∧ tmF k m < m := by
  intro K
  induction K with
  | zero => intro m h; exact absurd h (by simp [os])
  | succ K ih =>
    intro m h
    unfold os at h
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨K, by omega, h⟩
    · obtain ⟨k, hk, h2⟩ := ih m h
      exact ⟨k, by omega, h2⟩

def hintOK (n m : Nat) : Bool :=
  match List.lookup m (hints n) with
  | some p => p.all (fun k => decide (k < n - 1)) && decide (apP p m < m)
  | none => false

theorem hint_spec (n m : Nat) (h : hintOK n m = true) :
    ∃ p : List Nat, p.all (fun k => decide (k < n - 1)) = true ∧ apP p m < m := by
  unfold hintOK at h
  split at h
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2⟩
  · exact absurd h (by simp)

def cert (n j m : Nat) : Bool := os (n - 1) m || hintOK n m || ok n j m

def certRange (n j a b : Nat) : Bool := (List.range' a b).all (cert n j)

theorem joinCert {n j a b c : Nat} (h1 : certRange n j a b = true) (h2 : certRange n j (a + b) c = true) :
    certRange n j a (b + c) = true := by
  unfold certRange at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem good_of_cert (n j q M : Nat) (hF : Facts n) (hn : 0 < n) (hn6 : n ≤ 6)
    (hc : ∀ a, a < 3 → CondE n (a + 1)) (hlen : rules.length * n ^ 3 = q * 5 + j + 1)
    (h : certRange n j 0 M = true) : ∀ m, m < M → (answer n 3 m rules == threeCol n m) = true := by
  unfold certRange at h
  rw [List.all_eq_true] at h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hc' := h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    unfold cert at hc'
    rw [Bool.or_eq_true, Bool.or_eq_true] at hc'
    have hpath : ∀ p : List Nat, p.all (fun k => decide (k < n - 1)) = true → apP p m < m →
        (answer n 3 m rules == threeCol n m) = true := by
      intro p hp hlt
      have hg := ih (apP p m) hlt (by omega)
      have hs := path_same n hF hn6 p m hp
      rw [← hs.1, ← hs.2]
      exact hg
    rcases hc' with (hc' | hc') | hc'
    · obtain ⟨k, hk, hlt⟩ := os_spec (n - 1) m hc'
      exact hpath [k] (by simp [hk]) hlt
    · obtain ⟨p, hp, hlt⟩ := hint_spec n m hc'
      exact hpath p hp hlt
    · exact ok_answer n m q j hn hc hlen hc'

def okRange (n j a b : Nat) : Bool := (List.range' a b).all (ok n j)

theorem allRange (p : Nat → Bool) (M : Nat) (h : ∀ m, m < M → p m = true) : (List.range M).all p = true := by
  rw [List.all_eq_true]
  intro m hm
  exact h m (List.mem_range.mp hm)

theorem side (n j q M : Nat) (hn : 0 < n) (hc : ∀ a, a < 3 → CondE n (a + 1))
    (hlen : rules.length * n ^ 3 = q * 5 + j + 1) (h : okRange n j 0 M = true) :
    ∀ m, m < M → (answer n 3 m rules == threeCol n m) = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  intro m hm
  exact ok_answer n m q j hn hc hlen (h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

theorem facts4 : Facts 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem facts5 : Facts 5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem facts6 : Facts 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 1 0 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 2 2 0 2 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 3 1 0 8 = true } := ⟨c2.1, by decide +kernel⟩

noncomputable def c4_0 : { _u : Unit // certRange 4 3 0 16 = true } := ⟨c3.1, by decide +kernel⟩

noncomputable def c4_1 : { _u : Unit // certRange 4 3 0 64 = true } :=
  ⟨(), joinCert (a := 0) (b := 16) (c := 48) c4_0.2 (by decide +kernel)⟩

noncomputable def c5_0 : { _u : Unit // certRange 5 4 0 16 = true } := ⟨c4_1.1, by decide +kernel⟩

noncomputable def c5_1 : { _u : Unit // certRange 5 4 0 87 = true } :=
  ⟨(), joinCert (a := 0) (b := 16) (c := 71) c5_0.2 (by decide +kernel)⟩

noncomputable def c5_2 : { _u : Unit // certRange 5 4 0 223 = true } :=
  ⟨(), joinCert (a := 0) (b := 87) (c := 136) c5_1.2 (by decide +kernel)⟩

noncomputable def c5_3 : { _u : Unit // certRange 5 4 0 508 = true } :=
  ⟨(), joinCert (a := 0) (b := 223) (c := 285) c5_2.2 (by decide +kernel)⟩

noncomputable def c5_4 : { _u : Unit // certRange 5 4 0 1024 = true } :=
  ⟨(), joinCert (a := 0) (b := 508) (c := 516) c5_3.2 (by decide +kernel)⟩

noncomputable def c6_0 : { _u : Unit // certRange 6 0 0 16 = true } := ⟨c5_4.1, by decide +kernel⟩

noncomputable def c6_1 : { _u : Unit // certRange 6 0 0 87 = true } :=
  ⟨(), joinCert (a := 0) (b := 16) (c := 71) c6_0.2 (by decide +kernel)⟩

noncomputable def c6_2 : { _u : Unit // certRange 6 0 0 223 = true } :=
  ⟨(), joinCert (a := 0) (b := 87) (c := 136) c6_1.2 (by decide +kernel)⟩

noncomputable def c6_3 : { _u : Unit // certRange 6 0 0 508 = true } :=
  ⟨(), joinCert (a := 0) (b := 223) (c := 285) c6_2.2 (by decide +kernel)⟩

noncomputable def c6_4 : { _u : Unit // certRange 6 0 0 1110 = true } :=
  ⟨(), joinCert (a := 0) (b := 508) (c := 602) c6_3.2 (by decide +kernel)⟩

noncomputable def c6_5 : { _u : Unit // certRange 6 0 0 1152 = true } :=
  ⟨(), joinCert (a := 0) (b := 1110) (c := 42) c6_4.2 (by decide +kernel)⟩

noncomputable def c6_6 : { _u : Unit // certRange 6 0 0 1196 = true } :=
  ⟨(), joinCert (a := 0) (b := 1152) (c := 44) c6_5.2 (by decide +kernel)⟩

noncomputable def c6_7 : { _u : Unit // certRange 6 0 0 1248 = true } :=
  ⟨(), joinCert (a := 0) (b := 1196) (c := 52) c6_6.2 (by decide +kernel)⟩

noncomputable def c6_8 : { _u : Unit // certRange 6 0 0 1272 = true } :=
  ⟨(), joinCert (a := 0) (b := 1248) (c := 24) c6_7.2 (by decide +kernel)⟩

noncomputable def c6_9 : { _u : Unit // certRange 6 0 0 1464 = true } :=
  ⟨(), joinCert (a := 0) (b := 1272) (c := 192) c6_8.2 (by decide +kernel)⟩

noncomputable def c6_10 : { _u : Unit // certRange 6 0 0 1534 = true } :=
  ⟨(), joinCert (a := 0) (b := 1464) (c := 70) c6_9.2 (by decide +kernel)⟩

noncomputable def c6_11 : { _u : Unit // certRange 6 0 0 3296 = true } :=
  ⟨(), joinCert (a := 0) (b := 1534) (c := 1762) c6_10.2 (by decide +kernel)⟩

noncomputable def c6_12 : { _u : Unit // certRange 6 0 0 3328 = true } :=
  ⟨(), joinCert (a := 0) (b := 3296) (c := 32) c6_11.2 (by decide +kernel)⟩

noncomputable def c6_13 : { _u : Unit // certRange 6 0 0 3453 = true } :=
  ⟨(), joinCert (a := 0) (b := 3328) (c := 125) c6_12.2 (by decide +kernel)⟩

noncomputable def c6_14 : { _u : Unit // certRange 6 0 0 3584 = true } :=
  ⟨(), joinCert (a := 0) (b := 3453) (c := 131) c6_13.2 (by decide +kernel)⟩

noncomputable def c6_15 : { _u : Unit // certRange 6 0 0 3949 = true } :=
  ⟨(), joinCert (a := 0) (b := 3584) (c := 365) c6_14.2 (by decide +kernel)⟩

noncomputable def c6_16 : { _u : Unit // certRange 6 0 0 4095 = true } :=
  ⟨(), joinCert (a := 0) (b := 3949) (c := 146) c6_15.2 (by decide +kernel)⟩

noncomputable def c6_17 : { _u : Unit // certRange 6 0 0 7916 = true } :=
  ⟨(), joinCert (a := 0) (b := 4095) (c := 3821) c6_16.2 (by decide +kernel)⟩

noncomputable def c6_18 : { _u : Unit // certRange 6 0 0 8192 = true } :=
  ⟨(), joinCert (a := 0) (b := 7916) (c := 276) c6_17.2 (by decide +kernel)⟩

noncomputable def c6_19 : { _u : Unit // certRange 6 0 0 12288 = true } :=
  ⟨(), joinCert (a := 0) (b := 8192) (c := 4096) c6_18.2 (by decide +kernel)⟩

noncomputable def c6_20 : { _u : Unit // certRange 6 0 0 16384 = true } :=
  ⟨(), joinCert (a := 0) (b := 12288) (c := 4096) c6_19.2 (by decide +kernel)⟩

noncomputable def c6_21 : { _u : Unit // certRange 6 0 0 20480 = true } :=
  ⟨(), joinCert (a := 0) (b := 16384) (c := 4096) c6_20.2 (by decide +kernel)⟩

noncomputable def c6_22 : { _u : Unit // certRange 6 0 0 24576 = true } :=
  ⟨(), joinCert (a := 0) (b := 20480) (c := 4096) c6_21.2 (by decide +kernel)⟩

noncomputable def c6_23 : { _u : Unit // certRange 6 0 0 28672 = true } :=
  ⟨(), joinCert (a := 0) (b := 24576) (c := 4096) c6_22.2 (by decide +kernel)⟩

noncomputable def c6_24 : { _u : Unit // certRange 6 0 0 32768 = true } :=
  ⟨(), joinCert (a := 0) (b := 28672) (c := 4096) c6_23.2 (by decide +kernel)⟩

theorem right : rightTo 6 3 rules = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact allRange _ _ (side 1 0 18 1 (by decide) cond1 (by decide) c1.2)
  · exact allRange _ _ (side 2 2 145 2 (by decide) cond2 (by decide) c2.2)
  · exact allRange _ _ (side 3 1 491 8 (by decide) cond3 (by decide) c3.2)
  · exact allRange _ _ (good_of_cert 4 3 1164 64 facts4 (by decide) (by decide) cond4 (by decide) c4_1.2)
  · exact allRange _ _ (good_of_cert 5 4 2274 1024 facts5 (by decide) (by decide) cond5 (by decide) c5_4.2)
  · exact allRange _ _ (good_of_cert 6 0 3931 32768 facts6 (by decide) (by decide) cond6 (by decide) c6_24.2)

end PEqualNP.Outside.L_meta_115955

theorem PEqualNP.Outside.L_meta_115955 : ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 6 3 rules = true := by
  exact ⟨PEqualNP.Outside.L_meta_115955.rules, PEqualNP.Outside.L_meta_115955.formed, PEqualNP.Outside.L_meta_115955.right⟩
