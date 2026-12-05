import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24848_aux

open PEqualNP.UniformTemplate

def T : List Rule := [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2,
  Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12,
  Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19,
  Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.and 1 10, Rule.and 24 5, Rule.prev 27,
  Rule.or 26 25, Rule.not 27]

def NOT (n W : ℕ) : ℕ := (2 ^ (n ^ 2) - 1) ^^^ W
def EX (n a W : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => Nat.testBit W (setDig n t a v)

def R1 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => dig n t 1 == dig n t 1
def R2 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => decide (dig n t 2 < dig n t 1)
def R3 (n : ℕ) : ℕ := EX n 2 (R2 n)
def R4 (n : ℕ) : ℕ := NOT n (R3 n)
def R5 (s : List ℕ) : ℕ := getRel s 1
def R6 (n : ℕ) : ℕ := maskOf (n ^ 2) fun t => dig n t 1 == dig n t 2
def R7 (s : List ℕ) : ℕ := getRel s 23
def R8 (n : ℕ) (s : List ℕ) : ℕ := NOT n (R7 s)
def R9 (n : ℕ) (s : List ℕ) : ℕ := EX n 1 (R8 n s)
def R10 (n : ℕ) (s : List ℕ) : ℕ := NOT n (R9 n s)
def R11 (n : ℕ) (s : List ℕ) : ℕ := R6 n &&& R7 s
def R12 (n : ℕ) (s : List ℕ) : ℕ := EX n 1 (R11 n s)
def R13 (n : ℕ) (s : List ℕ) : ℕ := NOT n (R12 n s)
def R14 (n : ℕ) (s : List ℕ) : ℕ := R2 n &&& R13 n s
def R15 (n : ℕ) (s : List ℕ) : ℕ := EX n 2 (R14 n s)
def R16 (n : ℕ) (s : List ℕ) : ℕ := NOT n (R15 n s)
def R17 (n : ℕ) (s : List ℕ) : ℕ := R7 s ||| R16 n s
def R18 (n : ℕ) (s : List ℕ) : ℕ := R17 n s &&& R9 n s
def R19 (n : ℕ) : ℕ := NOT n (R1 n)
def R20 (n : ℕ) (s : List ℕ) : ℕ := R7 s &&& R19 n
def R21 (n : ℕ) (s : List ℕ) : ℕ := R18 n s &&& R1 n
def R22 (n : ℕ) (s : List ℕ) : ℕ := R20 n s ||| R21 n s
def R23 (n : ℕ) (s : List ℕ) : ℕ := R4 n ||| R22 n s
def R24 (n : ℕ) (s : List ℕ) : ℕ := R1 n &&& R10 n s
def R25 (n : ℕ) (s : List ℕ) : ℕ := R24 n s &&& R5 s
def R26 (s : List ℕ) : ℕ := getRel s 27
def R27 (n : ℕ) (s : List ℕ) : ℕ := R26 s ||| R25 n s
def R28 (n : ℕ) (s : List ℕ) : ℕ := NOT n (R27 n s)

def Rs (n : ℕ) (s : List ℕ) : List ℕ :=
  [R1 n, R2 n, R3 n, R4 n, R5 s, R6 n, R7 s, R8 n s, R9 n s, R10 n s, R11 n s, R12 n s, R13 n s,
   R14 n s, R15 n s, R16 n s, R17 n s, R18 n s, R19 n, R20 n s, R21 n s, R22 n s, R23 n s,
   R24 n s, R25 n s, R26 s, R27 n s, R28 n s]

set_option maxHeartbeats 4000000 in
theorem round_eq (n m : ℕ) (s : List ℕ) : round n 2 m T s = Rs n s := by
  simp only [PEqualNP.UniformTemplate.round, T, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append,
    evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, Rs, R1, R2, R3, R4, R5, R6, R7, R8,
    R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27,
    R28, NOT, EX]
  rfl

theorem iter_succ' (n m : ℕ) : ∀ (k : ℕ) (s : List ℕ),
    iter n 2 m T (k + 1) s = round n 2 m T (iter n 2 m T k s)
  | 0, _ => rfl
  | k + 1, s => by
    show iter n 2 m T (k + 1) (round n 2 m T s) = round n 2 m T (iter n 2 m T k (round n 2 m T s))
    exact iter_succ' n m k _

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

/-! coordinates -/

theorem lt_sq {n x y : ℕ} (hx : x < n) (hy : y < n) : x + n * y < n ^ 2 := by
  have h1 : x + n * y < n * (y + 1) := by rw [Nat.mul_succ]; omega
  have h2 : n * (y + 1) ≤ n * n := Nat.mul_le_mul_left n hy
  rw [pow_two]; omega

theorem mod_enc {n x y : ℕ} (hx : x < n) : (x + n * y) % n = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y : ℕ} (hx : x < n) : (x + n * y) / n = y := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig1 {n x y : ℕ} (hx : x < n) : dig n (x + n * y) 1 = x := by
  simp only [dig, Nat.sub_self, pow_zero, Nat.div_one]; exact mod_enc hx

theorem dig2 {n x y : ℕ} (hx : x < n) (hy : y < n) : dig n (x + n * y) 2 = y := by
  simp only [dig, show 2 - 1 = 1 from rfl, pow_one]
  rw [div_enc hx, Nat.mod_eq_of_lt hy]

theorem setDig1 {n x y v : ℕ} (hx : x < n) : setDig n (x + n * y) 1 v = v + n * y := by
  unfold setDig; rw [dig1 hx]; simp only [Nat.sub_self, pow_zero, Nat.mul_one]; omega

theorem setDig2 {n x y v : ℕ} (hx : x < n) (hy : y < n) : setDig n (x + n * y) 2 v = x + n * v := by
  unfold setDig; rw [dig2 hx hy]; simp only [show 2 - 1 = 1 from rfl, pow_one]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]; omega

def Rep (n W : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ x y, x < n → y < n → (Nat.testBit W (x + n * y) = true ↔ P x y)

theorem rep_maskOf {n : ℕ} (f : ℕ → Bool) (P : ℕ → ℕ → Prop)
    (h : ∀ x y, x < n → y < n → (f (x + n * y) = true ↔ P x y)) : Rep n (maskOf (n ^ 2) f) P := by
  intro x y hx hy
  rw [testBit_maskOf]
  simp only [lt_sq hx hy, decide_true, Bool.true_and]
  exact h x y hx hy

theorem rep_not {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) : Rep n (NOT n W) (fun x y => ¬ P x y) := by
  intro x y hx hy
  unfold NOT
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [lt_sq hx hy, decide_true, Bool.true_xor, Bool.not_eq_true']
  rw [← h x y hx hy]; simp

theorem rep_and {n W V : ℕ} {P Q : ℕ → ℕ → Prop} (h1 : Rep n W P) (h2 : Rep n V Q) :
    Rep n (W &&& V) (fun x y => P x y ∧ Q x y) := by
  intro x y hx hy
  rw [Nat.testBit_and, Bool.and_eq_true, h1 x y hx hy, h2 x y hx hy]

theorem rep_or {n W V : ℕ} {P Q : ℕ → ℕ → Prop} (h1 : Rep n W P) (h2 : Rep n V Q) :
    Rep n (W ||| V) (fun x y => P x y ∨ Q x y) := by
  intro x y hx hy
  rw [Nat.testBit_or, Bool.or_eq_true, h1 x y hx hy, h2 x y hx hy]

theorem rep_ex1 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) :
    Rep n (EX n 1 W) (fun _ y => ∃ v, v < n ∧ P v y) := by
  unfold EX
  apply rep_maskOf
  intro x y hx hy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [setDig1 hx] at hb
    exact ⟨v, hv, (h v y hv hy).1 hb⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, by rw [setDig1 hx]; exact (h v y hv hy).2 hp⟩

theorem rep_ex2 {n W : ℕ} {P : ℕ → ℕ → Prop} (h : Rep n W P) :
    Rep n (EX n 2 W) (fun x _ => ∃ v, v < n ∧ P x v) := by
  unfold EX
  apply rep_maskOf
  intro x y hx hy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [setDig2 hx hy] at hb
    exact ⟨v, hv, (h x v hx hv).1 hb⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, by rw [setDig2 hx hy]; exact (h x v hx hv).2 hp⟩

theorem rep_congr {n W : ℕ} {P Q : ℕ → ℕ → Prop} (h : Rep n W P)
    (hPQ : ∀ x y, x < n → y < n → (P x y ↔ Q x y)) : Rep n W Q := by
  intro x y hx hy
  rw [h x y hx hy]; exact hPQ x y hx hy

theorem r1 (n : ℕ) : Rep n (R1 n) (fun _ _ => True) :=
  rep_maskOf _ _ fun x y hx hy => by simp

theorem r2 (n : ℕ) : Rep n (R2 n) (fun x y => y < x) :=
  rep_maskOf _ _ fun x y hx hy => by rw [dig1 hx, dig2 hx hy]; simp

theorem r6 (n : ℕ) : Rep n (R6 n) (fun x y => x = y) :=
  rep_maskOf _ _ fun x y hx hy => by rw [dig1 hx, dig2 hx hy]; simp

/-! the clock -/

def J (n k : ℕ) : ℕ := if k = 0 then 0 else (k - 1) % n + 1

theorem J_le (n k : ℕ) (hn : 1 ≤ n) : J n k ≤ n := by
  unfold J
  split_ifs
  · omega
  · have := Nat.mod_lt (k - 1) (show 0 < n by omega); omega

theorem J_le_k (n k : ℕ) : J n k ≤ k := by
  unfold J
  split_ifs with h
  · omega
  · have := Nat.mod_le (k - 1) n; omega

theorem J_self (n : ℕ) (hn : 1 ≤ n) : J n n = n := by
  unfold J
  have h0 : ¬ n = 0 := by omega
  simp only [h0, ↓reduceIte]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem J_step (n k : ℕ) (hn : 1 ≤ n) : J n (k + 1) = if J n k < n then J n k + 1 else 1 := by
  have hJ : J n (k + 1) = k % n + 1 := by unfold J; simp
  rw [hJ]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have : J n 0 = 0 := by simp [J]
    have h0 : (0 : ℕ) < n := by omega
    simp only [this, h0, ↓reduceIte]; simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hJk : J n (k' + 1) = k' % n + 1 := by unfold J; simp
    rw [hJk]
    have hq := Nat.mod_lt k' (show 0 < n by omega)
    have e : (k' + 1) % n = (k' % n + 1) % n := by
      rw [Nat.add_mod, Nat.add_mod (k' % n) 1 n, Nat.mod_mod]
    rw [e]
    split_ifs with hc
    · rw [Nat.mod_eq_of_lt hc]
    · have : k' % n + 1 = n := by omega
      rw [this, Nat.mod_self]

def Inv (n k : ℕ) (s : List ℕ) : Prop :=
  Rep n (getRel s 1) (fun _ _ => k ≠ 0) ∧ Rep n (getRel s 23) (fun x _ => x < J n k) ∧
    Rep n (getRel s 27) (fun _ _ => n < k)

theorem inv_step (n m k : ℕ) (hn : 1 ≤ n) (s : List ℕ) (h : Inv n k s) :
    Inv n (k + 1) (round n 2 m T s) := by
  obtain ⟨h1, h23, h27⟩ := h
  rw [round_eq]
  have hJn := J_le n k hn
  have q1 := r1 n
  have q2 := r2 n
  have q3 : Rep n (R3 n) (fun x _ => 0 < x) := rep_congr (rep_ex2 q2) fun x y hx hy =>
    ⟨fun ⟨v, _, h⟩ => by omega, fun h => ⟨0, by omega, h⟩⟩
  have q4 : Rep n (R4 n) (fun x _ => x = 0) := rep_congr (rep_not q3) fun x y hx hy => by omega
  have q5 : Rep n (R5 s) _ := h1
  have q6 := r6 n
  have q7 : Rep n (R7 s) _ := h23
  have q8 : Rep n (R8 n s) _ := rep_not q7
  have q9 : Rep n (R9 n s) (fun _ _ => J n k < n) := rep_congr (rep_ex1 q8) fun x y hx hy =>
    ⟨fun ⟨v, hv, h⟩ => by omega, fun h => ⟨J n k, h, by omega⟩⟩
  have q10 : Rep n (R10 n s) (fun _ _ => n ≤ J n k) := rep_congr (rep_not q9) fun x y hx hy => by omega
  have q11 : Rep n (R11 n s) _ := rep_and q6 q7
  have q12 : Rep n (R12 n s) (fun _ y => y < J n k) := rep_congr (rep_ex1 q11) fun x y hx hy =>
    ⟨fun ⟨v, _, h1, h2⟩ => h1 ▸ h2, fun h => ⟨y, hy, rfl, h⟩⟩
  have q13 : Rep n (R13 n s) (fun _ y => J n k ≤ y) := rep_congr (rep_not q12) fun x y hx hy => by omega
  have q14 : Rep n (R14 n s) _ := rep_and q2 q13
  have q15 : Rep n (R15 n s) (fun x _ => J n k < x) := rep_congr (rep_ex2 q14) fun x y hx hy =>
    ⟨fun ⟨v, _, h1, h2⟩ => by omega, fun h => ⟨J n k, by omega, h, le_refl _⟩⟩
  have q16 : Rep n (R16 n s) (fun x _ => x ≤ J n k) := rep_congr (rep_not q15) fun x y hx hy => by omega
  have q17 : Rep n (R17 n s) (fun x _ => x ≤ J n k) := rep_congr (rep_or q7 q16) fun x y hx hy => by omega
  have q18 : Rep n (R18 n s) _ := rep_and q17 q9
  have q19 : Rep n (R19 n) (fun _ _ => False) := rep_congr (rep_not q1) fun x y hx hy => by simp
  have q20 : Rep n (R20 n s) (fun _ _ => False) := rep_congr (rep_and q7 q19) fun x y hx hy => by simp
  have q21 : Rep n (R21 n s) (fun x _ => x ≤ J n k ∧ J n k < n) :=
    rep_congr (rep_and q18 q1) fun x y hx hy => by simp
  have q22 : Rep n (R22 n s) (fun x _ => x ≤ J n k ∧ J n k < n) :=
    rep_congr (rep_or q20 q21) fun x y hx hy => by simp
  have q23 : Rep n (R23 n s) _ := rep_or q4 q22
  have q24 : Rep n (R24 n s) (fun _ _ => n ≤ J n k) := rep_congr (rep_and q1 q10) fun x y hx hy => by simp
  have q25 : Rep n (R25 n s) _ := rep_and q24 q5
  have q26 : Rep n (R26 s) _ := h27
  have q27 : Rep n (R27 n s) _ := rep_or q26 q25
  refine ⟨?_, ?_, ?_⟩
  · exact rep_congr q1 fun x y _ _ => by simp
  · show Rep n (R23 n s) _
    refine rep_congr q23 fun x y hx hy => ?_
    rw [J_step n k hn]
    split_ifs with hJ <;> omega
  · show Rep n (R27 n s) _
    refine rep_congr q27 fun x y hx hy => ?_
    have hJk := J_le_k n k
    by_cases hk : k = n
    · subst hk
      rw [J_self _ hn]; omega
    · omega

theorem inv_zero (n : ℕ) : Inv n 0 (T.map fun _ => 0) := by
  have z : ∀ i, getRel (T.map fun _ => (0 : ℕ)) i = 0 := by
    intro i; unfold getRel; simp [List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_⟩ <;> intro x y _ _ <;> rw [z] <;> simp [J]

theorem inv_all (n m : ℕ) (hn : 1 ≤ n) : ∀ k, Inv n k (iter n 2 m T k (T.map fun _ => 0))
  | 0 => inv_zero n
  | k + 1 => by
    rw [iter_succ']
    exact inv_step n m k hn _ (inv_all n m hn k)

end PEqualNP.Outside.L_lib_24848_aux

open PEqualNP.Outside.L_lib_24848_aux in
theorem PEqualNP.Outside.L_lib_24848 :
    (∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.and 24 5, PEqualNP.UniformTemplate.Rule.prev 27, PEqualNP.UniformTemplate.Rule.or 26 25, PEqualNP.UniformTemplate.Rule.not 27]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 27) t = true ↔ n < k)) := by
  intro n m k hn
  show ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 27) t = true ↔ n < k)
  intro t ht
  have h27 := (inv_all n m hn k).2.2
  have hn0 : 0 < n := by omega
  have hy : t / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn0, ← pow_two]; exact ht
  have e : t = t % n + n * (t / n) := (Nat.mod_add_div t n).symm
  rw [e]
  exact h27 _ _ (Nat.mod_lt _ hn0) hy
