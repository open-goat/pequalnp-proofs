import Mathlib
import PEqualNP.Defs

open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_lib_25087_aux

def T13 : List Rule :=
  [.E 1 2, .E 2 3, .eq 1 3, .not 3, .E 1 3, .not 5,
   .and 1 2, .and 4 6, .and 7 8, .ex 3 9, .ex 2 10, .ex 1 11, .not 12]

theorem T13_len : T13.length = 13 := by simp [T13]

theorem evalRule_prv_irrel (n m : ℕ) (rl : Rule) (hrl : rl ∈ T13) (acc prv₁ prv₂ : List ℕ) :
    evalRule n 3 m prv₁ acc rl = evalRule n 3 m prv₂ acc rl := by
  simp [T13, List.mem_cons] at hrl
  rcases hrl with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

theorem foldl_prv_congr (n m : ℕ) {prv₁ prv₂ : List ℕ} :
    ∀ (rules : List Rule),
      (∀ rl ∈ rules, ∀ acc, evalRule n 3 m prv₁ acc rl = evalRule n 3 m prv₂ acc rl) →
      ∀ (init : List ℕ),
        rules.foldl (fun cur rl => cur ++ [evalRule n 3 m prv₁ cur rl]) init
        = rules.foldl (fun cur rl => cur ++ [evalRule n 3 m prv₂ cur rl]) init := by
  intro rules
  induction rules with
  | nil => intro h init; rfl
  | cons rl rest ih =>
    intro h init
    have hrest : ∀ rl' ∈ rest, ∀ acc, evalRule n 3 m prv₁ acc rl' = evalRule n 3 m prv₂ acc rl' :=
      fun rl' hr' acc => h rl' (List.mem_cons.mpr (Or.inr hr')) acc
    have hhead : evalRule n 3 m prv₁ init rl = evalRule n 3 m prv₂ init rl :=
      h rl (List.mem_cons.mpr (Or.inl rfl)) init
    simp only [List.foldl_cons]
    calc
      rest.foldl (fun cur r => cur ++ [evalRule n 3 m prv₁ cur r]) (init ++ [evalRule n 3 m prv₁ init rl])
      _ = rest.foldl (fun cur r => cur ++ [evalRule n 3 m prv₂ cur r]) (init ++ [evalRule n 3 m prv₁ init rl]) :=
        ih hrest _
      _ = rest.foldl (fun cur r => cur ++ [evalRule n 3 m prv₂ cur r]) (init ++ [evalRule n 3 m prv₂ init rl]) := by
        rw [hhead]

theorem round_T13_sfree (n m : ℕ) (s : List ℕ) :
    round n 3 m T13 s = round n 3 m T13 [] := by
  unfold PEqualNP.UniformTemplate.round
  exact foldl_prv_congr n m T13 (fun rl hrl acc => evalRule_prv_irrel n m rl hrl acc s []) []

def R (n m : ℕ) : List ℕ := round n 3 m T13 []

theorem iter_stable (n m : ℕ) :
    ∀ (k : ℕ) (s : List ℕ), iter n 3 m T13 (k + 1) s = R n m := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [iter, R, round_T13_sfree]
  | succ k ih =>
    intro s
    have h1 : iter n 3 m T13 (k + 1 + 1) s = iter n 3 m T13 (k + 1) (round n 3 m T13 s) := by
      simp [iter]
    rw [h1, round_T13_sfree]
    exact ih _

theorem cond_a (n m : ℕ) (hn : 1 ≤ n) :
    ∀ k, T13.length * n ^ 3 ≤ k →
      (getRel (iter n 3 m T13 k (T13.map fun _ => 0)) T13.length == 2 ^ (n ^ 3) - 1)
      = answer n 3 m T13 := by
  intro k hk
  have hlen : T13.length = 13 := T13_len
  have hp3 : 1 ≤ n ^ 3 := by
    have h2 : 1 ≤ n * n := by simpa using Nat.mul_le_mul hn hn
    have h3 : 1 ≤ n * n * n := by simpa using Nat.mul_le_mul h2 hn
    have h4 : n ^ 3 = n * n * n := by ring
    rw [h4]
    exact h3
  have h13 : 1 ≤ T13.length := by rw [hlen]; norm_num
  have hcl : 1 ≤ T13.length * n ^ 3 := by simpa using Nat.mul_le_mul h13 hp3
  have hk1 : 1 ≤ k := by nlinarith
  have h1 : iter n 3 m T13 k (T13.map fun _ => 0) = R n m := by
    have : k = (k - 1) + 1 := by omega
    rw [this]
    exact iter_stable n m (k - 1) (T13.map fun _ => 0)
  have h2 : iter n 3 m T13 (T13.length * n ^ 3) (T13.map fun _ => 0) = R n m := by
    have : T13.length * n ^ 3 = (T13.length * n ^ 3 - 1) + 1 := by omega
    rw [this]
    exact iter_stable n m (T13.length * n ^ 3 - 1) (T13.map fun _ => 0)
  have hR : answer n 3 m T13 = (getRel (R n m) T13.length == 2 ^ (n ^ 3) - 1) := by
    simp only [answer, h2]
  rw [h1]
  exact hR.symm

theorem answer_settled (n m : ℕ) (hn : 1 ≤ n) :
    answer n 3 m T13 = (getRel (R n m) T13.length == 2 ^ (n ^ 3) - 1) := by
  have hp3 : 1 ≤ n ^ 3 := by
    have h2 : 1 ≤ n * n := by simpa using Nat.mul_le_mul hn hn
    have h3 : 1 ≤ n * n * n := by simpa using Nat.mul_le_mul h2 hn
    have h4 : n ^ 3 = n * n * n := by ring
    rw [h4]
    exact h3
  have h13 : 1 ≤ T13.length := by rw [T13_len]; norm_num
  have hcl : 1 ≤ T13.length * n ^ 3 := by simpa using Nat.mul_le_mul h13 hp3
  have h2 : iter n 3 m T13 (T13.length * n ^ 3) (T13.map fun _ => 0) = R n m := by
    have : T13.length * n ^ 3 = (T13.length * n ^ 3 - 1) + 1 := by omega
    rw [this]
    exact iter_stable n m (T13.length * n ^ 3 - 1) (T13.map fun _ => 0)
  simp only [answer, h2]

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
          simp [h1, h2, h3]

private theorem mod_pow_mod (n t k : ℕ) (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    t % n ^ k % n = t % n := by
  have h1 : (t % n ^ k + n * (n ^ (k - 1) * (t / n ^ k))) % n = t % n ^ k % n := by
    rw [Nat.add_mul_mod_self_left]
  have h2 : (t % n ^ k + n * (n ^ (k - 1) * (t / n ^ k))) % n =
      (t % n ^ k + n ^ k * (t / n ^ k)) % n := by
    rw [show n * (n ^ (k - 1) * (t / n ^ k)) = n ^ k * (t / n ^ k) by
      rw [← Nat.mul_assoc, ← pow_succ', show (k - 1) + 1 = k by omega]]
  have h3 : (t % n ^ k + n ^ k * (t / n ^ k)) % n = t % n := by
    rw [Nat.mod_add_div]
  exact Eq.trans (Eq.symm h1) (Eq.trans h2 h3)

private theorem decomp (n t p v : ℕ) :
    t - (t / p) % n * p + v * p = p * (t / p - (t / p) % n + v) + t % p := by
  set D := (t / p) % n with hD
  have h1 : D ≤ t / p := by rw [hD]; exact Nat.mod_le _ _
  have h2 : D * p ≤ p * (t / p) := by
    calc D * p ≤ (t / p) * p := Nat.mul_le_mul_right p h1
    _ = p * (t / p) := Nat.mul_comm _ _
  have hle : D * p ≤ t := by
    have hmd' := Nat.mod_add_div t p
    have hcm : (t / p) * p = p * (t / p) := Nat.mul_comm _ _
    have h2' : D * p ≤ (t / p) * p := Nat.mul_le_mul_right p h1
    omega
  have h3 : p * (t / p) - D * p = p * (t / p - D) := by
    rw [Nat.mul_comm D p, ← Nat.mul_sub]
  have h4 : t = t % p + p * (t / p) := (Nat.mod_add_div t p).symm
  have h5 : t - D * p = t % p + (p * (t / p) - D * p) := by omega
  have h6 : p * (t / p - D) + v * p = p * (t / p - D + v) := by
    rw [Nat.mul_add, Nat.mul_comm p v]
  omega

theorem dig_setDig_1 (n t v : ℕ) (_hn : 1 ≤ n) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  have hmd := Nat.mod_add_div t n
  simp [dig, setDig]
  have h : t - t % n = n * (t / n) := by omega
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hv

theorem dig_setDig_2 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) :
    dig n (setDig n t 2 v) 2 = v := by
  simp [dig, setDig]
  have hpos : 0 < n := by omega
  have hmd2 := Nat.mod_add_div (t / n) n
  have h1 : t - (t / n) % n * n + v * n =
      n * (t / n - (t / n) % n + v) + t % n := decomp n t n v
  have h2 : (n * (t / n - (t / n) % n + v) + t % n) / n =
      t / n - (t / n) % n + v := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos]
    rw [Nat.div_eq_of_lt (Nat.mod_lt t hpos)]
    omega
  have h3 : t / n - (t / n) % n = n * ((t / n) / n) := by omega
  rw [h1, h2, h3, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hv

theorem dig_setDig_3 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) :
    dig n (setDig n t 3 v) 3 = v := by
  simp [dig, setDig]
  have hpos2 : 0 < n ^ 2 := by nlinarith
  have hmd2 := Nat.mod_add_div (t / n ^ 2) n
  have h1 : t - (t / n ^ 2) % n * n ^ 2 + v * n ^ 2 =
      n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) + t % n ^ 2 :=
    decomp n t (n ^ 2) v
  have h2 : (n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) + t % n ^ 2) / n ^ 2 =
      t / n ^ 2 - (t / n ^ 2) % n + v := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos2]
    rw [Nat.div_eq_of_lt (Nat.mod_lt t hpos2)]
    omega
  have h3 : t / n ^ 2 - (t / n ^ 2) % n = n * ((t / n ^ 2) / n) := by omega
  rw [h1, h2, h3, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hv

theorem dig_setDig_other_2_1 (n t v : ℕ) (hn : 1 ≤ n) :
    dig n (setDig n t 2 v) 1 = dig n t 1 := by
  simp [dig, setDig]
  have hpos : 0 < n := by omega
  have hmd := Nat.mod_add_div t n
  have hdle : (t / n) % n ≤ t / n := Nat.mod_le _ _
  have hle : (t / n) % n * n ≤ t := by
    have hcm : (t / n) * n = n * (t / n) := Nat.mul_comm _ _
    have h2 : (t / n) % n * n ≤ (t / n) * n := Nat.mul_le_mul_right n hdle
    omega
  have hle2 : (t / n) % n * n ≤ n * (t / n) := by
    have hcm : (t / n) * n = n * (t / n) := Nat.mul_comm _ _
    have h2 : (t / n) % n * n ≤ (t / n) * n := Nat.mul_le_mul_right n hdle
    omega
  have e1 : n * (t / n - (t / n) % n) = n * (t / n) - (t / n) % n * n := by
    rw [Nat.mul_sub, Nat.mul_comm n ((t / n) % n)]
  have h1 : t - (t / n) % n * n = n * (t / n - (t / n) % n) + t % n := by omega
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.mod_lt t hpos)

theorem dig_setDig_other_3_1 (n t v : ℕ) (hn : 1 ≤ n) :
    dig n (setDig n t 3 v) 1 = dig n t 1 := by
  simp [dig, setDig]
  have h1 : t - (t / n ^ 2) % n * n ^ 2 + v * n ^ 2 =
      n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) + t % n ^ 2 :=
    decomp n t (n ^ 2) v
  rw [h1]
  rw [show n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) =
      n * (n * (t / n ^ 2 - (t / n ^ 2) % n + v)) by
    rw [pow_two, Nat.mul_assoc]]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  exact mod_pow_mod n t 2 (by omega) (by norm_num)

theorem dig_setDig_other_3_2 (n t v : ℕ) (hn : 1 ≤ n) :
    dig n (setDig n t 3 v) 2 = dig n t 2 := by
  simp [dig, setDig]
  have hpos : 0 < n := by omega
  have h1 : t - (t / n ^ 2) % n * n ^ 2 + v * n ^ 2 =
      n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) + t % n ^ 2 :=
    decomp n t (n ^ 2) v
  rw [h1]
  have h2 : (n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) + t % n ^ 2) / n =
      n * (t / n ^ 2 - (t / n ^ 2) % n + v) + (t % n ^ 2) / n := by
    rw [show n ^ 2 * (t / n ^ 2 - (t / n ^ 2) % n + v) =
        n * (n * (t / n ^ 2 - (t / n ^ 2) % n + v)) by
      rw [pow_two, Nat.mul_assoc]]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos]
    omega
  rw [h2]
  have h3 : (n * (t / n ^ 2 - (t / n ^ 2) % n + v) + (t % n ^ 2) / n) % n =
      ((t % n ^ 2) / n) % n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [h3]
  have h4 : t / n = n * (t / n ^ 2) + (t % n ^ 2) / n := by
    have h1' := Nat.mod_add_div t (n ^ 2)
    have hc : t / n = (t % n ^ 2 + n ^ 2 * (t / n ^ 2)) / n :=
      congrArg (· / n) h1'.symm
    rw [hc]
    rw [show n ^ 2 * (t / n ^ 2) = n * (n * (t / n ^ 2)) by
      rw [pow_two, Nat.mul_assoc]]
    rw [Nat.add_mul_div_left _ _ hpos]
    omega
  rw [h4, Nat.add_comm, Nat.add_mul_mod_self_left]

theorem setDig1_lt {n t v : ℕ} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 1 v < n ^ 3 := by
  have hpos : 0 < n := by omega
  have h1 : setDig n t 1 v = t - t % n + v := by simp [setDig, dig]
  have h2 : t - t % n = n * (t / n) := by
    have := Nat.mod_add_div t n
    omega
  rw [h1, h2]
  have h3 : t / n ≤ n ^ 2 - 1 := by
    have : t / n < n ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc t < n ^ 3 := ht
        _ = n ^ 2 * n := by ring
    omega
  have h4 : v ≤ n - 1 := by omega
  calc n * (t / n) + v ≤ n * (n ^ 2 - 1) + (n - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left n h3) h4
    _ < n ^ 3 := by
      cases n with
      | zero => omega
      | succ k =>
        have ha : (k + 1) - 1 = k := by omega
        have hs : (k + 1) ^ 2 - 1 = k * k + k + k := by
          rw [show (k + 1) ^ 2 = k * k + k + k + 1 by ring]
          omega
        have e : (k + 1) * ((k + 1) ^ 2 - 1) + ((k + 1) - 1) + 1 = (k + 1) ^ 3 := by
          rw [hs, ha]
          ring
        omega

theorem setDig2_lt {n t v : ℕ} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 2 v < n ^ 3 := by
  have hpos : 0 < n := by omega
  have h1 : setDig n t 2 v = t - (t / n) % n * n + v * n := by simp [setDig, dig]
  rw [h1, decomp n t n v]
  have h2 : t / n - (t / n) % n = n * ((t / n) / n) := by
    have := Nat.mod_add_div (t / n) n
    omega
  rw [h2]
  have h3 : (t / n) / n ≤ n - 1 := by
    have hsq : t / n < n ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc t < n ^ 3 := ht
        _ = n ^ 2 * n := by ring
    have hdiv : (t / n) / n < n := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc t / n < n ^ 2 := hsq
        _ = n * n := by ring
    omega
  have h4 : v ≤ n - 1 := by omega
  have h5 : t % n ≤ n - 1 := by
    have := Nat.mod_lt t hpos
    omega
  calc n * (n * ((t / n) / n) + v) + t % n
      ≤ n * (n * (n - 1) + (n - 1)) + (n - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left n h3) h4)) h5
    _ < n ^ 3 := by
      cases n with
      | zero => omega
      | succ k =>
        have ha : (k + 1) - 1 = k := by omega
        have e : (k + 1) * ((k + 1) * ((k + 1) - 1) + ((k + 1) - 1)) + ((k + 1) - 1) + 1 =
            (k + 1) ^ 3 := by
          rw [ha]
          ring
        omega

theorem setDig3_lt {n t v : ℕ} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 3 v < n ^ 3 := by
  have h1 : setDig n t 3 v = t - (t / n ^ 2) % n * n ^ 2 + v * n ^ 2 := by simp [setDig, dig]
  rw [h1, decomp n t (n ^ 2) v]
  have h2 : t / n ^ 2 - (t / n ^ 2) % n = n * ((t / n ^ 2) / n) := by
    have := Nat.mod_add_div (t / n ^ 2) n
    omega
  rw [h2]
  have h3 : (t / n ^ 2) / n = 0 := by
    have hpos2 : 0 < n ^ 2 := by nlinarith
    have hlt : t / n ^ 2 < n := by
      rw [Nat.div_lt_iff_lt_mul hpos2]
      calc t < n ^ 3 := ht
        _ = n * n ^ 2 := by ring
    exact Nat.div_eq_of_lt hlt
  rw [h3]
  have h4 : v ≤ n - 1 := by omega
  have h5 : t % n ^ 2 ≤ n ^ 2 - 1 := by
    have := Nat.mod_lt t (by nlinarith : 0 < n ^ 2)
    omega
  calc n ^ 2 * (0 + v) + t % n ^ 2 = n ^ 2 * v + t % n ^ 2 := by ring
    _ ≤ n ^ 2 * (n - 1) + (n ^ 2 - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left (n ^ 2) h4) h5
    _ < n ^ 3 := by
      cases n with
      | zero => omega
      | succ k =>
        have ha : (k + 1) - 1 = k := by omega
        have hs : (k + 1) ^ 2 - 1 = k * k + k + k := by
          rw [show (k + 1) ^ 2 = k * k + k + k + 1 by ring]
          omega
        have e : (k + 1) ^ 2 * ((k + 1) - 1) + ((k + 1) ^ 2 - 1) + 1 = (k + 1) ^ 3 := by
          rw [ha, hs]
          ring
        omega

def W1 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2)
def W2 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => adj m (dig n t 2) (dig n t 3)
def W3 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 3
def W4 (n m : ℕ) : ℕ := (2 ^ (n ^ 3) - 1) ^^^ W3 n m
def W5 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 3)
def W6 (n m : ℕ) : ℕ := (2 ^ (n ^ 3) - 1) ^^^ W5 n m
def W7 (n m : ℕ) : ℕ := W1 n m &&& W2 n m
def W8 (n m : ℕ) : ℕ := W4 n m &&& W6 n m
def W9 (n m : ℕ) : ℕ := W7 n m &&& W8 n m
def W10 (n m : ℕ) : ℕ :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W9 n m) (setDig n t 3 v)
def W11 (n m : ℕ) : ℕ :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W10 n m) (setDig n t 2 v)
def W12 (n m : ℕ) : ℕ :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W11 n m) (setDig n t 1 v)
def W13 (n m : ℕ) : ℕ := (2 ^ (n ^ 3) - 1) ^^^ W12 n m

def viol (m u v w : ℕ) : Bool :=
  adj m u v && adj m v w && !(u == w) && !(adj m u w)

def anyChain (n m : ℕ) : Bool :=
  (List.range n).any fun u => (List.range n).any fun v =>
    (List.range n).any fun w => viol m u v w

def P0 (n m : ℕ) : Prop :=
  ∃ u v w : ℕ, u < n ∧ v < n ∧ w < n ∧
    adj m u v = true ∧ adj m v w = true ∧ u ≠ w ∧ adj m u w = false

theorem R_expand (n m : ℕ) :
    R n m = [W1 n m, W2 n m, W3 n m, W4 n m, W5 n m, W6 n m,
      W7 n m, W8 n m, W9 n m, W10 n m, W11 n m, W12 n m, W13 n m] := by
  rfl

theorem getRel13 (n m : ℕ) : getRel (R n m) 13 = W13 n m := by
  rw [R_expand]
  rfl

theorem any_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ x < n, f x = g x) :
    (List.range n).any f = (List.range n).any g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrec : ∀ x < n, f x = g x := fun x hx => h x (Nat.lt_succ_of_lt hx)
    simp [List.range_succ, List.any_append, ih hrec, h n (by omega)]

theorem w9_bit (n m σ : ℕ) (hn : 1 ≤ n) (hσ : σ < n ^ 3) :
    (W9 n m).testBit σ = viol m (dig n σ 1) (dig n σ 2) (dig n σ 3) := by
  have hdec : decide (σ < n ^ 3) = true := decide_eq_true hσ
  have h1 : (W1 n m).testBit σ = adj m (dig n σ 1) (dig n σ 2) := by
    simp [W1, testBit_maskOf, hdec]
  have h2 : (W2 n m).testBit σ = adj m (dig n σ 2) (dig n σ 3) := by
    simp [W2, testBit_maskOf, hdec]
  have h3 : (W3 n m).testBit σ = (dig n σ 1 == dig n σ 3) := by
    simp [W3, testBit_maskOf, hdec]
  have h4 : (W4 n m).testBit σ = !(dig n σ 1 == dig n σ 3) := by
    simp [W4, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hdec, h3]
  have h5 : (W5 n m).testBit σ = adj m (dig n σ 1) (dig n σ 3) := by
    simp [W5, testBit_maskOf, hdec]
  have h6 : (W6 n m).testBit σ = !(adj m (dig n σ 1) (dig n σ 3)) := by
    simp [W6, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hdec, h5]
  have h7 : (W7 n m).testBit σ =
      (adj m (dig n σ 1) (dig n σ 2) && adj m (dig n σ 2) (dig n σ 3)) := by
    simp only [W7, Nat.testBit_and, h1, h2]
  have h8 : (W8 n m).testBit σ =
      (!(dig n σ 1 == dig n σ 3) && !(adj m (dig n σ 1) (dig n σ 3))) := by
    simp only [W8, Nat.testBit_and, h4, h6]
  simp only [W9, Nat.testBit_and, h7, h8, viol, Bool.and_assoc]

theorem w12_bit (n m t : ℕ) (hn : 1 ≤ n) (ht : t < n ^ 3) :
    (W12 n m).testBit t = anyChain n m := by
  have hdec : decide (t < n ^ 3) = true := decide_eq_true ht
  have step1 : (W12 n m).testBit t =
      (List.range n).any fun x1 => Nat.testBit (W11 n m) (setDig n t 1 x1) := by
    simp [W12, testBit_maskOf, hdec]
  rw [step1]
  have h1 : ∀ x1 < n, Nat.testBit (W11 n m) (setDig n t 1 x1) =
      (List.range n).any fun x2 =>
        Nat.testBit (W10 n m) (setDig n (setDig n t 1 x1) 2 x2) := by
    intro x1 hx1
    have hb : setDig n t 1 x1 < n ^ 3 := setDig1_lt hn ht hx1
    simp [W11, testBit_maskOf, decide_eq_true hb]
  rw [any_congr h1]
  have h2 : ∀ x1 < n,
      (List.range n).any (fun x2 =>
        Nat.testBit (W10 n m) (setDig n (setDig n t 1 x1) 2 x2)) =
      (List.range n).any (fun x2 =>
        (List.range n).any fun x3 =>
          Nat.testBit (W9 n m) (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3)) := by
    intro x1 hx1
    have h2' : ∀ x2 < n, Nat.testBit (W10 n m) (setDig n (setDig n t 1 x1) 2 x2) =
        (List.range n).any fun x3 =>
          Nat.testBit (W9 n m) (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3) := by
      intro x2 hx2
      have hb1 : setDig n t 1 x1 < n ^ 3 := setDig1_lt hn ht hx1
      have hb2 : setDig n (setDig n t 1 x1) 2 x2 < n ^ 3 := setDig2_lt hn hb1 hx2
      simp [W10, testBit_maskOf, decide_eq_true hb2]
    exact any_congr h2'
  rw [any_congr h2]
  have h3 : ∀ x1 < n,
      (List.range n).any (fun x2 =>
        (List.range n).any fun x3 =>
          Nat.testBit (W9 n m) (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3)) =
      (List.range n).any (fun x2 =>
        (List.range n).any fun x3 => viol m x1 x2 x3) := by
    intro x1 hx1
    have h3' : ∀ x2 < n,
        (List.range n).any (fun x3 =>
          Nat.testBit (W9 n m) (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3)) =
        (List.range n).any fun x3 => viol m x1 x2 x3 := by
      intro x2 hx2
      have h3'' : ∀ x3 < n, Nat.testBit (W9 n m)
          (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3) = viol m x1 x2 x3 := by
        intro x3 hx3
        have hb1 : setDig n t 1 x1 < n ^ 3 := setDig1_lt hn ht hx1
        have hb2 : setDig n (setDig n t 1 x1) 2 x2 < n ^ 3 := setDig2_lt hn hb1 hx2
        have hb3 : setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3 < n ^ 3 :=
          setDig3_lt hn hb2 hx3
        have d1 : dig n (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3) 1 = x1 := by
          rw [dig_setDig_other_3_1 n _ _ hn, dig_setDig_other_2_1 n _ _ hn,
            dig_setDig_1 n _ _ hn hx1]
        have d2 : dig n (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3) 2 = x2 := by
          rw [dig_setDig_other_3_2 n _ _ hn, dig_setDig_2 n _ _ hn hx2]
        have d3 : dig n (setDig n (setDig n (setDig n t 1 x1) 2 x2) 3 x3) 3 = x3 := by
          rw [dig_setDig_3 n _ _ hn hx3]
        rw [w9_bit n m _ hn hb3, d1, d2, d3]
      exact any_congr h3''
    exact any_congr h3'
  rw [any_congr h3]
  rfl

private theorem beq_false_iff {u v : ℕ} : (u == v) = false ↔ u ≠ v := by
  have h1 : ((u == v) = true) ↔ u = v := by simp
  constructor
  · intro h huv
    subst huv
    simp at h
  · intro hne
    by_contra hc
    have ht : (u == v) = true := by
      cases hcase : (u == v)
      · exact absurd hcase hc
      · rfl
    exact hne (h1.mp ht)

private theorem not_eq_true_iff {b : Bool} : (!b = true) ↔ b = false := by
  cases b <;> simp

theorem viol_eq_true {m u v w : ℕ} :
    viol m u v w = true ↔
      adj m u v = true ∧ adj m v w = true ∧ u ≠ w ∧ adj m u w = false := by
  simp [viol, and_assoc]

theorem anyChain_true_iff (n m : ℕ) : anyChain n m = true ↔ P0 n m := by
  simp only [anyChain, P0, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, hvio⟩
    exact ⟨u, v, w, hu, hv, hw, viol_eq_true.mp hvio⟩
  · rintro ⟨u, v, w, hu, hv, hw, h1, h2, h3, h4⟩
    exact ⟨u, hu, v, hv, w, hw, viol_eq_true.mpr ⟨h1, h2, h3, h4⟩⟩

theorem maskOf_zero (N : Nat) (p : Nat → Bool) (h : ∀ t < N, p t = false) :
    maskOf N p = 0 := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hN : p N = false := h N (by omega)
    have hrec : ∀ t < N, p t = false := fun t ht => h t (by omega)
    rw [ih hrec, hN]
    simp

theorem w12_zero_iff (n m : ℕ) (hn : 1 ≤ n) : W12 n m = 0 ↔ ¬ P0 n m := by
  have hp3 : 0 < n ^ 3 := pow_pos (by omega) 3
  constructor
  · intro h hP0
    have hchain : anyChain n m = true := (anyChain_true_iff n m).mpr hP0
    have hbit := w12_bit n m 0 hn hp3
    have h0 : (W12 n m).testBit 0 = false := by rw [h]; simp
    rw [hbit] at h0
    rw [hchain] at h0
    simp at h0
  · intro h
    have hchain : anyChain n m = false := by
      have hne : anyChain n m ≠ true := fun hc => h ((anyChain_true_iff n m).mp hc)
      cases hc : anyChain n m <;> simp_all
    have hmain : ∀ t < n ^ 3,
        (fun s => (List.range n).any fun x => Nat.testBit (W11 n m) (setDig n s 1 x)) t = false := by
      intro t ht
      have hbit := w12_bit n m t hn ht
      have htm := testBit_maskOf (n ^ 3)
        (fun s => (List.range n).any fun x => Nat.testBit (W11 n m) (setDig n s 1 x)) t
      rw [decide_eq_true ht, Bool.true_and] at htm
      have hstep : (fun s => (List.range n).any fun x => Nat.testBit (W11 n m) (setDig n s 1 x)) t =
          anyChain n m :=
        Eq.trans htm.symm hbit
      rw [hstep, hchain]
    show maskOf (n ^ 3) (fun s => (List.range n).any fun x => Nat.testBit (W11 n m) (setDig n s 1 x)) = 0
    exact maskOf_zero (n ^ 3) _ hmain

theorem xor_full_iff (n m : ℕ) :
    (2 ^ (n ^ 3) - 1) ^^^ W12 n m = 2 ^ (n ^ 3) - 1 ↔ W12 n m = 0 := by
  constructor
  · intro h
    calc W12 n m = 0 ^^^ W12 n m := (Nat.zero_xor _).symm
      _ = (2 ^ (n ^ 3) - 1 ^^^ (2 ^ (n ^ 3) - 1)) ^^^ W12 n m := by
        rw [show (0 : ℕ) = (2 ^ (n ^ 3) - 1) ^^^ (2 ^ (n ^ 3) - 1) from (Nat.xor_self _).symm]
      _ = (2 ^ (n ^ 3) - 1) ^^^ ((2 ^ (n ^ 3) - 1) ^^^ W12 n m) := Nat.xor_assoc _ _ _
      _ = (2 ^ (n ^ 3) - 1) ^^^ (2 ^ (n ^ 3) - 1) := by rw [h]
      _ = 0 := Nat.xor_self _
  · intro h
    rw [h]
    exact Nat.xor_zero _

theorem answer_iff (n m : ℕ) (hn : 1 ≤ n) : answer n 3 m T13 = true ↔ ¬ P0 n m := by
  rw [answer_settled n m hn, T13_len, getRel13]
  have hw : W13 n m = (2 ^ (n ^ 3) - 1) ^^^ W12 n m := rfl
  rw [hw]
  have hbeq : ((2 ^ (n ^ 3) - 1) ^^^ W12 n m == 2 ^ (n ^ 3) - 1) = true ↔
      (2 ^ (n ^ 3) - 1) ^^^ W12 n m = 2 ^ (n ^ 3) - 1 := by
    simp [Nat.beq_eq]
  rw [hbeq, xor_full_iff, w12_zero_iff n m hn]

theorem not_P0_iff (n m : ℕ) :
    ¬ P0 n m ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
        adj m u v = true → adj m v w = true → adj m u w = true) := by
  constructor
  · intro hP0 u v w hu hv hw hne habc hvw
    by_contra hneg
    have hf : adj m u w = false := by
      cases h : adj m u w <;> simp_all
    exact hP0 ⟨u, v, w, hu, hv, hw, habc, hvw, hne, hf⟩
  · intro h hP0
    rcases hP0 with ⟨u, v, w, hu, hv, hw, habc, hvw, hne', hf⟩
    have hgt : adj m u w = true := h u v w hu hv hw hne' habc hvw
    rw [hf] at hgt
    simp at hgt

theorem cond_b (n m : ℕ) (hn : 1 ≤ n) :
    answer n 3 m T13 = true ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
        adj m u v = true → adj m v w = true → adj m u w = true) :=
  (answer_iff n m hn).trans (not_P0_iff n m)
end PEqualNP.Outside.L_lib_25087_aux

theorem PEqualNP.Outside.L_lib_25087 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ rules.length ≤ 16 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true))
  ) := by
  refine ⟨PEqualNP.Outside.L_lib_25087_aux.T13, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro n m hn
    exact ⟨PEqualNP.Outside.L_lib_25087_aux.cond_a n m hn,
           PEqualNP.Outside.L_lib_25087_aux.cond_b n m hn⟩
