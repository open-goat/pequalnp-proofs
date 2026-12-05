import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24682

open PEqualNP.UniformTemplate

private theorem setDig_decomp {n t a v p x q d s : ℕ}
    (hp : p = n ^ (a - 1)) (hx : x = t / p)
    (hd : d = x % n) (hs : s = t % p)
    (ht : x * p + s = t) (hxq : q * n + d = x) :
    setDig n t a v = (q * n) * p + v * p + s := by
  calc
    setDig n t a v = t - d * p + v * p := by
      simp [UniformTemplate.setDig, UniformTemplate.dig, hp, hx, hd]
    _ = (x * p + s) - d * p + v * p := by rw [ht]
    _ = ((q * n + d) * p + s) - d * p + v * p := by rw [hxq]
    _ = (q * n) * p + v * p + s := by
      rw [Nat.add_mul]
      omega

private theorem block_replacement_lt {n p q v s : ℕ}
    (hv : v < n) (hs : s < p) :
    (q * n) * p + v * p + s < (q + 1) * (n * p) := by
  have hv1 : v + 1 ≤ n := Nat.succ_le_of_lt hv
  have hvs : v * p + s < n * p := by
    have hvs' : v * p + s < (v + 1) * p := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hs (v * p)
    exact lt_of_lt_of_le hvs' (Nat.mul_le_mul_right p hv1)
  calc
    (q * n) * p + v * p + s = (q * n) * p + (v * p + s) := by omega
    _ < (q * n) * p + n * p := Nat.add_lt_add_left hvs _
    _ = (q + 1) * (n * p) := by ring

private theorem exponent_split {n r a : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    n ^ r = n ^ (a - 1) * n ^ (r - a + 1) := by
  have h : (a - 1) + (r - a + 1) = r := by omega
  calc
    n ^ r = n ^ ((a - 1) + (r - a + 1)) := by rw [h]
    _ = n ^ (a - 1) * n ^ (r - a + 1) := by rw [Nat.pow_add]

private theorem block_power {n r a : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    n ^ r = n ^ (r - a) * (n * n ^ (a - 1)) := by
  rw [exponent_split ha har, Nat.pow_succ]
  ring

end PEqualNP.Outside.L_lib_24682

theorem PEqualNP.Outside.L_lib_24682 : (∀ (n r t a v : ℕ), 1 ≤ a → a ≤ r → t < n ^ r → v < n → PEqualNP.UniformTemplate.setDig n t a v < n ^ r) := by
  intro n r t a v ha har ht hv
  by_cases hn : n = 0
  · subst n
    have hr : 0 < r := lt_of_lt_of_le ha har
    simp [hr] at ht
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let p := n ^ (a - 1)
    let x := t / p
    let q := x / n
    let d := x % n
    let s := t % p
    have hp : 0 < p := by
      dsimp [p]
      exact Nat.pow_pos hnpos
    have hs : s < p := by
      exact Nat.mod_lt _ hp
    have htdecomp : x * p + s = t := by
      dsimp [x, s]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t p
    have hxq : q * n + d = x := by
      dsimp [q, d]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x n
    have hxp : x * p < n ^ r := by
      exact lt_of_le_of_lt (by omega : x * p ≤ x * p + s) (by simpa [htdecomp] using ht)
    have hpow : n ^ r = p * n ^ (r - a + 1) := by
      simpa [p] using PEqualNP.Outside.L_lib_24682.exponent_split ha har
    have hxpow : x < n ^ (r - a + 1) := by
      apply (Nat.mul_lt_mul_left hp).mp
      simpa [Nat.mul_comm, hpow] using hxp
    have hxpow' : x < n * n ^ (r - a) := by
      simpa [Nat.pow_succ, Nat.mul_comm] using hxpow
    have hqK : q < n ^ (r - a) := by
      dsimp [q]
      exact Nat.div_lt_of_lt_mul hxpow'
    have hq1 : q + 1 ≤ n ^ (r - a) := Nat.succ_le_of_lt hqK
    have hpowblock : n ^ r = n ^ (r - a) * (n * p) := by
      simpa [p] using PEqualNP.Outside.L_lib_24682.block_power ha har
    have hblock : (q + 1) * (n * p) ≤ n ^ r := by
      rw [hpowblock]
      exact Nat.mul_le_mul_right (n * p) hq1
    have hset : PEqualNP.UniformTemplate.setDig n t a v = (q * n) * p + v * p + s := by
      apply PEqualNP.Outside.L_lib_24682.setDig_decomp rfl rfl rfl rfl htdecomp hxq
    rw [hset]
    exact lt_of_lt_of_le
      (PEqualNP.Outside.L_lib_24682.block_replacement_lt hv hs) hblock
