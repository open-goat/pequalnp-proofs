import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26021_aux

theorem clause3 (A : ℕ → Bool) (F : List (List ℕ)) (k a b c : ℕ)
    (h : ∃ p : ℕ, p < (F.getD k []).length ∧ ∃ q : ℕ, q < (F.getD k []).length ∧
        (A ((F.getD k []).getD p 0 / 2) != ((F.getD k []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD k []).getD q 0 / 2) != ((F.getD k []).getD q 0 % 2 == 1)))
    (hk : F.getD k [] = [a, b, c]) :
    ((A (a / 2) != (a % 2 == 1)) == (A (b / 2) != (b % 2 == 1)) &&
      (A (b / 2) != (b % 2 == 1)) == (A (c / 2) != (c % 2 == 1))) = false := by
  rw [hk] at h
  obtain ⟨p, hp, q, hq, hne⟩ := h
  have hp3 : p < 3 := by simpa using hp
  have hq3 : q < 3 := by simpa using hq
  have hP : (A ([a, b, c].getD p 0 / 2) != ([a, b, c].getD p 0 % 2 == 1)) = (A (a / 2) != (a % 2 == 1)) ∨
      (A ([a, b, c].getD p 0 / 2) != ([a, b, c].getD p 0 % 2 == 1)) = (A (b / 2) != (b % 2 == 1)) ∨
      (A ([a, b, c].getD p 0 / 2) != ([a, b, c].getD p 0 % 2 == 1)) = (A (c / 2) != (c % 2 == 1)) := by
    interval_cases p <;> simp
  have hQ : (A ([a, b, c].getD q 0 / 2) != ([a, b, c].getD q 0 % 2 == 1)) = (A (a / 2) != (a % 2 == 1)) ∨
      (A ([a, b, c].getD q 0 / 2) != ([a, b, c].getD q 0 % 2 == 1)) = (A (b / 2) != (b % 2 == 1)) ∨
      (A ([a, b, c].getD q 0 / 2) != ([a, b, c].getD q 0 % 2 == 1)) = (A (c / 2) != (c % 2 == 1)) := by
    interval_cases q <;> simp
  revert hP hQ hne
  generalize (A ([a, b, c].getD p 0 / 2) != ([a, b, c].getD p 0 % 2 == 1)) = X
  generalize (A ([a, b, c].getD q 0 / 2) != ([a, b, c].getD q 0 % 2 == 1)) = Y
  generalize (A (a / 2) != (a % 2 == 1)) = u
  generalize (A (b / 2) != (b % 2 == 1)) = v
  generalize (A (c / 2) != (c % 2 == 1)) = w
  cases u <;> cases v <;> cases w <;> cases X <;> cases Y <;> simp

def L : List (List ℕ) := [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]]

set_option maxHeartbeats 0 in
theorem main_aux : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < L.length →
      ∃ p : ℕ, p < (L.getD c []).length ∧ ∃ q : ℕ, q < (L.getD c []).length ∧
        (A ((L.getD c []).getD p 0 / 2) != ((L.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((L.getD c []).getD q 0 / 2) != ((L.getD c []).getD q 0 % 2 == 1)) := by
  rintro ⟨A, hA⟩
  have c0 : ((A 0 != false) == (A 1 != false) && (A 1 != false) == (A 2 != false)) = false := clause3 A L 0 0 2 4 (hA 0 (by decide)) rfl
  have c1 : ((A 3 != true) == (A 4 != false) && (A 4 != false) == (A 5 != true)) = false := clause3 A L 1 7 8 11 (hA 1 (by decide)) rfl
  have c2 : ((A 6 != false) == (A 2 != true) && (A 2 != true) == (A 7 != true)) = false := clause3 A L 2 12 5 15 (hA 2 (by decide)) rfl
  have c3 : ((A 8 != true) == (A 6 != false) && (A 6 != false) == (A 9 != false)) = false := clause3 A L 3 17 12 18 (hA 3 (by decide)) rfl
  have c4 : ((A 10 != true) == (A 11 != true) && (A 11 != true) == (A 12 != false)) = false := clause3 A L 4 21 23 24 (hA 4 (by decide)) rfl
  have c5 : ((A 13 != false) == (A 14 != true) && (A 14 != true) == (A 15 != false)) = false := clause3 A L 5 26 29 30 (hA 5 (by decide)) rfl
  have c6 : ((A 9 != false) == (A 16 != false) && (A 16 != false) == (A 17 != false)) = false := clause3 A L 6 18 32 34 (hA 6 (by decide)) rfl
  have c7 : ((A 5 != true) == (A 17 != true) && (A 17 != true) == (A 2 != false)) = false := clause3 A L 7 11 35 4 (hA 7 (by decide)) rfl
  have c8 : ((A 1 != false) == (A 4 != false) && (A 4 != false) == (A 2 != false)) = false := clause3 A L 8 2 8 4 (hA 8 (by decide)) rfl
  have c9 : ((A 18 != false) == (A 19 != false) && (A 19 != false) == (A 20 != false)) = false := clause3 A L 9 36 38 40 (hA 9 (by decide)) rfl
  have c10 : ((A 0 != true) == (A 20 != false) && (A 20 != false) == (A 16 != false)) = false := clause3 A L 10 1 40 32 (hA 10 (by decide)) rfl
  have c11 : ((A 21 != true) == (A 17 != false) && (A 17 != false) == (A 22 != true)) = false := clause3 A L 11 43 34 45 (hA 11 (by decide)) rfl
  have c12 : ((A 9 != true) == (A 7 != false) && (A 7 != false) == (A 23 != false)) = false := clause3 A L 12 19 14 46 (hA 12 (by decide)) rfl
  have c13 : ((A 24 != false) == (A 23 != false) && (A 23 != false) == (A 15 != false)) = false := clause3 A L 13 48 46 30 (hA 13 (by decide)) rfl
  have c14 : ((A 25 != false) == (A 26 != false) && (A 26 != false) == (A 10 != false)) = false := clause3 A L 14 50 52 20 (hA 14 (by decide)) rfl
  have c15 : ((A 6 != false) == (A 20 != true) && (A 20 != true) == (A 27 != false)) = false := clause3 A L 15 12 41 54 (hA 15 (by decide)) rfl
  have c16 : ((A 2 != false) == (A 6 != false) && (A 6 != false) == (A 27 != true)) = false := clause3 A L 16 4 12 55 (hA 16 (by decide)) rfl
  have c17 : ((A 28 != true) == (A 7 != false) && (A 7 != false) == (A 29 != false)) = false := clause3 A L 17 57 14 58 (hA 17 (by decide)) rfl
  have c18 : ((A 12 != true) == (A 22 != true) && (A 22 != true) == (A 1 != true)) = false := clause3 A L 18 25 45 3 (hA 18 (by decide)) rfl
  have c19 : ((A 19 != true) == (A 2 != true) && (A 2 != true) == (A 30 != true)) = false := clause3 A L 19 39 5 61 (hA 19 (by decide)) rfl
  have c20 : ((A 16 != true) == (A 2 != false) && (A 2 != false) == (A 23 != true)) = false := clause3 A L 20 33 4 47 (hA 20 (by decide)) rfl
  have c21 : ((A 8 != false) == (A 23 != true) && (A 23 != true) == (A 31 != true)) = false := clause3 A L 21 16 47 63 (hA 21 (by decide)) rfl
  have c22 : ((A 24 != true) == (A 5 != true) && (A 5 != true) == (A 32 != false)) = false := clause3 A L 22 49 11 64 (hA 22 (by decide)) rfl
  have c23 : ((A 14 != true) == (A 8 != false) && (A 8 != false) == (A 18 != true)) = false := clause3 A L 23 29 16 37 (hA 23 (by decide)) rfl
  have c24 : ((A 31 != true) == (A 0 != false) && (A 0 != false) == (A 33 != true)) = false := clause3 A L 24 63 0 67 (hA 24 (by decide)) rfl
  have c25 : ((A 1 != false) == (A 5 != true) && (A 5 != true) == (A 22 != true)) = false := clause3 A L 25 2 11 45 (hA 25 (by decide)) rfl
  have c26 : ((A 31 != false) == (A 14 != false) && (A 14 != false) == (A 28 != false)) = false := clause3 A L 26 62 28 56 (hA 26 (by decide)) rfl
  have c27 : ((A 5 != false) == (A 3 != false) && (A 3 != false) == (A 15 != false)) = false := clause3 A L 27 10 6 30 (hA 27 (by decide)) rfl
  have c28 : ((A 18 != true) == (A 7 != false) && (A 7 != false) == (A 0 != true)) = false := clause3 A L 28 37 14 1 (hA 28 (by decide)) rfl
  have c29 : ((A 2 != false) == (A 21 != false) && (A 21 != false) == (A 29 != false)) = false := clause3 A L 29 4 42 58 (hA 29 (by decide)) rfl
  have c30 : ((A 8 != true) == (A 26 != false) && (A 26 != false) == (A 33 != false)) = false := clause3 A L 30 17 52 66 (hA 30 (by decide)) rfl
  have c31 : ((A 19 != false) == (A 13 != true) && (A 13 != true) == (A 28 != false)) = false := clause3 A L 31 38 27 56 (hA 31 (by decide)) rfl
  have c32 : ((A 34 != false) == (A 6 != true) && (A 6 != true) == (A 29 != false)) = false := clause3 A L 32 68 13 58 (hA 32 (by decide)) rfl
  have c33 : ((A 24 != true) == (A 34 != true) && (A 34 != true) == (A 18 != false)) = false := clause3 A L 33 49 69 36 (hA 33 (by decide)) rfl
  have c34 : ((A 28 != false) == (A 20 != false) && (A 20 != false) == (A 7 != true)) = false := clause3 A L 34 56 40 15 (hA 34 (by decide)) rfl
  have c35 : ((A 30 != false) == (A 35 != true) && (A 35 != true) == (A 36 != true)) = false := clause3 A L 35 60 71 73 (hA 35 (by decide)) rfl
  have c36 : ((A 22 != true) == (A 12 != false) && (A 12 != false) == (A 35 != true)) = false := clause3 A L 36 45 24 71 (hA 36 (by decide)) rfl
  have c37 : ((A 12 != true) == (A 28 != false) && (A 28 != false) == (A 9 != true)) = false := clause3 A L 37 25 56 19 (hA 37 (by decide)) rfl
  have c38 : ((A 31 != true) == (A 15 != true) && (A 15 != true) == (A 9 != false)) = false := clause3 A L 38 63 31 18 (hA 38 (by decide)) rfl
  have c39 : ((A 21 != false) == (A 30 != false) && (A 30 != false) == (A 3 != true)) = false := clause3 A L 39 42 60 7 (hA 39 (by decide)) rfl
  have c40 : ((A 33 != false) == (A 30 != false) && (A 30 != false) == (A 23 != true)) = false := clause3 A L 40 66 60 47 (hA 40 (by decide)) rfl
  have c41 : ((A 24 != true) == (A 6 != false) && (A 6 != false) == (A 7 != true)) = false := clause3 A L 41 49 12 15 (hA 41 (by decide)) rfl
  have c42 : ((A 17 != true) == (A 23 != true) && (A 23 != true) == (A 29 != false)) = false := clause3 A L 42 35 47 58 (hA 42 (by decide)) rfl
  have c43 : ((A 16 != true) == (A 5 != true) && (A 5 != true) == (A 36 != false)) = false := clause3 A L 43 33 11 72 (hA 43 (by decide)) rfl
  have c44 : ((A 32 != true) == (A 12 != false) && (A 12 != false) == (A 3 != false)) = false := clause3 A L 44 65 24 6 (hA 44 (by decide)) rfl
  have c45 : ((A 32 != true) == (A 5 != false) && (A 5 != false) == (A 25 != false)) = false := clause3 A L 45 65 10 50 (hA 45 (by decide)) rfl
  have c46 : ((A 7 != true) == (A 36 != true) && (A 36 != true) == (A 25 != false)) = false := clause3 A L 46 15 73 50 (hA 46 (by decide)) rfl
  have c47 : ((A 28 != true) == (A 18 != false) && (A 18 != false) == (A 3 != false)) = false := clause3 A L 47 57 36 6 (hA 47 (by decide)) rfl
  have c48 : ((A 23 != false) == (A 22 != false) && (A 22 != false) == (A 15 != false)) = false := clause3 A L 48 46 44 30 (hA 48 (by decide)) rfl
  have c49 : ((A 11 != true) == (A 25 != true) && (A 25 != true) == (A 32 != true)) = false := clause3 A L 49 23 51 65 (hA 49 (by decide)) rfl
  have c50 : ((A 9 != true) == (A 24 != false) && (A 24 != false) == (A 17 != false)) = false := clause3 A L 50 19 48 34 (hA 50 (by decide)) rfl
  have c51 : ((A 28 != true) == (A 24 != true) && (A 24 != true) == (A 15 != false)) = false := clause3 A L 51 57 49 30 (hA 51 (by decide)) rfl
  have c52 : ((A 6 != false) == (A 17 != false) && (A 17 != false) == (A 26 != true)) = false := clause3 A L 52 12 34 53 (hA 52 (by decide)) rfl
  clear hA
  generalize A 0 = x0 at *
  generalize A 1 = x1 at *
  generalize A 2 = x2 at *
  generalize A 3 = x3 at *
  generalize A 4 = x4 at *
  generalize A 5 = x5 at *
  generalize A 6 = x6 at *
  generalize A 7 = x7 at *
  generalize A 8 = x8 at *
  generalize A 9 = x9 at *
  generalize A 10 = x10 at *
  generalize A 11 = x11 at *
  generalize A 12 = x12 at *
  generalize A 13 = x13 at *
  generalize A 14 = x14 at *
  generalize A 15 = x15 at *
  generalize A 16 = x16 at *
  generalize A 17 = x17 at *
  generalize A 18 = x18 at *
  generalize A 19 = x19 at *
  generalize A 20 = x20 at *
  generalize A 21 = x21 at *
  generalize A 22 = x22 at *
  generalize A 23 = x23 at *
  generalize A 24 = x24 at *
  generalize A 25 = x25 at *
  generalize A 26 = x26 at *
  generalize A 27 = x27 at *
  generalize A 28 = x28 at *
  generalize A 29 = x29 at *
  generalize A 30 = x30 at *
  generalize A 31 = x31 at *
  generalize A 32 = x32 at *
  generalize A 33 = x33 at *
  generalize A 34 = x34 at *
  generalize A 35 = x35 at *
  generalize A 36 = x36 at *
  cases x2
  try simp at *
  cases x6
  try simp at *
  cases x27
  try simp at *
  cases x20
  try simp at *
  cases x7
  try simp at *
  cases x28
  try simp at *
  cases x9
  try simp at *
  cases x8
  try simp at *
  cases x23
  try simp at *
  cases x17
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x26
  try simp at *
  cases x5
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x36
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x30
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x17
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x36
  try simp at *
  cases x30
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x26
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  cases x32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x17
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x33
  try simp at *
  cases x26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x36
  try simp at *
  cases x30
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x24
  try simp at *
  cases x18
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x35
  try simp at *
  cases x9
  try simp at *
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x12
  try simp at *
  cases x9
  try simp at *
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x23
  try simp at *
  cases x9
  try simp at *
  cases x8
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x17
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x9
  try simp at *
  cases x8
  try simp at *
  cases x23
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x17
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x26
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x30
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x3
  try simp at *
  cases x4
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x17
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x5
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x32
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x23
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x36
  try simp at *
  cases x30
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x7
  try simp at *
  try simp at *
  cases x23
  try simp at *
  cases x9
  try simp at *
  cases x17
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x8
  try simp at *
  cases x24
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x30
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x13
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x32
  try simp at *
  cases x31
  try simp at *
  cases x8
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x4
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x13
  try simp at *
  cases x12
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x13
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x33
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x5
  try simp at *
  cases x36
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x32
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x13
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x33
  try simp at *
  cases x3
  try simp at *
  cases x4
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x22
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x13
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x22
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x13
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x33
  try simp at *
  cases x3
  try simp at *
  cases x4
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x1
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x9
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x17
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x29
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x13
  try simp at *
  cases x14
  try simp at *
  cases x12
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x36
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x32
  try simp at *
  cases x15
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x22
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x30
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x20
  try simp at *
  cases x0
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x27
  try simp at *
  cases x33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x21
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x6
  try simp at *
  cases x7
  try simp at *
  cases x23
  try simp at *
  cases x9
  try simp at *
  cases x8
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x28
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x26
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x3
  try simp at *
  cases x20
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x31
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x34
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x27
  try simp at *
  try simp at *
  cases x33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x18
  try simp at *
  cases x20
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x9
  try simp at *
  cases x8
  try simp at *
  cases x31
  try simp at *
  cases x17
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x26
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  cases x28
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x35
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x0
  try simp at *
  cases x20
  try simp at *
  cases x29
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x4
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x4
  try simp at *
  cases x12
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x34
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x4
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x4
  try simp at *
  cases x12
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x34
  try simp at *
  cases x18
  try simp at *
  cases x20
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x22
  try simp at *
  cases x28
  try simp at *
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x34
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x34
  try simp at *
  cases x35
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x3
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x1
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x15
  try simp at *
  cases x24
  try simp at *
  cases x18
  try simp at *
  cases x28
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x3
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x12
  try simp at *
  cases x35
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x26
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  cases x10
  try simp at *
  try simp at *
  cases x11
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x20
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x12
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x34
  try simp at *
  cases x15
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x18
  try simp at *
  cases x14
  try simp at *
  try simp at *
  cases x13
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x19
  try simp at *
  try simp at *
  cases x30
  try simp at *
  cases x12
  try simp at *
  cases x35
  try simp at *
  cases x3
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x12
  try simp at *
  cases x35
  try simp at *
  cases x5
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x13
  try simp at *
  cases x14
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x27
  try simp at *
  try simp at *
  cases x20
  try simp at *
  try simp at *
  cases x7
  try simp at *
  cases x28
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x9
  try simp at *
  cases x17
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x18
  try simp at *
  cases x34
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x13
  try simp at *
  cases x14
  try simp at *
  cases x8
  try simp at *
  cases x31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x12
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x4
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x35
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x13
  try simp at *
  cases x14
  try simp at *
  cases x18
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x28
  try simp at *
  cases x29
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  cases x23
  try simp at *
  try simp at *
  cases x9
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x12
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x17
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x13
  try simp at *
  cases x3
  try simp at *
  cases x15
  try simp at *
  cases x14
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x9
  try simp at *
  cases x23
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x23
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x5
  try simp at *
  cases x4
  try simp at *
  cases x17
  try simp at *
  try simp at *
  cases x9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x9
  try simp at *
  cases x31
  try simp at *
  cases x8
  try simp at *
  cases x14
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x9
  try simp at *
  cases x23
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x33
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x24
  try simp at *
  cases x15
  try simp at *
  try simp at *
  cases x31
  try simp at *
  cases x8
  try simp at *
  cases x33
  try simp at *
  try simp at *
  cases x26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x8
  try simp at *
  try simp at *
  cases x23
  try simp at *
  cases x16
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x0
  try simp at *
  try simp at *
  cases x1
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x22
  try simp at *
  cases x12
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x29
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x33
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x25
  try simp at *
  try simp at *
  cases x10
  try simp at *
  cases x11
  try simp at *
  try simp at *
  cases x32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x17
  try simp at *
  cases x5
  try simp at *
  try simp at *
  cases x24
  try simp at *
  try simp at *
  cases x15
  try simp at *
  try simp at *
  try simp at *
  cases x16
  try simp at *
  cases x29
  try simp at *
  try simp at *
  cases x21
  try simp at *
  cases x22
  try simp at *
  try simp at *
  cases x15
  try simp at *
  cases x31
  try simp at *
  try simp at *
  cases x14
  try simp at *
  cases x18
  try simp at *
  try simp at *
  cases x19
  try simp at *
  cases x24
  try simp at *
  cases x34
  try simp at *
  try simp at *
  cases x26
  try simp at *
  try simp at *
  cases x5
  try simp at *
  cases x32
  try simp at *
  cases x3
  try simp at *
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x36
  try simp at *
  cases x35
  try simp at *
  try simp at *
  cases x12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  cases x1
  try simp at *
  try simp at *
  cases x0
  try simp at *
  cases x4
  try simp at *
  cases x3
  try simp at *
  cases x12
  try simp at *
  cases x33
  try simp at *
  cases x35
  try simp at *
  cases x30
  try simp at *
  try simp at *
  cases x36
  try simp at *
  try simp at *
  cases x32
  try simp at *
  cases x25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *

end PEqualNP.Outside.L_lib_26021_aux

theorem PEqualNP.Outside.L_lib_26021 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    bad Cl
  ) := by
  intro Cl hCl
  subst hCl
  exact PEqualNP.Outside.L_lib_26021_aux.main_aux
