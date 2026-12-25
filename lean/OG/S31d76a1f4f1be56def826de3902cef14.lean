import Mathlib.Data.Nat.Log
import PEqualNP.Proof.Frege

open PEqualNP.ProofComplexity.Frege

namespace OG.S31d76a1f4f1be56def826de3902cef14

variable {V : Type}

noncomputable def depth : Formula V → ℕ :=
  Formula.rec (motive := fun _ => ℕ) (fun _ => 0) 0 0 (fun _ d => d + 1)
    (fun _ _ d e => max d e + 1) (fun _ _ d e => max d e + 1)
    (fun _ _ d e => max d e + 1)

lemma depth_lt_size (A : Formula V) : depth A < A.size := by
  induction A <;> simp only [depth, Formula.size] at * <;> omega

-- D is a subtree. T and F are the two formulas obtained by replacing
-- its chosen occurrence with a constant. Each replacement costs one symbol.
def Cut (k : ℕ) (A : Formula V) : Prop :=
  ∃ D T F : Formula V, k < D.size ∧ D.size ≤ 2 * k + 1 ∧
    T.size + D.size = A.size + 1 ∧ F.size + D.size = A.size + 1 ∧
    ∀ a : V → Bool, A.eval a = if D.eval a then T.eval a else F.eval a

lemma cut_root {k : ℕ} {A : Formula V} (lo : k < A.size) (hi : A.size ≤ 2 * k + 1) :
    Cut k A := by
  refine ⟨A, .top, .bot, lo, hi, ?_, ?_, ?_⟩
  · simp [Formula.size, Nat.add_comm]
  · simp [Formula.size, Nat.add_comm]
  · intro a
    cases A.eval a <;> rfl

-- Carry a cut through a parent with one child fixed.
lemma lift_cut {k : ℕ} {A : Formula V} (h : Cut k A)
    (f : Formula V → Formula V) (s : ℕ) (g : (V → Bool) → Bool → Bool)
    (hs : ∀ X, (f X).size = X.size + s)
    (he : ∀ a X, (f X).eval a = g a (X.eval a)) : Cut k (f A) := by
  obtain ⟨D, T, F, lo, hi, ht, hf, heval⟩ := h
  refine ⟨D, f T, f F, lo, hi, ?_, ?_, ?_⟩
  · rw [hs, hs]
    omega
  · rw [hs, hs]
    omega
  · intro a
    rw [he, heval, he, he]
    split <;> rfl

lemma cut_binary {k : ℕ} {A B : Formula V}
    (ha : k < A.size → Cut k A) (hb : k < B.size → Cut k B)
    (f : Formula V → Formula V → Formula V) (g : Bool → Bool → Bool)
    (hs : ∀ X Y, (f X Y).size = X.size + Y.size + 1)
    (he : ∀ a X Y, (f X Y).eval a = g (X.eval a) (Y.eval a))
    (h : k < (f A B).size) : Cut k (f A B) := by
  by_cases left : k < A.size
  · exact lift_cut (ha left) (fun X => f X B) (B.size + 1)
      (fun a x => g x (B.eval a)) (by intro X; rw [hs]; omega)
      (fun a X => he a X B)
  by_cases right : k < B.size
  · exact lift_cut (hb right) (f A) (A.size + 1)
      (fun a y => g (A.eval a) y) (by intro Y; rw [hs]; omega)
      (fun a Y => he a A Y)
  exact cut_root h (by rw [hs]; omega)

lemma find_cut (k : ℕ) (A : Formula V) (h : k < A.size) : Cut k A := by
  induction A with
  | var _ | bot | top => exact cut_root h (by simp [Formula.size])
  | not A ih =>
    by_cases inner : k < A.size
    · exact lift_cut (ih inner) Formula.not 1 (fun _ x => !x)
        (fun _ => rfl) (fun _ _ => rfl)
    exact cut_root h (by rw [Formula.size]; omega)
  | and A B ih jh =>
    exact cut_binary ih jh Formula.and (fun x y => x && y)
      (fun _ _ => rfl) (fun _ _ _ => rfl) h
  | or A B ih jh =>
    exact cut_binary ih jh Formula.or (fun x y => x || y)
      (fun _ _ => rfl) (fun _ _ _ => rfl) h
  | imp A B ih jh =>
    exact cut_binary ih jh Formula.imp (fun x y => !x || y)
      (fun _ _ => rfl) (fun _ _ _ => rfl) h

-- The size budget counts symbols beyond the first one.
def Balanced (V : Type) (m d : ℕ) : Prop :=
  ∀ A : Formula V, A.size ≤ m + 1 →
    ∃ B : Formula V, (∀ a : V → Bool, B.eval a = A.eval a) ∧ depth B ≤ d

-- An implication gives a two-level selector without an extra negation level.
lemma grow {m d k : ℕ} (h : Balanced V m d) (hk : 2 * k ≤ m) :
    Balanced V (m + k) (d + 2) := by
  intro A ha
  by_cases small : A.size ≤ m + 1
  · obtain ⟨B, he, hb⟩ := h A small
    exact ⟨B, he, by omega⟩
  obtain ⟨D, T, F, lo, hi, ht, hf, heval⟩ := find_cut k A (by omega)
  obtain ⟨P, ep, dp⟩ := h D (by omega)
  obtain ⟨X, ex, dx⟩ := h T (by omega)
  obtain ⟨Y, ey, dy⟩ := h F (by omega)
  refine ⟨.and (.imp P X) (.or P Y), ?_, ?_⟩
  · intro a
    simp only [Formula.eval, ep, ex, ey, heval]
    cases D.eval a <;> simp
  · change max (max (depth P) (depth X) + 1) (max (depth P) (depth Y) + 1) + 1 ≤ d + 2
    omega

-- Two applications with the same k grow the size budget from 2k to 3k
-- and then 4k. Thus each doubling costs at most four levels.
lemma levels (V : Type) (n : ℕ) : Balanced V (2 ^ (n + 2)) (4 * (n + 1)) := by
  induction n with
  | zero =>
    intro A ha
    refine ⟨A, fun _ => rfl, ?_⟩
    have := depth_lt_size A
    omega
  | succ n ih =>
    rw [Nat.pow_succ 2 (n + 1)] at ih
    have h₁ := grow (k := 2 ^ (n + 1)) ih (by omega)
    have h₂ := grow (k := 2 ^ (n + 1)) h₁ (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    convert h₂ using 1
    omega

-- A binary tree of bounded depth also gives a polynomial size bound.
lemma two_children {x y d e : ℕ} (hx : x + 1 ≤ 2 ^ (d + 1))
    (hy : y + 1 ≤ 2 ^ (e + 1)) :
    x + y + 1 + 1 ≤ 2 ^ (max d e + 1 + 1) := by
  have h₁ : x + 1 ≤ 2 ^ (max d e + 1) :=
    hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : y + 1 ≤ 2 ^ (max d e + 1) :=
    hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.pow_succ]
  omega

lemma size_of_depth (B : Formula V) : B.size + 1 ≤ 2 ^ (depth B + 1) := by
  induction B with
  | var _ | bot | top => exact Nat.le_refl 2
  | not A ih =>
    change A.size + 1 + 1 ≤ 2 ^ (depth A + 1 + 1)
    rw [Nat.pow_succ]
    omega
  | and A B ih jh | or A B ih jh | imp A B ih jh => exact two_children ih jh

lemma logarithmic (A : Formula V) :
    ∃ B : Formula V, (∀ a : V → Bool, B.eval a = A.eval a) ∧
      depth B ≤ 4 * Nat.log 2 A.size ∧ B.size < 2 * A.size ^ 4 := by
  have ha := depth_lt_size A
  have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.size
  have h : ∃ B : Formula V, (∀ a : V → Bool, B.eval a = A.eval a) ∧
      depth B ≤ 4 * Nat.log 2 A.size := by
    cases hn : Nat.log 2 A.size with
    | zero =>
      rw [hn] at hs
      exact ⟨A, fun _ => rfl, by omega⟩
    | succ n =>
      rw [hn] at hs
      exact levels V n A (Nat.le_trans hs.le (Nat.le_succ _))
  obtain ⟨B, he, hd⟩ := h
  refine ⟨B, he, hd, ?_⟩
  have hp := Nat.pow_le_pow_right (by decide : 2 > 0) hd
  rw [Nat.mul_comm 4, Nat.pow_mul] at hp
  have hb := hp.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : A.size ≠ 0)) 4)
  have ht := size_of_depth B
  rw [Nat.pow_succ] at ht
  omega

end OG.S31d76a1f4f1be56def826de3902cef14

theorem OG.S31d76a1f4f1be56def826de3902cef14 :
    ∃ c : ℕ, ∀ (V : Type) (A : PEqualNP.ProofComplexity.Frege.Formula V),
    ∃ B : PEqualNP.ProofComplexity.Frege.Formula V, (∀ a : V → Bool, B.eval a = A.eval a) ∧
    (PEqualNP.ProofComplexity.Frege.Formula.rec (motive := fun _ => ℕ)
      (fun _ => 0) 0 0 (fun _ d => d + 1) (fun _ _ d e => max d e + 1)
      (fun _ _ d e => max d e + 1) (fun _ _ d e => max d e + 1) B) ≤ c * (Nat.log 2 A.size + 1) := by
  refine ⟨4, ?_⟩
  intro V A
  obtain ⟨B, he, hd, _⟩ := OG.S31d76a1f4f1be56def826de3902cef14.logarithmic A
  refine ⟨B, he, ?_⟩
  exact hd.trans (by omega)
