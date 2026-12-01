import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_5263

def bit4 (v : Bool) : ZMod 4 := if v then 1 else 0

def sample (flag : Bool) : Finset (Fin 6 → Bool) :=
  (Finset.univ.filter (fun p =>
    (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat))).filter
    (fun p => (p 1 == p 2) == flag)

def affine (a : Fin 6 → ZMod 4) (b : ZMod 4) (p : Fin 6 → Bool) : ZMod 4 :=
  b + ∑ k, a k * bit4 (p k)

def first (flag : Bool) : Fin 6 → ZMod 4 :=
  if flag then ![0, 1, 1, 0, 1, 1] else ![0, 0, 0, 1, 2, 1]

def second (flag : Bool) : Fin 6 → ZMod 4 :=
  if flag then ![1, 0, 0, 0, 0, 1] else ![0, 1, 1, 0, 0, 0]

theorem mem_sample (flag : Bool) (p : Fin 6 → Bool) :
    p ∈ sample flag ↔
      affine (first flag) (if flag then 0 else 2) p = 0 ∧
      affine (second flag) 3 p = 0 := by
  have hp : p = ![p 0, p 1, p 2, p 3, p 4, p 5] := by
    funext k
    fin_cases k <;> rfl
  suffices h : ∀ a b c d e f : Bool,
      ![a, b, c, d, e, f] ∈ sample flag ↔
        affine (first flag) (if flag then 0 else 2) ![a, b, c, d, e, f] = 0 ∧
        affine (second flag) 3 ![a, b, c, d, e, f] = 0 by
    rw [hp]
    exact h (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
  intro a b c d e f
  simp only [sample, Finset.mem_filter, Finset.mem_univ, true_and]
  cases flag <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem affine_combination (S : Finset (Fin 6 → Bool)) (x : Fin 6 → Bool)
    (c : (Fin 6 → Bool) → ZMod 4) (a : Fin 6 → ZMod 4) (b : ZMod 4)
    (h₁ : ∑ p ∈ S, c p = 1)
    (h₂ : ∀ k, ∑ p ∈ S, c p * bit4 (p k) = bit4 (x k)) :
    ∑ p ∈ S, c p * affine a b p = affine a b x := by
  simp only [affine, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, h₁, one_mul, Finset.sum_comm]
  simp_rw [mul_left_comm (c _) (a _), ← Finset.mul_sum, h₂]

end PEqualNP.Outside.L_lib_5263

theorem PEqualNP.Outside.L_lib_5263 : (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  refine ⟨1, 2, by decide, ?_⟩
  intro flag
  dsimp only
  intro x
  change x ∈ L_lib_5263.sample flag ↔
    ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ L_lib_5263.sample flag, c p) = 1 ∧
      ∀ k : Fin 6, (∑ p ∈ L_lib_5263.sample flag, c p * L_lib_5263.bit4 (p k)) = L_lib_5263.bit4 (x k)
  constructor
  · intro hx
    classical
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [hx]
    · intro k
      simp only [ite_mul, one_mul, zero_mul]
      simp [hx]
  · rintro ⟨c, h₁, h₂⟩
    have vanishes (a : Fin 6 → ZMod 4) (b : ZMod 4)
        (h : ∀ p ∈ L_lib_5263.sample flag, L_lib_5263.affine a b p = 0) : L_lib_5263.affine a b x = 0 := by
      rw [← L_lib_5263.affine_combination (L_lib_5263.sample flag) x c a b h₁ h₂]
      exact Finset.sum_eq_zero fun p hp => by rw [h p hp, mul_zero]
    exact (L_lib_5263.mem_sample flag x).2
      ⟨vanishes _ _ fun p hp => ((L_lib_5263.mem_sample flag p).1 hp).1,
       vanishes _ _ fun p hp => ((L_lib_5263.mem_sample flag p).1 hp).2⟩
