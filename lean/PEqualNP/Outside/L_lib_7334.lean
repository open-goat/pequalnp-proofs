import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7334_aux

theorem rankCertificate {K A X : Type} [Field K] {n : Nat}
    (f : A → X → K) (good : A → Prop) (basisIndex : Fin n → A)
    (point : Fin n → X) (dual : Fin n → Fin n → K) (coeff : A → Fin n → K)
    (valid : ∀ i, good (basisIndex i))
    (pairing : ∀ i j, ∑ k, dual i k * f (basisIndex j) (point k) = if i = j then 1 else 0)
    (cover : ∀ a, good a → (∃ i, a = basisIndex i) ∨
      ∀ x, f a x = ∑ i, coeff a i * f (basisIndex i) x) :
    Module.finrank K (Submodule.span K {v | ∃ a, good a ∧ v = f a}) = n := by
  classical
  let U := Submodule.span K (Set.range (fun i => f (basisIndex i)))
  have memU (i : Fin n) : f (basisIndex i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have eqU : Submodule.span K {v | ∃ a, good a ∧ v = f a} = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      rcases cover a ha with ⟨i, rfl⟩ | hex
      · exact memU i
      · have heq : f a = ∑ i, coeff a i • f (basisIndex i) := by
          funext x
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hex x
        rw [heq]
        exact U.sum_mem fun i _ => U.smul_mem _ (memU i)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨basisIndex i, valid i, rfl⟩
  have li : LinearIndependent K (fun i => f (basisIndex i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hz (k : Fin n) : ∑ j, g j * f (basisIndex j) (point k) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg (point k)
    calc
      g i = ∑ j, g j * (if i = j then 1 else 0) := by simp [mul_ite]
      _ = ∑ j, g j * (∑ k, dual i k * f (basisIndex j) (point k)) := by simp_rw [pairing]
      _ = ∑ k, dual i k * (∑ j, g j * f (basisIndex j) (point k)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by simp [hz]
  rw [eqU]
  simpa [U] using finrank_span_eq_card li

def subsetOfMask (m : Nat) : Finset (Fin 5) :=
  Finset.univ.filter fun j => m.testBit j.val

def pointOfMask (m : Nat) (j : Fin 5) : ZMod 2 :=
  if m.testBit j.val then 1 else 0

def parity (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4

def feature2 (y : ZMod 2) (S : Finset (Fin 5)) (x : Fin 5 → ZMod 2) : ZMod 2 :=
  if parity x = y then ∏ j ∈ S, x j else 0

def feature3 (y : ZMod 2) (S : Finset (Fin 5)) (x : Fin 5 → ZMod 2) : ZMod 3 :=
  if parity x = y then ∏ j ∈ S, (if x j = 1 then 1 else 0) else 0

def p2y0Basis (i : Fin 13) : Finset (Fin 5) :=
  subsetOfMask ((![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 16, 17, 18] : Fin 13 → Nat) i)

def p2y0Point (i : Fin 13) : Fin 5 → ZMod 2 :=
  pointOfMask ((![0, 3, 5, 6, 25, 26, 28, 14, 11, 8, 21, 22, 19] : Fin 13 → Nat) i)

def p2y0Dual (i k : Fin 13) : ZMod 2 :=
  (((![1, 1950, 2209, 3900, 7758, 6613, 5862, 513, 394, 649, 7182, 6154, 5126] : Fin 13 → Nat) i / 2 ^ k.val : Nat) : ZMod 2)

def p2y0Coeff (S : Finset (Fin 5)) (i : Fin 13) : ZMod 2 :=
  (((if S = subsetOfMask 12 then 790 else if S = subsetOfMask 20 then 6166 else if S = subsetOfMask 24 then 22 else 0 : Nat) / 2 ^ i.val : Nat) : ZMod 2)

set_option maxHeartbeats 1500000 in
theorem p2y0Rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    {v | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = feature2 0 S}) = 13 := by
  apply rankCertificate (feature2 0) (fun S => S.card ≤ 2) p2y0Basis p2y0Point p2y0Dual p2y0Coeff
  · decide +kernel
  · decide +kernel
  · decide +kernel

def p2y1Basis (i : Fin 13) : Finset (Fin 5) :=
  subsetOfMask ((![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 16, 17, 18] : Fin 13 → Nat) i)

def p2y1Point (i : Fin 13) : Fin 5 → ZMod 2 :=
  pointOfMask ((![1, 2, 4, 7, 24, 27, 29, 15, 10, 9, 20, 23, 18] : Fin 13 → Nat) i)

def p2y1Dual (i k : Fin 13) : ZMod 2 :=
  (((![1951, 1950, 1949, 3900, 1947, 6613, 5862, 907, 394, 649, 1028, 6154, 5126] : Fin 13 → Nat) i / 2 ^ k.val : Nat) : ZMod 2)

def p2y1Coeff (S : Finset (Fin 5)) (i : Fin 13) : ZMod 2 :=
  (((if S = subsetOfMask 12 then 919 else if S = subsetOfMask 20 then 7191 else if S = subsetOfMask 24 then 23 else 0 : Nat) / 2 ^ i.val : Nat) : ZMod 2)

set_option maxHeartbeats 1500000 in
theorem p2y1Rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    {v | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = feature2 1 S}) = 13 := by
  apply rankCertificate (feature2 1) (fun S => S.card ≤ 2) p2y1Basis p2y1Point p2y1Dual p2y1Coeff
  · decide +kernel
  · decide +kernel
  · decide +kernel

def p3y0Basis (i : Fin 16) : Finset (Fin 5) :=
  subsetOfMask ((![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24] : Fin 16 → Nat) i)

def p3y0Point (i : Fin 16) : Fin 5 → ZMod 2 :=
  pointOfMask ((![0, 3, 5, 6, 25, 26, 28, 14, 11, 8, 13, 22, 19, 16, 21, 31] : Fin 16 → Nat) i)

def p3y0Dual (i k : Fin 16) : ZMod 3 :=
  (((![1, 42687839, 33362129, 38025040, 41969183, 42328564, 37665700, 19685, 153158, 96278, 148760, 1594325, 12400358, 7794518, 12046040, 28696720] : Fin 16 → Nat) i / 3 ^ k.val : Nat) : ZMod 3)

def p3y0Coeff (_S : Finset (Fin 5)) (_i : Fin 16) : ZMod 3 :=
  0

set_option maxHeartbeats 1500000 in
theorem p3y0Rank : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
    {v | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = feature3 0 S}) = 16 := by
  apply rankCertificate (feature3 0) (fun S => S.card ≤ 2) p3y0Basis p3y0Point p3y0Dual p3y0Coeff
  · decide +kernel
  · decide +kernel
  · decide +kernel

def p3y1Basis (i : Fin 16) : Finset (Fin 5) :=
  subsetOfMask ((![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24] : Fin 16 → Nat) i)

def p3y1Point (i : Fin 16) : Fin 5 → ZMod 2 :=
  pointOfMask ((![1, 2, 4, 7, 24, 27, 29, 15, 10, 9, 12, 23, 18, 17, 20, 30] : Fin 16 → Nat) i)

def p3y1Dual (i k : Fin 16) : ZMod 3 :=
  (((![42687837, 21343960, 21343962, 26545040, 21343968, 22241516, 37665700, 172840, 109402, 96278, 148760, 13994680, 8857402, 7794518, 12046040, 28696720] : Fin 16 → Nat) i / 3 ^ k.val : Nat) : ZMod 3)

def p3y1Coeff (_S : Finset (Fin 5)) (_i : Fin 16) : ZMod 3 :=
  0

set_option maxHeartbeats 1500000 in
theorem p3y1Rank : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
    {v | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = feature3 1 S}) = 16 := by
  apply rankCertificate (feature3 1) (fun S => S.card ≤ 2) p3y1Basis p3y1Point p3y1Dual p3y1Coeff
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_lib_7334_aux

open PEqualNP.Outside.L_lib_7334_aux


theorem PEqualNP.Outside.L_lib_7334 : (let P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4
let mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)
let mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)
let span2 (y : ZMod 2) : Submodule (ZMod 2) ((Fin 5 → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}
let span3 (y : ZMod 2) : Submodule (ZMod 3) ((Fin 5 → ZMod 2) → ZMod 3) :=
  Submodule.span (ZMod 3) {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}
(∃ M : Fin 3 → Fin 3 → ℤ,
  (∀ a : Fin 3, M a a = 0) ∧
  (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M a b) = (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
  (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M a b) = (if b = 0 then (1 : ℤ) else (0 : ℤ)))) ∧
(∀ y : ZMod 2, ∃ w : (Fin 5 → ZMod 2) → ℤ,
  (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w x = 0) ∧
  (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w = 1 ∧
  (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
    w x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0)) ∧
(∀ y : ZMod 2, Module.finrank (ZMod 2) (span2 y) = 13 ∧ Module.finrank (ZMod 3) (span3 y) = 16)) := by
  dsimp only
  constructor
  · exact ⟨![![0, 1, 0], ![0, 0, 0], ![1, -1, 0]], by decide⟩
  constructor
  · intro y
    have hy : y = 0 ∨ y = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y
    rcases hy with rfl | rfl
    · exact ⟨fun x => if x = pointOfMask 0 then 1 else 0, by decide +kernel⟩
    · exact ⟨fun x => if x = pointOfMask 20 ∨ x = pointOfMask 10 then 1 else if x = pointOfMask 30 then -1 else 0, by decide +kernel⟩
  · intro y
    have hy : y = 0 ∨ y = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y
    rcases hy with rfl | rfl
    · exact ⟨p2y0Rank, p3y0Rank⟩
    · exact ⟨p2y1Rank, p3y1Rank⟩
