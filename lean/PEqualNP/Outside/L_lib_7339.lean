import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_7339

abbrev Color := ZMod 3

noncomputable abbrev character : AddChar Color ℂ := ZMod.stdAddChar

theorem orthogonal (d : Color) :
    (∑ t : Color, character (t * d)) = if d = 0 then 3 else 0 := by
  by_cases hd : d = 0
  · subst d
    simp [ZMod.card]
  · rw [ite_eq_right hd]
    simpa [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 hd)

def edgeWeight (t : Color) : ℂ := if t = 0 then 2 else -1

theorem edgeTransform (d : Color) :
    (∑ t : Color, edgeWeight t * character (t * d)) = if d ≠ 0 then 3 else 0 := by
  calc
    _ = (∑ t : Color, if t = 0 then (3 : ℂ) else 0) - ∑ t : Color, character (t * d) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = 0
      · subst t
        norm_num [edgeWeight]
      · simp [edgeWeight, ht]
    _ = _ := by rw [orthogonal]; by_cases hd : d = 0 <;> simp [hd]

theorem characterSum {ι : Type} (s : Finset ι) (f : ι → Color) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

def divergence {n m : ℕ} (src dst : Fin m → Fin n) (f : Fin m → Color) (v : Fin n) : Color :=
  ∑ e : Fin m, ((if src e = v then f e else 0) - (if dst e = v then f e else 0))

theorem pairing {n m : ℕ} (src dst : Fin m → Fin n) (c : Fin n → Color) (f : Fin m → Color) :
    (∑ e, f e * (c (src e) - c (dst e))) = ∑ v, c v * divergence src dst f v := by
  classical
  simp only [divergence, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_sub, mul_ite, Finset.sum_sub_distrib, mul_comm]

theorem phase {n m : ℕ} (src dst : Fin m → Fin n) (c : Fin n → Color) (f : Fin m → Color) :
    (∏ e, character (f e * (c (src e) - c (dst e)))) =
      ∏ v, character (c v * divergence src dst f v) := by
  rw [← characterSum, ← characterSum, pairing]

theorem indicatorProduct {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (z : ℂ) :
    (∏ i, if p i then z else 0) = if ∀ i, p i then z ^ n else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem vertexTransform {n m : ℕ} (src dst : Fin m → Fin n) (f : Fin m → Color) :
    (∑ c : Fin n → Color, ∏ e, character (f e * (c (src e) - c (dst e)))) =
      if ∀ v, divergence src dst f v = 0 then 3 ^ n else 0 := by
  classical
  simp_rw [phase src dst]
  rw [← Fintype.prod_sum (fun (v : Fin n) (t : Color) => character (t * divergence src dst f v))]
  simp_rw [orthogonal]
  exact indicatorProduct _ _

theorem expandTransform {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ c : Fin n → Color, ∏ e : Fin m, ∑ t : Color, edgeWeight t * character (t * (c (src e) - c (dst e)))) =
    ∑ f : Fin m → Color, (∏ e, edgeWeight (f e)) *
      ∑ c : Fin n → Color, ∏ e, character (f e * (c (src e) - c (dst e))) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]

def supportSize {m : ℕ} (f : Fin m → Color) : ℕ := (Finset.univ.filter fun e => f e ≠ 0).card

theorem weightProduct {m : ℕ} (f : Fin m → Color) :
    (∏ e, edgeWeight (f e)) = 2 ^ (m - supportSize f) * (-1) ^ supportSize f := by
  classical
  have hc : (Finset.univ.filter fun e => f e = 0).card + supportSize f = m := by
    simpa [supportSize] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun e => f e = 0)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => f e = 0)]
  have hz : (∏ e ∈ Finset.univ.filter (fun e => f e = 0), edgeWeight (f e)) =
      2 ^ (Finset.univ.filter fun e => f e = 0).card := by
    refine (Finset.prod_congr rfl (fun e he => ?_)).trans (Finset.prod_const _)
    simp [edgeWeight, (Finset.mem_filter.mp he).2]
  have hn : (∏ e ∈ Finset.univ.filter (fun e => f e ≠ 0), edgeWeight (f e)) = (-1) ^ supportSize f := by
    refine (Finset.prod_congr rfl (fun e he => ?_)).trans (Finset.prod_const _)
    simp [edgeWeight, (Finset.mem_filter.mp he).2]
  rw [hz, hn, show (Finset.univ.filter fun e => f e = 0).card = m - supportSize f by omega]

theorem coloringCount {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ c : Fin n → Color, ∏ e : Fin m, ∑ t : Color, edgeWeight t * character (t * (c (src e) - c (dst e)))) =
      (3 : ℂ) ^ m * ((Finset.univ.filter fun c : Fin n → Color => ∀ e, c (src e) ≠ c (dst e)).card : ℂ) := by
  classical
  simp_rw [edgeTransform, sub_ne_zero, indicatorProduct]
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem flowCount {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ f : Fin m → Color, (∏ e, edgeWeight (f e)) *
      ∑ c : Fin n → Color, ∏ e, character (f e * (c (src e) - c (dst e)))) =
    (3 : ℂ) ^ n * ∑ f ∈ Finset.univ.filter (fun f : Fin m → Color => ∀ v, divergence src dst f v = 0),
      2 ^ (m - supportSize f) * (-1) ^ supportSize f := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  rw [weightProduct, vertexTransform]
  by_cases h : ∀ v, divergence src dst f v = 0 <;> simp [h, mul_comm]

end PEqualNP.Outside.L_lib_7339

open PEqualNP.Outside.L_lib_7339 in
theorem PEqualNP.Outside.L_lib_7339 : ∀ (n m : ℕ) (src dst : Fin m → Fin n),
  let colorings : Finset (Fin n → ZMod 3) :=
    (Finset.univ : Finset (Fin n → ZMod 3)).filter (fun c => ∀ e : Fin m, c (src e) ≠ c (dst e))
  let flows : Finset (Fin m → ZMod 3) :=
    (Finset.univ : Finset (Fin m → ZMod 3)).filter (fun f =>
      ∀ v : Fin n,
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (if src e = v then f e else (0 : ZMod 3)) - (if dst e = v then f e else (0 : ZMod 3))) = (0 : ZMod 3))
  let wt (f : Fin m → ZMod 3) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => f e ≠ (0 : ZMod 3))).card
  (3 : ℤ) ^ m * (colorings.card : ℤ) =
    (3 : ℤ) ^ n * Finset.sum flows (fun f => (2 : ℤ) ^ (m - wt f) * (-1 : ℤ) ^ (wt f)) := by
  intro n m src dst
  have h := (coloringCount src dst).symm.trans ((expandTransform src dst).trans (flowCount src dst))
  dsimp only [divergence, supportSize] at h
  exact_mod_cast h
