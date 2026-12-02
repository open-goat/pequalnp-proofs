import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7334_aux

def P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4

def mom2 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 2 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 => x j) else (0 : ZMod 2)

def mom3 (y : ZMod 2) (S : Finset (Fin 5)) : (Fin 5 → ZMod 2) → ZMod 3 :=
  fun x => if P5 x = y then Finset.prod S (fun j : Fin 5 =>
    if x j = (1 : ZMod 2) then (1 : ZMod 3) else (0 : ZMod 3)) else (0 : ZMod 3)

theorem finrank_of_dual {K : Type*} [Field K] {X : Type*} {r : ℕ}
    (G : Set (X → K)) (u : Fin r → X → K) (p : Fin r → X) (B : Fin r → Fin r → K)
    (hu : ∀ i, u i ∈ G)
    (hG : ∀ v ∈ G, v ∈ Submodule.span K (Set.range u))
    (hB : ∀ i j, ∑ k, B j k * u i (p k) = if i = j then 1 else 0) :
    Module.finrank K (Submodule.span K G) = r := by
  have hspan : Submodule.span K G = Submodule.span K (Set.range u) := by
    apply le_antisymm
    · exact Submodule.span_le.mpr hG
    · exact Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (hu i))
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : ∀ x, ∑ i, g i * u i x = 0 := fun x => by
      have := congrFun hg x
      simpa [Finset.sum_apply] using this
    calc g j = ∑ i, g i * (if i = j then 1 else 0) := by simp
      _ = ∑ i, g i * ∑ k, B j k * u i (p k) := by simp only [hB]
      _ = ∑ k, B j k * ∑ i, g i * u i (p k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
      _ = 0 := by simp [h1]
  rw [hspan, finrank_span_eq_card hli]
  simp

theorem mem_of_coeffs {K : Type*} [Field K] {X : Type*} {r : ℕ}
    (u : Fin r → X → K) (v : X → K) (a : Fin r → K)
    (h : ∀ x, v x = ∑ i, a i * u i x) : v ∈ Submodule.span K (Set.range u) := by
  have hv : v = ∑ i, a i • u i := by
    funext x
    simp [Finset.sum_apply, h x]
  rw [hv]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

def pts3_0 : Fin 16 → Fin 5 → ZMod 2 := ![![0, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 1, 0, 1, 0], ![1, 0, 1, 1, 0], ![0, 1, 1, 1, 0], ![0, 0, 0, 0, 1], ![1, 1, 0, 0, 1], ![1, 0, 1, 0, 1], ![0, 1, 1, 0, 1], ![1, 0, 0, 1, 1], ![0, 1, 0, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 1, 1, 1]]
def B3_0 : Fin 16 → Fin 16 → ZMod 3 := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 1, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2], ![2, 0, 1, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2], ![2, 1, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2], ![1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2], ![2, 1, 1, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 1, 1, 2, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], ![1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2], ![2, 1, 2, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0], ![2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0], ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]]
def pts3_1 : Fin 16 → Fin 5 → ZMod 2 := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0], ![1, 1, 1, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![1, 1, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1], ![0, 1, 1, 1, 1]]
def B3_1 : Fin 16 → Fin 16 → ZMod 3 := ![![0, 0, 0, 1, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2], ![1, 0, 0, 2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1], ![0, 0, 1, 2, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 0, 0, 0, 0, 2, 2, 2, 1, 0, 0, 0, 0], ![2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1], ![2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1], ![1, 2, 2, 1, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 2, 1, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], ![1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2], ![2, 1, 2, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0], ![2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0], ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]]
def pts2_0 : Fin 13 → Fin 5 → ZMod 2 := ![![0, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 1, 0, 1, 0], ![1, 0, 1, 1, 0], ![0, 0, 0, 0, 1], ![1, 1, 0, 0, 1], ![1, 0, 1, 0, 1], ![1, 0, 0, 1, 1], ![0, 1, 0, 1, 1], ![0, 0, 1, 1, 1]]
def B2_0 : Fin 13 → Fin 13 → ZMod 2 := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0], ![1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]]
def pts2_1 : Fin 13 → Fin 5 → ZMod 2 := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 1, 1]]
def B2_1 : Fin 13 → Fin 13 → ZMod 2 := ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0], ![1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]]

def S16 : Fin 16 → Finset (Fin 5) :=
  ![∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4},
    {2, 3}, {2, 4}, {3, 4}]

def S13 : Fin 13 → Finset (Fin 5) :=
  ![∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}]

theorem S16_card : ∀ i, (S16 i).card ≤ 2 := by decide

theorem S13_card : ∀ i, (S13 i).card ≤ 2 := by decide

theorem S16_cover : ∀ S : Finset (Fin 5), S.card ≤ 2 → ∃ i, S16 i = S := by decide

theorem S13_cover : ∀ S : Finset (Fin 5), S.card ≤ 2 →
    (∃ i, S13 i = S) ∨ S = {3, 4} ∨ S = {2, 3} ∨ S = {2, 4} := by decide

set_option maxRecDepth 100000 in
theorem dual3_0 : ∀ i j, ∑ k, B3_0 j k * mom3 0 (S16 i) (pts3_0 k) = if i = j then 1 else 0 := by
  decide

set_option maxRecDepth 100000 in
theorem dual3_1 : ∀ i j, ∑ k, B3_1 j k * mom3 1 (S16 i) (pts3_1 k) = if i = j then 1 else 0 := by
  decide

set_option maxRecDepth 100000 in
theorem dual2_0 : ∀ i j, ∑ k, B2_0 j k * mom2 0 (S13 i) (pts2_0 k) = if i = j then 1 else 0 := by
  decide

set_option maxRecDepth 100000 in
theorem dual2_1 : ∀ i j, ∑ k, B2_1 j k * mom2 1 (S13 i) (pts2_1 k) = if i = j then 1 else 0 := by
  decide

def a34 (y : ZMod 2) : Fin 13 → ZMod 2 := ![y, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def a23 (y : ZMod 2) : Fin 13 → ZMod 2 := ![y, 1, 1, 1, y, 0, 0, 0, 1, 0, 0, 1, 0]
def a24 (y : ZMod 2) : Fin 13 → ZMod 2 := ![y, 1, 1, 1, 0, y, 0, 0, 0, 1, 0, 0, 1]

set_option maxRecDepth 100000 in
theorem rel34 : ∀ y x, mom2 y {3, 4} x = ∑ i, a34 y i * mom2 y (S13 i) x := by decide

set_option maxRecDepth 100000 in
theorem rel23 : ∀ y x, mom2 y {2, 3} x = ∑ i, a23 y i * mom2 y (S13 i) x := by decide

set_option maxRecDepth 100000 in
theorem rel24 : ∀ y x, mom2 y {2, 4} x = ∑ i, a24 y i * mom2 y (S13 i) x := by decide

theorem rank3 (y : ZMod 2) : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
    {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}) = 16 := by
  have key : ∀ (p : Fin 16 → Fin 5 → ZMod 2) (B : Fin 16 → Fin 16 → ZMod 3),
      (∀ i j, ∑ k, B j k * mom3 y (S16 i) (p k) = if i = j then 1 else 0) →
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
        {v : (Fin 5 → ZMod 2) → ZMod 3 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom3 y S}) = 16 := by
    intro p B hB
    refine finrank_of_dual _ (fun i => mom3 y (S16 i)) p B ?_ ?_ hB
    · intro i
      exact ⟨S16 i, S16_card i, rfl⟩
    · rintro v ⟨S, hS, rfl⟩
      obtain ⟨i, hi⟩ := S16_cover S hS
      exact Submodule.subset_span ⟨i, by simp only [hi]⟩
  fin_cases y
  · exact key pts3_0 B3_0 dual3_0
  · exact key pts3_1 B3_1 dual3_1

theorem rank2 (y : ZMod 2) : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}) = 13 := by
  have key : ∀ (p : Fin 13 → Fin 5 → ZMod 2) (B : Fin 13 → Fin 13 → ZMod 2),
      (∀ i j, ∑ k, B j k * mom2 y (S13 i) (p k) = if i = j then 1 else 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {v : (Fin 5 → ZMod 2) → ZMod 2 | ∃ S : Finset (Fin 5), S.card ≤ 2 ∧ v = mom2 y S}) = 13 := by
    intro p B hB
    refine finrank_of_dual _ (fun i => mom2 y (S13 i)) p B ?_ ?_ hB
    · intro i
      exact ⟨S13 i, S13_card i, rfl⟩
    · rintro v ⟨S, hS, rfl⟩
      rcases S13_cover S hS with ⟨i, hi⟩ | h | h | h
      · exact Submodule.subset_span ⟨i, by simp only [hi]⟩
      · subst h; exact mem_of_coeffs _ _ (a34 y) (rel34 y)
      · subst h; exact mem_of_coeffs _ _ (a23 y) (rel23 y)
      · subst h; exact mem_of_coeffs _ _ (a24 y) (rel24 y)
  fin_cases y
  · exact key pts2_0 B2_0 dual2_0
  · exact key pts2_1 B2_1 dual2_1

def w0 (x : Fin 5 → ZMod 2) : ℤ := if x = ![0, 0, 0, 0, 0] then 1 else 0

def w1 (x : Fin 5 → ZMod 2) : ℤ :=
  if x = ![1, 0, 0, 1, 0] then 1 else if x = ![0, 1, 0, 0, 1] then 1
  else if x = ![1, 1, 0, 1, 1] then -1 else 0

set_option maxRecDepth 100000 in
theorem w0_ok : (∀ x : Fin 5 → ZMod 2, P5 x ≠ 0 → w0 x = 0) ∧
    (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w0 = 1 ∧
    (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
      w0 x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0) := by decide

set_option maxRecDepth 100000 in
theorem w1_ok : (∀ x : Fin 5 → ZMod 2, P5 x ≠ 1 → w1 x = 0) ∧
    (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w1 = 1 ∧
    (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
      w1 x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0) := by decide

theorem part2 : ∀ y : ZMod 2, ∃ w : (Fin 5 → ZMod 2) → ℤ,
    (∀ x : Fin 5 → ZMod 2, P5 x ≠ y → w x = 0) ∧
    (Finset.univ : Finset (Fin 5 → ZMod 2)).sum w = 1 ∧
    (∀ j : Fin 5, (Finset.univ : Finset (Fin 5 → ZMod 2)).sum (fun x : Fin 5 → ZMod 2 =>
      w x * (if x j = (1 : ZMod 2) then (1 : ℤ) else (0 : ℤ))) = 0) := by
  intro y
  fin_cases y
  · exact ⟨w0, w0_ok⟩
  · exact ⟨w1, w1_ok⟩

theorem part1 : ∃ M : Fin 3 → Fin 3 → ℤ,
    (∀ a : Fin 3, M a a = 0) ∧
    (∀ a : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun b : Fin 3 => M a b) =
      (if a = 0 then (1 : ℤ) else (0 : ℤ))) ∧
    (∀ b : Fin 3, (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => M a b) =
      (if b = 0 then (1 : ℤ) else (0 : ℤ))) :=
  ⟨![![0, 0, 1], ![1, 0, -1], ![0, 0, 0]], by decide⟩

end PEqualNP.Outside.L_lib_7334_aux

open PEqualNP.Outside.L_lib_7334_aux in
theorem PEqualNP.Outside.L_lib_7334 : let P5 (x : Fin 5 → ZMod 2) : ZMod 2 := x 0 + x 1 + x 2 + x 3 * x 4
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
(∀ y : ZMod 2, Module.finrank (ZMod 2) (span2 y) = 13 ∧ Module.finrank (ZMod 3) (span3 y) = 16) := by
  intro P5 mom2 mom3 span2 span3
  exact ⟨part1, part2, fun y => ⟨rank2 y, rank3 y⟩⟩
