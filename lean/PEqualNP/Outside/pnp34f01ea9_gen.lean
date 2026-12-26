import Mathlib
import PEqualNP.Outside.pnp34f01ea9_run2

/- Generic branch (xi != 0 AND nu != 0) of the pnp34f01ea9 assembly.
   Shell file: contains sorry pending the four-membership construction. -/

namespace OG.Gen

open OG.Run OG.Words OG.I1 OG.Degen

/-- Extraction engine: c â  0 and c â¢ K in the span â K in the span. -/
theorem smul_mem_span_inv {K : Fin 3 → Fin 3 → ℚ} {T : Set (Fin 3 → Fin 3 → ℚ)}
    (c : ℚ) (hc : c ≠ 0) (h : c • K ∈ Submodule.span ℚ T) :
    K ∈ Submodule.span ℚ T := by
  have hK : K = (c⁻¹) • (c • K) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hK]
  exact Submodule.smul_mem _ _ h

/-- Reject-difference extraction: two reject functionals differing by
c • K (c ≠ 0) put K into the span. -/
theorem sub_extract {X Y K : Fin 3 → Fin 3 → ℚ} {T : Set (Fin 3 → Fin 3 → ℚ)}
    (c : ℚ) (hc : c ≠ 0)
    (hX : X ∈ Submodule.span ℚ T) (hY : Y ∈ Submodule.span ℚ T)
    (h : X - Y = c • K) :
    K ∈ Submodule.span ℚ T := by
  refine smul_mem_span_inv c hc ?_
  rw [← h]
  exact Submodule.sub_mem _ hX hY

/-- Quad expansion: bilinearity of the rank-1 functional in both args. -/
theorem outer_quad_diff (α β p q : Fin 3 → ℚ) :
    outerM (α + p) (β + q)
      = outerM α β + outerM p β + outerM α q + outerM p q := by
  rw [oml_add_left, oml_add_right, oml_add_right]; ring

/-- Scalar version used for letter-pair differences. -/
theorem outer_pair_diff (α β s t : Fin 3 → ℚ) (c e : ℚ) :
    outerM (α + c • s) (β + e • t) - outerM α β
      = c • outerM s β + e • outerM α t + (c * e) • outerM s t := by
  have h := outer_quad_diff α β (c • s) (e • t)
  rw [h, oml_smul_left, oml_smul_right, oml_smul_left, oml_smul_right]
  simp only [smul_smul]
  ring

/-- Single-letter difference at color 2, word [1F] vs [NF]: three-term
expansion in the A/B update directions. -/
theorem c2_single_1F (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (s0 p0 q0 r0 : Fin 3 → ℚ)
    (hA1 : A (some 1, false) = A (none, false) + outerM s0 p0)
    (hB1 : B (some 1, false) = B (none, false) + outerM q0 r0) :
    outerM (mv (A (some 1, false)) x) (mv (B (some 1, false)) y)
      - outerM (mv (A (none, false)) x) (mv (B (none, false)) y)
      = (∑ j, p0 j * x j) • outerM s0 (mv (B (none, false)) y)
        + (∑ j, r0 j * y j) • outerM (mv (A (none, false)) x) q0
        + ((∑ j, p0 j * x j) * (∑ j, r0 j * y j)) • outerM s0 q0 := by
  classical
  have eA : mv (A (some 1, false)) x
      = mv (A (none, false)) x + (∑ j, p0 j * x j) • s0 := by
    rw [hA1, mv_addM, mv_outer]
  have eB : mv (B (some 1, false)) y
      = mv (B (none, false)) y + (∑ j, r0 j * y j) • q0 := by
    rw [hB1, mv_addM, mv_outer]
  rw [eA, eB]
  rw [outer_pair_diff]

/-- Word [0F] vs [NF]: B-side identical (B_0F = B_NF), two-term A-expansion. -/
theorem c2_single_0F (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (s0 s1 p0 p1 : Fin 3 → ℚ)
    (hA0 : A (some 0, false)
      = A (none, false) + outerM s0 p0 + outerM s1 p1)
    (hB0 : B (some 0, false) = B (none, false)) :
    outerM (mv (A (some 0, false)) x) (mv (B (some 0, false)) y)
      - outerM (mv (A (none, false)) x) (mv (B (none, false)) y)
      = (∑ j, p0 j * x j) • outerM s0 (mv (B (none, false)) y)
        + (∑ j, p1 j * x j) • outerM s1 (mv (B (none, false)) y) := by
  classical
  have eA : mv (A (some 0, false)) x
      = mv (A (none, false)) x + (∑ j, p0 j * x j) • s0
        + (∑ j, p1 j * x j) • s1 := by
    rw [hA0, mv_addM, mv_addM]
    rw [mv_outer, mv_outer]
  rw [eA]
  have hBB : mv (B (some 0, false)) y = mv (B (none, false)) y := by rw [hB0]
  rw [hBB]
  rw [oml_add_left, oml_add_left]
  rw [oml_smul_left, oml_smul_left]
  ring

theorem pair_zero_of_mem_span {C M : Fin 3 → Fin 3 → ℚ}
    {S : Finset (Fin 3 → Fin 3 → ℚ)}
    (hr : ∀ r ∈ S, pair C r = 0)
    (hM : M ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    pair C M = 0 := by
  have key : Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))
      ≤ LinearMap.ker (pairL C) := by
    rw [Submodule.span_le]
    intro r hrn
    exact hr r hrn
  exact key hM

/-- Four-term kill: if each summand functional of the NT decomposition lies
in the span of reject functionals, the NT pair vanishes. -/
theorem generic_kill4 (C : Fin 3 → Fin 3 → ℚ)
    (S : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ S, pair C r = 0)
    (A_NF A_NT B_NF B_NT : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + outerM u v)
    (hB : B_NT = B_NF + outerM u' v')
    (m0 : outerM (mv A_NF x) (mv B_NF y) ∈ Submodule.span ℚ (↑S : Set _))
    (m1 : outerM (mv A_NF x) u' ∈ Submodule.span ℚ (↑S : Set _))
    (m2 : outerM u (mv B_NF y) ∈ Submodule.span ℚ (↑S : Set _))
    (m3 : outerM u u' ∈ Submodule.span ℚ (↑S : Set _)) :
    pair C (outerM (mv A_NT x) (mv B_NT y)) = 0 := by
  classical
  rw [ntF_diff A_NF A_NT B_NF B_NT u v u' v' x y hA hB]
  rw [pair_add, pair_add, pair_add]
  rw [pair_smul, pair_smul, pair_smul]
  simp only [pair_zero_of_mem_span hr m0, pair_zero_of_mem_span hr m1,
    pair_zero_of_mem_span hr m2, pair_zero_of_mem_span hr m3]
  ring

/-- Generic branch, colour 2. Shell: the four memberships are the open part. -/
theorem generic_branch
    (A B : L → Fin 3 → Fin 3 → ℚ)
    (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0
      ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hu2 : B (none, true) = B (none, false) + outerM u' v')
    (hxi : ∑ i, v i * x i ≠ 0)
    (hnu : ∑ i, v' i * y i ≠ 0) : False := by
  classical
  -- the NT-word functional is nonzero
  have hNTscore : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
      * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
    (H [NT]).mpr (nt_acc 2)
  have hsp := score_pair P Q 2 (runm A x [NT]) (runm B y [NT].reverse)
  have e1 : runm A x [NT] = mv (A (none, true)) x := rfl
  have e2 : runm B y [NT].reverse = mv (B (none, true)) y := rfl
  rw [e1, e2] at hsp
  have hNTne : pair (CofPQ P Q 2)
      (outerM (mv (A (none, true)) x) (mv (B (none, true)) y)) ≠ 0 := by
    intro h; exact hNTscore (hsp.symm.trans h)
  sorry

end OG.Gen
