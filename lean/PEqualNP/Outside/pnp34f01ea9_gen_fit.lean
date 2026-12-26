import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_fit_linear
import PEqualNP.Outside.pnp34f01ea9_spantop_instance
import PEqualNP.Outside.pnp34f01ea9_rejects10

/- Assembly: generic-branch closure for the concrete fit-linear instance.
   All instance data is discharged here (hu/hu2 via the rank-1 updates,
   hxi/hnu by exact arithmetic); the only remaining hypothesis is the
   per-word score bridge `H` (P Q against runm), which is the next gap. -/

namespace OG.SpanTopCerts

open OG.Run OG.Words OG.I1 OG.SpanTop

/-- A-side NT update: `Amat (none,true) = Amat (none,false) + vu⊗vv`. -/
theorem Amat_NT : Amat (none, true) = Amat (none, false) + outerM vu vv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Amat, outerM, vu, vv] <;> norm_num

/-- B-side NT update: `Bmat (none,true) = Bmat (none,false) + vup⊗vvp`. -/
theorem Bmat_NT : Bmat (none, true) = Bmat (none, false) + outerM vup vvp := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bmat, outerM, vup, vvp] <;> norm_num

/-- ξ = vvᵀvx = -202/175 ≠ 0. -/
theorem xi_ne_zero : ∑ i, vv i * vx i ≠ 0 := by
  simp [Fin.sum_univ_three, vv, vx]
  norm_num

/-- ν = vvpᵀvy = -47/35 ≠ 0. -/
theorem nu_ne_zero : ∑ i, vvp i * vy i ≠ 0 := by
  simp [Fin.sum_univ_three, vvp, vy]
  norm_num

/-- Generic-branch closure at the fit-linear instance: the score bridge `H`
    (colour 2) together with the just-proven instance certificates is
    contradictory.  All Lean-side content is sorry-free. -/
theorem generic_branch_fit
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm Amat vx w i)
        * (∑ j, Q 2 k j * runm Bmat vy w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  generic_branch_of_certs Amat Bmat vx vy P Q H vu vv vup vvp
    Amat_NT Bmat_NT xi_ne_zero nu_ne_zero
    Ek span_range_Ek_top Ek_mem_span

/-- Variant consuming the 10-word carrier set: the 9-word instance
    certificates transfer, so `hcert` is discharged by span-TOP itself. -/
theorem generic_branch_fit10
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm Amat vx w i)
        * (∑ j, Q 2 k j * runm Bmat vy w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  generic_branch_of_rejects10_certs Amat Bmat vx vy P Q H vu vv vup vvp
    Amat_NT Bmat_NT xi_ne_zero nu_ne_zero
    Ek span_range_Ek_top
    (fun k => by
      rw [rejects10_span_top_of_rejects9 Amat Bmat vx vy rejects9_span_top]
      exact Submodule.mem_top)

end OG.SpanTopCerts
