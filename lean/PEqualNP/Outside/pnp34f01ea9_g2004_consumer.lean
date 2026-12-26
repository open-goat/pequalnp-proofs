import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_rejects_g2004

/- h2 (b)-branch abstract consumer: given ANY 9 functionals E that (i) span TOP and
   (ii) each lie in span(rejectsG2004), the seed2004 generic branch closes.
   Instance-specific Fwv/certK data plugs in as hcert; the semantic match between
   certificate source model and the hub fit model is tracked separately. -/

namespace OG.SpanTop

open OG.Run OG.Words OG.I1 OG.Degen

theorem generic_branch_of_g2004_certs
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hu2 : B (none, true) = B (none, false) + outerM u' v')
    (hxi : ∑ i, v i * x i ≠ 0)
    (hnu : ∑ i, v' i * y i ≠ 0)
    (E : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hE : Submodule.span ℚ (Set.range E) = ⊤)
    (hcert : ∀ k, E k ∈ Submodule.span ℚ (↑(rejectsG2004 A B x y) :
      Set (Fin 3 → Fin 3 → ℚ))) : False :=
  generic_branch_of_span_top A B x y P Q H u v u' v' hu hu2 hxi hnu
    (rejectsG2004 A B x y)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejectsG2004_hsub A B x y r hr
      exact ⟨w, hw, heq⟩)
    (span_top_of_certs _ E hE hcert)

end OG.SpanTop