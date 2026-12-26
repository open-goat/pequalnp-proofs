import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_rejects_g2004
import PEqualNP.Outside.pnp34f01ea9_g2004_consumer
import PEqualNP.Outside.pnp34f01ea9_collapse_lemma

/- P2 assembly — the collapse-locus generic-branch closure, consuming the
   kernel lemma `accept_mem_span_contra` directly.

   The collapse locus (W1) has the property: every covered-accepted word's
   functional lies in span(rejects).  Under that property, the two premises
   (rejects killed by C, and H at the accepted word) are contradictory:

     accept_mem_span_contra  gives  False  immediately.

   This file states the generic-locus version as a template: for a reject set
   whose accepted-word functionals enter its span, there is NO C satisfying both
   H and the reject-kills.  In Lean this is a one-step consumption of the kernel. -/

namespace OG.SpanTopCollapse

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Degen

/-- Collapse-locus consumer: if one accepted word's functional is in the reject
    span, then no C can kill all rejects AND satisfy H at that word. -/
theorem collapse_consumer (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (w : List L) (hwacc : Acc w 2)
    (hmem : (fun i j => runm A x w i * runm B y w.reverse j) ∈
      Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (H : ∀ v : List L, pair C (fun i j => runm A x v i * runm B y v.reverse j) ≠ 0 ↔ Acc v 2) :
    False :=
  accept_mem_span_contra A B x y C rejects hr w hwacc hmem ((H w).mpr hwacc)

end OG.SpanTopCollapse
