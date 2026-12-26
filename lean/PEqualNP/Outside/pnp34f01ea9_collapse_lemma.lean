import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop

/- P2 — collapse-locus kernel lemma (the Lean form of the W1 finding).

   W1 showed numerically that in the collapse locus (ANF rank-1 + parallel updates)
   141 of the 142 covered-accepted words have their functional inside the span of
   the rejected functionals.  Any C that kills every rejected functional therefore
   also kills those accepted words, contradicting the score bridge H.

   The kernel lemma is the general abstract form, independent of any instance:

     if some word w (with eq : Acc w 2) has its functional in span(rejects),
     then no C satisfying `∀ r ∈ rejects, pair C r = 0` can satisfy H at w.

   This is what `generic_branch_of_span_top`'s hsub path consumes: it turns a
   single memberships fact into a contradiction without any span-TOP hypothesis. -/

namespace OG.SpanTopCollapse

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Degen

theorem accept_mem_span_contra (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (w : List L) (hwacc : Acc w 2)
    (hmem : (fun i j => runm A x w i * runm B y w.reverse j) ∈
      Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (hne : pair C (fun i j => runm A x w i * runm B y w.reverse j) ≠ 0) : False := by
  have key : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) ≤ LinearMap.ker (pairL C) := by
    rw [Submodule.span_le]
    intro r hrn
    exact hr r hrn
  exact hne (key hmem)

end OG.SpanTopCollapse
