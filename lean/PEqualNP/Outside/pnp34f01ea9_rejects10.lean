import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop

/- h2 generic branch with the 10-word carrier set.

   Numeric scan (dl/_reject_repair2.py) showed that the fixed 9-word set
   `rejects9` drops to rank 8 on the `all_parallel` degenerate family, while
   the legal colour-2 reject word `[NT, 1F]` repairs it to rank 9 on 29/29
   instances (5 families x 6 seeds).  So we package the 10-word set
   `rejects10` and show `generic_branch_of_span_top` consumes it verbatim:
   every element still comes from a colour-2-rejected word (`rejects10_hsub`),
   so `span(rejects10) = TOP` closes the generic branch. -/

namespace OG.SpanTop

open OG.Run OG.Words OG.I1 OG.Degen

/-- The 9-word carrier set plus one repair word `[NT, (some 1, false)]`. -/
def rejects10 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    Finset (Fin 3 → Fin 3 → ℚ) :=
  insert (c2F A B x y [NT, (some 1, false)]) (rejects9 A B x y)

theorem rejects9_subset_rejects10 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    rejects9 A B x y ⊆ rejects10 A B x y :=
  Finset.subset_insert _ _

/-- Every element of the 10-word set still comes from a colour-2-rejected word. -/
theorem rejects10_hsub (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (r : Fin 3 → Fin 3 → ℚ) (hr : r ∈ rejects10 A B x y) :
    ∃ w : List L, ¬ Acc w 2 ∧ r = c2F A B x y w := by
  unfold rejects10 at hr
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl | hr
  · refine ⟨[NT, (some 1, false)], ?_, rfl⟩
    intro hacc
    have h1 : ((some 1, false) : L).2 = false := rfl
    have h2 : ((some 1, false) : L).1 = some 1 := rfl
    rcases hacc (some 1, false) (List.mem_cons_of_mem _ List.mem_cons_self) with h | h
    · rw [h1] at h; simp at h
    · rw [h2] at h; simp at h
  · exact rejects9_hsub A B x y r hr

/-- Generic branch at colour 2, closed using the 10-word carrier set and
    instance certificates for it. -/
theorem generic_branch_of_rejects10_certs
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
    (hcert : ∀ k, E k ∈ Submodule.span ℚ (↑(rejects10 A B x y) :
      Set (Fin 3 → Fin 3 → ℚ))) : False :=
  generic_branch_of_span_top A B x y P Q H u v u' v' hu hu2 hxi hnu
    (rejects10 A B x y)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejects10_hsub A B x y r hr
      exact ⟨w, hw, heq⟩)
    (span_top_of_certs _ E hE hcert)

/-- Monotonicity: a spanning subset transfers to the 10-word set. -/
theorem span_top_of_span_subset {S T : Finset (Fin 3 → Fin 3 → ℚ)}
    (hsub : S ⊆ T) (hS : Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) :
    Submodule.span ℚ (↑T : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hle : Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))
      ≤ Submodule.span ℚ (↑T : Set (Fin 3 → Fin 3 → ℚ)) :=
    Submodule.span_mono (by intro x hx; exact Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hx)))
  exact top_unique (hS ▸ hle)

/-- The fit-linear instance's 10-word set also spans TOP (inherits the 9-word
    instance certificates via monotonicity). -/
theorem rejects10_span_top_of_rejects9
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (h9 : Submodule.span ℚ (↑(rejects9 A B x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) :
    Submodule.span ℚ (↑(rejects10 A B x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_span_subset (rejects9_subset_rejects10 A B x y) h9

end OG.SpanTop
