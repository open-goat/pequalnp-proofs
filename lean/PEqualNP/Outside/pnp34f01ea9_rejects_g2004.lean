import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop

/- h2 (b)-branch carrier set for the seed2004 in-model degenerate instance:
   the greedy rank-driven 9 words (8 from rejects9 + repair word `[1F, NT]`).
   Rejection is word-intrinsic, so the hsub lemma holds for ANY A B x y. -/

namespace OG.SpanTop

open OG.Run OG.Words OG.I1 OG.Degen

/-- The seed2004 greedy carrier set: rejects9 plus the repair word `[1F, NT]`. -/
def rejectsG2004 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    Finset (Fin 3 → Fin 3 → ℚ) :=
  insert (c2F A B x y [(some 1, false), (none, true)]) (rejects9 A B x y)

theorem rejects9_subset_rejectsG2004 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    rejects9 A B x y ⊆ rejectsG2004 A B x y :=
  Finset.subset_insert _ _

/-- `[1F, NT]` is rejected at colour 2 (1F is a false-bit letter of colour 1). -/
theorem word_1F_NT_rej2 : ¬ Acc [(some 1, false), (none, true)] 2 := by
  intro hacc
  have h1 : ((some 1, false) : L).2 = false := rfl
  have h2 : ((some 1, false) : L).1 = some 1 := rfl
  rcases hacc (some 1, false) (List.mem_cons_self) with h | h
  · rw [h1] at h; simp at h
  · rw [h2] at h; simp at h

/-- Every element of the seed2004 carrier set comes from a colour-2-rejected word. -/
theorem rejectsG2004_hsub (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (r : Fin 3 → Fin 3 → ℚ) (hr : r ∈ rejectsG2004 A B x y) :
    ∃ w : List L, ¬ Acc w 2 ∧ r = c2F A B x y w := by
  unfold rejectsG2004 at hr
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl | hr
  · exact ⟨[(some 1, false), (none, true)], word_1F_NT_rej2, rfl⟩
  · exact rejects9_hsub A B x y r hr

end OG.SpanTop
