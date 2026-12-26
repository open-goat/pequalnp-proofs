import Mathlib
import PEqualNP.Outside.pnp34f01ea9_run2

/- span-TOP transcription (iter 60 direction, corrected per iter 62/63):
   Unconditional span-TOP of the color-2 reject functionals is FALSE
   (gen_adv.py all_parallel locus, ~1/8 of instances), so the span-TOP
   premise stays an explicit hypothesis.  What IS transcribed here, sorry-free:

   1. `span_top_of_certs`     : instance certificates (9 basis matrices in the
                                 reject span) => span(rejects) = TOP.
                                 This is the certificate-consumption engine the
                                 generic branch needs (generic_kill's hfull).
   2. `killer_zero_of_span_top` : annihilator criterion (iter 62 dual form):
                                 span = TOP => any C killing all rejects is 0
                                 (sum-of-squares, no dual-space machinery).
   3. `pair_diff_2T2F`        : full THREE-term word-difference identity at
                                 color 2 (generic_branch_notes identity 2,
                                 corrected: the R-term xi*delta was missing):
                                 F_[2T,e] - F_[2F,e]
                                   = xi*P + gamma*Q + (xi*gamma)*R.
   4. `mR_extract`/`mQ_extract` : conditional extractions from the identity
                                 (denominator-vanishing case splits; uniform
                                 certificates do not exist per iter 62, so m3
                                 extraction is necessarily conditional).
   5. `rejects9` + `generic_branch_of_span_top` / `generic_branch_of_certs` :
                                 the generic branch (xi != 0 AND nu != 0) closes
                                 to False given instance certificates for the
                                 9-word reject set; `sorry` is pushed entirely
                                 into the (instance-specific) certificate data. -/

namespace OG.SpanTop

open OG.Run OG.Words OG.I1 OG.Degen

/-! ### 0. helpers (self-copied from pnp34f01ea9_gen.lean; gen is not imported
because it still carries the generic_branch sorry and is only check-compiled). -/

/-- Extraction engine: c â  0 and c â¢ K in the span â K in the span. -/
theorem smul_mem_span_inv {K : Fin 3 → Fin 3 → ℚ} {T : Set (Fin 3 → Fin 3 → ℚ)}
    (c : ℚ) (hc : c ≠ 0) (h : c • K ∈ Submodule.span ℚ T) :
    K ∈ Submodule.span ℚ T := by
  have hK : K = (c⁻¹) • (c • K) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hK]
  exact Submodule.smul_mem _ _ h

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

/-! ### 1. certificate engine and annihilator criterion -/

/-- span-TOP from instance certificates: if the 9 explicitly given matrices
`E k` span the whole space and each lies in the span of the reject set, then
the reject set spans TOP.  (Consumes exactly the iter-60b certificate data.) -/
theorem span_top_of_certs (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (E : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hE : Submodule.span ℚ (Set.range E) = ⊤)
    (hmem : ∀ k, E k ∈ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← hE, Submodule.span_le]
  rintro e ⟨k, rfl⟩
  exact hmem k

/-- Annihilator criterion (iter 62 dual form): if the rejects span TOP and C
pairs to zero on every reject, then C = 0.  Sum-of-squares argument; no
dual-space existence machinery needed. -/
theorem killer_zero_of_span_top (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hfull : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤)
    (hr : ∀ r ∈ rejects, pair C r = 0) : C = 0 := by
  have hker : ∀ M : Fin 3 → Fin 3 → ℚ, pair C M = 0 := by
    intro M
    have hle : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ))
        ≤ LinearMap.ker (pairL C) := by
      rw [Submodule.span_le]
      intro r hrn
      exact hr r hrn
    exact hle (by rw [hfull]; trivial)
  have h2 : ∑ i : Fin 3, ∑ j : Fin 3, C i j * C i j = 0 := hker C
  have hsq2 : ∑ i : Fin 3, ∑ j : Fin 3, (C i j) ^ 2 = 0 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, (C i j) ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3, C i j * C i j :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := h2
  have hz : ∀ i : Fin 3, ∀ j : Fin 3, C i j = 0 := by
    intro i j
    have hnn1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        (0:ℚ) ≤ ∑ j : Fin 3, (C i j) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hiff1 := Finset.sum_eq_zero_iff_of_nonneg hnn1
    have hij : (∑ j : Fin 3, (C i j) ^ 2) = 0 := hiff1.mp hsq2 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg (C i j))).mp hij j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  funext i j
  simpa using hz i j

/-- Certificate + annihilator combined: with instance certificates, the only
functional killing all rejects is zero. -/
theorem killer_zero_of_certs (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ)) (E : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hE : Submodule.span ℚ (Set.range E) = ⊤)
    (hmem : ∀ k, E k ∈ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (hr : ∀ r ∈ rejects, pair C r = 0) : C = 0 :=
  killer_zero_of_span_top C rejects (span_top_of_certs rejects E hE hmem) hr

/-! ### 2. word-difference identity at color 2 (full three-term form) -/

theorem runm_two (A : L → Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) (e1 e2 : L) :
    runm A x [e1, e2] = mv (A e2) (mv (A e1) x) := by
  rw [runm_cons', runm_single]; rfl

theorem runm_two_rev (A : L → Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) (e1 e2 : L) :
    runm A x ([e1, e2].reverse) = mv (A e1) (mv (A e2) x) := by
  have hr : [e1, e2].reverse = [e2, e1] := by simp
  rw [hr, runm_cons', runm_single]; rfl

/-- Identity 2 of generic_branch_notes, full three-term form: the reject-word
pair [2T,e] / [2F,e] differs by `xi•P + gamma•Q + (xi*gamma)•R`, where
P = outerM (A e side) (B 2F side), Q = outerM (A e side) u', R = outerM (A e) u.
(`delta` here is the B-letter-2 T-update direction `delta2`; `gamma = delta2·r_e`
with r_e = mv (B e) y.  The notes' two-term form dropped the R term.) -/
theorem pair_diff_2T2F (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (u v u' δ2 : Fin 3 → ℚ) (e : L) (xi γ : ℚ)
    (hA : A (some 2, true) = A (some 2, false) + outerM u v)
    (hB : B (some 2, true) = B (some 2, false) + outerM u' δ2)
    (hxi : ∑ j, v j * x j = xi)
    (hγ : ∑ j, δ2 j * mv (B e) y j = γ) :
    outerM (runm A x [(some 2, true), e])
        (runm B y ([(some 2, true), e]).reverse)
      - outerM (runm A x [(some 2, false), e])
          (runm B y ([(some 2, false), e]).reverse)
      = xi • outerM (mv (A e) u)
            (mv (B (some 2, false)) (mv (B e) y))
        + γ • outerM (mv (A e) (mv (A (some 2, false)) x)) u'
        + (xi * γ) • outerM (mv (A e) u) u' := by
  have hAT : mv (A (some 2, true)) x
      = mv (A (some 2, false)) x + xi • u := by
    rw [hA, mv_addM, mv_outer, hxi]
  have hBT : mv (B (some 2, true)) (mv (B e) y)
      = mv (B (some 2, false)) (mv (B e) y) + γ • u' := by
    rw [hB, mv_addM, mv_outer, hγ]
  have mvl : mv (A e) (mv (A (some 2, false)) x + xi • u)
      = mv (A e) (mv (A (some 2, false)) x) + xi • mv (A e) u := by
    rw [mv_add, mv_smul]
  rw [runm_two A x (some 2, true) e, hAT, runm_two A x (some 2, false) e,
    runm_two_rev B y (some 2, true) e, runm_two_rev B y (some 2, false) e, hBT, mvl]
  exact outer_pair_diff (mv (A e) (mv (A (some 2, false)) x))
    (mv (B (some 2, false)) (mv (B e) y)) (mv (A e) u) u' xi γ

/-! ### 3. conditional extractions (no uniform certificates: iter 62) -/

/-- Span algebra: from `M + N + K` in the span with `M, N` in the span, `K` is
in the span. -/
theorem span_sub2 {M N K : Fin 3 → Fin 3 → ℚ} {S : Finset (Fin 3 → Fin 3 → ℚ)}
    (h : M + N + K ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hM : M ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hN : N ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    K ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
  have key : M + N + K - (M + N) = K := by ring
  have h2 : M + N + K - (M + N) ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) :=
    Submodule.sub_mem _ h (Submodule.add_mem _ hM hN)
  rwa [key] at h2

/-- m3-type extraction (R = outerM (A e) u' tensor): if the two reject words
[2T,e], [2F,e] lie in the span, xi â  0, gamma â  0, and P, Q lie in the span,
then R lies in the span. -/
theorem mR_extract (S : Finset (Fin 3 → Fin 3 → ℚ))
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (u v u' δ2 : Fin 3 → ℚ) (e : L) (xi γ : ℚ)
    (hA : A (some 2, true) = A (some 2, false) + outerM u v)
    (hB : B (some 2, true) = B (some 2, false) + outerM u' δ2)
    (hxi : ∑ j, v j * x j = xi) (hγ : ∑ j, δ2 j * mv (B e) y j = γ)
    (hxi0 : xi ≠ 0) (hγ0 : γ ≠ 0)
    (hF1 : outerM (runm A x [(some 2, true), e])
        (runm B y ([(some 2, true), e]).reverse) ∈ Submodule.span ℚ (↑S : Set _))
    (hF0 : outerM (runm A x [(some 2, false), e])
        (runm B y ([(some 2, false), e]).reverse) ∈ Submodule.span ℚ (↑S : Set _))
    (hP : outerM (mv (A e) u)
        (mv (B (some 2, false)) (mv (B e) y)) ∈ Submodule.span ℚ (↑S : Set _))
    (hQ : outerM (mv (A e) (mv (A (some 2, false)) x)) u'
        ∈ Submodule.span ℚ (↑S : Set _)) :
    outerM (mv (A e) u) u' ∈ Submodule.span ℚ (↑S : Set _) := by
  have hdiff := pair_diff_2T2F A B x y u v u' δ2 e xi γ hA hB hxi hγ
  have hmem : outerM (runm A x [(some 2, true), e])
        (runm B y ([(some 2, true), e]).reverse)
      - outerM (runm A x [(some 2, false), e])
          (runm B y ([(some 2, false), e]).reverse)
      ∈ Submodule.span ℚ (↑S : Set _) := Submodule.sub_mem _ hF1 hF0
  rw [hdiff] at hmem
  have h3 : (xi * γ) • outerM (mv (A e) u) u' ∈ Submodule.span ℚ (↑S : Set _) :=
    span_sub2 hmem (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  exact smul_mem_span_inv _ (mul_ne_zero hxi0 hγ0) h3

/-- m1-type extraction (Q = outerM (A e side) u'): if the two reject words lie
in the span, xi â  0, gamma â  0, and P, R lie in the span, then Q does too. -/
theorem mQ_extract (S : Finset (Fin 3 → Fin 3 → ℚ))
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (u v u' δ2 : Fin 3 → ℚ) (e : L) (xi γ : ℚ)
    (hA : A (some 2, true) = A (some 2, false) + outerM u v)
    (hB : B (some 2, true) = B (some 2, false) + outerM u' δ2)
    (hxi : ∑ j, v j * x j = xi) (hγ : ∑ j, δ2 j * mv (B e) y j = γ)
    (hxi0 : xi ≠ 0) (hγ0 : γ ≠ 0)
    (hF1 : outerM (runm A x [(some 2, true), e])
        (runm B y ([(some 2, true), e]).reverse) ∈ Submodule.span ℚ (↑S : Set _))
    (hF0 : outerM (runm A x [(some 2, false), e])
        (runm B y ([(some 2, false), e]).reverse) ∈ Submodule.span ℚ (↑S : Set _))
    (hP : outerM (mv (A e) u)
        (mv (B (some 2, false)) (mv (B e) y)) ∈ Submodule.span ℚ (↑S : Set _))
    (hR : outerM (mv (A e) u) u' ∈ Submodule.span ℚ (↑S : Set _)) :
    outerM (mv (A e) (mv (A (some 2, false)) x)) u'
      ∈ Submodule.span ℚ (↑S : Set _) := by
  have hdiff := pair_diff_2T2F A B x y u v u' δ2 e xi γ hA hB hxi hγ
  have hmem : outerM (runm A x [(some 2, true), e])
        (runm B y ([(some 2, true), e]).reverse)
      - outerM (runm A x [(some 2, false), e])
          (runm B y ([(some 2, false), e]).reverse)
      ∈ Submodule.span ℚ (↑S : Set _) := Submodule.sub_mem _ hF1 hF0
  rw [hdiff] at hmem
  have hre : xi • outerM (mv (A e) u)
          (mv (B (some 2, false)) (mv (B e) y))
      + γ • outerM (mv (A e) (mv (A (some 2, false)) x)) u'
      + (xi * γ) • outerM (mv (A e) u) u'
      = xi • outerM (mv (A e) u)
          (mv (B (some 2, false)) (mv (B e) y))
      + (xi * γ) • outerM (mv (A e) u) u'
      + γ • outerM (mv (A e) (mv (A (some 2, false)) x)) u' := by ring
  rw [hre] at hmem
  have h3 : γ • outerM (mv (A e) (mv (A (some 2, false)) x)) u'
      ∈ Submodule.span ℚ (↑S : Set _) :=
    span_sub2 hmem (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hR)
  exact smul_mem_span_inv _ hγ0 h3

/-! ### 4. the 9-word reject carrier set at color 2 (iter 60b minimal set) -/

/-- The color-2 word functional `F_w = outerM (runm A x w) (runm B y w.rev)`. -/
def c2F (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) (w : List L) :
    Fin 3 → Fin 3 → ℚ := outerM (runm A x w) (runm B y w.reverse)

/-- The iter-60b minimal 9-word reject set at color 2:
[NF], [0F], [1F], [NF,2F], [NF,2T], [NF,1F], [NF,1T], [NF,0F], [NF,0T].
Explicit insert chain (iter-44 lesson: no .image on function-type Finsets). -/
def rejects9 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    Finset (Fin 3 → Fin 3 → ℚ) := by
  classical
  exact insert (c2F A B x y [NF])
    (insert (c2F A B x y [(some 0, false)])
      (insert (c2F A B x y [(some 1, false)])
        (insert (c2F A B x y [NF, (some 2, false)])
          (insert (c2F A B x y [NF, (some 2, true)])
            (insert (c2F A B x y [NF, (some 1, false)])
              (insert (c2F A B x y [NF, (some 1, true)])
                (insert (c2F A B x y [NF, (some 0, false)])
                  (insert (c2F A B x y [NF, (some 0, true)]) ∅))))))))

/-- Every element of `rejects9` is the functional of a color-2-rejected word. -/
theorem rejects9_hsub (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (r : Fin 3 → Fin 3 → ℚ) (hr : r ∈ rejects9 A B x y) :
    ∃ w : List L, ¬ Acc w 2 ∧ r = c2F A B x y w := by
  unfold rejects9 at hr
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl | hr
  · exact ⟨[NF], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[(some 0, false)], single_rej (some 0, false) 2 (by simp), rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[(some 1, false)], single_rej (some 1, false) 2 (by simp), rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 2, false)], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 2, true)], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 1, false)], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 1, true)], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 0, false)], nf_rej _ List.mem_cons_self 2, rfl⟩
  rcases hr with rfl | hr
  · exact ⟨[NF, (some 0, true)], nf_rej _ List.mem_cons_self 2, rfl⟩
  · exact absurd hr (Finset.notMem_empty r)

/-! ### 5. generic-branch closure down to instance certificates -/

/-- Generic branch (xi â  0 AND nu â  0), color 2, closed CONDITIONALLY: given a
reject set whose functionals all come from color-2-rejected words (`hsub`) and
which spans TOP (`hfull`, supplied per-instance by `span_top_of_certs`), the
branch is contradictory.  This is generic_kill applied with E := F_NT;
the NT functional is nonzero by the score bridge. -/
theorem generic_branch_of_span_top
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (_hu2 : B (none, true) = B (none, false) + outerM u' v')
    (_hxi : ∑ i, v i * x i ≠ 0)
    (_hnu : ∑ i, v' i * y i ≠ 0)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hsub : ∀ r ∈ rejects, ∃ w : List L, ¬ Acc w 2 ∧
      r = outerM (runm A x w) (runm B y w.reverse))
    (hfull : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) : False := by
  classical
  have hrS : ∀ r ∈ rejects, pair (CofPQ P Q 2) r = 0 := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := hsub r hr
    exact reject_pair_zero P Q 2 (runm A x w) (runm B y w.reverse) (Acc w 2)
      (H w) hw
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
  exact generic_kill (CofPQ P Q 2) rejects hfull hrS _ hNTne

/-- Full span-TOP transcription: instance certificates for the 9-word color-2
reject set close the generic branch.  All instance-specific content (the
certificate data `hcert`, impossible to uniformize per iter 62) sits in the
hypotheses; the Lean side is sorry-free. -/
theorem generic_branch_of_certs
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
    (hcert : ∀ k, E k ∈ Submodule.span ℚ (↑(rejects9 A B x y) :
      Set (Fin 3 → Fin 3 → ℚ))) : False :=
  generic_branch_of_span_top A B x y P Q H u v u' v' hu hu2 hxi hnu
    (rejects9 A B x y)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejects9_hsub A B x y r hr
      exact ⟨w, hw, heq⟩)
    (span_top_of_certs _ E hE hcert)

end OG.SpanTop
