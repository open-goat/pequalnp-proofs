import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_fit_linear

/- span-TOP instance chain (fit-linear instance, sympy seed 23 exact rationals):
   every standard basis matrix `Ek k` is an exact rational combination of the
   nine fit-instance word functionals `Fwv j` (`certs_valid`), and each `Fwv j`
   is the `c2F` functional of a `rejects9` word (`word9_bind`), so
   `rejects9 Amat Bmat vx vy` spans TOP.  This is the instance data consumed by
   `OG.SpanTop.generic_branch_of_certs` to close the color-2 generic branch.
   0-sorry. -/

namespace OG.SpanTopCerts

open OG.Run OG.Words OG.I1 OG.SpanTop

/-- The nine `rejects9` words, in `Fwv` order (Fwv_bind_0..8 word order). -/
def word9 : Fin 9 → List L :=
  ![ [(none, false)], [(some 1, false)], [(some 0, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]

/-- Each fit word functional is the `c2F` functional of the corresponding
    rejects9 word. -/
theorem word9_bind (j : Fin 9) : c2F Amat Bmat vx vy (word9 j) = Fwv j := by
  fin_cases j
  · exact Fwv_bind_0
  · exact Fwv_bind_1
  · exact Fwv_bind_2
  · exact Fwv_bind_3
  · exact Fwv_bind_4
  · exact Fwv_bind_5
  · exact Fwv_bind_6
  · exact Fwv_bind_7
  · exact Fwv_bind_8

/-- Every one of the nine fit word functionals lies in the reject span. -/
theorem rejects9_mem (j : Fin 9) :
    c2F Amat Bmat vx vy (word9 j) ∈ rejects9 Amat Bmat vx vy := by
  unfold rejects9
  fin_cases j
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _))))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _))))))))

theorem Fwv_mem_span_rejects (j : Fin 9) :
    Fwv j ∈ Submodule.span ℚ (↑(rejects9 Amat Bmat vx vy) :
      Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [← word9_bind j]
  exact Submodule.subset_span (rejects9_mem j)

/-- Bridge: a `Fin 9` sum is the 9-term chain.  (`Fin.sum_univ_nine` does not
    exist in this Mathlib; the `Fin.sum_univ_ofNat` simproc from
    `Mathlib.Data.Fin.Tuple.Reflection` expands the univ sum, then AC-normalize.) -/
theorem sumFin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ j : Fin 9, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_ofNat]

/-- `Ek k` is the indicator matrix of the row-major position `k`. -/
def fin3 (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

set_option maxHeartbeats 4000000 in
theorem Ek_apply (k : Fin 9) (a b : Fin 3) :
    Ek k a b = if (k : ℕ) = 3 * a.val + b.val then (1 : ℚ) else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> norm_num [Ek]

set_option maxHeartbeats 4000000 in
/-- The certificate identity, lifted from component form (`certs_valid`) to
    matrix form: `Ek k` is the rational linear combination `∑ certK k j' • Fwv j'`. -/
theorem Ek_eq_sum (k : Fin 9) : Ek k = ∑ j' : Fin 9, certK k j' • Fwv j' := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  exact (certs_valid k i j).symm

set_option maxHeartbeats 4000000 in
/-- The nine standard basis matrices span the whole 3×3 space. -/
theorem span_range_Ek_top : Submodule.span ℚ (Set.range Ek) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Ek (fin3 i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      Ek_apply]
    fin_cases a <;> fin_cases b <;> simp [fin3, Fin.val_mk] <;> norm_num [Ek]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨fin3 i j, rfl⟩))

/-- Each standard basis matrix lies in the reject span (certificates consumed). -/
theorem Ek_mem_span (k : Fin 9) :
    Ek k ∈ Submodule.span ℚ (↑(rejects9 Amat Bmat vx vy) :
      Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [Ek_eq_sum k]
  exact Submodule.sum_mem _ fun j' _ =>
    Submodule.smul_mem _ _ (Fwv_mem_span_rejects j')

/-- span-TOP for the fit instance: the 9-word color-2 reject set spans TOP. -/
theorem rejects9_span_top :
    Submodule.span ℚ (↑(rejects9 Amat Bmat vx vy) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_certs (rejects9 Amat Bmat vx vy) Ek span_range_Ek_top Ek_mem_span

end OG.SpanTopCerts
