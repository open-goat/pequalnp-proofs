import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25294 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u, adj u u = false) →
    (Finset.univ.filter fun c : Fin n → Fin n => (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin n, ∃ u, c u = x).card = Nat.factorial n
  ) := by
  intro n adj hloop
  have hset : (Finset.univ.filter fun c : Fin n → Fin n =>
      (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin n, ∃ u, c u = x) =
      Finset.univ.filter fun c : Fin n → Fin n => Function.Surjective c := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hs⟩
      exact hs
    · intro hs
      refine ⟨?_, hs⟩
      intro u v huv hcuv
      have huv' : u = v := Finite.injective_iff_surjective.mpr hs hcuv
      subst huv'
      rw [hloop] at huv
      exact absurd huv (by decide)
  have hcard : (Finset.univ.filter fun c : Fin n → Fin n => Function.Surjective c).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    symm
    refine Finset.card_bij (fun σ _ => ⇑σ) ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact σ.surjective
    · intro a _ b _ hab
      exact Equiv.ext (congrFun hab)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨Equiv.ofBijective c ⟨Finite.injective_iff_surjective.mpr hc, hc⟩,
        Finset.mem_univ _, rfl⟩
  rw [hset, hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
