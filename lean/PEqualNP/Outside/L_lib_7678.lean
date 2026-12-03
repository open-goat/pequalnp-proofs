import Mathlib

open MvPolynomial

theorem PEqualNP.Outside.L_lib_7678 :
    ∀ {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G] (n m : ℕ)
      (actV : G →* Equiv.Perm (Fin n)) (actE : G →* Equiv.Perm (Fin m))
      (invG : R) (f H : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) R),
      (Fintype.card G : R) * invG = 1 →
      (∀ g : G, MvPolynomial.rename (fun i => actV g i) P = P) →
      (∀ (g : G) (e : Fin m), MvPolynomial.rename (fun i => actV g i) (f e) = f (actE g e)) →
      Finset.univ.sum (fun e : Fin m => H e * f e) = P →
      ∃ Hbar : Fin m → MvPolynomial (Fin n) R,
        (∀ (g : G) (e : Fin m), MvPolynomial.rename (fun i => actV g i) (Hbar e) = Hbar (actE g e)) ∧
        Finset.univ.sum (fun e : Fin m => Hbar e * f e) = P ∧
        (∀ e : Fin m, (Hbar e).totalDegree ≤ Finset.univ.sup (fun j : Fin m => (H j).totalDegree)) := by
  intro R _ G _ _ n m actV actE invG f H P hcard hinv hf hP
  let T (g : G) (e : Fin m) := rename (fun i => actV g i) (H (actE g⁻¹ e))
  let Hbar (e : Fin m) := C invG * ∑ g : G, T g e
  refine ⟨Hbar, ?_, ?_, ?_⟩
  · intro h e
    simp only [Hbar, map_mul, rename_C, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    have hmul : (h * g)⁻¹ * h = g⁻¹ := by group
    have hedge : actE (h * g)⁻¹ (actE h e) = actE g⁻¹ e := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, hmul]
    simp only [T, Equiv.coe_mulLeft, hedge, rename_rename, map_mul, Equiv.Perm.mul_apply] <;> rfl
  · have htranslate (g : G) : (∑ e : Fin m, T g e * f e) = P := by
      calc
        (∑ e : Fin m, T g e * f e) = ∑ j : Fin m, rename (fun i => actV g i) (H j * f j) := by
          symm
          refine Fintype.sum_equiv (actE g) _ _ fun j => ?_
          have hcancel : actE g⁻¹ (actE g j) = j := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one] <;> rfl
          simp only [T, hcancel, map_mul, hf]
        _ = P := by rw [← map_sum, hP, hinv]
    have hcardC : C invG * (Fintype.card G : MvPolynomial (Fin n) R) = 1 := by
      rw [← map_natCast (C : R →+* MvPolynomial (Fin n) R), ← map_mul, mul_comm invG, hcard,
        map_one]
    calc
      (∑ e : Fin m, Hbar e * f e) = C invG * ∑ e : Fin m, ∑ g : G, T g e * f e := by
        simp only [Hbar, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = C invG * ∑ g : G, ∑ e : Fin m, T g e * f e := by rw [Finset.sum_comm]
      _ = P := by
        simp only [htranslate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, hcardC, one_mul]
  · intro e
    change (C invG * ∑ g : G, T g e).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine totalDegree_finsetSum_le fun g _ => ?_
    exact (totalDegree_rename_le _ _).trans
      (Finset.le_sup (f := fun j : Fin m => (H j).totalDegree) (Finset.mem_univ _))
