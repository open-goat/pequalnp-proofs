import Mathlib
import PEqualNP.Gct.L023
import PEqualNP.Gct.L024

/- Donor: OpenAI, openai/math commit 3344da59991ed94f9ba711217b29c1d760badfa6.
Project definitions and supporting lemmas: open-goat/pequalnp-proofs. -/

namespace PEqualNP.Outside.L_gct_026_aux
section
namespace OAI
namespace PermanentBorder.Multigraded
open MvPolynomial
variable {K σ G:Type*} [Field K] [AddCommGroup G]
variable (w:σ→G)
abbrev Piece (d:G):=weightedHomogeneousSubmodule K w d
lemma promu {a:MvPolynomial σ K} {e:G}
    (ha:a.IsWeightedHomogeneous w e) (g:MvPolynomial σ K) (d:G) :
    weightedHomogeneousComponent w d (a*g) =
      a*weightedHomogeneousComponent w (d-e) g:=by
  classical
  ext z
  simp only [coeff_weightedHomogeneousComponent, coeff_mul]
  have hi:(if Finsupp.weight w z=d then
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z, a.coeff xy.1*g.coeff xy.2 else 0) =
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal z,
        if Finsupp.weight w z=d then a.coeff xy.1*g.coeff xy.2 else 0:=by
    rw [Finset.sum_ite_irrel]
    simp
  rw [hi]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hxy
  have hsum:x+y=z:=Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases hx:a.coeff x=0
  · simp [hx]
  · have hwe:Finsupp.weight w x=e:=ha hx
    have hcond:Finsupp.weight w z=d↔Finsupp.weight w y=d-e:=by
      rw [← hsum, map_add, hwe]
      rw [eq_sub_iff_add_eq, add_comm]
    simp only [hcond]
    split_ifs <;> simp
noncomputable def mulPiece {a:MvPolynomial σ K} {e:G}
    (ha:a.IsWeightedHomogeneous w e) (d:G) :
    Piece (K:=K) w (d-e) →ₗ[K] Piece (K:=K) w d :=
  ((LinearMap.mulLeft K a).comp (Piece (K:=K) w (d-e)).subtype).codRestrict _
    (fun p => by
      change IsWeightedHomogeneous w (a*p.val) d
      simpa only [add_sub_cancel] using ha.mul p.property)
end PermanentBorder.Multigraded
namespace PermanentBorder.Multigraded
open MvPolynomial
section Blocks
variable {K σ ι:Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
end Blocks
end PermanentBorder.Multigraded
namespace PermanentBorder.Multigraded
open MvPolynomial
section LinearLeaves
variable {K σ ι:Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
end LinearLeaves
end PermanentBorder.Multigraded
end OAI
end
section
namespace OAI
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma hoaes {K L σ:Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {f:MvPolynomial σ K} {r:ℕ} (hf:f.IsHomogeneous r)
    (a:L) (x:σ→L) :
    aeval (fun i => a*x i) f=a^r*aeval x f:=by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hf.degree_eq_sum_deg_support hs]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring
end PermanentBorder.SliceParameters
namespace PermanentBorder.CI
open MvPolynomial Topology
open scoped Topology Classical
variable {ι:Type*} [Fintype ι]
end PermanentBorder.CI
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma vapoc {K L σ:Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Finite σ] (I:Ideal (MvPolynomial σ K))
    (hz:∀ y ∈ zeroLocus L I, y=0) (j:σ) :
    ∃ n:ℕ, (X j:MvPolynomial σ K)^n ∈ I:=by
  have hx:(X j:MvPolynomial σ K) ∈ vanishingIdeal K (zeroLocus L I):=by
    intro y hy
    rw [hz y hy]
    simp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hx
  exact hx
lemma momeo {K σ:Type*} [CommSemiring K] [Fintype σ]
    (I:Ideal (MvPolynomial σ K)) (N:σ→ℕ)
    (hN:∀ j, (X j:MvPolynomial σ K)^(N j) ∈ I)
    (s:σ →₀ ℕ) (c:K) (hs:(∑ j, N j) < s.degree) : monomial s c ∈ I:=by
  classical
  obtain ⟨j,hj⟩ : ∃ j, N j ≤ s j:=by
    by_contra h
    have hle (j:σ) : s j ≤ N j:=le_of_lt (not_le.mp (not_exists.mp h j))
    have hh:=Finset.sum_le_sum (fun j (_:j ∈ Finset.univ) => hle j)
    have hd:s.degree = ∑ j, s j:=by
      exact Finsupp.sum_fintype s (fun _ n => n) (fun _ => rfl)
    rw [hd] at hs
    exact (not_le_of_gt hs) hh
  have he:Finsupp.single j (N j)+(s - Finsupp.single j (N j))=s := add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hj)
  rw [← he, monomial_single_add]
  exact I.mul_mem_right _ (hN j)
theorem hopic {K L σ:Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Fintype σ] (I:Ideal (MvPolynomial σ K))
    (hz:∀ y ∈ zeroLocus L I, y=0) :
    ∃ D:ℕ, ∀ f:MvPolynomial σ K, f.IsHomogeneous D→f ∈ I:=by
  classical
  choose N hN using vapoc I hz
  refine ⟨(∑ j, N j)+1, ?_⟩
  intro f hf
  rw [← f.support_sum_monomial_coeff]
  apply I.sum_mem
  intro s hs
  apply momeo I N hN
  have hd:s.degree=(∑ j, N j)+1:=by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  omega
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
abbrev Degre (σ:Type*) (d:ℤ) := {s:σ →₀ ℕ // (s.degree:ℤ)=d}
instance degreeIndex_finite {σ:Type*} [Finite σ] (d:ℤ) : Finite (Degre σ d):=by
  refine Set.Finite.to_subtype (s := {s:σ →₀ ℕ | (s.degree:ℤ)=d}) ?_
  apply (Finsupp.finite_of_degree_le d.toNat).subset
  intro s hs
  change s.degree ≤ d.toNat
  rw [← hs]
  simp
noncomputable instance degreeIndex_fintype {σ:Type*} [Finite σ] (d:ℤ) :
    Fintype (Degre σ d):=Fintype.ofFinite _
lemma intde {σ:Type*} (s:σ →₀ ℕ) :
    Finsupp.weight (fun _:σ => (1:ℤ)) s=(s.degree:ℤ):=by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
lemma homin {K σ:Type*} [CommSemiring K]
    {f:MvPolynomial σ K} {d:ℕ} (hf:f.IsHomogeneous d) :
    f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) d:=by
  intro s hs
  rw [intde]
  have h:s.degree=d:=by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hs
  rw [h]
lemma intho {K σ:Type*} [CommSemiring K]
    {f:MvPolynomial σ K} {d:ℕ}
    (hf:f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) d) :
    f.IsHomogeneous d:=by
  intro s hs
  change Finsupp.weight (fun _:σ => (1:ℕ)) s=d
  rw [← Finsupp.degree_eq_weight_one]
  exact_mod_cast (intde s ▸ hf hs)
lemma hosud {K σ:Type*} [CommSemiring K] [Finite σ]
    {f:MvPolynomial σ K} {d:ℤ}
    (hf:f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) d) :
    f = ∑ s:Degre σ d, monomial s.val (f.coeff s.val):=by
  classical
  ext t
  rw [coeff_sum]
  by_cases ht:(t.degree:ℤ)=d
  · rw [Finset.sum_eq_single (⟨t,ht⟩ : Degre σ d)]
    · simp
    · intro s _ hs
      have he:s.val ≠ t:=fun h => hs (Subtype.ext h)
      simp [coeff_monomial, he]
    · simp
  · have hz:f.coeff t=0:=by
      by_contra hn
      exact ht (intde t ▸ hf hn)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro s _
    have he:s.val ≠ t:=fun h => ht (h ▸ s.property)
    simp [coeff_monomial, he]
lemma cosud {K σ:Type*} [CommSemiring K] [Finite σ]
    (d:ℤ) (b:Degre σ d→K) (s:Degre σ d) :
    (∑ t:Degre σ d, monomial t.val (b t)).coeff s.val=b s:=by
  classical
  rw [coeff_sum, Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    have he:t.val ≠ s.val:=fun h => ht (Subtype.ext h)
    simp [coeff_monomial, he]
  · simp
lemma sudeh {K σ:Type*} [CommSemiring K] [Finite σ]
    (d:ℤ) (b:Degre σ d→K) :
    (∑ t:Degre σ d, monomial t.val (b t)).IsWeightedHomogeneous
      (fun _:σ => (1:ℤ)) d:=by
  apply IsWeightedHomogeneous.sum
  intro t _
  exact isWeightedHomogeneous_monomial _ _ _ ((intde t.val).trans t.property)
lemma hoexd {K σ:Type*} [CommSemiring K] [Finite σ]
    {f g:MvPolynomial σ K} {d:ℤ}
    (hf:f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) d)
    (hg:g.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) d)
    (h:∀ s:Degre σ d, f.coeff s.val=g.coeff s.val) : f=g:=by
  rw [hosud hf, hosud hg]
  exact Finset.sum_congr rfl (fun s _ => congrArg (monomial s.val) (h s))
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
section Matrix
variable {K σ ι:Type*} [CommRing K] [Finite σ] [Fintype ι]
noncomputable def macau0 (e:ι→ℤ) (F:ι→MvPolynomial σ K) (D:ℤ) :
    Matrix (Degre σ D) (Σ i:ι, Degre σ (D-e i)) K :=
  fun s t => (F t.1*monomial t.2.val 1).coeff s.val
noncomputable def macau (e:ι→ℤ) (F:ι→MvPolynomial σ K) (D:ℤ)
    (b:(Σ i:ι, Degre σ (D-e i))→K) : MvPolynomial σ K :=
  ∑ t, b t • (F t.1*monomial t.2.val 1)
lemma coema (e:ι→ℤ) (F:ι→MvPolynomial σ K) (D:ℤ)
    (b:(Σ i:ι, Degre σ (D-e i))→K) (s:Degre σ D) :
    (macau e F D b).coeff s.val=(macau0 e F D).mulVec b s:=by
  classical
  simp only [macau, coeff_sum, coeff_smul, smul_eq_mul,
    macau0, Matrix.mulVec, dotProduct, mul_comm]
lemma macme (e:ι→ℤ) (F:ι→MvPolynomial σ K) (D:ℤ)
    (b:(Σ i:ι, Degre σ (D-e i))→K) :
    macau e F D b ∈ Ideal.span (Set.range F):=by
  apply Ideal.sum_mem
  intro t _
  exact Submodule.smul_mem ((Ideal.span (Set.range F)).restrictScalars K) _
    (Ideal.mul_mem_right _ _ Ideal.mem_span_range_self)
lemma macho (e:ι→ℤ) (F:ι→MvPolynomial σ K)
    (hF:∀ i, (F i).IsWeightedHomogeneous (fun _:σ => (1:ℤ)) (e i)) (D:ℤ)
    (b:(Σ i:ι, Degre σ (D-e i))→K) :
    (macau e F D b).IsWeightedHomogeneous (fun _:σ => (1:ℤ)) D:=by
  apply IsWeightedHomogeneous.sum
  intro t _
  apply (weightedHomogeneousSubmodule K (fun _:σ => (1:ℤ)) D).smul_mem
  have hm:(monomial t.2.val (1:K)).IsWeightedHomogeneous
      (fun _:σ => (1:ℤ)) (D-e t.1) :=
    isWeightedHomogeneous_monomial _ _ _ ((intde t.2.val).trans t.2.property)
  rw [mem_weightedHomogeneousSubmodule]
  simpa only [add_sub_cancel] using (hF t.1).mul hm
omit [Finite σ] [Fintype ι] in
lemma macma {L:Type*} [CommRing L] (φ:K →+* L)
    (e:ι→ℤ) (F:ι→MvPolynomial σ K) (D:ℤ) :
    macau0 e (fun i => map φ (F i)) D=(macau0 e F D).map φ:=by
  classical
  ext s t
  change (map φ (F t.1)*monomial t.2.val 1).coeff s.val =
    φ ((F t.1*monomial t.2.val 1).coeff s.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]
end Matrix
section Surjectivity
variable {K σ ι:Type*} [Field K] [Finite σ] [Fintype ι]
theorem masui (e:ι→ℤ) (F:ι→MvPolynomial σ K)
    (hF:∀ i, (F i).IsWeightedHomogeneous (fun _:σ => (1:ℤ)) (e i)) (D:ℤ) :
    Function.Surjective (macau0 e F D).mulVec ↔
      ∀ f:MvPolynomial σ K,
        f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) D →
          f ∈ Ideal.span (Set.range F):=by
  classical
  constructor
  · intro hs f hf
    obtain ⟨b,hb⟩ := hs (fun s => f.coeff s.val)
    have he:macau e F D b=f:=by
      apply hoexd (macho e F hF D b) hf
      intro s
      rw [coema, hb]
    rw [← he]
    exact macme e F D b
  · intro hs b
    let f := ∑ t:Degre σ D, monomial t.val (b t)
    have hf:f.IsWeightedHomogeneous (fun _:σ => (1:ℤ)) D :=
      sudeh D b
    obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hs f hf)
    let g' := fun i => weightedHomogeneousComponent (fun _:σ => (1:ℤ)) (D-e i) (g i)
    have hg'h (i:ι) : (g' i).IsWeightedHomogeneous (fun _:σ => (1:ℤ)) (D-e i) :=
      weightedHomogeneousComponent_mem _ _ _
    have he:∑ i, F i*g' i=f:=by
      simp_rw [g', ← PermanentBorder.Multigraded.promu _ (hF _)]
      rw [← map_sum]
      simp_rw [mul_comm (F _) _]
      rw [hg, weightedHomogeneousComponent_eq_self hf]
    let c:(Σ i:ι, Degre σ (D-e i))→K:=fun t => (g' t.1).coeff t.2.val
    have hc:macau e F D c=f:=by
      rw [macau, Fintype.sum_sigma]
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      rw [hosud (hg'h i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      change (g' i).coeff s.val • (F i*monomial s.val 1) =
        F i*monomial s.val ((g' i).coeff s.val)
      rw [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one]
    refine ⟨c, ?_⟩
    ext s
    rw [← coema, hc]
    exact cosud D b s
end Surjectivity
end PermanentBorder.SliceParameters
end OAI
end
section
namespace OAI
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma exmar {K α β:Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq α]
    (A:Matrix α β K) (hA:Function.Surjective A.mulVec) :
    ∃ B:Matrix β α K, A*B=1:=by
  classical
  choose b hb using fun i:α => hA (Pi.single i 1)
  refine ⟨fun j i => b i j, ?_⟩
  ext i j
  change (A.mulVec (b j)) i=(1:Matrix α α K) i j
  rw [hb]
  simp [Matrix.one_apply, Pi.single_apply]
theorem inpor {K L σ α β:Type*}
    [Field K] [Field L] [CharZero L] [Infinite L] [Fintype α] [Fintype β]
    (P:Matrix α β (MvPolynomial σ ℤ)) (x:σ→K)
    (hP:Function.Surjective (P.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ y:σ→L,
      Function.Surjective (P.map (eval₂Hom (Int.castRingHom L) y)).mulVec:=by
  classical
  let τ:=σ ⊕ (β × α)
  let A:Matrix α β (MvPolynomial τ ℤ):=P.map (rename Sum.inl)
  let B:Matrix β α (MvPolynomial τ ℤ):=fun i j => X (Sum.inr (i,j))
  let p:MvPolynomial τ ℤ:=(A*B).det
  obtain ⟨b,hb⟩ := exmar _ hP
  let z:τ→K:=Sum.elim x (fun ij => b ij.1 ij.2)
  let φ:MvPolynomial τ ℤ →+* K:=eval₂Hom (Int.castRingHom K) z
  have hA:A.map φ=P.map (eval₂Hom (Int.castRingHom K) x):=by
    ext i j
    simp [A, φ, z, Matrix.map_apply, eval₂_rename, Function.comp_def]
  have hB:B.map φ=b:=by
    ext i j
    change φ (X (Sum.inr (i,j)))=b i j
    exact eval₂_X _ _ _
  have hp:φ p=1:=by
    rw [show φ p=(φ.mapMatrix (A*B)).det from RingHom.map_det φ (A*B)]
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, hA, hB, hb]
    exact Matrix.det_one
  have hpn:p ≠ 0:=by
    intro h
    have:(0:K)=1:=by simpa only [h, map_zero] using hp
    exact zero_ne_one this
  let pL:MvPolynomial τ L:=map (Int.castRingHom L) p
  have hpLn:pL ≠ 0:=by
    simpa only [map_zero] using
      (MvPolynomial.map_injective (Int.castRingHom L) Int.cast_injective).ne hpn
  obtain ⟨w,hw⟩ : ∃ w:τ→L, eval w pL ≠ 0:=by
    by_contra h
    apply hpLn
    apply MvPolynomial.funext
    intro w
    simp only [map_zero]
    exact not_not.mp (not_exists.mp h w)
  let ψ:MvPolynomial τ ℤ →+* L:=eval₂Hom (Int.castRingHom L) w
  have hψ:ψ p ≠ 0:=by
    simpa only [pL, eval_map, ψ, coe_eval₂Hom] using hw
  have hu:IsUnit ((A*B).map ψ):=by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hψ
  have hs:=Matrix.mulVec_surjective_iff_isUnit.mpr hu
  refine ⟨fun i => w (Sum.inl i), ?_⟩
  have hAL:A.map ψ=P.map (eval₂Hom (Int.castRingHom L) (fun i => w (Sum.inl i))):=by
    ext i j
    simp [A, ψ, Matrix.map_apply, eval₂_rename, Function.comp_def]
  intro v
  obtain ⟨t,ht⟩ := hs v
  refine ⟨(B.map ψ).mulVec t, ?_⟩
  rw [← hAL, Matrix.mulVec_mulVec]
  simpa only [Matrix.map_mul] using ht
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
end PermanentBorder.SliceParameters
namespace PermanentBorder.Polar
open MvPolynomial Matrix PermanentBorder.SliceParameters
section Generic
variable {K τ:Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype τ]
end Generic
end PermanentBorder.Polar
namespace PermanentBorder.Polar
open MvPolynomial Matrix PermanentBorder.SliceParameters
open scoped Classical
variable {τ:Type*} [Fintype τ]
end PermanentBorder.Polar
namespace PermanentBorder.Polar
open scoped Classical
variable {ι:Type*} [Fintype ι]
end PermanentBorder.Polar
end OAI
end
section
namespace OAI
namespace PermanentBorder.Polar
open scoped Classical
variable {ι:Type*} [Fintype ι]
end PermanentBorder.Polar
namespace PermanentBorder.Polar
open MvPolynomial
open scoped Classical
variable {τ:Type*} [Fintype τ]
end PermanentBorder.Polar
namespace PermanentBorder
open Filter
open scoped Topology
abbrev Variables (m:ℕ):=Fin m × Fin m
abbrev Poly (σ:Type*):=MvPolynomial σ ℂ
noncomputable def perma (m:ℕ) : Poly (Variables m) :=
  ∑ τ:Equiv.Perm (Fin m), ∏ i:Fin m, MvPolynomial.X (i, τ i)
end PermanentBorder
namespace PermanentBorder
open MvPolynomial Filter
open scoped Topology
section FixedCoefficientSpace
variable {σ τ:Type*} [Fintype σ]
end FixedCoefficientSpace
section DeterminantDegree
variable {σ:Type*} [Fintype σ]
end DeterminantDegree
section AffineSubstitution
variable {σ τ:Type*} [Fintype σ] [Fintype τ]
noncomputable def affineSubstitution (b:σ→ℂ) (B:σ→τ→ℂ) :
    Poly σ →ₐ[ℂ] Poly τ :=
  MvPolynomial.aeval (fun v => C (b v) + ∑ w:τ, C (B v w)*X w)
end AffineSubstitution
end PermanentBorder
namespace PermanentBorder
open MvPolynomial Filter
open scoped Topology
section ScalarNormalization
variable {σ:Type*} [Fintype σ]
end ScalarNormalization
end PermanentBorder
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector
open MvPolynomial
variable {n R:Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
noncomputable def allOnes (V:Type*) [Fintype V] : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)
@[simp] theorem allOnes_apply {V:Type*} [Fintype V] (i:V) : allOnes V i=1:=rfl
noncomputable def edgeE (e:n × n) : (n ⊕ n) →₀ ℕ :=
  Finsupp.single (.inl e.1) 1+Finsupp.single (.inr e.2) 1
noncomputable def occup (S:Finset (n × n)) : (n ⊕ n) →₀ ℕ :=
  ∑ e ∈ S, edgeE e
omit [Fintype n] in
 theorem occupancy_left (S:Finset (n × n)) (i:n) :
    occup S (.inl i)=(S.filter (fun e => e.1=i)).card:=by
  classical
  rw [Finset.card_filter]
  simp only [occup, Finsupp.finsetSum_apply, edgeE, Finsupp.add_apply,
    Finsupp.single_apply, Sum.inl.injEq, Sum.inr_ne_inl,
    ite_false, add_zero]
omit [Fintype n] in
 theorem occupancy_right (S:Finset (n × n)) (j:n) :
    occup S (.inr j)=(S.filter (fun e => e.2=j)).card:=by
  classical
  rw [Finset.card_filter]
  simp only [occup, Finsupp.finsetSum_apply, edgeE, Finsupp.add_apply,
    Finsupp.single_apply, Sum.inr.injEq, Sum.inl_ne_inr,
    ite_false, zero_add]
noncomputable def permG (σ:Equiv.Perm n) : Finset (n × n) :=
  Finset.univ.image (fun j => (σ j,j))
@[simp] theorem mem_permGraph (σ:Equiv.Perm n) (i j:n) :
    (i,j) ∈ permG σ↔σ j=i:=by
  simp [permG, eq_comm]
 theorem permGraph_injective:Function.Injective (permG (n:=n)):=by
  intro σ τ h
  ext j
  have hmem:(σ j,j) ∈ permG σ:=by simp
  rw [h] at hmem
  exact (mem_permGraph τ _ _).mp hmem |>.symm
 theorem occupancy_permGraph (σ:Equiv.Perm n) :
    occup (permG σ)=allOnes (n ⊕ n):=by
  classical
  ext v
  cases v with
  | inl i =>
    rw [occupancy_left, allOnes_apply]
    apply Finset.card_eq_one.mpr
    refine ⟨(i,σ.symm i), ?_⟩
    ext ⟨r,c⟩
    simp only [Finset.mem_filter, mem_permGraph, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂, σ.injective ((h₁.trans h₂).trans (σ.apply_symm_apply i).symm)⟩
    · rintro ⟨rfl,rfl⟩
      simp
  | inr j =>
    rw [occupancy_right, allOnes_apply]
    apply Finset.card_eq_one.mpr
    refine ⟨(σ j,j), ?_⟩
    ext ⟨r,c⟩
    simp only [Finset.mem_filter, mem_permGraph, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact ⟨h₁.symm,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
 theorem unique_column {S:Finset (n × n)}
    (h:occup S=allOnes (n ⊕ n)) (j:n) :
    ∃! i, (i,j) ∈ S:=by
  have hc:(S.filter (fun e => e.2=j)).card=1:=by
    rw [← occupancy_right, h, allOnes_apply]
  obtain ⟨⟨r,c⟩, hset⟩ := Finset.card_eq_one.mp hc
  have hm:(r,c) ∈ S.filter (fun e => e.2=j):=by simp [hset]
  obtain ⟨hr, rfl⟩ := Finset.mem_filter.mp hm
  refine ⟨r, hr, ?_⟩
  intro i hi
  have hmem:(i,c) ∈ S.filter (fun e => e.2=c):=by simp [hi]
  rw [hset] at hmem
  exact congrArg Prod.fst (Finset.mem_singleton.mp hmem)
 theorem unique_row {S:Finset (n × n)}
    (h:occup S=allOnes (n ⊕ n)) (i:n) :
    ∃! j, (i,j) ∈ S:=by
  have hc:(S.filter (fun e => e.1=i)).card=1:=by
    rw [← occupancy_left, h, allOnes_apply]
  obtain ⟨⟨r,c⟩, hset⟩ := Finset.card_eq_one.mp hc
  have hm:(r,c) ∈ S.filter (fun e => e.1=i):=by simp [hset]
  obtain ⟨hmem0, rfl⟩ := Finset.mem_filter.mp hm
  refine ⟨c, hmem0, ?_⟩
  intro j hj
  have hmem:(r,j) ∈ S.filter (fun e => e.1=r):=by simp [hj]
  rw [hset] at hmem
  exact congrArg Prod.snd (Finset.mem_singleton.mp hmem)
 theorem occupancy_eq_iff {S:Finset (n × n)} :
    occup S=allOnes (n ⊕ n) ↔ ∃ σ:Equiv.Perm n, S=permG σ:=by
  classical
  constructor
  · intro h
    choose f hf hfu using unique_column h
    have hinj:Function.Injective f:=by
      intro i j hij
      obtain ⟨c,hc,hcu⟩ := unique_row h (f i)
      exact (hcu i (hf i)).trans (hcu j (hij ▸ hf j)).symm
    have hsurj:Function.Surjective f:=Finite.surjective_of_injective hinj
    let σ:Equiv.Perm n:=Equiv.ofBijective f ⟨hinj,hsurj⟩
    refine ⟨σ, ?_⟩
    ext ⟨r,c⟩
    rw [mem_permGraph]
    change (r,c) ∈ S↔f c=r
    constructor
    · intro hr
      exact (hfu c r hr).symm
    · rintro rfl
      exact hf c
  · rintro ⟨σ,rfl⟩
    exact occupancy_permGraph σ
noncomputable def edgeP (M:Matrix n n R) : MvPolynomial (n ⊕ n) R :=
  ∏ e:n × n, (1+monomial (edgeE e) (M e.1 e.2))
omit [DecidableEq n] in
 theorem edgeProduct_expansion (M:Matrix n n R) :
    edgeP M = ∑ S:Finset (n × n),
      monomial (occup S) (∏ e ∈ S, M e.1 e.2):=by
  classical
  simp only [edgeP, add_comm (1:MvPolynomial (n ⊕ n) R)]
  rw [Finset.prod_add_one]
  simp only [← monomial_sum_prod, occup, Finset.powerset_univ]
 theorem edgeProduct_permanent (M:Matrix n n R) :
    (edgeP M).coeff (allOnes (n ⊕ n))=M.permanent:=by
  classical
  rw [edgeProduct_expansion, coeff_sum]
  simp only [coeff_monomial]
  let good:=Finset.univ.filter (fun S:Finset (n × n) => occup S=allOnes (n ⊕ n))
  have hgood:good=Finset.univ.image (permG (n:=n)):=by
    ext S
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, occupancy_eq_iff]
    exact ⟨fun ⟨σ,h⟩ => ⟨σ,h.symm⟩, fun ⟨σ,h⟩ => ⟨σ,h.symm⟩⟩
  calc
    (∑ S:Finset (n × n), if occup S=allOnes (n ⊕ n) then ∏ e ∈ S, M e.1 e.2 else 0) =
        ∑ S ∈ good, ∏ e ∈ S, M e.1 e.2:=by rw [Finset.sum_filter]
    _ = ∑ σ:Equiv.Perm n, ∏ e ∈ permG σ, M e.1 e.2:=by
      rw [hgood, Finset.sum_image]
      exact fun σ _ τ _ h => permGraph_injective h
    _=M.permanent:=by
      unfold Matrix.permanent
      apply Finset.sum_congr rfl
      intro σ _
      unfold permG
      rw [Finset.prod_image]
      intro i _ j _ hij
      exact congrArg Prod.snd hij
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I J R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
 theorem coeff_separate_univariate (p:I→Polynomial R) (d:I →₀ ℕ) :
    (∏ i, Polynomial.eval₂ C (X i) (p i) : MvPolynomial I R).coeff d =
      ∏ i, (p i).coeff (d i):=by
  classical
  have hexp (i:I) : Polynomial.eval₂ C (X i) (p i) =
      ∑ k ∈ (p i).support, C ((p i).coeff k)*X i^k:=by
    conv_lhs => rw [Polynomial.as_sum_support (p i)]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
  have heq (k:I→ℕ) : d=Finsupp.indicator Finset.univ (fun i _ => k i)↔k=d:=by
    simp only [Finsupp.ext_iff, Finsupp.indicator_of_mem (Finset.mem_univ _),
      funext_iff, eq_comm]
  simp_rw [heq]
  rw [Finset.sum_eq_single (fun i => d i)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hd
    have hnot:¬ ∀ i, d i ∈ (p i).support:=by
      simpa only [Fintype.mem_piFinset] using hd
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    simp only [Polynomial.mem_support_iff, not_not] at hi
    simp only [ite_true, mul_one]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hi
 theorem coeff_one_edge_factors (s:Finset J) (a:J→R) :
    (∏ j ∈ s, (1+Polynomial.C (a j)*Polynomial.X)).coeff 1 = ∑ j ∈ s, a j:=by
  classical
  have hzero (t:Finset J) :
      (∏ j ∈ t, (1+Polynomial.C (a j)*Polynomial.X)).coeff 0=1:=by
    rw [Polynomial.coeff_zero_prod]
    simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X]
  induction s using Finset.induction_on with
  | empty => norm_num [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_mul, one_mul,
      Polynomial.coeff_add, mul_assoc, mul_comm Polynomial.X,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hzero, ih, mul_one]
    exact add_comm _ _
 theorem coeff_row_edge_product [Fintype J] (a:I→J→R) :
    (∏ i, ∏ j, (1+C (a i j)*X i) : MvPolynomial I R).coeff
        (Finsupp.equivFunOnFinite.symm (fun _ => 1)) =
      ∏ i, ∑ j, a i j:=by
  classical
  let p:I→Polynomial R:=fun i => ∏ j, (1+Polynomial.C (a i j)*Polynomial.X)
  have hp (i:I) : Polynomial.eval₂ C (X i) (p i) = ∏ j, (1+C (a i j)*X i):=by
    simp only [p, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [← show (∏ i, Polynomial.eval₂ C (X i) (p i)) =
      (∏ i, ∏ j, (1+C (a i j)*X i)) from Finset.prod_congr rfl (fun i _ => hp i),
      coeff_separate_univariate]
  apply Finset.prod_congr rfl
  intro i _
  exact coeff_one_edge_factors Finset.univ (a i)
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {A B R:Type*} [CommSemiring R]
 theorem sumRingEquiv_monomial (d:A →₀ ℕ) (e:B →₀ ℕ) (r:R) :
    sumRingEquiv R A B (monomial (d.sumElim e) r)=monomial d (monomial e r):=by
  simp [sumRingEquiv, monomial]
 theorem coeff_nested (p:MvPolynomial (A ⊕ B) R) (d:A →₀ ℕ) (e:B →₀ ℕ) :
    p.coeff (d.sumElim e)=((sumRingEquiv R A B p).coeff d).coeff e:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
  | monomial f r =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective f
    have hab:Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)=a.sumElim b:=by
      ext x; cases x <;> rfl
    rw [hab, sumRingEquiv_monomial]
    simp only [coeff_monomial]
    have habde:a.sumElim b=d.sumElim e↔a=d∧b=e:=by
      constructor
      · intro h; constructor
        · ext x; exact congrArg (fun f => f (Sum.inl x)) h
        · ext x; exact congrArg (fun f => f (Sum.inr x)) h
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [habde]
    by_cases ha:a=d <;> by_cases hb:b=e <;> simp [ha, hb]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
omit [DecidableEq I] in
 theorem edgeProduct_nested (M:Matrix I I R) :
    sumRingEquiv R I I (edgeP M) =
      ∏ i, ∏ j, (1+C (C (M i j)*X j)*X i):=by
  classical
  have hm (i j:I) : monomial (edgeE (i,j)) (M i j) =
      C (M i j)*X (.inl i)*X (.inr j):=by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
    simp only [mul_one, edgeE]
  simp only [edgeP, map_prod, map_add, map_one]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [hm]
  simp [mul_comm, mul_left_comm]
 theorem row_product_permanent (M:Matrix I I R) :
    (∏ i, ∑ j, C (M i j)*X j).coeff (allOnes I)=M.permanent:=by
  rw [← edgeProduct_permanent]
  have hones:allOnes (I ⊕ I)=(allOnes I).sumElim (allOnes I):=by
    ext i; cases i <;> rfl
  rw [hones, coeff_nested, edgeProduct_nested]
  exact congrArg (fun (p:MvPolynomial I R) => p.coeff (allOnes I))
    (coeff_row_edge_product (fun i j => C (M i j)*X j)).symm
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I E R:Type*} [Fintype I] [Fintype E] [DecidableEq I] [CommSemiring R]
noncomputable def graph (src dst:E→I) (w:E→R) : Matrix I I R :=
  fun i j => ∑ e, if src e=i∧dst e=j then w e else 0
 theorem graph_row_sum (src dst:E→I) (w:E→R) (i:I) :
    (∑ e, if src e=i then C (w e)*X (dst e) else 0:MvPolynomial I R) =
      ∑ j, C (graph src dst w i j)*X j:=by
  classical
  simp only [graph, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h:src e=i
  · simp only [h, true_and, apply_ite, map_zero, ite_mul, zero_mul]
    simp
  · simp [h]
 theorem coeff_graph_edges (src dst:E→I) (w:E→R) :
    (∏ e, (1+monomial (edgeE (src e,dst e)) (w e))).coeff
      (allOnes (I ⊕ I))=(graph src dst w).permanent:=by
  classical
  have hm (e:E) : monomial (edgeE (src e,dst e)) (w e) =
      C (w e)*X (.inl (src e))*X (.inr (dst e)):=by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
    simp only [mul_one, edgeE]
  have hones:allOnes (I ⊕ I)=(allOnes I).sumElim (allOnes I):=by
    ext x; cases x <;> rfl
  rw [hones, coeff_nested]
  simp only [map_prod, map_add, map_one, hm, map_mul,
    sumRingEquiv_C, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  have hf (e:E) : (1+C (C (w e))*X (src e)*C (X (dst e)) :
      MvPolynomial I (MvPolynomial I R)) =
      ∏ i, (1+C (if src e=i then C (w e)*X (dst e) else 0)*X i):=by
    rw [Finset.prod_eq_single (src e)]
    · simp [map_mul, mul_comm, mul_left_comm]
    · intro i hi hie
      simp [Ne.symm hie]
    · simp
  simp_rw [hf]
  rw [Finset.prod_comm]
  change (((_:MvPolynomial I (MvPolynomial I R)).coeff
    (Finsupp.equivFunOnFinite.symm (fun _ => 1))).coeff (allOnes I))=_
  rw [coeff_row_edge_product]
  simp_rw [graph_row_sum]
  exact row_product_permanent _
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {R:Type*} [CommRing R]
noncomputable def three:Fin 3 →₀ ℕ :=
  Finsupp.single 0 1+Finsupp.single 1 1+Finsupp.single 2 1
noncomputable def gadge (a b c d:R) : MvPolynomial (Fin 3) R :=
  (1+C a*X 0)*(1+C b*X 1) *
    (-X 0 - X 1+X 2+C c)*(-X 0 - X 1+X 2+C d) *
    (X 0+X 1+X 2)
 theorem coeff_gadgetAfterRows (a b c d:R) :
    (gadge a b c d).coeff three = -2+a*b*c*d:=by
  classical
  unfold gadge
  ring_nf
  have h2:(2:MvPolynomial (Fin 3) R)=C (2:R):=(map_ofNat C 2).symm
  have h3:(3:MvPolynomial (Fin 3) R)=C (3:R):=(map_ofNat C 3).symm
  simp only [h2, h3, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub,
    X, C_apply, monomial_pow, monomial_mul_monomial, coeff_monomial]
  have heq (x y:Fin 3 →₀ ℕ) : x=y↔x 0=y 0∧x 1=y 1∧x 2=y 2:=by
    rw [Finsupp.ext_iff]
    simp [Fin.forall_fin_succ]
  simp only [three, heq, Finsupp.add_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have h01:(0:Fin 3) ≠ 1:=by decide
  have h02:(0:Fin 3) ≠ 2:=by decide
  have h12:(1:Fin 3) ≠ 2:=by decide
  norm_num [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  ring
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {R:Type*} [CommRing R]
noncomputable def gadgetH:Matrix (Fin 3) (Fin 3) R := !![-1,-1,1; -1,-1,1; 1,1,1]
noncomputable def gadge0 (c d:R) : Fin 3→Option (Fin 3)→MvPolynomial (Fin 3) R :=
  fun i j => match j with
  | none => C (![c,d,0] i)
  | some j => C (gadgetH i j)*X j
noncomputable def gadge2 (a b c d:R) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) R) :=
  C ((1+C a*X 0)*(1+C b*X 1)) *
    ∏ i, ∏ j, (1+C (gadge0 c d i j)*X i)
 theorem gadgetNested_rows (a b c d:R) :
    (gadge2 a b c d).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) =
      gadge a b c d:=by
  classical
  rw [gadge2, coeff_C_mul, coeff_row_edge_product]
  simp only [Fin.prod_univ_succ, Fintype.prod_empty, mul_one, Fintype.sum_option,
    gadge0, Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
  simp [gadgetH, gadge]
  ring
noncomputable def gadge1 (a b c d:R) : MvPolynomial (Fin 3 ⊕ Fin 3) R :=
  (1+C a*X (.inr 0))*(1+C b*X (.inr 1)) *
    ∏ i, ((1+C (![c,d,0] i)*X (.inl i)) *
      ∏ j, (1+C (gadgetH i j)*X (.inr j)*X (.inl i)))
 theorem gadgetEdges_nested (a b c d:R) :
    sumRingEquiv R (Fin 3) (Fin 3) (gadge1 a b c d)=gadge2 a b c d:=by
  classical
  simp [gadge1, gadge2, map_prod, Fintype.prod_option, gadge0,
    map_mul, mul_assoc]
 theorem gadgetEdges_coefficient (a b c d:R) :
    (gadge1 a b c d).coeff (three.sumElim three) = -2+a*b*c*d:=by
  rw [coeff_nested, gadgetEdges_nested]
  have hones:three=Finsupp.equivFunOnFinite.symm (fun _ => 1):=by
    ext i; fin_cases i <;> simp [three]
  rw [hones, gadgetNested_rows, ← hones, coeff_gadgetAfterRows]
end PermanentBorder.Selector
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector
open MvPolynomial
variable {I J R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def blockExponent (d:I→J →₀ ℕ) : I × J →₀ ℕ :=
  ∑ i, (d i).mapDomain (fun j => (i,j))
omit [Fintype I] in
 theorem mapDomain_block_apply (d:J →₀ ℕ) (i k:I) (j:J) :
    d.mapDomain (fun j => (i,j)) (k,j)=if i=k then d j else 0:=by
  classical
  by_cases h:i=k
  · subst k
    simpa using Finsupp.mapDomain_apply_of_injective (fun a b h => congrArg Prod.snd h) d j
  · rw [ite_eq_right h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, ha⟩
    exact h (congrArg Prod.fst ha)
 @[simp] theorem blockExponent_apply (d:I→J →₀ ℕ) (i:I) (j:J) :
    blockExponent d (i,j)=d i j:=by
  classical
  simp only [blockExponent, Finsupp.finsetSum_apply, mapDomain_block_apply]
  simp
 theorem blockExponent_injective:Function.Injective (blockExponent (I:=I) (J:=J)):=by
  intro d e h
  funext i
  ext j
  simpa using congrArg (fun a:I × J →₀ ℕ => a (i,j)) h
 theorem coeff_independent_blocks (p:I→MvPolynomial J R) (d:I→J →₀ ℕ) :
    (∏ i, rename (fun j => (i,j)) (p i)).coeff (blockExponent d) =
      ∏ i, (p i).coeff (d i):=by
  classical
  have hexp (i:I) : rename (fun j => (i,j)) (p i) =
      ∑ k ∈ (p i).support, monomial (k.mapDomain (fun j => (i,j))) ((p i).coeff k):=by
    conv_lhs => rw [MvPolynomial.as_sum (p i)]
    simp only [map_sum, rename_monomial]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  change (∑ k ∈ Fintype.piFinset (fun i => (p i).support),
    if blockExponent k=blockExponent d then ∏ i, (p i).coeff (k i) else 0)=_
  simp only [blockExponent_injective.eq_iff]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k _ h; simp [h]
  · intro hd
    have hnot:¬ ∀ i, d i ∈ (p i).support:=by
      simpa only [Fintype.mem_piFinset] using hd
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    simp only [mem_support_iff, not_not] at hi
    simp only [ite_true]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommRing R]
 theorem eliminate_gadget_network (outside:R) (w a b c d:I→R) :
    (C outside * ∏ i, rename (fun j => (i,j))
      (gadge1 (-2*w i*a i) (b i) (c i) (d i))).coeff
        (blockExponent (fun (_:I) => three.sumElim three)) =
      outside*(-2:R)^Fintype.card I * ∏ i, (1+w i*a i*b i*c i*d i):=by
  rw [coeff_C_mul, coeff_independent_blocks]
  simp_rw [gadgetEdges_coefficient]
  have h (i:I) : (-2+(-2*w i*a i)*b i*c i*d i) =
      (-2:R)*(1+w i*a i*b i*c i*d i):=by ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I G E R:Type*} [Fintype E] [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [CommRing R]
abbrev Expan (I G:Type*):=I ⊕ (G × Fin 3)
abbrev Inter (G:Type*):=G × (Fin 3 ⊕ Fin 3)
abbrev Gadge:=Fin 2 ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))
abbrev Expan0 (E G:Type*):=E ⊕ (G × Gadge)
noncomputable def baseE (src dst:E→I) (ω:E→R) : MvPolynomial (I ⊕ I) R :=
  ∏ e, (1+monomial (edgeE (src e,dst e)) (ω e))
def verte:(Expan I G ⊕ Expan I G) ≃
    (Inter G ⊕ (I ⊕ I)) where
  toFun
  | .inl (.inl i) => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr i)
  | .inl (.inr (g,r)) => .inl (g,.inl r)
  | .inr (.inr (g,c)) => .inl (g,.inr c)
  invFun
  | .inr (.inl i) => .inl (.inl i)
  | .inr (.inr i) => .inr (.inl i)
  | .inl (g,.inl r) => .inl (.inr (g,r))
  | .inl (g,.inr c) => .inr (.inr (g,c))
  left_inv x:=by rcases x with (i|⟨g,r⟩)|(i|⟨g,c⟩) <;> rfl
  right_inv x:=by rcases x with ⟨g,r|c⟩|(i|j) <;> rfl
 theorem allOnes_map_equiv {A B:Type*} [Fintype A] [Fintype B] (e:A ≃ B) :
    (allOnes A).mapDomain e=allOnes B:=by
  classical
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  rfl
noncomputable def expan2 (src:E→I) (u₁ u₂:G→I) : Expan0 E G→Expan I G
  | .inl e => .inl (src e)
  | .inr (g,.inl b) => .inl (if b=0 then u₁ g else u₂ g)
  | .inr (g,.inr (.inl r)) => .inr (g,r)
  | .inr (g,.inr (.inr (r,_))) => .inr (g,r)
noncomputable def expan1 (dst:E→I) (v₁ v₂:G→I) : Expan0 E G→Expan I G
  | .inl e => .inl (dst e)
  | .inr (g,.inl b) => .inr (g,b.castLE (by decide))
  | .inr (g,.inr (.inl r)) => .inl (if r=0 then v₁ g else v₂ g)
  | .inr (g,.inr (.inr (_,c))) => .inr (g,c)
noncomputable def expan0 (ω:E→R) (w:G→R) : Expan0 E G→R
  | .inl e => ω e
  | .inr (g,.inl b) => if b=0 then -2*w g else 1
  | .inr (_,.inr (.inl r)) => if r=2 then 0 else 1
  | .inr (_,.inr (.inr (r,c))) => gadgetH r c
noncomputable def expan (src dst:E→I) (ω:E→R) (w:G→R)
    (u₁ u₂ v₁ v₂:G→I) : Matrix (Expan I G) (Expan I G) R :=
  graph (expan2 src u₁ u₂) (expan1 dst v₁ v₂) (expan0 ω w)
noncomputable def split0:MvPolynomial (Expan I G ⊕ Expan I G) R →+*
    MvPolynomial (Inter G) (MvPolynomial (I ⊕ I) R) :=
  (sumRingEquiv R _ _).toRingHom.comp ((rename verte).toRingHom)
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 @[simp] theorem splitPolynomial_C (a:R) :
    split0 (I:=I) (G:=G) (C a)=C (C a):=by
  simp [split0]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 @[simp] theorem splitPolynomial_outer_left (i:I) :
    split0 (G:=G) (X (.inl (.inl i)) : MvPolynomial _ R)=C (X (.inl i)):=by
  simp [split0, verte]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 @[simp] theorem splitPolynomial_outer_right (i:I) :
    split0 (G:=G) (X (.inr (.inl i)) : MvPolynomial _ R)=C (X (.inr i)):=by
  simp [split0, verte]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 @[simp] theorem splitPolynomial_inner_left (g:G) (r:Fin 3) :
    split0 (I:=I) (X (.inl (.inr (g,r))) : MvPolynomial _ R)=X (g,.inl r):=by
  simp [split0, verte]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 @[simp] theorem splitPolynomial_inner_right (g:G) (c:Fin 3) :
    split0 (I:=I) (X (.inr (.inr (g,c))) : MvPolynomial _ R)=X (g,.inr c):=by
  simp [split0, verte]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 theorem split_edge (i j:Expan I G) (a:R) :
    split0 (1+monomial (edgeE (i,j)) a) =
    1+split0 (C a)*split0 (X (.inl i))*split0 (X (.inr j)):=by
  have hm:monomial (edgeE (i,j)) a=C a*X (.inl i)*X (.inr j):=by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
    simp only [edgeE,mul_one]
  rw [hm, map_add, map_one, map_mul, map_mul]
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
 theorem gadget_factors (g:G) (w:R) (a b c d:I) :
    (∏ x:Fin 2,
        (1+C (C (if x=0 then -2*w else 1))*C (X (Sum.inl (if x=0 then a else b))) *
            X (g, Sum.inr (x.castLE (by decide))))) *
      ((∏ x:Fin 3, (1+C (C (if x=2 then 0 else 1))*X (g, Sum.inl x) *
          C (X (Sum.inr (if x=0 then c else d))))) *
        ∏ x:Fin 3, ∏ y:Fin 3, (1+C (C (gadgetH x y:R))*X (g, Sum.inl x)*X (g, Sum.inr y))) =
    rename (fun z => (g,z))
      (gadge1 (-2*C w*X (.inl a)) (X (.inl b)) (X (.inr c)) (X (.inr d))):=by
  classical
  simp only [gadge1, map_mul, map_prod, map_add, map_one, rename_C, rename_X]
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (·*·)
  · simp [Fin.prod_univ_succ, map_mul, mul_assoc, map_ofNat, neg_mul]
    ring
  · apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro i _
      fin_cases i <;> simp [mul_comm]
    · apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      have hc:C (gadgetH i j:R)=(gadgetH i j:MvPolynomial (I ⊕ I) R):=by
        fin_cases i <;> fin_cases j <;> simp [gadgetH]
      rw [hc]
      ac_rfl
omit [Fintype I] [DecidableEq I] [DecidableEq G] in
 theorem split_expanded_edges (src dst:E→I) (ω:E→R) (w:G→R) (u₁ u₂ v₁ v₂:G→I) :
    split0 (∏ e, (1+monomial
      (edgeE (expan2 src u₁ u₂ e, expan1 dst v₁ v₂ e)) (expan0 ω w e))) =
    C (baseE src dst ω) * ∏ g, rename (fun z => (g,z))
      (gadge1 (-2*C (w g)*X (.inl (u₁ g))) (X (.inl (u₂ g)))
        (X (.inr (v₁ g))) (X (.inr (v₂ g)))):=by
  classical
  simp only [map_prod, map_mul, Fintype.prod_sum_type, Fintype.prod_prod_type,
    split_edge, expan2, expan1, expan0, splitPolynomial_C,
    splitPolynomial_outer_left, splitPolynomial_outer_right,
    splitPolynomial_inner_left, splitPolynomial_inner_right]
  congr 1
  · simp only [baseE, map_prod, map_add, map_one]
    apply Finset.prod_congr rfl
    intro e _
    have hm:monomial (edgeE (src e,dst e)) (ω e) =
        C (ω e)*X (.inl (src e))*X (.inr (dst e)):=by
      rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
      simp only [edgeE, mul_one]
    rw [hm, map_mul, map_mul]
  · apply Finset.prod_congr rfl
    intro g _
    exact gadget_factors g (w g) (u₁ g) (u₂ g) (v₁ g) (v₂ g)
 theorem block_three_ones:blockExponent (fun (_:G) => three.sumElim three) =
    allOnes (Inter G):=by
  classical
  ext ⟨g,i⟩
  simp only [blockExponent, Finsupp.finsetSum_apply, mapDomain_block_apply]
  rw [Finset.sum_eq_single g]
  · simp only
    cases i with
    | inl i => fin_cases i <;> simp [three, allOnes]
    | inr i => fin_cases i <;> simp [three, allOnes]
  · intro b _ hb; simp [hb]
  · simp
omit [DecidableEq I] [DecidableEq G] in
 theorem splitPolynomial_top_coefficient
    (p:MvPolynomial (Expan I G ⊕ Expan I G) R) :
    p.coeff (allOnes _)=((split0 p).coeff (allOnes (Inter G))).coeff
      (allOnes (I ⊕ I)):=by
  have h:=coeff_rename_mapDomain verte verte.injective p (allOnes _)
  rw [allOnes_map_equiv] at h
  rw [← h]
  have ho:allOnes (Inter G ⊕ (I ⊕ I)) =
      (allOnes (Inter G)).sumElim (allOnes (I ⊕ I)):=by
    ext x; cases x <;> rfl
  rw [ho, coeff_nested]
  rfl
 theorem expanded_permanent (src dst:E→I) (ω:E→R) (w:G→R) (u₁ u₂ v₁ v₂:G→I) :
    (expan src dst ω w u₁ u₂ v₁ v₂).permanent =
      (-2:R)^Fintype.card G*(baseE src dst ω * ∏ g,
      (1+C (w g)*X (.inl (u₁ g))*X (.inl (u₂ g))*
        X (.inr (v₁ g))*X (.inr (v₂ g)))).coeff (allOnes (I ⊕ I)):=by
  rw [expan, ← coeff_graph_edges, splitPolynomial_top_coefficient,
    split_expanded_edges, ← block_three_ones]
  rw [eliminate_gadget_network]
  have hc:(-2:MvPolynomial (I ⊕ I) R)^Fintype.card G=C ((-2:R)^Fintype.card G):=by simp only [map_pow, map_neg, map_ofNat]
  rw [hc, mul_comm (baseE src dst ω), mul_assoc, coeff_C_mul]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
 theorem colored_diagonal_edges (M:Matrix I I R) (s t:I→R) :
    (edgeP M*(∏ i, (1+C (s i)*X (.inl i)*X (.inr i))) *
      (∏ i, (1+C (t i)*X (.inl i)*X (.inr i)))).coeff (allOnes (I ⊕ I)) =
      (M+Matrix.diagonal (fun i => s i+t i)).permanent:=by
  classical
  let src:(I × I) ⊕ (I ⊕ I)→I
    | .inl (i,_) => i
    | .inr (.inl i) => i
    | .inr (.inr i) => i
  let dst:(I × I) ⊕ (I ⊕ I)→I
    | .inl (_,j) => j
    | .inr (.inl i) => i
    | .inr (.inr i) => i
  let w:(I × I) ⊕ (I ⊕ I)→R
    | .inl (i,j) => M i j
    | .inr (.inl i) => s i
    | .inr (.inr i) => t i
  have hm (i:I) (r:R) : monomial (edgeE (i,i)) r =
      C r*X (.inl i)*X (.inr i):=by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
    simp only [edgeE,mul_one]
  have hpoly:(∏ e, (1+monomial (edgeE (src e,dst e)) (w e))) =
      edgeP M*(∏ i, (1+C (s i)*X (.inl i)*X (.inr i))) *
      (∏ i, (1+C (t i)*X (.inl i)*X (.inr i))):=by
    simp only [Fintype.prod_sum_type, src,dst,w,hm,edgeP,mul_assoc]
  rw [← hpoly, coeff_graph_edges]
  congr 1
  ext i j
  simp only [graph, Fintype.sum_sum_type, Fintype.sum_prod_type, src,dst,w,
    Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij:i=j
  · subst j
    simp [and_self, ite_and]
  · simp [hij, ite_and]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {A B R:Type*} [CommSemiring R]
 theorem coeff_commAlgEquiv (p:MvPolynomial A (MvPolynomial B R))
    (d:A →₀ ℕ) (e:B →₀ ℕ) :
    ((commAlgEquiv R A B p).coeff e).coeff d=(p.coeff d).coeff e:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp,hq]
  | monomial f r =>
    induction r using MvPolynomial.induction_on' with
    | add r s hr hs => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hr,hs]
    | monomial g x =>
      have h:commAlgEquiv R A B (monomial f (monomial g x)) =
          monomial g (monomial f x):=by
        exact AddMonoidAlgebra.commAlgEquiv_single_single ..
      rw [h]
      by_cases hf:f=d <;> by_cases hg:g=e <;> simp [coeff_monomial, hf,hg]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {A B R S:Type*} [CommSemiring R] [CommSemiring S]
 theorem commAlgEquiv_map_C (p:MvPolynomial A R) :
    commAlgEquiv R A B (map C p)=C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp,hq]
  | mul_X p i hp => simp [hp]
 theorem edgeProduct_map {I:Type*} [Fintype I] (M:Matrix I I R) (f:R →+* S) :
    edgeP (Matrix.of fun i j => f (M i j))=map f (edgeP M):=by
  simp [edgeP, map_prod, Matrix.of_apply]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def count (q:ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => q)
noncomputable def eleme (a:I→R) (q:ℕ) : R :=
  (∏ i, (1+Polynomial.C (a i)*Polynomial.X)).coeff q
noncomputable def diago (M:Matrix I I R) (θ:I→R) (q:ℕ) : R :=
  ((Matrix.of fun i j => C (M i j) : Matrix I I (MvPolynomial (Fin 2) R)) +
    (Matrix.diagonal (fun i => X (0:Fin 2)+C (θ i)*X 1) : Matrix I I (MvPolynomial (Fin 2) R))).permanent.coeff
    (count q)
omit [DecidableEq I] in
 theorem swap_colored_edge_product (M:Matrix I I R) (θ:I→R) :
    commAlgEquiv R (I ⊕ I) (Fin 2)
      (edgeP (Matrix.of fun i j => C (M i j)) *
        (∏ i, (1+C (X 0)*X (.inl i)*X (.inr i))) *
        (∏ i, (1+C (C (θ i)*X 1)*X (.inl i)*X (.inr i)))) =
    C (edgeP M)*(∏ i, (1+C (X (.inl i)*X (.inr i))*X 0)) *
      (∏ i, (1+C (C (θ i)*X (.inl i)*X (.inr i))*X 1)):=by
  rw [edgeProduct_map, map_mul, map_mul, commAlgEquiv_map_C]
  simp only [map_prod]
  apply congrArg₂ (·*·)
  · apply congrArg (C (edgeP M) * ·)
    apply Finset.prod_congr rfl
    intro i _
    simp only [map_add, map_one, map_mul, commAlgEquiv_C_X, commAlgEquiv_X]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    simp only [map_add, map_one, map_mul, commAlgEquiv_C, map_mul, map_C,
      map_X, commAlgEquiv_X]
    ring
omit [DecidableEq I] in
 theorem two_color_coefficient (e:R) (a b:I→R) (q:ℕ) :
    (C e*(∏ i, (1+C (a i)*X 0))*(∏ i, (1+C (b i)*X 1)) :
      MvPolynomial (Fin 2) R).coeff (count q) =
    e*eleme a q*eleme b q:=by
  let p:Fin 2→Polynomial R :=
    ![∏ i, (1+Polynomial.C (a i)*Polynomial.X),
      ∏ i, (1+Polynomial.C (b i)*Polynomial.X)]
  have h:(∏ x, Polynomial.eval₂ C (X x) (p x)) =
      (∏ i, (1+C (a i)*X (0:Fin 2)))*(∏ i, (1+C (b i)*X 1)):=by
    simp [p, Fin.prod_univ_succ, Polynomial.eval₂_finsetProd]
  rw [mul_assoc, ← h, coeff_C_mul, coeff_separate_univariate]
  simp [p, Fin.prod_univ_succ, eleme, count, mul_assoc]
 theorem diagonalCoefficient_boundary (M:Matrix I I R) (θ:I→R) (q:ℕ) :
    diago M θ q =
    (edgeP M*eleme (fun i => X (.inl i)*X (.inr i)) q *
      eleme (fun i => C (θ i)*X (.inl i)*X (.inr i)) q).coeff (allOnes (I ⊕ I)):=by
  have h:=colored_diagonal_edges (Matrix.of fun i j => C (M i j) : Matrix I I (MvPolynomial (Fin 2) R))
    (fun _ => X 0) (fun i => C (θ i)*X 1)
  apply_fun (fun p:MvPolynomial (Fin 2) R => p.coeff (count q)) at h
  rw [← coeff_commAlgEquiv, swap_colored_edge_product, two_color_coefficient] at h
  simpa only [diago] using h.symm
end PermanentBorder.Selector
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def subse (s:Finset I) : I →₀ ℕ :=
  Finsupp.indicator s (fun _ _ => 1)
omit [Fintype I] in
@[simp] theorem subsetExponent_apply (s:Finset I) (i:I) :
    subse s i=if i ∈ s then 1 else 0:=by
  classical
  by_cases h:i ∈ s <;> simp [subse, h]
omit [Fintype I] in
@[simp] theorem subsetExponent_support (s:Finset I) : (subse s).support=s:=by
  ext i; simp [Finsupp.mem_support_iff]
omit [Fintype I] in
@[simp] theorem subsetExponent_degree (s:Finset I) :
    (subse s).sum (fun _ m => m)=s.card:=by
  simp [Finsupp.sum, subsetExponent_apply]
omit [Fintype I] in
@[simp] theorem subsetExponent_multinomial (s:Finset I) :
    (subse s).multinomial=s.card.factorial:=by
  simp only [Finsupp.multinomial, Finsupp.sum, Finsupp.prod, subsetExponent_support,
    subsetExponent_apply]
  have hsum:(∑ x ∈ s, (if x ∈ s then 1 else 0))=s.card:=by simp
  have hprod:(∏ x ∈ s, (if x ∈ s then 1 else 0).factorial)=1:=by
    apply Finset.prod_eq_one
    intro x hx
    rw [ite_eq_left hx]; rfl
  simp only [id_eq, hsum, hprod, Nat.div_one]
 theorem coeff_gate_half (s:Finset I) (h:ℕ) :
    ((∑ i, X i:MvPolynomial I R)^h).coeff (subse s) =
      if s.card=h then (h.factorial:R) else 0:=by
  rw [coeff_sum_X_pow_of_fintype, subsetExponent_degree, subsetExponent_multinomial]
  split_ifs with hs
  · rw [hs]
  · simp
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {A B R:Type*} [CommSemiring R]
 theorem sumRingEquiv_monomial (d:A →₀ ℕ) (e:B →₀ ℕ) (r:R) :
    sumRingEquiv R A B (monomial (d.sumElim e) r)=monomial d (monomial e r):=by
  simp [sumRingEquiv, monomial]
 theorem coeff_nested (p:MvPolynomial (A ⊕ B) R) (d:A →₀ ℕ) (e:B →₀ ℕ) :
    p.coeff (d.sumElim e)=((sumRingEquiv R A B p).coeff d).coeff e:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
  | monomial f r =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective f
    have hab:Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)=a.sumElim b:=by
      ext x; cases x <;> rfl
    rw [hab, sumRingEquiv_monomial]
    simp only [coeff_monomial]
    have habde:a.sumElim b=d.sumElim e↔a=d∧b=e:=by
      constructor
      · intro h; constructor
        · ext x; exact congrArg (fun f => f (Sum.inl x)) h
        · ext x; exact congrArg (fun f => f (Sum.inr x)) h
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [habde]
    by_cases ha:a=d <;> by_cases hb:b=e <;> simp [ha, hb]
end PermanentBorder.Selector.Gates
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {A B R:Type*} [CommSemiring R]
 theorem sumRingEquiv_rename_inl (p:MvPolynomial A R) :
    sumRingEquiv R A B (rename Sum.inl p)=map C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
 theorem sumRingEquiv_rename_inr (p:MvPolynomial B R) :
    sumRingEquiv R A B (rename Sum.inr p)=C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
 theorem coeff_sum_product (p:MvPolynomial A R) (q:MvPolynomial B R)
    (d:A →₀ ℕ) (e:B →₀ ℕ) :
    (rename Sum.inl p*rename Sum.inr q).coeff (d.sumElim e)=p.coeff d*q.coeff e:=by
  rw [coeff_nested, map_mul, sumRingEquiv_rename_inl, sumRingEquiv_rename_inr,
    mul_comm, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul]
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I J R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
 theorem coeff_separate_univariate (p:I→Polynomial R) (d:I →₀ ℕ) :
    (∏ i, Polynomial.eval₂ C (X i) (p i) : MvPolynomial I R).coeff d =
      ∏ i, (p i).coeff (d i):=by
  classical
  have hexp (i:I) : Polynomial.eval₂ C (X i) (p i) =
      ∑ k ∈ (p i).support, C ((p i).coeff k)*X i^k:=by
    conv_lhs => rw [Polynomial.as_sum_support (p i)]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
  have heq (k:I→ℕ) : d=Finsupp.indicator Finset.univ (fun i _ => k i)↔k=d:=by
    simp only [Finsupp.ext_iff, Finsupp.indicator_of_mem (Finset.mem_univ _),
      funext_iff, eq_comm]
  simp_rw [heq]
  rw [Finset.sum_eq_single (fun i => d i)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hd
    have hnot:¬ ∀ i, d i ∈ (p i).support:=by
      simpa only [Fintype.mem_piFinset] using hd
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    simp only [Polynomial.mem_support_iff, not_not] at hi
    simp only [ite_true, mul_one]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hi
 theorem coeff_one_edge_factors (s:Finset J) (a:J→R) :
    (∏ j ∈ s, (1+Polynomial.C (a j)*Polynomial.X)).coeff 1 = ∑ j ∈ s, a j:=by
  classical
  have hzero (t:Finset J) :
      (∏ j ∈ t, (1+Polynomial.C (a j)*Polynomial.X)).coeff 0=1:=by
    rw [Polynomial.coeff_zero_prod]
    simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X]
  induction s using Finset.induction_on with
  | empty => norm_num [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_mul, one_mul,
      Polynomial.coeff_add, mul_assoc, mul_comm Polynomial.X,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hzero, ih, mul_one]
    exact add_comm _ _
 theorem coeff_row_edge_product [Fintype J] (a:I→J→R) :
    (∏ i, ∏ j, (1+C (a i j)*X i) : MvPolynomial I R).coeff
        (Finsupp.equivFunOnFinite.symm (fun _ => 1)) =
      ∏ i, ∑ j, a i j:=by
  classical
  let p:I→Polynomial R:=fun i => ∏ j, (1+Polynomial.C (a i j)*Polynomial.X)
  have hp (i:I) : Polynomial.eval₂ C (X i) (p i) = ∏ j, (1+C (a i j)*X i):=by
    simp only [p, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [← show (∏ i, Polynomial.eval₂ C (X i) (p i)) =
      (∏ i, ∏ j, (1+C (a i j)*X i)) from Finset.prod_congr rfl (fun i _ => hp i),
      coeff_separate_univariate]
  apply Finset.prod_congr rfl
  intro i _
  exact coeff_one_edge_factors Finset.univ (a i)
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def gateO (h:ℕ) : MvPolynomial (I ⊕ I) R :=
  rename Sum.inl ((∑ i, X i)^h)*rename Sum.inr ((∑ i, X i)^h)
 theorem coeff_gateOuter (s:Finset I) (h:ℕ) :
    (gateO (R:=R) h).coeff ((subse s).sumElim (subse s)) =
      if s.card=h then (h.factorial:R)^2 else 0:=by
  rw [gateO, coeff_sum_product, coeff_gate_half]
  split_ifs <;> simp [pow_two]
noncomputable def gateC0 (h:ℕ) :
    (Fin h ⊕ Fin h)→I→MvPolynomial (I ⊕ I) R :=
  fun v i => match v with
  | .inl _ => X (.inr i)
  | .inr _ => X (.inl i)
noncomputable def gateC (h:ℕ) :
    MvPolynomial (Fin h ⊕ Fin h) (MvPolynomial (I ⊕ I) R) :=
  ∏ v, ∏ i, (1+C (gateC0 h v i)*X v)
omit [DecidableEq I] in
 theorem gateCrossEdges_coefficient (h:ℕ) :
    (gateC (I:=I) (R:=R) h).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ => 1))=gateO h:=by
  rw [gateC, coeff_row_edge_product]
  simp [Fintype.prod_sum_type, gateC0, gateO, map_pow, map_sum, mul_comm]
 theorem subsetExponent_add_compl (s:Finset I) :
    subse sᶜ+subse s=subse Finset.univ:=by
  ext i
  by_cases hi:i ∈ s <;> simp [hi]
 theorem coeff_gate_prescribed_distinguished (s:Finset I) (h:ℕ) :
    ((gateO (R:=R) h) *
      monomial ((subse s).sumElim (subse s)) 1).coeff
      ((subse Finset.univ).sumElim (subse Finset.univ)) =
        if Fintype.card I - s.card=h then (h.factorial:R)^2 else 0:=by
  have heq:(subse Finset.univ).sumElim (subse Finset.univ) =
      ((subse sᶜ).sumElim (subse sᶜ)) +
      ((subse s).sumElim (subse s)):=by
    rw [← subsetExponent_add_compl s]
    ext i; cases i <;> rfl
  rw [heq, coeff_mul_monomial, mul_one, coeff_gateOuter, Finset.card_compl]
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def paire (i:I) : I ⊕ I →₀ ℕ :=
  (Finsupp.single i 1).sumElim (Finsupp.single i 1)
omit [Fintype I] in
 theorem sum_pairedExponent (s:Finset I) :
    (∑ i ∈ s, paire i)=(subse s).sumElim (subse s):=by
  classical
  ext v
  cases v with
  | inl i => simp [paire, Finsupp.finsetSum_apply, Finsupp.sumElim_inl,
      Finsupp.single_apply, eq_comm]
  | inr i => simp [paire, Finsupp.finsetSum_apply, Finsupp.sumElim_inr,
      Finsupp.single_apply, eq_comm]
 theorem independent_boundary_expansion (a:I→R) :
    (∏ i, (1+monomial (paire i) (a i))) =
      ∑ s:Finset I, monomial ((subse s).sumElim (subse s)) (∏ i ∈ s, a i):=by
  classical
  simp only [add_comm (1:MvPolynomial (I ⊕ I) R)]
  rw [Finset.prod_add_one]
  simp only [← monomial_sum_prod, sum_pairedExponent, Finset.powerset_univ]
omit [DecidableEq I] in
 theorem univariate_boundary_coefficient (a:I→R) (q:ℕ) :
    (∏ i, (1+Polynomial.C (a i)*Polynomial.X)).coeff q =
      ∑ s:Finset I, if s.card=q then ∏ i ∈ s, a i else 0:=by
  classical
  simp only [add_comm (1:Polynomial R)]
  rw [Finset.prod_add_one]
  simp only [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Polynomial.finsetSum_coeff,
    eq_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.powerset_univ]
 theorem gate_filters_prescribed_count (a:I→R) (q:ℕ) (hq:q ≤ Fintype.card I) :
    (gateO (Fintype.card I-q) * ∏ i, (1+monomial (paire i) (a i))).coeff
      ((subse Finset.univ).sumElim (subse Finset.univ)) =
      ((Fintype.card I-q).factorial:R)^2 *
        (∏ i, (1+Polynomial.C (a i)*Polynomial.X)).coeff q:=by
  classical
  rw [independent_boundary_expansion, Finset.mul_sum, coeff_sum,
    univariate_boundary_coefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hm (e:I ⊕ I →₀ ℕ) (a:R) : monomial e a=C a*monomial e 1:=by simp only [C_mul_monomial, mul_one]
  rw [hm, ← mul_assoc, mul_comm (gateO _), mul_assoc, coeff_C_mul,
    coeff_gate_prescribed_distinguished]
  have hcard:s.card ≤ Fintype.card I:=Finset.card_le_univ s
  have heq:Fintype.card I - s.card=Fintype.card I - q↔s.card=q:=by omega
  simp only [heq]
  split_ifs <;> simp [mul_comm]
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I J R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {I C R:Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] [CommSemiring R]
end PermanentBorder.Selector.Gates
namespace PermanentBorder.Selector.Gates
open MvPolynomial
variable {A B I R:Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
noncomputable def allOnes (A:Type*) [Fintype A] : A →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)
 theorem allOnes_map_equiv [Fintype A] [Fintype B] (e:A ≃ B) :
    (allOnes A).mapDomain e=allOnes B:=by
  classical
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  rfl
 theorem allOnes_sum [Fintype A] [Fintype B] :
    allOnes (A ⊕ B)=(allOnes A).sumElim (allOnes B):=by
  ext v; cases v <;> rfl
 theorem subset_univ_ones:subse (Finset.univ:Finset I)=allOnes I:=by
  ext i
  simp [allOnes]
def sumSq:((A ⊕ B) ⊕ (A ⊕ B)) ≃ ((B ⊕ B) ⊕ (A ⊕ A)) where
  toFun
  | .inl (.inl i) => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr i)
  | .inl (.inr j) => .inl (.inl j)
  | .inr (.inr j) => .inl (.inr j)
  invFun
  | .inr (.inl i) => .inl (.inl i)
  | .inr (.inr i) => .inr (.inl i)
  | .inl (.inl j) => .inl (.inr j)
  | .inl (.inr j) => .inr (.inr j)
  left_inv x:=by rcases x with (i|j)|(i|j) <;> rfl
  right_inv x:=by rcases x with (i|j)|(i|j) <;> rfl
noncomputable def fullG (a:I→R) (h:ℕ) :
    MvPolynomial ((I ⊕ Fin h) ⊕ (I ⊕ Fin h)) R :=
  (∏ i, ∏ j, (1+X (.inl (.inl i))*X (.inr (.inr j)))) *
  (∏ j, ∏ i, (1+X (.inl (.inr j))*X (.inr (.inl i)))) *
  ∏ i, (1+C (a i)*X (.inl (.inl i))*X (.inr (.inl i)))
 theorem full_gate_split (a:I→R) (h:ℕ) :
    sumRingEquiv R (Fin h ⊕ Fin h) (I ⊕ I)
      (rename sumSq (fullG a h)) =
    gateC h*C (∏ i, (1+monomial (paire i) (a i))):=by
  classical
  simp only [fullG, map_mul, map_prod, map_add, map_one, rename_X, rename_C]
  simp only [sumSq, Equiv.coe_fn_mk, sumRingEquiv_X_inl, sumRingEquiv_X_inr, sumRingEquiv_C]
  apply congrArg₂ (·*·)
  · simp only [gateC, Fintype.prod_sum_type, gateC0]
    rw [mul_comm]
    apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_comm]
    · exact Finset.prod_comm
  · apply Finset.prod_congr rfl
    intro i _
    have hm:monomial (paire i) (a i)=C (a i)*X (.inl i)*X (.inr i):=by
      rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
      congr 1
      · ext v; cases v; simp [paire]
      · simp
    rw [hm, map_mul, map_mul]
 theorem full_gate_count (a:I→R) (q:ℕ) (hq:q ≤ Fintype.card I) :
    (fullG a (Fintype.card I-q)).coeff (allOnes _) =
    (((Fintype.card I-q).factorial:R)^2) *
      (∏ i, (1+Polynomial.C (a i)*Polynomial.X)).coeff q:=by
  have hr:=coeff_rename_mapDomain sumSq sumSq.injective
    (fullG a (Fintype.card I-q)) (allOnes _)
  rw [allOnes_map_equiv] at hr
  have hc:(gateC (I:=I) (R:=R) (Fintype.card I-q)).coeff
      (allOnes _)=gateO (Fintype.card I-q):=gateCrossEdges_coefficient _
  rw [← hr, allOnes_sum, coeff_nested, full_gate_split, mul_comm, coeff_C_mul, hc, mul_comm]
  rw [allOnes_sum, ← subset_univ_ones]
  exact gate_filters_prescribed_count a q hq
end PermanentBorder.Selector.Gates
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommRing R]
abbrev Selec (I:Type*) (h:ℕ):=I ⊕ (Fin 2 × (I ⊕ Fin h))
abbrev Selec2 (I:Type*) (h:ℕ):=(I × I) ⊕
  (Fin 2 × ((I × Fin h) ⊕ (Fin h × I)))
abbrev Selec1 (I:Type*) (h:ℕ):=Fin 2 × ((I ⊕ Fin h) ⊕ (I ⊕ Fin h))
noncomputable def selecd (h:ℕ) : Selec2 I h→Selec I h
  | .inl (i,_) => .inl i
  | .inr (c,.inl (i,_)) => .inr (c,.inl i)
  | .inr (c,.inr (j,_)) => .inr (c,.inr j)
noncomputable def selecc (h:ℕ) : Selec2 I h→Selec I h
  | .inl (_,i) => .inl i
  | .inr (c,.inl (_,j)) => .inr (c,.inr j)
  | .inr (c,.inr (_,i)) => .inr (c,.inl i)
noncomputable def selec3 (M:Matrix I I R) (h:ℕ) : Selec2 I h→R
  | .inl (i,j) => M i j
  | .inr _ => 1
noncomputable def selec6 (θ:I→R) (g:Fin 2 × I) : R :=
  if g.1=0 then 1 else θ g.2
noncomputable def selecb (h:ℕ) (g:Fin 2 × I) : Selec I h := .inl g.2
noncomputable def seleca (h:ℕ) (g:Fin 2 × I) : Selec I h := .inr (g.1,.inl g.2)
noncomputable def selec2 (M:Matrix I I R) (θ:I→R) (h:ℕ) :=
  expan (selecd h) (selecc h) (selec3 M h)
    (selec6 θ) (selecb h) (seleca h) (selecb h) (seleca h)
noncomputable def selec7 (M:Matrix I I R) (θ:I→R) (h:ℕ) :
    MvPolynomial (Selec I h ⊕ Selec I h) R :=
  baseE (selecd h) (selecc h) (selec3 M h) *
  ∏ g:Fin 2 × I, (1+C (selec6 θ g) *
    X (.inl (selecb h g))*X (.inl (seleca h g))*
    X (.inr (selecb h g))*X (.inr (seleca h g)))
def selec1 (h:ℕ) : (Selec I h ⊕ Selec I h) ≃
    (Selec1 I h ⊕ (I ⊕ I)) where
  toFun
  | .inl (.inl i) => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr i)
  | .inl (.inr (c,v)) => .inl (c,.inl v)
  | .inr (.inr (c,v)) => .inl (c,.inr v)
  invFun
  | .inr (.inl i) => .inl (.inl i)
  | .inr (.inr i) => .inr (.inl i)
  | .inl (c,.inl v) => .inl (.inr (c,v))
  | .inl (c,.inr v) => .inr (.inr (c,v))
  left_inv x:=by rcases x with (i|⟨c,v⟩)|(i|⟨c,v⟩) <;> rfl
  right_inv x:=by rcases x with ⟨c,v|v⟩|(i|i) <;> rfl
noncomputable def selec5 (h:ℕ) : MvPolynomial (Selec I h ⊕ Selec I h) R →+*
    MvPolynomial (Selec1 I h) (MvPolynomial (I ⊕ I) R) :=
  (sumRingEquiv R _ _).toRingHom.comp ((rename (selec1 h)).toRingHom)
omit [Fintype I] [DecidableEq I] in
@[simp] theorem selectorSplit_C (h:ℕ) (r:R) : selec5 (I:=I) h (C r)=C (C r):=by
  simp [selec5]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem selectorSplit_main_left (h:ℕ) (i:I) :
    selec5 h (X (.inl (.inl i)) : MvPolynomial _ R)=C (X (.inl i)):=by
  simp [selec5, selec1]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem selectorSplit_main_right (h:ℕ) (i:I) :
    selec5 h (X (.inr (.inl i)) : MvPolynomial _ R)=C (X (.inr i)):=by
  simp [selec5, selec1]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem selectorSplit_gate_left (h:ℕ) (c:Fin 2) (v:I ⊕ Fin h) :
    selec5 h (X (.inl (.inr (c,v))) : MvPolynomial _ R)=X (c,.inl v):=by
  simp [selec5, selec1]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem selectorSplit_gate_right (h:ℕ) (c:Fin 2) (v:I ⊕ Fin h) :
    selec5 h (X (.inr (.inr (c,v))) : MvPolynomial _ R)=X (c,.inr v):=by
  simp [selec5, selec1]
omit [DecidableEq I] in
 theorem selectorSplit_coeff (h:ℕ) (p:MvPolynomial (Selec I h ⊕ Selec I h) R) :
    p.coeff (allOnes _)=((selec5 h p).coeff (allOnes (Selec1 I h))).coeff (allOnes (I ⊕ I)):=by
  have hr:=coeff_rename_mapDomain (selec1 h) (selec1 h).injective p (allOnes _)
  rw [allOnes_map_equiv] at hr
  rw [← hr]
  have ho:allOnes (Selec1 I h ⊕ (I ⊕ I)) =
    (allOnes (Selec1 I h)).sumElim (allOnes (I ⊕ I)):=by ext v; cases v <;> rfl
  rw [ho, coeff_nested]
  rfl
noncomputable def selec (θ:I→R) (c:Fin 2) (i:I) : MvPolynomial (I ⊕ I) R :=
  C (selec6 θ (c,i))*X (.inl i)*X (.inr i)
omit [DecidableEq I] in
 theorem selectorSplit_base (M:Matrix I I R) (h:ℕ) :
    selec5 h (baseE (selecd h) (selecc h) (selec3 M h)) =
    C (edgeP M) * ∏ c:Fin 2,
      ((∏ i:I, ∏ j:Fin h, (1+X (c,.inl (.inl i))*X (c,.inr (.inr j)))) *
       (∏ j:Fin h, ∏ i:I, (1+X (c,.inl (.inr j))*X (c,.inr (.inl i))))):=by
  classical
  have hm (i j:Selec I h) (r:R) : monomial (edgeE (i,j)) r =
      C r*X (.inl i)*X (.inr j):=by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
    simp only [edgeE, mul_one]
  simp only [baseE, hm, map_prod, map_add, map_one, map_mul, Fintype.prod_sum_type,
    Fintype.prod_prod_type, selecd, selecc, selec3,
    selectorSplit_C, selectorSplit_main_left, selectorSplit_main_right,
    selectorSplit_gate_left, selectorSplit_gate_right, one_mul]
  apply congrArg₂ (·*·)
  · simp only [edgeP, Fintype.prod_prod_type, map_prod, map_add, map_one]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    have hx:monomial (edgeE (i,j)) (M i j)=C (M i j)*X (.inl i)*X (.inr j):=by
      rw [C_mul_X_eq_monomial, X, monomial_mul_monomial]
      simp only [edgeE, mul_one]
    rw [hx, map_mul, map_mul]
  · simp only
omit [DecidableEq I] in
 theorem selectorSplit_choices (θ:I→R) (h:ℕ) :
    selec5 h (∏ g:Fin 2 × I, (1+C (selec6 θ g) *
      X (.inl (selecb h g))*X (.inl (seleca h g))*
      X (.inr (selecb h g))*X (.inr (seleca h g)))) =
    ∏ c:Fin 2, ∏ i:I, (1+C (selec θ c i)*
      X (c,.inl (.inl i))*X (c,.inr (.inl i))):=by
  simp only [map_prod, map_add, map_one, map_mul, Fintype.prod_prod_type,
    selecb, seleca, selectorSplit_C, selectorSplit_main_left,
    selectorSplit_main_right, selectorSplit_gate_left, selectorSplit_gate_right,
    selec]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro i _
  ring
omit [DecidableEq I] in
 theorem selectorSplit_boundary (M:Matrix I I R) (θ:I→R) (h:ℕ) :
    selec5 h (selec7 M θ h) =
    C (edgeP M) * ∏ c:Fin 2, rename (fun v => (c,v))
      (Gates.fullG (selec θ c) h):=by
  rw [selec7, map_mul, selectorSplit_base, selectorSplit_choices, mul_assoc,
    ← Finset.prod_mul_distrib]
  apply congrArg (C (edgeP M)*·)
  apply Finset.prod_congr rfl
  intro c _
  simp only [Gates.fullG, map_mul, map_prod, map_add, map_one, rename_X, rename_C]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommRing R]
 theorem allOnes_block {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] :
    allOnes (A × B)=blockExponent (fun _:A => allOnes B):=by
  ext ⟨a,b⟩
  simp
 theorem two_gates_count (a:Fin 2→I→R) (q:ℕ) (hq:q ≤ Fintype.card I) :
    (∏ c:Fin 2, rename (fun v => (c,v))
      (Gates.fullG (a c) (Fintype.card I-q))).coeff (allOnes _) =
    (((Fintype.card I-q).factorial:R)^4) *
      (eleme (a 0) q*eleme (a 1) q):=by
  rw [allOnes_block, coeff_independent_blocks]
  have hc (c:Fin 2) : (Gates.fullG (a c) (Fintype.card I-q)).coeff (allOnes _) =
    (((Fintype.card I-q).factorial:R)^2)*eleme (a c) q :=
      Gates.full_gate_count (a c) q hq
  simp_rw [hc]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.succ_zero_eq_one]
  ring
 theorem selector_boundary_coeff (M:Matrix I I R) (θ:I→R) (q:ℕ)
    (hq:q ≤ Fintype.card I) :
    (selec7 M θ (Fintype.card I-q)).coeff (allOnes _) =
      (((Fintype.card I-q).factorial:R)^4)*diago M θ q:=by
  rw [selectorSplit_coeff, selectorSplit_boundary, coeff_C_mul, two_gates_count _ q hq]
  have h0:selec θ 0=fun i => X (.inl i)*X (.inr i):=by
    funext i; simp [selec, selec6]
  have h1:selec θ 1=fun i => C (θ i)*X (.inl i)*X (.inr i):=by
    funext i; simp [selec, selec6]
  rw [h0,h1]
  have hc:(((Fintype.card I-q).factorial:MvPolynomial (I ⊕ I) R)^4) =
    C (((Fintype.card I-q).factorial:R)^4):=by simp only [map_pow, map_natCast]
  rw [hc]
  have hp (p a b:MvPolynomial (I ⊕ I) R) (c:R) : p*(C c*(a*b))=C c*(p*a*b):=by ring
  rw [hp, coeff_C_mul, ← diagonalCoefficient_boundary]
 theorem selector_matrix_permanent (M:Matrix I I R) (θ:I→R) (q:ℕ)
    (hq:q ≤ Fintype.card I) :
    (selec2 M θ (Fintype.card I-q)).permanent =
    ((-2:R)^(2*Fintype.card I)*((Fintype.card I-q).factorial:R)^4) *
      diago M θ q:=by
  rw [selec2, expanded_permanent]
  change (-2:R)^Fintype.card (Fin 2 × I) *
    (selec7 M θ (Fintype.card I-q)).coeff (allOnes _)=_
  rw [selector_boundary_coeff M θ q hq]
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc]
omit [DecidableEq I] in
 theorem selector_matrix_card (q:ℕ) (hq:q ≤ Fintype.card I) :
    Fintype.card (Expan (Selec I (Fintype.card I-q)) (Fin 2 × I)) =
      11*Fintype.card I - 2*q:=by
  simp only [Expan, Selec, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {A B R:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [CommSemiring R]
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
 theorem rename_inner (p:MvPolynomial A R) :
    sumRingEquiv R A B (rename Sum.inl p)=map C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
 theorem rename_outer (p:MvPolynomial B R) :
    sumRingEquiv R A B (rename Sum.inr p)=C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
 theorem permanent_block_diagonal (P:Matrix A A R) (Q:Matrix B B R) :
    (Matrix.fromBlocks P 0 0 Q).permanent=P.permanent*Q.permanent:=by
  rw [← row_product_permanent]
  have hp:(∏ i, ∑ j, C (Matrix.fromBlocks P 0 0 Q i j)*X j) =
      rename Sum.inl (∏ i, ∑ j, C (P i j)*X j) *
      rename Sum.inr (∏ i, ∑ j, C (Q i j)*X j):=by
    simp [Fintype.prod_sum_type, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [hp]
  have hones:allOnes (A ⊕ B)=(allOnes A).sumElim (allOnes B):=by
    ext i; cases i <;> rfl
  rw [hones, coeff_nested, map_mul, rename_inner, rename_outer, mul_comm, coeff_C_mul,
    coeff_map, mul_comm, coeff_C_mul, row_product_permanent, row_product_permanent]
 theorem permanent_reindex_equiv (P:Matrix A A R) (e:B ≃ A) :
    (P.submatrix e e).permanent=P.permanent:=by
  classical
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ ?_
  intro σ
  simpa only [Matrix.submatrix_apply, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply] using
    (e.prod_comp (fun i => P ((Equiv.permCongr e σ) i) i))
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R:Type*} [Fintype I] [DecidableEq I] [CommRing R]
abbrev Selec0 (I:Type*) (h:ℕ):=Expan (Selec I h) (Fin 2 × I)
noncomputable def selec4 (M:Matrix I I R) (h:ℕ) :
    Matrix (Selec0 I h) (Selec0 I h) R
  | .inl (.inl i), .inl (.inl j) => M i j
  | _, _ => 0
 theorem selectorMatrix_affine (M:Matrix I I R) (θ:I→R) (h:ℕ)
    (r c:Selec0 I h) :
    selec2 M θ h r c=selec2 0 θ h r c+selec4 M h r c:=by
  classical
  simp only [selec2, expan, graph, Fintype.sum_sum_type,
    Fintype.sum_prod_type, expan0, selec3, expan2, expan1,
    selecd, selecc]
  rcases r with (a|a)|a <;> rcases c with (b|b)|b <;>
    simp [selec4, ite_and]
end PermanentBorder.Selector
namespace PermanentBorder.Selector
open MvPolynomial
variable {I R S:Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]
 theorem gadgetH_map (f:R →+* S) (r c:Fin 3) :
    f (gadgetH (R:=R) r c)=gadgetH r c:=by
  fin_cases r <;> fin_cases c <;> simp [gadgetH]
 theorem selectorMatrix_map (f:R →+* S) (M:Matrix I I R) (θ:I→R) (h:ℕ)
    (r c:Selec0 I h) :
    selec2 (M.map f) (fun i => f (θ i)) h r c=f (selec2 M θ h r c):=by
  classical
  simp only [selec2, expan, graph, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [apply_ite f, map_zero]
  split_ifs
  · rcases e with (⟨i,j⟩|⟨c,⟨i,j⟩|⟨j,i⟩⟩)|⟨g,b|r|⟨r,c⟩⟩ <;>
      simp only [expan0, selec3, Matrix.map_apply, selec6] <;>
      (try split_ifs) <;> simp_all [gadgetH_map, map_ofNat]
  · rfl
noncomputable def selec0 (h:ℕ) (ij:I × I) :
    Matrix (Selec0 I h) (Selec0 I h) R :=
  fun r c => if r = .inl (.inl ij.1)∧c = .inl (.inl ij.2) then 1 else 0
 theorem selectorLinearEntries_sum (M:Matrix I I R) (h:ℕ)
    (r c:Selec0 I h) :
    selec4 M h r c = ∑ ij, selec0 h ij r c*M ij.1 ij.2:=by
  classical
  rcases r with (a|a)|a <;> rcases c with (b|b)|b <;>
    simp [selec4, selec0, Fintype.sum_prod_type, ite_and]
 theorem selector_polynomial_affine (θ:I→R) (h:ℕ) (r c:Selec0 I h) :
    selec2 (Matrix.of fun i j => X (i,j)) (fun i => C (θ i)) h r c =
      C (selec2 0 θ h r c) +
        ∑ ij:I × I, C (selec0 h ij r c)*X ij:=by
  rw [selectorMatrix_affine]
  have hm:(0:Matrix I I R).map (C:R →+* MvPolynomial (I × I) R)=0:=by ext; simp
  rw [← hm, selectorMatrix_map]
  congr 1
  rw [selectorLinearEntries_sum]
  apply Finset.sum_congr rfl
  intro ij _
  unfold selec0
  split_ifs <;> simp_all
end PermanentBorder.Selector
namespace PermanentBorder
open MvPolynomial
variable {σ V T:Type*} [Fintype σ] [Fintype V] [DecidableEq V]
 theorem affineSubstitution_permanent (m:ℕ) (b:Variables m→ℂ)
    (B:Variables m→σ→ℂ) :
    affineSubstitution b B (perma m) =
      (Matrix.of fun i j => C (b (i,j)) + ∑ w, C (B (i,j) w)*X w).permanent:=by
  classical
  unfold perma affineSubstitution
  simp only [map_sum, map_prod, aeval_X]
  exact Matrix.permanent_transpose
    (Matrix.of fun i j => C (b (i,j)) + ∑ w, C (B (i,j) w)*X w)
omit [Fintype V] [DecidableEq V] in
 theorem polynomial_fromBlocks_affine [Fintype T] [DecidableEq T]
    (P:Matrix V V (Poly σ)) (A₀:Matrix V V ℂ) (A:σ→Matrix V V ℂ)
    (hP:∀ i j, P i j=C (A₀ i j) + ∑ w, C (A w i j)*X w)
    (i j:V ⊕ T) :
    Matrix.fromBlocks P 0 0 1 i j =
      C (Matrix.fromBlocks A₀ 0 0 (1:Matrix T T ℂ) i j) +
      ∑ w, C (Matrix.fromBlocks (A w) 0 0 (0:Matrix T T ℂ) i j)*X w:=by
  classical
  rcases i with i|i <;> rcases j with j|j
  · exact hP i j
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks, Matrix.one_apply]
 theorem exists_affine_permanent_padding (m:ℕ) (hm:Fintype.card V ≤ m)
    (P:Matrix V V (Poly σ)) (A₀:Matrix V V ℂ) (A:σ→Matrix V V ℂ)
    (hP:∀ i j, P i j=C (A₀ i j) + ∑ w, C (A w i j)*X w) :
    ∃ (b:Variables m→ℂ) (B:Variables m→σ→ℂ),
      affineSubstitution b B (perma m)=P.permanent:=by
  classical
  let T:=V ⊕ Fin (m-Fintype.card V)
  let e:Fin m ≃ T:=Fintype.equivOfCardEq (by
    simp only [T, Fintype.card_fin, Fintype.card_sum]
    omega)
  let C₀:Matrix T T ℂ:=Matrix.fromBlocks A₀ 0 0 1
  let A' : σ→Matrix T T ℂ:=fun w => Matrix.fromBlocks (A w) 0 0 0
  let P' : Matrix T T (Poly σ):=Matrix.fromBlocks P 0 0 1
  let b:Variables m→ℂ:=fun ij => C₀ (e ij.1) (e ij.2)
  let B:Variables m→σ→ℂ:=fun ij w => A' w (e ij.1) (e ij.2)
  refine ⟨b,B,?_⟩
  rw [affineSubstitution_permanent]
  have he:(Matrix.of fun i j => C (b (i,j)) + ∑ w, C (B (i,j) w)*X w) =
      P'.submatrix e e:=by
    funext i j
    exact (polynomial_fromBlocks_affine P A₀ A hP (e i) (e j)).symm
  rw [he, Selector.permanent_reindex_equiv, Selector.permanent_block_diagonal,
    Matrix.permanent_one, mul_one]
end PermanentBorder
namespace PermanentBorder
open MvPolynomial
noncomputable def coefficientPolynomial (k q:ℕ) (θ:Fin k→ℂ) : Poly (Variables k) :=
  Selector.diago (Matrix.of fun i j => X (i,j)) (fun i => C (θ i)) q
noncomputable def selec8 (k q:ℕ) : ℂ :=
  (-2)^(2*k)*((k-q).factorial:ℂ)^4
 theorem selectorScalar_ne_zero (k q:ℕ) : selec8 k q ≠ 0:=by
  unfold selec8
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
 theorem exists_selector_affine_projection (k q m:ℕ) (hq:q ≤ k)
    (hm:11*k-2*q ≤ m) (θ:Fin k→ℂ) :
    ∃ (b:Variables m→ℂ) (B:Variables m→Variables k→ℂ),
      affineSubstitution b B (perma m) =
        selec8 k q • coefficientPolynomial k q θ:=by
  classical
  let V:=Selector.Selec0 (Fin k) (Fintype.card (Fin k)-q)
  let P:Matrix V V (Poly (Variables k)) :=
    Selector.selec2 (Matrix.of fun i j => X (i,j)) (fun i => C (θ i)) (Fintype.card (Fin k)-q)
  have hcard:Fintype.card V=11*k-2*q:=by
    simpa only [V, Selector.Selec0, Fintype.card_fin] using
      (Selector.selector_matrix_card (I:=Fin k) q (by simpa using hq))
  obtain ⟨b,B,h⟩ := exists_affine_permanent_padding m (by omega:Fintype.card V ≤ m) P
    (Selector.selec2 0 θ (Fintype.card (Fin k)-q)) (Selector.selec0 (Fintype.card (Fin k)-q))
    (Selector.selector_polynomial_affine θ (Fintype.card (Fin k)-q))
  refine ⟨b,B,h.trans ?_⟩
  have he:=Selector.selector_matrix_permanent
    (Matrix.of fun i j:Fin k => (X (i,j) : Poly (Variables k)))
    (fun i => C (θ i)) q (by simpa using hq)
  simp only [Fintype.card_fin] at he
  change P.permanent=_ at he
  rw [he, smul_eq_C_mul]
  simp only [selec8, coefficientPolynomial, map_mul, map_pow, map_neg,
    map_ofNat, map_natCast]
end PermanentBorder
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector
open MvPolynomial
variable {A B R:Type*} [Fintype A] [Fintype B] [CommSemiring R]
 theorem weight_one_sumElim (d:A →₀ ℕ) (e:B →₀ ℕ) :
    Finsupp.weight (1:A ⊕ B→ℕ) (d.sumElim e) =
      Finsupp.weight (1:A→ℕ) d+Finsupp.weight (1:B→ℕ) e:=by
  simp only [Finsupp.weight_eq_sum, Pi.one_apply, smul_eq_mul, mul_one,
    Fintype.sum_sum_type, Finsupp.sumElim_inl, Finsupp.sumElim_inr]
 theorem homogeneous_coefficient {p:MvPolynomial (A ⊕ B) R} {r:ℕ}
    (hp:p.IsHomogeneous r) (d:A →₀ ℕ) :
    ((sumRingEquiv R A B p).coeff d).IsHomogeneous
      (r - Finsupp.weight (1:A→ℕ) d):=by
  intro e he
  rw [← coeff_nested] at he
  have hh:=hp he
  rw [weight_one_sumElim] at hh
  omega
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def unive (θ:I→R) :
    Matrix I I (MvPolynomial (Fin 2 ⊕ (I × I)) R) :=
  Matrix.of fun i j => X (.inr (i,j)) +
    if i=j then X (.inl 0)+C (θ i)*X (.inl 1) else 0
 theorem universalHomogeneousPencil_permanent (θ:I→R) :
    (unive θ).permanent.IsHomogeneous (Fintype.card I):=by
  classical
  unfold Matrix.permanent
  apply IsHomogeneous.sum
  intro σ _
  convert IsHomogeneous.prod Finset.univ
    (fun i => unive θ (σ i) i) (fun _ => 1) ?_ using 1 <;> try simp
  intro i _
  apply IsHomogeneous.add (isHomogeneous_X _ _)
  split_ifs
  · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_zero _ _ _
 theorem coefficientPolynomial_homogeneous (θ:I→R) (q:ℕ) :
    (diago (Matrix.of fun i j => (X (i,j) : MvPolynomial (I × I) R))
      (fun i => C (θ i)) q).IsHomogeneous (Fintype.card I - 2*q):=by
  classical
  have hm:sumRingEquiv R (Fin 2) (I × I) (unive θ).permanent =
      ((Matrix.of fun i j => C (X (i,j))) +
        Matrix.diagonal (fun i => X (0:Fin 2)+C (C (θ i))*X 1)).permanent:=by
    unfold Matrix.permanent
    simp only [map_sum, map_prod]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi:σ i=i
    · simp [unive, hi]
    · simp [unive, hi]
  have hw:Finsupp.weight (1:Fin 2→ℕ) (count q)=2*q:=by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, count]
  have h:=homogeneous_coefficient (universalHomogeneousPencil_permanent θ) (count q)
  rw [hm, hw] at h
  exact h
end PermanentBorder.Selector
namespace PermanentBorder.HomogeneousPadding
open MvPolynomial
variable {σ τ R:Type*} [Fintype σ] [CommRing R]
variable [Fintype τ]
end PermanentBorder.HomogeneousPadding
namespace PermanentBorder
open MvPolynomial
end PermanentBorder
namespace PermanentBorder.Selector
open MvPolynomial
lemma diama {I R S:Type*} [Fintype I] [DecidableEq I]
    [CommSemiring R] [CommSemiring S] (φ:R →+* S)
    (M:Matrix I I R) (θ:I→R) (q:ℕ) :
    φ (diago M θ q) =
      diago (fun i j => φ (M i j)) (fun i => φ (θ i)) q:=by
  classical
  unfold diago
  rw [← coeff_map]
  apply congrArg (fun polynomial:MvPolynomial (Fin 2) S => polynomial.coeff (count q))
  unfold Matrix.permanent
  simp only [map_sum,map_prod]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.add_apply, Matrix.of_apply,Matrix.diagonal_apply,map_add,map_C]
  split_ifs <;> simp
noncomputable def integ (k q:ℕ) :
    MvPolynomial (Variables k) (MvPolynomial (Fin k) ℤ) :=
  diago (Matrix.of fun i j => X (i,j)) (fun i => C (X i)) q
lemma intho0 (k q:ℕ) :
    (integ k q).IsHomogeneous (k-2*q):=by
  simpa only [integ,Fintype.card_fin] using
    coefficientPolynomial_homogeneous (fun i:Fin k => (X i:MvPolynomial (Fin k) ℤ)) q
lemma intsp {K:Type*} [CommRing K]
    (k q:ℕ) (θ:Fin k→K) :
    map (eval₂Hom (Int.castRingHom K) θ) (integ k q) =
      diago (Matrix.of fun i j => (X (i,j) : MvPolynomial (Variables k) K))
        (fun i => C (θ i)) q:=by
  unfold integ
  rw [diama]
  simp only [Matrix.of_apply,map_X,map_C,eval₂Hom_X']
  rfl
lemma intco (k q:ℕ) (θ:Fin k→ℂ) :
    map (eval₂Hom (Int.castRingHom ℂ) θ) (integ k q) =
      coefficientPolynomial k q θ:=by
  exact intsp k q θ
end PermanentBorder.Selector
namespace PermanentBorder.AlgebraicDimension
open Order
theorem krleo {R S:Type*} [CommRing R] [CommRing S]
    (f:R →+* S) (hf:Function.Injective f) (hi:f.IsIntegral) :
    ringKrullDim R ≤ ringKrullDim S:=by
  let:Algebra R S:=f.toAlgebra
  let:Algebra.IsIntegral R S := ⟨hi⟩
  change (⨆ l:LTSeries (PrimeSpectrum R), (l.length:WithBot ℕ∞)) ≤ _
  apply iSup_le
  intro l
  have h0:(⊥ : Ideal S).comap (algebraMap R S) ≤ l.head.asIdeal:=by
    rw [← RingHom.ker_eq_comap_bot]
    change RingHom.ker f ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
    exact bot_le
  obtain ⟨P, _, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    l.head.asIdeal (⊥ : Ideal S) h0
  let:P.IsPrime:=hP
  let:P.LiesOver l.head.asIdeal := ⟨hPc.symm⟩
  obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact le_krullDim_iff.mpr ⟨L, hlen⟩
universe u
theorem trleo {K A:Type u} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (n:ℕ) (h:ringKrullDim A ≤ n) :
    Algebra.trdeg K A ≤ (n:Cardinal):=by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R:=MvPolynomial (Fin s) K
  let:Algebra R A:=g.toRingHom.toAlgebra
  let:IsScalarTower K R A:=IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
  let:Algebra.IsIntegral R A := ⟨hint⟩
  have hs:s ≤ n:=by
    have hd:=(krleo g.toRingHom hg hint).trans h
    simpa using hd
  let:FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have ht:Algebra.trdeg K A=s:=by
    rw [← trdeg_add_eq K R (A:=A), trdeg_eq_zero (R:=R), add_zero]
    simp [R]
  rw [ht]
  exact_mod_cast hs
theorem field_image_trdeg_le {K A L:Type u} [Field K] [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]
    (n:ℕ) (h:ringKrullDim A ≤ n) (f:A →ₐ[K] L) :
    Algebra.trdeg K f.range ≤ (n:Cardinal):=by
  let:Algebra.FiniteType K f.range:=Algebra.FiniteType.of_surjective
    f.rangeRestrict f.rangeRestrict_surjective
  have hd:ringKrullDim f.range ≤ ringKrullDim A :=
    ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  exact trleo n (hd.trans h)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem pofit {K L:Type u} [Field K] [Field L] [Algebra K L]
    {v:ℕ} (I:Ideal (MvPolynomial (Fin v) K)) (n:ℕ)
    (h:ringKrullDim (MvPolynomial (Fin v) K ⧸ I) ≤ n)
    (x:Fin v→L) (hx:∀ p ∈ I, MvPolynomial.aeval x p=0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (n:Cardinal):=by
  let f:=Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) hx
  have hr:f.range=Algebra.adjoin K (Set.range x):=by
    rw [← MvPolynomial.aeval_range]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Ideal.Quotient.mk I p, rfl⟩
  have ht:=field_image_trdeg_le n h f
  rw [hr] at ht
  rw [← trdeg_add_eq K (Algebra.adjoin K (Set.range x)),
    trdeg_eq_zero (R:=Algebra.adjoin K (Set.range x)), add_zero]
  exact ht
end PermanentBorder.AlgebraicDimension
namespace PermanentBorder.SliceParameters
universe u
open MvPolynomial
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma field_adjoin_trdeg_le {κ:Type*} [Fintype κ] (x:κ→L) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤
      (Fintype.card κ:Cardinal):=by
  let A:=Algebra.adjoin K (Set.range x)
  let y:κ→A:=fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have htop:Algebra.adjoin K (Set.range y) = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective A.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin, Algebra.map_top, A.range_val, ← Set.range_comp]
    rfl
  let:Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) A:=by
    constructor
    intro a
    have ha:a ∈ Algebra.adjoin K (Set.range y):=by rw [htop]; trivial
    exact isAlgebraic_algebraMap (R:=Algebra.adjoin K (Set.range y)) ⟨a, ha⟩
  have hA:Algebra.trdeg K A ≤ (Fintype.card κ:Cardinal):=by
    calc
      Algebra.trdeg K A ≤ Cardinal.mk (Set.range y) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range y)
      _ ≤ Fintype.card κ:=by
        simpa using (Cardinal.mk_range_le_lift (f:=y))
  rw [← trdeg_add_eq K A, trdeg_eq_zero (R:=A), add_zero]
  exact hA
lemma addpa {κ:Type*} [Fintype κ] (F:IntermediateField K L)
    (n:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal)) (z:κ→L) :
    ∃ E:IntermediateField K L,
      F ≤ E∧(∀ i, z i ∈ E) ∧
      Algebra.trdeg K E ≤ (n+Fintype.card κ:ℕ):=by
  let E:=IntermediateField.adjoin F (Set.range z)
  let:FaithfulSMul F E:=(faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let:IsScalarTower K F E:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨E.restrictScalars K, ?_, ?_, ?_⟩
  · intro x hx
    exact E.algebraMap_mem ⟨x, hx⟩
  · intro i
    exact IntermediateField.subset_adjoin F _ (Set.mem_range_self i)
  · change Algebra.trdeg K E ≤ _
    rw [← trdeg_add_eq K F]
    exact (add_le_add hF (field_adjoin_trdeg_le (K:=F) z)).trans_eq (by simp)
lemma incal {κ:Type*} [Fintype κ] (H:κ→L)
    (hH:AlgebraicIndependent K H) (F:IntermediateField K L)
    (hF:∀ i, H i ∈ F) (n:ℕ) (ht:Algebra.trdeg K F ≤ (n:Cardinal)) :
    Fintype.card κ ≤ n:=by
  let x:κ→F:=fun i => ⟨H i, hF i⟩
  have hx:AlgebraicIndependent K x:=hH.of_comp F.val
  have hc:=hx.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr ht)
  simpa using hc
end PermanentBorder.SliceParameters
end OAI
end
section
namespace OAI
namespace PermanentBorder.SliceParameters
universe u
open MvPolynomial
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
lemma aemef {v:ℕ} (F:IntermediateField K L)
    (x:Fin v→L) (hx:∀ i, x i ∈ F) (p:MvPolynomial (Fin v) K) :
    aeval x p ∈ F:=by
  have h:(aeval (R:=K) x).range ≤ F.toSubalgebra:=by
    rw [aeval_range, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact h ⟨p, rfl⟩
lemma pivme {ι:Type*} [Fintype ι] (F:IntermediateField K L)
    (a b:ι→L) (j:ι) (ha:∀ i, a i ∈ F) (hj:a j ≠ 0)
    (hb:∀ i, i ≠ j→b i ∈ F) (hs:(∑ i, a i*b i) ∈ F) :
    b j ∈ F:=by
  classical
  have he:(∑ i ∈ Finset.univ.erase j, a i*b i) ∈ F:=by
    apply F.sum_mem
    intro i hi
    exact F.mul_mem (ha i) (hb i (Finset.mem_erase.mp hi).1)
  have hp:a j*b j ∈ F:=by
    have hh:=F.sub_mem hs he
    convert hh using 1
    symm
    exact sub_eq_of_eq_add (by
      simpa only [add_comm] using (Finset.sum_erase_add Finset.univ
        (fun i => a i*b i) (Finset.mem_univ j)).symm)
  simpa [mul_div_cancel_left₀, hj] using F.div_mem hp (ha j)
theorem norav {v d n:ℕ}
    (I:Ideal (MvPolynomial (Fin v) K))
    (hdim:ringKrullDim (MvPolynomial (Fin v) K ⧸ I) ≤ n)
    (hn:n+d < v)
    (H:Fin v × Fin (d+1)→L) (hH:AlgebraicIndependent K H)
    (x:Fin v→L) (y:Fin (d+1)→L) (j:Fin (d+1)) (hyj:y j=1)
    (hxy:∀ i, ∑ c, y c*H (i,c)=x i)
    (hx:∀ p ∈ I, aeval x p=0) : False:=by
  classical
  let C := {c:Fin (d+1) // c ≠ j}
  let κ:=C ⊕ (Fin v × C)
  let z:κ→L:=Sum.elim (fun c => y c.val) (fun ic => H (ic.1,ic.2.val))
  let F:=IntermediateField.adjoin K (Set.range x)
  have hF:Algebra.trdeg K F ≤ (n:Cardinal) :=
    AlgebraicDimension.pofit I n hdim x hx
  obtain ⟨E, hFE, hz, ht⟩ := addpa F n hF z
  have hxE (i:Fin v) : x i ∈ E :=
    hFE (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  have hyE (c:Fin (d+1)) : y c ∈ E:=by
    by_cases hc:c=j
    · rw [hc, hyj]
      exact E.one_mem
    · exact hz (Sum.inl ⟨c,hc⟩)
  have hHE (ic:Fin v × Fin (d+1)) : H ic ∈ E:=by
    obtain ⟨i,c⟩ := ic
    by_cases hc:c=j
    · subst c
      apply pivme E y (fun c => H (i,c)) j hyE
      · simp [hyj]
      · intro a ha
        exact hz (Sum.inr (i,⟨a,ha⟩))
      · rw [hxy]
        exact hxE i
    · exact hz (Sum.inr (i,⟨c,hc⟩))
  have hC:Fintype.card C=d:=by
    simp [C, Fintype.card_subtype_compl]
  have hκ:Fintype.card κ=d+v*d:=by
    simp [κ, hC]
  have hc:=incal H hH E hHE _ ht
  simp only [Fintype.card_prod, Fintype.card_fin, hκ] at hc
  nlinarith
end PermanentBorder.SliceParameters
namespace PermanentBorder.ParameterBounds
open Algebra MvPolynomial
universe u
variable {K A:Type u} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
theorem trlto {n:ℕ} (x:Fin n→A)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) A]
    (p:MvPolynomial (Fin n) K) (hp:p ≠ 0) (hx:aeval x p=0) :
    Algebra.trdeg K A < (n:Cardinal):=by
  by_contra! ht
  have ht' : Cardinal.lift.{u} (Cardinal.mk (Fin n)) ≤
      Cardinal.lift.{0} (Algebra.trdeg K A):=by simpa using ht
  have hi:=(Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x ht').1
  apply hp
  exact hi (by simpa using hx)
theorem adtrl {n:ℕ} (x:Fin n→A)
    (p:MvPolynomial (Fin n) K) (hp:p ≠ 0) (hx:aeval x p=0) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range x)) < (n:Cardinal):=by
  let B:=Algebra.adjoin K (Set.range x)
  let y:Fin n→B:=fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have htop:Algebra.adjoin K (Set.range y) = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective B.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin, Algebra.map_top, B.range_val, ← Set.range_comp]
    rfl
  let:Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) B:=by
    constructor
    intro b
    have hb:b ∈ Algebra.adjoin K (Set.range y):=by rw [htop]; trivial
    exact isAlgebraic_algebraMap (R:=Algebra.adjoin K (Set.range y)) ⟨b, hb⟩
  apply trlto y p hp
  apply (show Function.Injective B.val from Subtype.val_injective)
  rw [map_zero, MvPolynomial.comp_aeval_apply]
  exact hx
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem fiadt {L:Type u} [Field L] [Algebra K L]
    {n:ℕ} (x:Fin n→L) (p:MvPolynomial (Fin n) K) (hp:p ≠ 0)
    (hx:aeval x p=0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) < (n:Cardinal):=by
  rw [← trdeg_add_eq K (Algebra.adjoin K (Set.range x)),
    trdeg_eq_zero (R:=Algebra.adjoin K (Set.range x)), add_zero]
  exact adtrl x p hp hx
end PermanentBorder.ParameterBounds
namespace PermanentBorder.SliceParameters
universe u
open MvPolynomial
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
theorem notai {v d:ℕ}
    (f:MvPolynomial (Fin (v+1)) K) (hf:f ≠ 0)
    (H:Fin (v+1) × Fin (d+1)→L) (hH:AlgebraicIndependent K H)
    (x:Fin (v+1)→L) (y:Fin (d+1)→L) (j:Fin (d+1)) (hyj:y j=1)
    (hxy:∀ i, ∑ c, y c*H (i,c)=x i)
    (hfx:aeval x f=0)
    (i₀:Fin (v+1)) (hp:aeval x (pderiv i₀ f) ≠ 0)
    (horth:∀ c, ∑ i, aeval x (pderiv i f)*H (i,c)=0) : False:=by
  classical
  let C := {c:Fin (d+1) // c ≠ j}
  let R := {i:Fin (v+1) // i ≠ i₀}
  let κ:=C ⊕ (R × C)
  let z:κ→L:=Sum.elim (fun c => y c.val) (fun ic => H (ic.1.val,ic.2.val))
  let F:=IntermediateField.adjoin K (Set.range x)
  have hF:Algebra.trdeg K F ≤ (v:Cardinal):=by
    apply Cardinal.lt_natCast_add_one_iff.mp
    simpa only [Nat.cast_add, Nat.cast_one] using
      ParameterBounds.fiadt x f hf hfx
  obtain ⟨E, hFE, hz, ht⟩ := addpa F v hF z
  have hxE (i:Fin (v+1)) : x i ∈ E :=
    hFE (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  have hyE (c:Fin (d+1)) : y c ∈ E:=by
    by_cases hc:c=j
    · rw [hc, hyj]
      exact E.one_mem
    · exact hz (Sum.inl ⟨c,hc⟩)
  have hpE (i:Fin (v+1)) : aeval x (pderiv i f) ∈ E :=
    aemef E x hxE _
  have hHother (i:Fin (v+1)) (c:Fin (d+1)) (hc:c ≠ j) : H (i,c) ∈ E:=by
    by_cases hi:i=i₀
    · subst i
      apply pivme E (fun i => aeval x (pderiv i f)) (fun i => H (i,c)) i₀ hpE hp
      · intro a ha
        exact hz (Sum.inr (⟨a,ha⟩,⟨c,hc⟩))
      · rw [horth]
        exact E.zero_mem
    · exact hz (Sum.inr (⟨i,hi⟩,⟨c,hc⟩))
  have hHE (ic:Fin (v+1) × Fin (d+1)) : H ic ∈ E:=by
    obtain ⟨i,c⟩ := ic
    by_cases hc:c=j
    · subst c
      apply pivme E y (fun c => H (i,c)) j hyE
      · simp [hyj]
      · exact hHother i
      · rw [hxy]
        exact hxE i
    · exact hHother i c hc
  have hC:Fintype.card C=d:=by
    simp [C, Fintype.card_subtype_compl]
  have hR:Fintype.card R=v:=by
    simp [R, Fintype.card_subtype_compl]
  have hκ:Fintype.card κ=d+v*d:=by
    simp [κ, hC, hR]
  have hc:=incal H hH E hHE _ ht
  simp only [Fintype.card_prod, Fintype.card_fin, hκ] at hc
  nlinarith
theorem genos {v d n:ℕ}
    (f:MvPolynomial (Fin (v+1)) K) (hf:f ≠ 0)
    (hdim:ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      Ideal.span (Set.range (fun i => pderiv i f))) ≤ n)
    (hn:n+d < v+1)
    (H:Fin (v+1) × Fin (d+1)→L) (hH:AlgebraicIndependent K H)
    (y:Fin (d+1)→L) (j:Fin (d+1)) (hyj:y j=1) :
    let x:=fun i => ∑ c, y c*H (i,c)
    aeval x f=0 → ¬ ∀ c, ∑ i, aeval x (pderiv i f)*H (i,c)=0:=by
  intro x hf0 ho
  by_cases hp:∀ i, aeval x (pderiv i f)=0
  · apply norav (Ideal.span (Set.range (fun i => pderiv i f)))
      hdim hn H hH x y j hyj (fun _ => rfl)
    have hker:Ideal.span (Set.range (fun i => pderiv i f)) ≤
        RingHom.ker (aeval x):=by
      rw [Ideal.span_le, Set.range_subset_iff]
      exact hp
    exact fun p h => hker h
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hp
    exact notai f hf H hH x y j hyj (fun _ => rfl) hf0 i₀ hi₀ ho
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
universe u
open MvPolynomial
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
theorem gehos {v d n r:ℕ}
    (f:MvPolynomial (Fin (v+1)) K) (hf:f ≠ 0) (hhom:f.IsHomogeneous r)
    (hdim:ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      Ideal.span (Set.range (fun i => pderiv i f))) ≤ n)
    (hn:n+d < v+1)
    (H:Fin (v+1) × Fin (d+1)→L) (hH:AlgebraicIndependent K H)
    (y:Fin (d+1)→L)
    (hzero:aeval (fun i => ∑ c, y c*H (i,c)) f=0)
    (htangent:∀ c, ∑ i,
      aeval (fun i => ∑ c, y c*H (i,c)) (pderiv i f)*H (i,c)=0) : y=0:=by
  classical
  by_contra hy
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0:=by
    by_contra h
    apply hy
    ext j
    exact not_not.mp (not_exists.mp h j)
  let a:=(y j)⁻¹
  let y' := fun c => a*y c
  have hj' : y' j=1:=inv_mul_cancel₀ hj
  have hscale:(fun i => ∑ c, y' c*H (i,c)) =
      (fun i => a*(∑ c, y c*H (i,c))):=by
    ext i
    simp [y', Finset.mul_sum, mul_assoc]
  apply genos f hf hdim hn H hH y' j hj'
  · rw [hscale, hoaes hhom, hzero, mul_zero]
  · intro c
    rw [hscale]
    simp_rw [hoaes hhom.pderiv, mul_assoc, ← Finset.mul_sum]
    rw [htangent c, mul_zero]
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
variable {K α β:Type*} [CommRing K] [Fintype β]
noncomputable def secti (H:α × β→K) (i:α) : MvPolynomial β K :=
  ∑ c, C (H (i,c))*X c
noncomputable def linea (H:α × β→K) :
    MvPolynomial α K →ₐ[K] MvPolynomial β K:=aeval (secti H)
lemma secho (H:α × β→K) (i:α) :
    (secti H i).IsHomogeneous 1:=by
  apply IsHomogeneous.sum
  intro c _
  exact isHomogeneous_C_mul_X _ _
lemma linho (H:α × β→K) {f:MvPolynomial α K} {r:ℕ}
    (hf:f.IsHomogeneous r) : (linea H f).IsHomogeneous r:=by
  simpa only [one_mul, linea] using hf.aeval (secti H) (secho H)
@[simp] lemma eval_sectionForm (H:α × β→K) (y:β→K) (i:α) :
    eval y (secti H i) = ∑ c, y c*H (i,c):=by
  simp [secti, mul_comm]
@[simp] lemma eval_linearSection (H:α × β→K) (y:β→K) (f:MvPolynomial α K) :
    eval y (linea H f)=eval (fun i => ∑ c, y c*H (i,c)) f:=by
  have h:(eval y).comp (linea H).toRingHom =
      eval (fun i => ∑ c, y c*H (i,c)):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [linea]
    · intro i
      simp [linea]
  exact DFunLike.congr_fun h f
@[simp] lemma pderiv_sectionForm (H:α × β→K) (i:α) (c:β) :
    pderiv c (secti H i)=C (H (i,c)):=by
  classical
  simp [secti, pderiv_X, Pi.single_apply]
@[simp] lemma linearSection_X (H:α × β→K) (i:α) :
    linea H (X i)=secti H i:=aeval_X _ _
variable [Fintype α]
lemma pdeli (H:α × β→K) (f:MvPolynomial α K) (c:β) :
    pderiv c (linea H f) =
      ∑ i, C (H (i,c))*linea H (pderiv i f):=by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [linea]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp [map_mul, hp, pderiv_X, Pi.single_apply, apply_ite, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, mul_comm, add_comm]
    apply Finset.sum_congr rfl
    intro i _
    ring
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
noncomputable def singu {R β:Type*} [CommRing R] (f:MvPolynomial β R) :
    Option β→MvPolynomial β R:=fun j => match j with
    | none => f
    | some i => pderiv i f
def singu0 {β:Type*} (r:ℕ) : Option β→ℤ :=
  fun j => match j with
    | none => r
    | some _ => (r-1:ℕ)
lemma sinho {R β:Type*} [CommRing R] {f:MvPolynomial β R} {r:ℕ}
    (hf:f.IsHomogeneous r) (j:Option β) :
    (singu f j).IsWeightedHomogeneous (fun _:β => (1:ℤ))
      (singu0 r j):=by
  cases j with
  | none => exact homin hf
  | some i => exact homin hf.pderiv
theorem geslc {v d n r:ℕ}
    (f:MvPolynomial (Fin (v+1)) K) (hf:f ≠ 0) (hhom:f.IsHomogeneous r)
    (hdim:ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      Ideal.span (Set.range (fun i => pderiv i f))) ≤ n)
    (hn:n+d < v+1) [IsAlgClosed L]
    (H:Fin (v+1) × Fin (d+1)→L) (hH:AlgebraicIndependent K H) :
    ∃ D:ℕ, Function.Surjective
      (macau0 (singu0 r)
        (singu (linea H (map (algebraMap K L) f))) D).mulVec:=by
  classical
  let g:=linea H (map (algebraMap K L) f)
  have hg:g.IsHomogeneous r:=linho H (hhom.map _)
  have hz:∀ y ∈ zeroLocus L (Ideal.span (Set.range (singu g))), y=0:=by
    intro y hy
    have hh (j:Option (Fin (d+1))) : eval y (singu g j)=0:=by
      exact hy _ Ideal.mem_span_range_self
    apply gehos f hf hhom hdim hn H hH y
    · have h:=hh none
      simpa only [singu, g, eval_linearSection, eval_map, aeval_def] using h
    · intro c
      have h:=hh (some c)
      simp only [singu, g, pdeli, map_sum, map_mul, eval_C,
        eval_linearSection, pderiv_map, eval_map] at h
      simpa only [mul_comm, aeval_def] using h
  obtain ⟨D,hD⟩ := hopic
    (Ideal.span (Set.range (singu g))) hz
  refine ⟨D, (masui _ _ (sinho hg) D).mpr ?_⟩
  intro p hp
  exact hD p (intho hp)
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma linma {K L α β:Type*} [CommRing K] [CommRing L] [Fintype β]
    (φ:K →+* L) (H:α × β→K) (f:MvPolynomial α K) :
    map φ (linea H f)=linea (fun i => φ (H i)) (map φ f):=by
  apply MvPolynomial.induction_on f
  · intro a
    simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p i hp
    simp only [map_mul, linearSection_X, hp, map_X,
      secti, map_sum, map_C]
end PermanentBorder.SliceParameters
end OAI
end
section
namespace OAI
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma sinma {K L β:Type*} [CommRing K] [CommRing L]
    (φ:K →+* L) (f:MvPolynomial β K) (j:Option β) :
    map φ (singu f j)=singu (map φ f) j:=by
  cases j with
  | none => rfl
  | some i => exact pderiv_map.symm
noncomputable def unive0 {σ α β:Type*} [Fintype β]
    (F:MvPolynomial α (MvPolynomial σ ℤ)) :
    MvPolynomial β (MvPolynomial (σ ⊕ (α × β)) ℤ) :=
  linea (fun i => X (Sum.inr i)) (map (rename (R:=ℤ) (fun i:σ => (Sum.inl i:σ ⊕ (α × β)))).toRingHom F)
lemma unisp {K σ α β:Type*} [CommRing K] [Fintype β]
    (F:MvPolynomial α (MvPolynomial σ ℤ)) (θ:σ→K) (H:α × β→K) :
    map (eval₂Hom (Int.castRingHom K) (Sum.elim θ H)) (unive0 F) =
      linea H (map (eval₂Hom (Int.castRingHom K) θ) F):=by
  rw [unive0, linma, map_map]
  have he:(eval₂Hom (Int.castRingHom K) (Sum.elim θ H)).comp (rename (R:=ℤ) (fun i:σ => (Sum.inl i:σ ⊕ (α × β)))).toRingHom =
      eval₂Hom (Int.castRingHom K) θ:=by
    ext i <;> simp
  rw [he]
  have hH:(fun i:α × β =>
      eval₂Hom (Int.castRingHom K) (Sum.elim θ H) (X (Sum.inr i)))=H:=by
    funext i
    exact eval₂_X _ _ _
  rw [hH]
lemma unmam {M σ α β:Type*} [Field M] [Fintype β]
    (F:MvPolynomial α (MvPolynomial σ ℤ)) (r D:ℕ)
    (t:σ→M) (A:α × β→M) :
    (macau0 (singu0 r)
      (singu (unive0 (β:=β) F)) D).map
        (eval₂Hom (Int.castRingHom M) (Sum.elim t A)) =
      macau0 (singu0 r)
        (singu (linea A (map (eval₂Hom (Int.castRingHom M) t) F))) D:=by
  rw [← macma]
  apply congrArg (fun Q => macau0 (singu0 r) Q D)
  funext j
  rw [sinma, unisp]
theorem trsec {K L σ α β:Type*}
    [Field K] [Field L] [CharZero L] [Infinite L] [Fintype β]
    (F:MvPolynomial α (MvPolynomial σ ℤ)) (r D:ℕ)
    (θ:σ→K) (H:α × β→K)
    (h:Function.Surjective
      (macau0 (singu0 r)
        (singu (linea H
          (map (eval₂Hom (Int.castRingHom K) θ) F))) D).mulVec) :
    ∃ θ' : σ→L, ∃ H' : α × β→L,
      Function.Surjective
        (macau0 (singu0 r)
          (singu (linea H'
            (map (eval₂Hom (Int.castRingHom L) θ') F))) D).mulVec:=by
  classical
  let P:=macau0 (singu0 r) (singu (unive0 (β:=β) F)) D
  have hp:Function.Surjective
      (P.map (eval₂Hom (Int.castRingHom K) (Sum.elim θ H))).mulVec:=by
    dsimp only [P]
    rwa [unmam]
  obtain ⟨w,hw⟩ := inpor (L:=L) P (Sum.elim θ H) hp
  refine ⟨fun i => w (Sum.inl i), fun i => w (Sum.inr i), ?_⟩
  have hw' : Sum.elim (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i))=w:=by
    funext i
    cases i <;> rfl
  dsimp only [P] at hw
  rw [← unmam, hw']
  exact hw
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma manon {K σ ι:Type*} [Field K] [Fintype σ] [Fintype ι]
    (e:ι→ℤ) (F:ι→MvPolynomial σ K)
    (hF:∀ i, (F i).IsWeightedHomogeneous (fun _:σ => (1:ℤ)) (e i)) (D:ℕ)
    (h:Function.Surjective (macau0 e F D).mulVec)
    (y:σ→K) (hy:∀ i, eval y (F i)=0) : y=0:=by
  classical
  have hz:y ∈ zeroLocus K (Ideal.span (Set.range F)):=by
    rw [zeroLocus_span]
    rintro _ ⟨i,rfl⟩
    exact hy i
  have hD:=(masui e F hF D).mp h
  ext j
  have hx:(X j:MvPolynomial σ K)^D ∈ Ideal.span (Set.range F) :=
    hD _ (homin (by simpa only [one_mul] using (isHomogeneous_X K j).pow D))
  have hv:y j^D=0:=by simpa using hz _ hx
  by_contra hj
  exact pow_ne_zero D hj hv
theorem cesme {K β:Type*} [Field K] [Fintype β]
    (g:MvPolynomial β K) (r D:ℕ) (hg:g.IsHomogeneous r)
    (h:Function.Surjective
      (macau0 (singu0 r) (singu g) D).mulVec) :
    ∀ y:β→K, eval y g=0→(∀ j, eval y (pderiv j g)=0)→y=0:=by
  intro y hy hd
  apply manon _ _ (sinho hg) D h y
  intro j
  cases j with
  | none => exact hy
  | some j => exact hd j
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
universe u v
variable (K:Type u) [Field K] (ι:Type v)
abbrev Gener:=AlgebraicClosure (FractionRing (MvPolynomial ι K))
noncomputable def indep:ι→Gener K ι:=fun i =>
  algebraMap (FractionRing (MvPolynomial ι K)) (Gener K ι)
    (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i))
lemma indin:AlgebraicIndependent K (indep K ι):=by
  let R:=MvPolynomial ι K
  let Q:=FractionRing R
  have hQ:AlgebraicIndependent K (fun i:ι => algebraMap R Q (X i)) :=
    (MvPolynomial.algebraicIndependent_X ι K).map'
      (f:=IsScalarTower.toAlgHom K R Q) (IsFractionRing.injective R Q)
  exact hQ.map' (f:=IsScalarTower.toAlgHom K Q (Gener K ι))
    (RingHom.injective (algebraMap Q (Gener K ι)))
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
universe u v
lemma speto {K L σ α:Type*} [CommRing K] [CommRing L]
    (φ:K →+* L) (F:MvPolynomial α (MvPolynomial σ ℤ)) (θ:σ→K) :
    map φ (map (eval₂Hom (Int.castRingHom K) θ) F) =
      map (eval₂Hom (Int.castRingHom L) (fun i => φ (θ i))) F:=by
  rw [map_map]
  apply congrArg (fun ψ:MvPolynomial σ ℤ →+* L => map ψ F)
  ext i <;> simp
theorem excos0 {K:Type u} [Field K] {σ:Type v}
    {v d n r:ℕ} (F:MvPolynomial (Fin (v+1)) (MvPolynomial σ ℤ))
    (hF:F.IsHomogeneous r) (θ:σ→K)
    (hf:map (eval₂Hom (Int.castRingHom K) θ) F ≠ 0)
    (hdim:ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      Ideal.span (Set.range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F)))) ≤ n)
    (hn:n+d < v+1) :
    ∃ θ' : σ→ℂ, ∃ H' : Fin (v+1) × Fin (d+1)→ℂ,
      let g:=linea H' (map (eval₂Hom (Int.castRingHom ℂ) θ') F)
      g ≠ 0∧g.IsHomogeneous r ∧
      (∀ y:Fin (d+1)→ℂ, eval y g=0 →
        (∀ j, eval y (pderiv j g)=0)→y=0):=by
  classical
  let M:=Gener K (Fin (v+1) × Fin (d+1))
  let H:=indep K (Fin (v+1) × Fin (d+1))
  obtain ⟨D,hD⟩ := geslc
    (L:=M) _ hf (hF.map _) hdim hn H (indin K _)
  rw [speto] at hD
  obtain ⟨t,A,hA⟩ := trsec (L:=ℂ) F r D
    (fun i => algebraMap K M (θ i)) H hD
  refine ⟨t,A, ?_⟩
  let g:=linea A (map (eval₂Hom (Int.castRingHom ℂ) t) F)
  have hg:g.IsHomogeneous r:=linho A (hF.map _)
  have hs:=cesme g r D hg hA
  refine ⟨?_,hg,hs⟩
  intro h
  change g=0 at h
  have hzero:=hs (fun _ => 1) (by rw [h, map_zero]) (by
    intro j
    rw [h, map_zero, map_zero])
  exact one_ne_zero (congrFun hzero (0:Fin (d+1)))
end PermanentBorder.SliceParameters
namespace PermanentBorder.SliceParameters
open MvPolynomial
lemma grare0 {K α β:Type*} [CommRing K]
    (e:α ≃ β) (f:MvPolynomial α K) :
    Ideal.span (Set.range (fun j => pderiv j (rename e f))) =
      (Ideal.span (Set.range (fun i => pderiv i f))).map
        (renameEquiv K e).toRingEquiv.toRingHom:=by
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨pderiv (e.symm j) f,⟨e.symm j,rfl⟩,?_⟩
    change rename e (pderiv (e.symm j) f)=pderiv j (rename e f)
    rw [← pderiv_rename e.injective,e.apply_symm_apply]
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨e i,pderiv_rename e.injective i f⟩
lemma grare {K α β:Type*} [CommRing K]
    (e:α ≃ β) (f:MvPolynomial α K) :
    ringKrullDim (MvPolynomial β K ⧸ Ideal.span (Set.range (fun j => pderiv j (rename e f)))) =
      ringKrullDim (MvPolynomial α K ⧸ Ideal.span (Set.range (fun i => pderiv i f))):=by
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv _ _ (renameEquiv K e).toRingEquiv (grare0 e f)).symm
lemma noofg {K α:Type*} [Field K] [Fintype α]
    (f:MvPolynomial α K) (n:ℕ)
    (hdim:ringKrullDim (MvPolynomial α K ⧸
      Ideal.span (Set.range (fun i => pderiv i f))) ≤ n)
    (hn:n < Fintype.card α) : f ≠ 0:=by
  intro h
  rw [h] at hdim
  have hz:Ideal.span (Set.range (fun i:α => pderiv i (0:MvPolynomial α K))) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp
  rw [hz,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing] at hdim
  have hdim' : ((Fintype.card α:ℕ) : WithBot ℕ∞) ≤ n:=by simpa using hdim
  have hi:Fintype.card α ≤ n:=by exact_mod_cast hdim'
  omega
theorem excos {K α σ:Type} [Field K] [Fintype α]
    {v d n r:ℕ} (hv:Fintype.card α=v+1)
    (F:MvPolynomial α (MvPolynomial σ ℤ)) (hF:F.IsHomogeneous r) (θ:σ→K)
    (hf:map (eval₂Hom (Int.castRingHom K) θ) F ≠ 0)
    (hdim:ringKrullDim (MvPolynomial α K ⧸
      Ideal.span (Set.range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F)))) ≤ n)
    (hn:n+d < v+1) :
    ∃ θ' : σ→ℂ, ∃ H' : α × Fin (d+1)→ℂ,
      let g:=linea H' (map (eval₂Hom (Int.castRingHom ℂ) θ') F)
      g ≠ 0∧g.IsHomogeneous r ∧
      (∀ y:Fin (d+1)→ℂ, eval y g=0 →
        (∀ j, eval y (pderiv j g)=0)→y=0):=by
  classical
  let e:α ≃ Fin (v+1):=Fintype.equivFinOfCardEq hv
  let F' := rename e F
  have he (L:Type) [CommRing L] (t:σ→L) :
      map (eval₂Hom (Int.castRingHom L) t) F' =
        rename e (map (eval₂Hom (Int.castRingHom L) t) F):=by
    exact map_rename _ _ _
  have hf' : map (eval₂Hom (Int.castRingHom K) θ) F' ≠ 0:=by
    rw [he]
    exact fun h => hf ((rename_injective _ e.injective).eq_iff.mp (h.trans (map_zero _).symm))
  have hd' : ringKrullDim (MvPolynomial (Fin (v+1)) K ⧸
      Ideal.span (Set.range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) θ) F')))) ≤ n:=by
    rw [he,grare]
    exact hdim
  obtain ⟨t,H,hh⟩ := excos0 F' hF.rename_isHomogeneous θ hf' hd' hn
  refine ⟨t,(fun ij => H (e ij.1,ij.2)),?_⟩
  have hl (f:MvPolynomial α ℂ) :
      linea H (rename e f)=linea (fun ij => H (e ij.1,ij.2)) f:=by
    have hhom:(linea H).comp (rename e) =
        linea (fun ij => H (e ij.1,ij.2)):=by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,rename_X,linearSection_X]
      rfl
    exact DFunLike.congr_fun hhom f
  rw [he,hl] at hh
  exact hh
end PermanentBorder.SliceParameters
namespace PermanentBorder.Parameters
abbrev selec9 (k:ℕ):=(k-1) / 3
end PermanentBorder.Parameters
namespace PermanentBorder
open MvPolynomial
lemma SliceParameters.linearSection_eq_affineSubstitution {α β:Type*}
    [Fintype β] (H:α × β→ℂ) :
    SliceParameters.linea H=affineSubstitution (fun _ => 0) (fun i j => H (i,j)):=by
  apply MvPolynomial.algHom_ext
  intro i
  simp [SliceParameters.linea,SliceParameters.secti,affineSubstitution]
end PermanentBorder
namespace PermanentBorder
open MvPolynomial Parameters
end PermanentBorder
end OAI
end
section
namespace OAI
namespace PermanentBorder.Conductor
open Module
section Conductor
variable (B A:Type*) [CommRing B] [CommRing A] [Algebra B A]
def algeb:Ideal B :=
 {carrier := {a | ∀ x:A, ∃ b:B, algebraMap B A b=algebraMap B A a*x},
   zero_mem' := (by intro x; exact ⟨0, by simp⟩), add_mem' := by
     intro a b ha hb x
     obtain ⟨c, hc⟩ := ha x
     obtain ⟨d, hd⟩ := hb x
     exact ⟨c+d, by simp only [map_add, hc, hd, add_mul]⟩,
   smul_mem' := by
     intro a b hb x
     obtain ⟨c, hc⟩ := hb x
     exact ⟨a*c, by simp only [smul_eq_mul, map_mul, hc, mul_assoc]⟩}
end Conductor
section Multiplication
variable {S B A:Type*} [CommRing S] [CommRing B] [CommRing A]
  [Algebra S B] [Algebra S A] [Algebra B A] [IsScalarTower S B A]
variable (hi:Function.Injective (algebraMap B A))
noncomputable def condu (a:B) (ha:a ∈ algeb B A) :
    A →ₗ[S] B where
  toFun x:=Classical.choose (ha x)
  map_add' x y:=by
    apply hi
    rw [Classical.choose_spec (ha (x+y)), map_add,
      Classical.choose_spec (ha x), Classical.choose_spec (ha y), mul_add]
  map_smul' s x:=by
    apply hi
    rw [Classical.choose_spec (ha (s • x))]
    change algebraMap B A a*(s • x) =
      (IsScalarTower.toAlgHom S B A) (s • Classical.choose (ha x))
    rw [map_smul]
    change algebraMap B A a*(s • x)=s • algebraMap B A (Classical.choose (ha x))
    rw [Classical.choose_spec (ha x), mul_smul_comm]
@[simp] theorem conductorMultiplication_spec (a:B) (ha:a ∈ algeb B A) (x:A) :
    algebraMap B A (condu (S:=S) hi a ha x)=algebraMap B A a*x :=
  Classical.choose_spec (ha x)
@[simp] theorem conductorMultiplication_algebraMap (a:B)
    (ha:a ∈ algeb B A) (b:B) :
    condu (S:=S) hi a ha (algebraMap B A b)=a*b:=by
  apply hi
  simp
end Multiplication
section DualImage
variable {S B A:Type*} [CommRing S] [IsDomain S] [CommRing B] [CommRing A]
  [Algebra S B] [Algebra S A] [Algebra B A] [IsScalarTower S B A]
  [NoZeroSMulDivisors S A]
variable (hi:Function.Injective (algebraMap B A))
  (hden:∀ x:A, ∃ s:S, s ≠ 0 ∧ ∃ b:B, s • x=algebraMap B A b)
  (lam:B →ₗ[S] S) (e:B ≃ₗ[S] Module.Dual S B)
  (he:∀ a b:B, e a b=lam (a*b))
include hi hden e he
theorem indur (a:B) :
    (∃ ℓ:A →ₗ[S] S, ∀ b:B, ℓ (algebraMap B A b)=lam (a*b)) ↔
      a ∈ algeb B A:=by
  constructor
  · rintro ⟨ℓ, hℓ⟩ x
    let ψ:B →ₗ[S] S :=
      {toFun:=fun b => ℓ (algebraMap B A b*x),
        map_add' := by intro b c; simp [add_mul],
        map_smul' := by
          intro s b
          change ℓ ((IsScalarTower.toAlgHom S B A) (s • b)*x)=_
          rw [map_smul, smul_mul_assoc, map_smul]
          rfl}
    let c:B:=e.symm ψ
    have hc (b:B) : e c b=ℓ (algebraMap B A b*x):=by
      change e (e.symm ψ) b=ψ b
      rw [e.apply_symm_apply]
    obtain ⟨s, hs, z, hz⟩ := hden x
    have hsc:s • c=a*z:=by
      apply e.injective
      ext b
      calc
        e (s • c) b=s • (e c b):=by simp
        _=s • ℓ (algebraMap B A b*x):=by rw [hc]
        _=ℓ (algebraMap B A b*(s • x)):=by
          rw [mul_smul_comm, map_smul]
        _=lam (a*(b*z)):=by rw [hz, ← map_mul, hℓ]
        _=e (a*z) b:=by rw [he]; congr 1; ring
    refine ⟨c, ?_⟩
    apply smul_right_injective A hs
    calc
      s • algebraMap B A c=(IsScalarTower.toAlgHom S B A) (s • c):=by rw [map_smul]; rfl
      _=algebraMap B A (a*z):=by rw [hsc]; rfl
      _=algebraMap B A a*(s • x):=by rw [map_mul, hz]
      _=s • (algebraMap B A a*x):=mul_smul_comm _ _ _
  · intro ha
    refine ⟨lam.comp (condu hi a ha), ?_⟩
    intro b
    simp
end DualImage
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Module
section SmithDual
variable {S V W ι:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
  [Fintype ι]
theorem exduc (b:Basis ι S W) (i:V →ₗ[S] W)
    (hi:Function.Injective i) (hrank:Module.finrank S V=Module.finrank S W) :
    Nonempty ((W ⧸ LinearMap.range i) ≃ₗ[S]
      ((Module.Dual S V) ⧸ LinearMap.range i.dualMap)):=by
  classical
  let j:=LinearEquiv.ofInjective i hi
  have hrank' : Module.finrank S (LinearMap.range i)=Module.finrank S W:=by
    rw [← j.finrank_eq, hrank]
  obtain ⟨bw, a, bn, hh⟩ := (LinearMap.range i).exists_smith_normal_form_of_rank_eq b hrank'
  let bv:Basis ι S V:=bn.map j.symm
  have hib (k:ι) : i (bv k)=a k • bw k:=by
    change i (j.symm (bn k))=a k • bw k
    rw [← hh]
    exact congrArg Subtype.val (j.apply_symm_apply (bn k))
  let α:W ≃ₗ[S] Module.Dual S V:=bw.equiv bv.dualBasis (Equiv.refl ι)
  let β:V ≃ₗ[S] Module.Dual S W:=bv.equiv bw.dualBasis (Equiv.refl ι)
  have hid:α.toLinearMap.comp i=i.dualMap.comp β.toLinearMap:=by
    apply bv.ext
    intro k
    apply bv.ext
    intro l
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply]
    rw [hib, map_smul, show α (bw k)=bv.dualBasis k by simp [α],
      show β (bv k)=bw.dualBasis k by simp [β], hib]
    simp only [LinearMap.smul_apply, LinearMap.map_smul, Basis.dualBasis_apply]
    by_cases h:k=l
    · simp [h]
    · simp [h]
  have hr:Submodule.map α.toLinearMap (LinearMap.range i)=LinearMap.range i.dualMap:=by
    rw [← LinearMap.range_comp, hid, LinearMap.range_comp]
    rw [β.range, Submodule.map_top]
  exact ⟨Submodule.Quotient.equiv _ _ α hr⟩
end SmithDual
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Module Matrix
section MonicPairing
variable {R:Type*} [CommRing R] [Nontrivial R]
variable {f:R[X]} (hf:f.Monic)
noncomputable def topRe:AdjoinRoot f →ₗ[R] R :=
  (Polynomial.lcoeff R (f.natDegree-1)).comp (AdjoinRoot.modByMonicHom hf)
noncomputable def coeff1:AdjoinRoot f →ₗ[R] Module.Dual R (AdjoinRoot f) :=
  (Algebra.lmul R (AdjoinRoot f)).toLinearMap.compr₂ (topRe hf)
omit [Nontrivial R] in
@[simp] theorem coefficientPairing_apply (a b:AdjoinRoot f) :
    coeff1 hf a b=topRe hf (a*b):=rfl
theorem toppo {l:ℕ} (hl:l < f.natDegree) :
    topRe hf (AdjoinRoot.root f^l) =
      if f.natDegree-1=l then 1 else 0:=by
  change (AdjoinRoot.modByMonicHom hf (AdjoinRoot.root f^l)).coeff _=_
  rw [show AdjoinRoot.root f^l=AdjoinRoot.mk f (X^l) by simp]
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr]
  · simp [coeff_X_pow]
  · simpa only [degree_X_pow, degree_eq_natDegree hf.ne_zero, Nat.cast_lt] using hl
noncomputable def pairi:Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf)
    (AdjoinRoot.powerBasisAux' hf).dualBasis (coeff1 hf)
omit [Nontrivial R] in
theorem paiap (i j:Fin f.natDegree) :
    pairi hf i j =
      topRe hf (AdjoinRoot.root f^((i:ℕ)+j)):=by
  rw [pairi, LinearMap.toMatrix_apply, Basis.dualBasis_repr,
    coefficientPairing_apply]
  have hb (l:Fin f.natDegree) :
      AdjoinRoot.powerBasisAux' hf l=AdjoinRoot.root f^(l:ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow l
  rw [hb, hb, ← pow_add, add_comm]
theorem pared :
    ((pairi hf).submatrix id Fin.revPerm).det=1:=by
  let A:=(pairi hf).submatrix id Fin.revPerm
  have ha (i j:Fin f.natDegree) :
      A i j=topRe hf
        (AdjoinRoot.root f^((i:ℕ)+(f.natDegree-1-j))):=by
    simp only [A, submatrix_apply, id_eq, paiap, Fin.revPerm_apply, Fin.val_rev]
    congr 2; omega
  have htri:A.IsLowerTriangular:=by
    intro i j hij
    change i < j at hij
    rw [ha, toppo hf (by omega)]
    rw [ite_eq_right (by omega)]
  rw [Matrix.det_of_isLowerTriangular A htri]
  have hdiag (i:Fin f.natDegree) : A i i=1:=by
    rw [ha, toppo hf (by omega)]
    rw [ite_eq_left (by omega)]
  simp only [hdiag, Finset.prod_const_one]
theorem padei:IsUnit (pairi hf).det:=by
  have h:IsUnit (((pairi hf).submatrix id Fin.revPerm).det):=by
    rw [pared hf]
    exact isUnit_one
  rw [Matrix.det_permute'] at h
  exact isUnit_of_mul_isUnit_right h
noncomputable def coeff0 :
    AdjoinRoot f ≃ₗ[R] Module.Dual R (AdjoinRoot f) :=
  Matrix.toLinOfInv (AdjoinRoot.powerBasisAux' hf)
    (AdjoinRoot.powerBasisAux' hf).dualBasis
    (Matrix.mul_nonsing_inv _ (padei hf))
    (Matrix.nonsing_inv_mul _ (padei hf))
@[simp] theorem coefficientPairingEquiv_apply (a b:AdjoinRoot f) :
    coeff0 hf a b=topRe hf (a*b):=by
  change (Matrix.toLin (AdjoinRoot.powerBasisAux' hf)
    (AdjoinRoot.powerBasisAux' hf).dualBasis (pairi hf)) a b=_
  rw [pairi, Matrix.toLin_toMatrix]
  rfl
end MonicPairing
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Module
section Colength
variable {S B A:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [CommRing B] [CommRing A] [Algebra S B] [Algebra S A] [Algebra B A]
  [IsScalarTower S B A] [NoZeroSMulDivisors S A] [Module.Finite S A]
omit [IsPrincipalIdealRing S] [NoZeroSMulDivisors S A] in
theorem fieqo
    (hi:Function.Injective (algebraMap B A))
    (hden:∀ x:A, ∃ s:S, s ≠ 0 ∧ ∃ b:B, s • x=algebraMap B A b) :
    Module.finrank S B=Module.finrank S A:=by
  let i:B →ₗ[S] A:=(IsScalarTower.toAlgHom S B A).toLinearMap
  have ht:Module.IsTorsion S (A ⧸ LinearMap.range i):=by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨s, hs, b, hb⟩ := hden x
      refine ⟨⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩, ?_⟩
      change s • (Submodule.Quotient.mk x:A ⧸ LinearMap.range i)=0
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hb.symm⟩
  have hr:=(LinearMap.range i).finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at hr
  exact (LinearEquiv.ofInjective i hi).finrank_eq.trans hr
end Colength
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Module Polynomial
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Module
section RootEmbedding
variable {Q L:Type*} [Field Q] [Field L] [Algebra Q L]
variable {f:Q[X]} (hf:f.Monic)
noncomputable def rootE:AdjoinRoot f →ₐ[Q] ((f.rootSet L)→L) :=
  AlgHom.pi fun x => AdjoinRoot.liftAlgHom f (Algebra.ofId Q L) x.val (aeval_eq_zero_of_mem_rootSet x.property)
@[simp] theorem rootEvaluation_mk (p:Q[X]) (x:f.rootSet L) :
    rootE (f:=f) (AdjoinRoot.mk f p) x=aeval x.val p:=by
  rfl
include hf in
theorem rooin (hsep:f.Separable)
    (hsplit:(f.map (algebraMap Q L)).Splits) :
    Function.Injective (rootE (f:=f) (L:=L)):=by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  let p:=AdjoinRoot.modByMonicHom hf z
  have hpz:AdjoinRoot.mk f p=z:=AdjoinRoot.mk_leftInverse hf z
  have hpd:p.degree < f.degree:=by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    exact degree_modByMonic_lt g hf
  have hp:p=0:=by
    by_contra hp
    have hpmap:p.map (algebraMap Q L) ≠ 0:=mt
      (fun h => Polynomial.map_injective _ (algebraMap Q L).injective (h.trans (Polynomial.map_zero _).symm)) hp
    have hc:Fintype.card (f.rootSet L)=f.natDegree:=by
      exact card_rootSet_eq_natDegree hsep hsplit
    have hd:(p.map (algebraMap Q L)).natDegree < Fintype.card (f.rootSet L):=by
      rw [natDegree_map, hc]
      exact natDegree_lt_natDegree hp hpd
    apply hpmap
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (p.map (algebraMap Q L)) (f:=fun x:f.rootSet L => x.val) Subtype.val_injective ?_ hd
    intro x
    have:=congrFun hz x
    rw [← hpz, rootEvaluation_mk] at this
    simpa only [eval_map, aeval_def, Pi.zero_apply] using this
  rw [← hpz, hp, map_zero]
end RootEmbedding
section Normalization
variable {S Q:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f:Q[X]} (hf:f.Monic) (hsep:f.Separable)
include hf hsep in
theorem fiina :
    Module.Finite S (integralClosure S (AdjoinRoot f)):=by
  let L:=f.SplittingField
  let:Algebra.IsSeparable Q L :=
    Algebra.isSeparable_of_separable_splitting_field Q L hsep
  let:Module.Finite S (integralClosure S L) :=
    IsIntegralClosure.finite S Q L (integralClosure S L)
  let ev (x:f.rootSet L) : AdjoinRoot f →ₐ[S] L :=
    (AdjoinRoot.liftAlgHom f (Algebra.ofId Q L) x.val
      (aeval_eq_zero_of_mem_rootSet x.property)).restrictScalars S
  let ι:integralClosure S (AdjoinRoot f) →ₗ[S] (f.rootSet L→integralClosure S L) :=
    {toFun:=fun z x => ⟨ev x z.val, IsIntegral.map (ev x) z.property⟩,
      map_add' := by intro z w; ext x; simp,
      map_smul' := by intro s z; ext x; simp}
  apply Module.Finite.of_injective ι
  intro z w h
  apply Subtype.ext
  apply rooin hf hsep (SplittingField.splits f)
  funext x
  exact congrArg Subtype.val (congrFun h x)
end Normalization
end PermanentBorder.Conductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.Conductor
open Polynomial Module
section GenericLattice
variable {S Q:Type*} [CommRing S] [IsDomain S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable (f:S[X])
noncomputable def gener :
    AdjoinRoot f →ₐ[S] AdjoinRoot (f.map (algebraMap S Q)) :=
  AdjoinRoot.mapAlgHom (Algebra.ofId S Q) f (f.map (algebraMap S Q)) (dvd_refl _)
omit [IsDomain S] [IsFractionRing S Q] in
@[simp] theorem genericBaseChange_mk (g:S[X]) :
    gener (Q:=Q) f (AdjoinRoot.mk f g) =
      AdjoinRoot.mk (f.map (algebraMap S Q)) (g.map (algebraMap S Q)):=by
  change aeval (AdjoinRoot.root (f.map (algebraMap S Q))) g=_
  exact AdjoinRoot.aeval_eq_of_algebra (R:=S) (S:=Q) _ g
omit [IsDomain S] in
theorem genin (hf:f.Monic) :
    Function.Injective (gener (Q:=Q) f):=by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [genericBaseChange_mk, AdjoinRoot.mk_eq_zero] at hz
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap S Q) (IsFractionRing.injective S Q)
  rw [Polynomial.map_zero, map_modByMonic _ hf,
    (modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hz]
theorem gende
    (x:AdjoinRoot (f.map (algebraMap S Q))) :
    ∃ s:S, s ≠ 0 ∧ ∃ b:AdjoinRoot f,
      s • x=gener (Q:=Q) f b:=by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨s, hs, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors S) p
  refine ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs,
    AdjoinRoot.mk f (IsLocalization.integerNormalization (nonZeroDivisors S) p), ?_⟩
  rw [genericBaseChange_mk, hp]
  exact (map_smul (((AdjoinRoot.mkₐ (f.map (algebraMap S Q))).restrictScalars S).toLinearMap) s p).symm
variable (hf:f.Monic)
noncomputable def norma :
    AdjoinRoot f →ₐ[S] integralClosure S (AdjoinRoot (f.map (algebraMap S Q))):=by
  haveI:Module.Finite S (AdjoinRoot f):=hf.finite_adjoinRoot
  exact (gener (Q:=Q) f).codRestrict _
    (fun z => IsIntegral.map (gener (Q:=Q) f) (Algebra.IsIntegral.isIntegral z))
omit [IsDomain S] in
theorem norin :
    Function.Injective (norma (Q:=Q) f hf):=by
  intro z w h
  apply genin (Q:=Q) f hf
  exact congrArg Subtype.val h
theorem norde
    (x:integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) :
    ∃ s:S, s ≠ 0 ∧ ∃ b:AdjoinRoot f,
      s • x=norma (Q:=Q) f hf b:=by
  obtain ⟨s, hs, b, hb⟩ := gende f x.val
  exact ⟨s, hs, b, Subtype.ext hb⟩
end GenericLattice
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Module
section ActualNormalization
variable {S Q:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f:S[X]} (hf:f.Monic)
omit [IsDomain S] [IsPrincipalIdealRing S] in
theorem norto:NoZeroSMulDivisors S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))):=by
  let ι:(integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) →ₗ[S] AdjoinRoot (f.map (algebraMap S Q)) :=
    (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))).val.toLinearMap
  have:NoZeroSMulDivisors S (AdjoinRoot (f.map (algebraMap S Q))):=by
    constructor
    intro s x h
    rw [← IsScalarTower.algebraMap_smul Q s x] at h
    rcases eq_zero_or_eq_zero_of_smul_eq_zero h with hs | hx
    · exact Or.inl ((IsFractionRing.injective S Q) (hs.trans (map_zero _).symm))
    · exact Or.inr hx
  exact Function.Injective.noZeroSMulDivisors ι Subtype.val_injective
    (map_zero ι) (map_smul ι)
end ActualNormalization
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section Eigenbasis
variable {Q L ι:Type*} [Field Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι]
theorem exspe (T:Matrix ι ι Q)
    (hsep:T.charpoly.Separable)
    (hsplit:(T.charpoly.map (algebraMap Q L)).Splits) :
    ∃ b:Basis (T.charpoly.rootSet L) L (ι→L),
      ∀ μ, (T.map (algebraMap Q L)) *ᵥ b μ=μ.val • b μ:=by
  classical
  let U:=T.map (algebraMap Q L)
  have he (μ:T.charpoly.rootSet L) : Module.End.HasEigenvalue U.mulVecLin μ.val:=by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    change (T.map (algebraMap Q L)).charpoly.IsRoot _
    rw [charpoly_map]
    simpa only [IsRoot, eval_map, aeval_def] using (mem_rootSet.mp μ.property).2
  choose v hv using fun μ => (he μ).exists_hasEigenvector
  have hvi:LinearIndependent L v :=
    Module.End.eigenvectors_linearIndependent' U.mulVecLin _ Subtype.val_injective v hv
  have hc:Fintype.card (T.charpoly.rootSet L)=Module.finrank L (ι→L):=by
    rw [card_rootSet_eq_natDegree hsep hsplit, T.charpoly_natDegree_eq_dim,
      Module.finrank_fintype_fun_eq_card]
  let b:=basisOfLinearIndependentOfCardEqFinrank' v hvi hc
  refine ⟨b, fun μ => ?_⟩
  simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank', U, Matrix.mulVecLin_apply] using (hv μ).apply_eq_smul
end Eigenbasis
section NonzeroCoordinates
variable {Q L ι γ:Type*} [Field Q] [Infinite Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι] [Finite γ]
theorem exgrv (b:Basis γ L (ι→L)) :
    ∃ v:ι→Q, ∀ j, b.repr (algebraMap Q L ∘ v) j ≠ 0:=by
  classical
  let c:(ι→Q) →ₗ[Q] (ι→L) :=
    {toFun:=fun v => (algebraMap Q L) ∘ v,
      map_add' := by intro x y; ext; simp,
      map_smul' := by intro a x; ext; simp [Algebra.smul_def]}
  let p (j:γ):=LinearMap.ker ((b.coord j).restrictScalars Q |>.comp c)
  have hp (j:γ) : p j ≠ ⊤ := by
    intro h
    have hz (i:ι) : b.repr (Pi.single i 1) j=0:=by
      have he:Pi.single i 1 ∈ p j:=h ▸ Submodule.mem_top
      change b.repr (algebraMap Q L ∘ Pi.single i 1) j=0 at he
      have hc:algebraMap Q L ∘ Pi.single i (1:Q)=Pi.single i (1:L):=by
        ext x; simp [Pi.single_apply, apply_ite]
      simpa only [hc] using he
    have hh:b.repr (b j) j=0:=by
      have hb:b j = ∑ i, (b j i) • Pi.single i (1:L):=by
        ext i; simp [Pi.single_apply]
      rw [hb, map_sum, Finsupp.finsetSum_apply]
      simp [hz]
    simp at hh
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨v, hv⟩
end NonzeroCoordinates
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section Coordinates
variable {L V γ:Type*} [Field L] [AddCommGroup V] [Module L V]
variable (b:Basis γ L V) (φ:V →ₗ[L] V) (μ:γ→L)
variable (hφ:∀ i, φ (b i)=μ i • b i)
include hφ in
theorem eicoa0 (j:γ) (x:V) :
    b.coord j (φ x)=μ j*b.coord j x:=by
  classical
  have he:(b.coord j).comp φ=μ j • b.coord j:=by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hφ, map_smul, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst i; rfl
    · simp
  exact congrArg (fun f:V →ₗ[L] L => f x) he
include hφ in
theorem eicop (j:γ) (x:V) (n:ℕ) :
    b.coord j ((φ^n) x)=μ j^n*b.coord j x:=by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ', Module.End.mul_apply, eicoa0 b φ μ hφ,
      hn, pow_succ', mul_assoc]
include hφ in
theorem eicoa (j:γ) (x:V) (p:L[X]) :
    b.coord j ((aeval φ p) x)=p.eval (μ j)*b.coord j x:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, eicop b φ μ hφ, eval_monomial, smul_eq_mul,
      mul_assoc]
end Coordinates
section Extension
variable {Q L ι:Type*} [Field Q] [Field L] [Algebra Q L]
  [Fintype ι] [DecidableEq ι]
theorem maaem (T:Matrix ι ι Q) (p:Q[X]) (v:ι→Q) :
    (aeval T.mulVecLin p) v=(aeval T p) *ᵥ v:=by
  have h:=Polynomial.aeval_algHom_apply
    (Matrix.toLinAlgEquiv' (R:=Q) (n:=ι)) T p
  exact congrArg (fun f:(ι→Q) →ₗ[Q] (ι→Q) => f v) h
theorem maaem0 (T:Matrix ι ι Q) (p:Q[X]) (v:ι→Q) :
    algebraMap Q L ∘ ((aeval T.mulVecLin p) v) =
      (aeval (T.map (algebraMap Q L)).mulVecLin (p.map (algebraMap Q L)))
        (algebraMap Q L ∘ v):=by
  rw [maaem, maaem]
  have hm:(aeval T p).map (algebraMap Q L) =
      aeval (T.map (algebraMap Q L)) (p.map (algebraMap Q L)):=by
    apply Polynomial.map_aeval_eq_aeval_map (R:=Q) (S:=Matrix ι ι Q)
      (T:=L) (U:=Matrix ι ι L) (φ:=algebraMap Q L)
      (ψ:=(algebraMap Q L).mapMatrix)
    ext c i j
    simp only [RingHom.comp_apply, Matrix.algebraMap_matrix_apply,
      Algebra.algebraMap_self, Matrix.map_apply, RingHom.mapMatrix_apply]
    split_ifs <;> simp_all
  rw [← hm]
  funext i
  exact (algebraMap Q L).map_mulVec (aeval T p) v i
end Extension
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section
variable {Q ι:Type*} [Field Q] [Fintype ι] [DecidableEq ι]
noncomputable def cycli (T:Matrix ι ι Q) (v:ι→Q) :
    AdjoinRoot T.charpoly →ₗ[Q] (ι→Q):=by
  let ev:Q[X] →ₗ[Q] (ι→Q) :=
    (LinearMap.applyₗ v).comp (aeval T.mulVecLin).toLinearMap
  let I:=(Ideal.span ({T.charpoly} : Set Q[X])).restrictScalars Q
  exact I.liftQ ev (by
    intro p hp
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change (aeval T.mulVecLin (T.charpoly*g)) v=0
    rw [map_mul]
    have hc:aeval T.mulVecLin T.charpoly=0:=by
      simpa only [Matrix.charpoly_mulVecLin] using T.mulVecLin.aeval_self_charpoly
    rw [hc, zero_mul, LinearMap.zero_apply])
@[simp] theorem cyclicMap_mk (T:Matrix ι ι Q) (v:ι→Q) (p:Q[X]) :
    cycli T v (AdjoinRoot.mk T.charpoly p)=(aeval T.mulVecLin p) v:=rfl
theorem cyrom (T:Matrix ι ι Q) (v:ι→Q)
    (x:AdjoinRoot T.charpoly) :
    cycli T v (AdjoinRoot.root T.charpoly*x)=T *ᵥ cycli T v x:=by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  change cycli T v (AdjoinRoot.mk T.charpoly X*AdjoinRoot.mk T.charpoly p)=_
  rw [← map_mul, cyclicMap_mk, map_mul, aeval_X, Module.End.mul_apply, cyclicMap_mk]
  rfl
end
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section
variable {Q ι:Type*} [Field Q] [Infinite Q] [Fintype ι] [DecidableEq ι]
theorem excyb (T:Matrix ι ι Q)
    (hsep:T.charpoly.Separable) :
    ∃ v:ι→Q, Function.Bijective (cycli T v):=by
  let L:=T.charpoly.SplittingField
  obtain ⟨b, hb⟩ := exspe (L:=L) T hsep
    (SplittingField.splits T.charpoly)
  obtain ⟨v, hv⟩ := exgrv (Q:=Q) b
  have hi:Function.Injective (cycli T v):=by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply rooin T.charpoly_monic hsep (SplittingField.splits T.charpoly)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [cyclicMap_mk] at hz
    funext μ
    rw [rootEvaluation_mk, map_zero, Pi.zero_apply]
    have hve:(aeval (T.map (algebraMap Q L)).mulVecLin (p.map (algebraMap Q L)))
        (algebraMap Q L ∘ v)=0:=by
      rw [← maaem0, hz]
      ext i; simp
    have he:=eicoa b (T.map (algebraMap Q L)).mulVecLin
      (fun μ => μ.val) (fun μ => by simpa using hb μ) μ
      (algebraMap Q L ∘ v) (p.map (algebraMap Q L))
    rw [hve, map_zero] at he
    have hp:aeval μ.val p*(b.repr (algebraMap Q L ∘ v)) μ=0:=by
      simpa only [eval_map, aeval_def, Basis.coord_apply] using he.symm
    exact (mul_eq_zero.mp hp).resolve_right (hv μ)
  let:Module.Finite Q (AdjoinRoot T.charpoly):=T.charpoly_monic.finite_adjoinRoot
  have hd:Module.finrank Q (AdjoinRoot T.charpoly)=Module.finrank Q (ι→Q):=by
    rw [show Module.finrank Q (AdjoinRoot T.charpoly)=T.charpoly.natDegree from
      finrank_quotient_span_eq_natDegree, T.charpoly_natDegree_eq_dim,
      Module.finrank_fintype_fun_eq_card]
  exact ⟨v, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
theorem exgem (T:Matrix ι ι Q)
    (hsep:T.charpoly.Separable) :
    ∃ e:(ι→Q) ≃ₗ[Q] AdjoinRoot T.charpoly,
      ∀ x, e (T *ᵥ x)=AdjoinRoot.root T.charpoly*e x:=by
  obtain ⟨v, hv⟩ := excyb T hsep
  let e:=LinearEquiv.ofBijective (cycli T v) hv
  refine ⟨e.symm, fun x => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change T *ᵥ x=cycli T v (AdjoinRoot.root T.charpoly*e.symm x)
  rw [cyrom]
  exact congrArg T.mulVec (e.apply_symm_apply x).symm
end
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
section Semilocal
variable {S A:Type*} [CommRing S] [IsLocalRing S]
  [CommRing A] [Algebra S A] [Module.Finite S A]
include S in
theorem fimao:Finite (MaximalSpectrum A):=by
  classical
  let m:=IsLocalRing.maximalIdeal S
  let J:=m.map (algebraMap S A)
  have hle (M:MaximalSpectrum A) : J ≤ M.asIdeal:=by
    change m.map (algebraMap S A) ≤ M.asIdeal
    rw [Ideal.map_le_iff_le_comap]
    have hm:(M.asIdeal.comap (algebraMap S A)).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal M.asIdeal
    exact (IsLocalRing.eq_maximalIdeal hm).symm.le
  let:Algebra (S ⧸ m) (A ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have:IsScalarTower S (S ⧸ m) (A ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have:Module.Finite (S ⧸ m) (A ⧸ J) :=
    Module.Finite.of_restrictScalars_finite S _ _
  let:Field (S ⧸ m):=Ideal.Quotient.field m
  have:IsArtinianRing (A ⧸ J):=IsArtinianRing.of_finite (S ⧸ m) _
  have hker:RingHom.ker (Ideal.Quotient.mk J)=J:=by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let ι:MaximalSpectrum A→MaximalSpectrum (A ⧸ J):=fun M =>
    ⟨M.asIdeal.map (Ideal.Quotient.mk J),
      Ideal.IsMaximal.map_of_surjective_of_ker_le (Ideal.Quotient.mk_surjective)
        (by rw [hker]; exact hle M)⟩
  apply Finite.of_injective ι
  intro M N h
  apply MaximalSpectrum.ext
  have he:=congrArg MaximalSpectrum.asIdeal h
  have hi (P:MaximalSpectrum A) :
      (P.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)=P.asIdeal:=by
    rw [Ideal.comap_map_of_surjective _ (Ideal.Quotient.mk_surjective)]
    rw [← RingHom.ker_eq_comap_bot, hker, sup_of_le_left (hle P)]
  exact (hi M).symm.trans ((congrArg (Ideal.comap (Ideal.Quotient.mk J)) he).trans (hi N))
end Semilocal
section FieldNormalization
variable {S Q L:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [Algebra.IsSeparable Q L]
include Q in
theorem intis :
    IsPrincipalIdealRing (integralClosure S L):=by
  have:Module.Finite S (integralClosure S L) :=
    IsIntegralClosure.finite S Q L (integralClosure S L)
  have:Finite (MaximalSpectrum (integralClosure S L)) :=
    fimao (S:=S)
  have:IsDedekindDomain (integralClosure S L) :=
    integralClosure.isDedekindDomain S Q L
  apply IsPrincipalIdealRing.of_finite_maximals
  rw [← MaximalSpectrum.range_asIdeal]
  exact Set.finite_range _
end FieldNormalization
end PermanentBorder.Conductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.Conductor
section Coordinate
variable {O L ι:Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field L] [Algebra O L] [IsFractionRing O L] [Finite ι]
theorem prico (w:ι→L) (hw:∃ i, w i ≠ 0) :
    ∃ g:L, g ≠ 0 ∧ ∃ c:ι→O,
      (∀ i, w i=algebraMap O L (c i)*g)∧Ideal.span (Set.range c) = ⊤ := by
  classical
  let M:=Submodule.span O (Set.range w)
  have hfg:M.FG:=Submodule.fg_span (Set.finite_range w)
  let I:FractionalIdeal (nonZeroDivisors O) L :=
    ⟨M, FractionalIdeal.isFractional_of_fg hfg⟩
  have:M.IsPrincipal:=FractionalIdeal.isPrincipal I
  let g:=Submodule.IsPrincipal.generator M
  have hg:g ≠ 0:=by
    intro hz
    have hm:M = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero M).mpr hz
    obtain ⟨i, hi⟩ := hw
    apply hi
    have hwi:w i ∈ M:=Submodule.subset_span (Set.mem_range_self i)
    simpa [hm] using hwi
  have hc (i:ι) : ∃ c:O, w i=c • g :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator M).mp
      (Submodule.subset_span (Set.mem_range_self i))
  choose c hc using hc
  refine ⟨g, hg, c, (fun i => by simpa [Algebra.smul_def] using hc i), ?_⟩
  let J:=Ideal.span (Set.range c)
  have hrep (x:L) (hx:x ∈ M) : ∃ a:O, a ∈ J∧x=a • g:=by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨c i, Ideal.subset_span (Set.mem_range_self i), hc i⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a+b, J.add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨a*b, J.mul_mem_left a hb, (mul_smul _ _ _).symm⟩
  obtain ⟨a, ha, he⟩ := hrep g (Submodule.IsPrincipal.generator_mem M)
  have he' : algebraMap O L a=1:=by
    apply (mul_right_inj' hg).mp
    simpa [Algebra.smul_def, mul_comm] using he.symm
  have ha1:a=1:=(IsFractionRing.injective O L) (by simpa using he')
  exact Ideal.eq_top_of_isUnit_mem J (ha1 ▸ ha) isUnit_one
end Coordinate
open scoped BigOperators
section GenericCombination
variable {K O ι γ:Type*} [Field K] [Infinite K] [CommRing O] [Algebra K O]
  [Fintype ι] [Finite γ] [Finite (MaximalSpectrum O)]
theorem siunc (v:γ→ι→O)
    (hv:∀ j, Ideal.span (Set.range (v j)) = ⊤) :
    ∃ a:ι→K, ∀ j, IsUnit (∑ i, algebraMap K O (a i)*v j i):=by
  classical
  let ℓ (j:γ) : (ι→K) →ₗ[K] O :=
    {toFun:=fun a => ∑ i, a i • v j i,
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib],
      map_smul' := by intro c a; simp [smul_smul, Finset.smul_sum]}
  let p (j:γ × MaximalSpectrum O) : Submodule K (ι→K) :=
    (j.2.asIdeal.restrictScalars K).comap (ℓ j.1)
  have hp (j:γ × MaximalSpectrum O) : p j ≠ ⊤ := by
    intro h
    have hm:Ideal.span (Set.range (v j.1)) ≤ j.2.asIdeal:=by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have ht:Pi.single i (1:K) ∈ p j:=by rw [h]; trivial
      change (∑ t, (Pi.single i (1:K) : ι→K) t • v j.1 t) ∈ j.2.asIdeal at ht
      simpa using ht
    rw [hv] at hm
    exact j.2.isMaximal.ne_top (top_le_iff.mp hm)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨a, fun j => ?_⟩
  by_contra hu
  obtain ⟨M, hM, hvM⟩ := exists_max_ideal_of_mem_nonunits hu
  exact ha (j, ⟨M, hM⟩) (by simpa only [p, Submodule.mem_comap,
    Submodule.restrictScalars_mem, LinearMap.coe_mk, AddHom.coe_mk, ℓ,
    Algebra.smul_def] using hvM)
end GenericCombination
section Ratios
variable {K O L ι γ:Type*} [Field K] [Infinite K]
  [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra K O]
  [Field L] [Algebra O L] [IsFractionRing O L] [Algebra K L] [IsScalarTower K O L]
  [Fintype ι] [Finite γ] [Finite (MaximalSpectrum O)]
theorem sicog (w:ι→γ→L)
    (hw:∀ j, ∃ i, w i j ≠ 0) :
    ∃ a:ι→K,
      (∀ j, (∑ i, algebraMap K L (a i)*w i j) ≠ 0) ∧
      ∀ i j, ∃ c:O, w i j=algebraMap O L c *
        (∑ t, algebraMap K L (a t)*w t j):=by
  classical
  choose g hg c hc hspan using fun j => prico (O:=O) (fun i => w i j) (hw j)
  obtain ⟨a, ha⟩ := siunc (K:=K) c hspan
  let u (j:γ) : Oˣ:=(ha j).unit
  have hu (j:γ) : (u j:O) = ∑ i, algebraMap K O (a i)*c j i:=(ha j).unit_spec
  have hh (j:γ) : (∑ i, algebraMap K L (a i)*w i j) =
      algebraMap O L (u j)*g j:=by
    rw [hu, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, ← IsScalarTower.algebraMap_apply K O L, hc]
    ring
  refine ⟨a, fun j => ?_, fun i j => ?_⟩
  · rw [hh]
    exact mul_ne_zero ((u j).isUnit.map (algebraMap O L)).ne_zero (hg j)
  · refine ⟨c j i * ↑(u j)⁻¹, ?_⟩
    rw [hh, hc, map_mul]
    have hi:algebraMap O L (↑(u j)⁻¹:O)*algebraMap O L (u j)=1:=by
      rw [← map_mul, Units.inv_mul, map_one]
    calc
      algebraMap O L (c j i)*g j =
          algebraMap O L (c j i)*(1*g j):=by rw [one_mul]
      _=_:=by rw [← hi]; ring
end Ratios
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
section Coordinates
variable {S A L γ:Type*} [CommRing S] [CommRing A] [Field L]
  [Algebra S A] [Algebra S L] [Finite γ]
  [Module.Finite S (integralClosure S L)]
theorem isofc (f:A →ₐ[S] (γ→L))
    (hf:Function.Injective f) {x:A} (hx:∀ j, IsIntegral S (f x j)) :
    IsIntegral S x:=by
  let z:γ→integralClosure S L:=fun j => ⟨f x j, hx j⟩
  let ρ:(γ→integralClosure S L) →ₐ[S] (γ→L) :=
    AlgHom.pi fun j => (integralClosure S L).val.comp
      (Pi.evalAlgHom S (fun _:γ => integralClosure S L) j)
  have hz:IsIntegral S z:=Algebra.IsIntegral.isIntegral z
  have hr:ρ z=f x:=rfl
  exact (isIntegral_algHom_iff f hf).mp (hr ▸ hz.map ρ)
end Coordinates
section UnitCoordinates
variable {Q A L γ:Type*} [Field Q] [CommRing A] [Field L]
  [Algebra Q A] [Algebra Q L] [Module.Finite Q A]
theorem isofc0 (f:A →ₐ[Q] (γ→L))
    (hf:Function.Injective f) {x:A} (hx:∀ j, f x j ≠ 0) : IsUnit x:=by
  have:IsArtinianRing A:=IsArtinianRing.of_finite Q A
  apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply hf
  ext j
  have h:=congrFun (congrArg f hz) j
  simpa only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
    mul_eq_zero, hx j, or_false] using h
end UnitCoordinates
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open scoped BigOperators
section NormalizedLattice
variable {K S Q A L ι γ:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [CommRing A] [Algebra Q A] [Algebra S A] [IsScalarTower S Q A]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [Algebra K L] [IsScalarTower K S L]
  [Module.Finite Q A] [FiniteDimensional Q L] [Algebra.IsSeparable Q L]
  [Fintype ι] [Finite γ]
include K in
theorem exnol (f:A →ₐ[Q] (γ→L))
    (hf:Function.Injective f) (l:ι→A)
    (hl:∀ j, ∃ i, f (l i) j ≠ 0) :
    ∃ u:Aˣ, (u:A) ∈ Submodule.span S (Set.range l) ∧
      ∀ x ∈ Submodule.span S (Set.range l), IsIntegral S ((↑u⁻¹:A)*x):=by
  classical
  let O:=integralClosure S L
  have:Module.Finite S O:=IsIntegralClosure.finite S Q L O
  have:IsPrincipalIdealRing O:=intis (Q:=Q)
  have:Finite (MaximalSpectrum O):=fimao (S:=S)
  have:IsFractionRing O L:=IsIntegralClosure.isFractionRing_of_finite_extension S Q L O
  let:Algebra K O:=((integralClosure S L).restrictScalars K).algebra
  have:IsScalarTower K O L:=IsScalarTower.of_algebraMap_eq fun x => rfl
  obtain ⟨a, ha, hrat⟩ := sicog (K:=K) (O:=O)
    (fun i j => f (l i) j) hl
  let h:A := ∑ i, algebraMap K S (a i) • l i
  have hh (j:γ) : f h j = ∑ i, algebraMap K L (a i)*f (l i) j:=by
    change (f.restrictScalars S) h j=_
    simp [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K S L]
  have hu:IsUnit h:=isofc0 f hf (fun j => hh j ▸ ha j)
  let u:=hu.unit
  have huval:(u:A)=h:=hu.unit_spec
  have hmem:h ∈ Submodule.span S (Set.range l):=by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨u, huval.symm ▸ hmem, ?_⟩
  have hli (i:ι) : IsIntegral S ((↑u⁻¹:A)*l i):=by
    apply isofc (f.restrictScalars S) hf
    intro j
    obtain ⟨c, hc⟩ := hrat i j
    have he:f ((↑u⁻¹:A)*l i) j=algebraMap O L c:=by
      rw [map_mul, Pi.mul_apply, hc, ← hh j, ← huval]
      have hinv:f (↑u⁻¹:A) j*f (u:A) j=1:=by
        have hi:=congrFun (congrArg f (Units.inv_mul u)) j
        simpa only [map_mul, map_one, Pi.mul_apply, Pi.one_apply] using hi
      calc
        f (↑u⁻¹:A) j*(algebraMap O L c*f (u:A) j) =
          algebraMap O L c*(f (↑u⁻¹:A) j*f (u:A) j):=by ring
        _=algebraMap O L c:=by rw [hinv, mul_one]
    change IsIntegral S (f ((↑u⁻¹:A)*l i) j)
    rw [he]
    exact c.property
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hli i
  | zero => simpa using (isIntegral_zero:IsIntegral S (0:A))
  | add x y _ _ hx hy => simpa only [mul_add] using hx.add hy
  | smul s x _ hx =>
    simpa only [mul_smul_comm] using hx.smul s
end NormalizedLattice
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section MatrixGenerators
variable {K S Q ι:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Fintype ι] [DecidableEq ι]
include K in
theorem exnom (T:Matrix ι ι S)
    (hsep:(T.charpoly.map (algebraMap S Q)).Separable) :
    ∃ (l:ι→AdjoinRoot (T.charpoly.map (algebraMap S Q)))
      (u:(AdjoinRoot (T.charpoly.map (algebraMap S Q)))ˣ),
      (∀ j, gener (Q:=Q) T.charpoly (AdjoinRoot.root T.charpoly)*l j =
        ∑ i, algebraMap S (AdjoinRoot (T.charpoly.map (algebraMap S Q))) (T i j)*l i) ∧
      (u:AdjoinRoot (T.charpoly.map (algebraMap S Q))) ∈
        Submodule.span S (Set.range l) ∧
      ∀ x ∈ Submodule.span S (Set.range l), IsIntegral S ((↑u⁻¹)*x):=by
  classical
  let:Algebra K Q:=((algebraMap S Q).comp (algebraMap K S)).toAlgebra
  let:IsScalarTower K S Q:=IsScalarTower.of_algebraMap_eq fun x => rfl
  have:Infinite Q:=Infinite.of_injective (algebraMap K Q) (algebraMap K Q).injective
  let f:=T.charpoly.map (algebraMap S Q)
  let A:=AdjoinRoot f
  let L:=f.SplittingField
  have:IsScalarTower K S L:=IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K Q L, IsScalarTower.algebraMap_apply S Q L,
      IsScalarTower.algebraMap_apply K S Q]
  have:Module.Finite Q A:=(T.charpoly_monic.map _).finite_adjoinRoot
  have:Algebra.IsSeparable Q L:=Algebra.isSeparable_of_separable_splitting_field Q L hsep
  obtain ⟨e, he⟩ : ∃ e:(ι→Q) ≃ₗ[Q] A,
      ∀ x, e ((T.map (algebraMap S Q)) *ᵥ x)=AdjoinRoot.root f*e x:=by
    have hs:(T.map (algebraMap S Q)).charpoly.Separable:=by
      simpa only [charpoly_map] using hsep
    obtain ⟨e₀, he₀⟩ := exgem (T.map (algebraMap S Q)) hs
    let a:=AdjoinRoot.algEquivOfEq Q (T.map (algebraMap S Q)).charpoly f
      (charpoly_map T (algebraMap S Q))
    refine ⟨e₀.trans a.toLinearEquiv, fun x => ?_⟩
    change a (e₀ _)=AdjoinRoot.root f*a (e₀ x)
    rw [he₀, map_mul, show a (AdjoinRoot.root (T.map (algebraMap S Q)).charpoly) =
      AdjoinRoot.root f from AdjoinRoot.algEquivOfEq_root (R:=Q) _ _ _]
  let l:ι→A:=fun i => e (Pi.single i 1)
  have hsum (x:ι→Q) : e x = ∑ i, x i • l i:=by
    have hx:x = ∑ i, x i • Pi.single i (1:Q):=by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, l]
  have hl (j:f.rootSet L) : ∃ i, rootE (f:=f) (L:=L) (l i) j ≠ 0:=by
    by_contra hn
    push Not at hn
    have h:=congrFun (congrArg (rootE (f:=f) (L:=L)) (hsum (e.symm 1))) j
    rw [e.apply_symm_apply] at h
    simp [hn] at h
  obtain ⟨u, hu, hnorm⟩ := exnol (K:=K) (S:=S)
    (rootE (f:=f) (L:=L))
    (rooin (T.charpoly_monic.map _) hsep (SplittingField.splits f)) l hl
  refine ⟨l, u, ?_, hu, hnorm⟩
  intro j
  have hg:gener (Q:=Q) T.charpoly (AdjoinRoot.root T.charpoly) =
      AdjoinRoot.root f:=by
    simpa only [AdjoinRoot.root, Polynomial.map_X] using
      genericBaseChange_mk (Q:=Q) T.charpoly X
  rw [hg, ← he, hsum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Matrix.map_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply S Q A]
  rfl
end MatrixGenerators
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Matrix Polynomial
section MatrixFactorization
variable {R ι:Type*} [CommRing R] [IsDomain R]
  [Fintype ι] [DecidableEq ι]
abbrev DetQu (M:Matrix ι ι R):=R ⧸ Ideal.span {M.det}
theorem keeqa (M:Matrix ι ι R) (hM:M.det ≠ 0)
    (v:ι→DetQu M) :
    (M.map (Ideal.Quotient.mk (Ideal.span {M.det}))) *ᵥ v=0 ↔
      ∃ w:ι→DetQu M,
        (M.adjugate.map (Ideal.Quotient.mk (Ideal.span {M.det}))) *ᵥ w=v:=by
  classical
  let π:R →+* DetQu M:=Ideal.Quotient.mk _
  constructor
  · intro hv
    change (M.map π) *ᵥ v=0 at hv
    obtain ⟨b, hb⟩ : ∃ b:ι→R, ∀ i, π (b i)=v i:=by
      choose b hb using (fun i => Ideal.Quotient.mk_surjective (v i))
      exact ⟨b, hb⟩
    have hdiv (i:ι) : M.det ∣ (M *ᵥ b) i:=by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hm:=π.map_mulVec M b i
      rw [show (π ∘ b)=v by funext j; exact hb j] at hm
      simpa only [hv, Pi.zero_apply, Function.comp_apply] using hm
    choose c hc using hdiv
    have hMc:M *ᵥ b=M.det • c:=by funext i; exact hc i
    have hid:M.det • b=M.det • (M.adjugate *ᵥ c):=by
      calc
        M.det • b=M.adjugate *ᵥ (M *ᵥ b):=by
          rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
        _=M.det • (M.adjugate *ᵥ c):=by rw [hMc, mulVec_smul]
    have hb' : M.adjugate *ᵥ c=b:=by
      funext i
      exact (mul_left_cancel₀ hM (congrFun hid i)).symm
    refine ⟨π ∘ c, ?_⟩
    funext i
    change (M.adjugate.map π *ᵥ (π ∘ c)) i=v i
    rw [← π.map_mulVec, hb']
    exact hb i
  · rintro ⟨w, rfl⟩
    change (M.map π) *ᵥ ((M.adjugate.map π) *ᵥ w)=0
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_adjugate]
    have hd:π M.det=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton M.det))
    have hz:(M.det • (1:Matrix ι ι R)).map π=0:=by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hd, zero_mul,
        Matrix.zero_apply]
    rw [hz, zero_mulVec]
theorem rokee (M:Matrix ι ι R) (hM:M.det ≠ 0)
    (v:ι→DetQu M) :
    v ᵥ* (M.map (Ideal.Quotient.mk (Ideal.span {M.det})))=0 ↔
      ∃ w:ι→DetQu M,
        w ᵥ* (M.adjugate.map (Ideal.Quotient.mk (Ideal.span {M.det})))=v:=by
  have ht:=keeqa Mᵀ (by simpa using hM)
  dsimp only [DetQu] at ht
  rw [det_transpose] at ht
  simp only [← adjugate_transpose, Matrix.transpose_map, mulVec_transpose] at ht
  exact ht v
end MatrixFactorization
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Matrix Polynomial
section
variable {S ι A:Type*} [CommRing S] [IsDomain S]
  [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra S A]
def matri {B:Type*} [CommRing B] (N:Matrix ι ι B) : Ideal B :=
  Ideal.span (Set.range (fun ij:ι × ι => N ij.1 ij.2))
omit [Fintype ι] [DecidableEq ι] in
theorem enmem {B:Type*} [CommRing B]
    (N:Matrix ι ι B) (i j:ι) : N i j ∈ matri N :=
  Ideal.subset_span ⟨(i,j), rfl⟩
omit [IsDomain S] in
theorem mapch (T:Matrix ι ι S) :
    T.charmatrix.map (AdjoinRoot.mk T.charpoly) =
      Matrix.scalar ι (AdjoinRoot.root T.charpoly) -
        T.map (algebraMap S (AdjoinRoot T.charpoly)):=by
  ext i j
  simp only [charmatrix, Matrix.map_apply, Matrix.sub_apply, map_sub,
    Matrix.scalar_apply, Matrix.diagonal_apply, AdjoinRoot.root]
  split_ifs <;> rfl
theorem comea (T:Matrix ι ι S)
    (g:AdjoinRoot T.charpoly →ₐ[S] A) (hg:Function.Injective g)
    (l:ι→A)
    (hl:∀ j, g (AdjoinRoot.root T.charpoly)*l j =
      ∑ i, algebraMap S A (T i j)*l i)
    (u:Aˣ) (hu:(u:A) ∈ Submodule.span S (Set.range l))
    (hnorm:∀ x ∈ Submodule.span S (Set.range l), IsIntegral S ((↑u⁻¹:A)*x))
    (a:AdjoinRoot T.charpoly)
    (ha:∀ x:A, IsIntegral S x → ∃ b:AdjoinRoot T.charpoly,
      g b=g a*x) :
    a ∈ matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)):=by
  classical
  have hex (i:ι) : ∃ r:AdjoinRoot T.charpoly,
      g r=g a*((↑u⁻¹:A)*l i) :=
    ha _ (hnorm _ (Submodule.subset_span ⟨i, rfl⟩))
  choose r hr using hex
  have hrow:r ᵥ* T.charmatrix.map (AdjoinRoot.mk T.charpoly)=0:=by
    rw [mapch, vecMul_sub]
    apply sub_eq_zero.mpr
    ext j
    simp only [scalar_apply]
    rw [vecMul_diagonal]
    simp only [vecMul, dotProduct]
    apply hg
    simp only [map_mul, map_sum, hr, AlgHom.commutes, Matrix.map_apply]
    calc
      (g a*((↑u⁻¹:A)*l j))*g (AdjoinRoot.root T.charpoly) =
          (g a*(↑u⁻¹:A))*(g (AdjoinRoot.root T.charpoly)*l j):=by ring
      _=(g a*(↑u⁻¹:A)) * ∑ i, algebraMap S A (T i j)*l i:=by rw [hl]
      _ = ∑ i, (g a*((↑u⁻¹:A)*l i))*algebraMap S A (T i j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  obtain ⟨w, hw⟩ := (rokee T.charmatrix T.charpoly_monic.ne_zero r).mp hrow
  have hrmem (j:ι) : r j ∈
      matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)):=by
    rw [← hw]
    exact Ideal.sum_mem _ (fun i _ =>
      Ideal.mul_mem_left _ (w i) (enmem _ i j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hu
  have hae:a = ∑ i, algebraMap S (AdjoinRoot T.charpoly) (c i)*r i:=by
    apply hg
    simp only [map_sum, map_mul, AlgHom.commutes, hr]
    have hc' : ∑ i, algebraMap S A (c i)*l i=(u:A):=by
      simpa only [Algebra.smul_def] using hc
    calc
      g a=(g a*(↑u⁻¹:A))*(u:A):=by simp [mul_assoc]
      _=(g a*(↑u⁻¹:A)) * ∑ i, algebraMap S A (c i)*l i:=by rw [hc']
      _ = ∑ i, algebraMap S A (c i)*(g a*((↑u⁻¹:A)*l i)):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [hae]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hrmem i))
end
end PermanentBorder.Conductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.Conductor
open Polynomial Matrix Module
section LocalComparison
variable {K S Q ι:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Fintype ι] [DecidableEq ι]
include K in
theorem nocol0 (T:Matrix ι ι S)
    (hsep:(T.charpoly.map (algebraMap S Q)).Separable) :
    letI:=(norma (Q:=Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
    algeb (AdjoinRoot T.charpoly)
      (integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q)))) ≤
      matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)):=by
  let:=(norma (Q:=Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  obtain ⟨l, u, hl, hu, hnorm⟩ := exnom (K:=K) T hsep
  intro a ha
  apply comea T (gener (Q:=Q) T.charpoly)
    (genin (Q:=Q) T.charpoly T.charpoly_monic) l hl u hu hnorm a
  intro x hx
  obtain ⟨b, hb⟩ := ha (⟨x, hx⟩ : integralClosure S
    (AdjoinRoot (T.charpoly.map (algebraMap S Q))))
  exact ⟨b, congrArg Subtype.val hb⟩
end LocalComparison
end PermanentBorder.Conductor
namespace PermanentBorder.RootLocalization
open Polynomial
section BaseChange
variable {S U:Type*} [CommRing S] [CommRing U] [Algebra S U]
variable (f:S[X]) (g:U[X]) (hfg:f.map (algebraMap S U)=g)
noncomputable def chang:AdjoinRoot f →ₐ[S] AdjoinRoot g :=
  AdjoinRoot.mapAlgHom (Algebra.ofId S U) f g hfg.symm.dvd
@[simp] theorem changeRoot_mk (p:S[X]) :
    chang f g hfg (AdjoinRoot.mk f p) =
      AdjoinRoot.mk g (p.map (algebraMap S U)):=by
  change aeval (AdjoinRoot.root g) p=_
  exact AdjoinRoot.aeval_eq_of_algebra (R:=S) (S:=U) _ p
@[simp] theorem changeRoot_root :
    chang f g hfg (AdjoinRoot.root f)=AdjoinRoot.root g:=by
  simpa only [AdjoinRoot.root, Polynomial.map_X] using changeRoot_mk f g hfg X
theorem chain (hf:f.Monic)
    (hSU:Function.Injective (algebraMap S U)) :
    Function.Injective (chang f g hfg):=by
  subst g
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [changeRoot_mk, AdjoinRoot.mk_eq_zero] at hz
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap S U) hSU
  rw [Polynomial.map_zero, map_modByMonic _ hf,
    (modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hz]
variable (M:Submonoid S) [IsLocalization M U]
theorem chade (x:AdjoinRoot g) :
    ∃ s:M, ∃ b:AdjoinRoot f, s • x=chang f g hfg b:=by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨s, hs, hp⟩ := IsLocalization.integerNormalization_spec M p
  refine ⟨⟨s, hs⟩, AdjoinRoot.mk f (IsLocalization.integerNormalization M p), ?_⟩
  rw [changeRoot_mk, hp]
  exact (map_smul (((AdjoinRoot.mkₐ g).restrictScalars S).toLinearMap) s p).symm
theorem chais (hf:f.Monic) (hM:M ≤ nonZeroDivisors S) :
    IsLocalizedModule M (chang f g hfg).toLinearMap where
  map_units s:=by
    have h:=(IsLocalization.map_units U s).map (Algebra.lsmul S S (AdjoinRoot g)).toRingHom
    convert h using 1
    ext z
    change (s:S) • z=(algebraMap S U (s:S)) • z
    exact (algebraMap_smul U (s:S) z).symm
  surj x:=by
    obtain ⟨s, b, hb⟩ := chade f g hfg M x
    exact ⟨⟨b,s⟩, hb⟩
  exists_of_eq h:=by
    refine ⟨1, ?_⟩
    simpa only [one_smul] using
      chain f g hfg hf (IsLocalization.injective U hM) h
end BaseChange
end PermanentBorder.RootLocalization
namespace PermanentBorder.ConductorLocalization
section
variable {S U B C E:Type*} [CommRing S] [CommRing U] [CommRing B]
  [CommRing C] [CommRing E] [Algebra S U] [Algebra S B] [Algebra S C]
  [Algebra U C] [IsScalarTower S U C] [Algebra S E] [Algebra U E]
  [IsScalarTower S U E]
variable (M:Submonoid S) [IsLocalization M U]
include M in
theorem incol0 (j:B →ₐ[S] C) (g:B →ₐ[S] E)
    (q:C →ₐ[U] E) (hcomp:(q.restrictScalars S).comp j=g)
    (b:B) (hb:∀ x:E, IsIntegral S x → ∃ a:B, g a=g b*x) :
    ∀ x:E, IsIntegral U x → ∃ a:C, q a=q (j b)*x:=by
  intro x hx
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M:=M) x hx
  obtain ⟨a, ha⟩ := hb ((s:S) • x) hs
  obtain ⟨u, hu⟩ := IsLocalization.map_units U s
  have hu' : (u:U)=algebraMap S U (s:S):=hu
  refine ⟨(↑u⁻¹:U) • j a, ?_⟩
  have hj (a:B) : q (j a)=g a:=AlgHom.congr_fun hcomp a
  rw [map_smul, hj, ha, mul_smul_comm, ← hj b]
  rw [← algebraMap_smul U (s:S), ← hu', smul_smul]
  simp
end
end PermanentBorder.ConductorLocalization
namespace PermanentBorder.IdealLocalization
section
variable {S B C:Type*} [CommRing S] [CommRing B] [CommRing C]
  [Algebra S B] [Algebra S C]
variable (M:Submonoid S) (j:B →ₐ[S] C) [IsLocalizedModule M j.toLinearMap]
noncomputable def locI (I:Ideal B) : Ideal C where
  __:=(I.restrictScalars S).localized₀ M j.toLinearMap
  smul_mem' c _ hx:=by
    obtain ⟨x,hx,s,rfl⟩ := hx
    obtain ⟨⟨y,t⟩,hy⟩ := IsLocalizedModule.surj M j.toLinearMap c
    have hy' : IsLocalizedModule.mk' j.toLinearMap y t=c :=
      IsLocalizedModule.mk'_eq_iff.mpr hy.symm
    rw [← hy', smul_eq_mul, IsLocalizedModule.mk'_mul_mk']
    exact ⟨y*x,I.mul_mem_left y hx,t*s,rfl⟩
theorem malel (I:Ideal B) :
    I.map j.toRingHom ≤ locI M j I:=by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact ⟨x,hx,1, by simp⟩
theorem mamel (I:Ideal B) (x:C)
    (hx:x ∈ I.map j.toRingHom) :
    x ∈ (I.restrictScalars S).localized₀ M j.toLinearMap :=
  malel M j I hx
end
end PermanentBorder.IdealLocalization
namespace PermanentBorder.Conductor
open Polynomial Matrix RootLocalization
section
variable {S U ι:Type*} [CommRing S] [CommRing U] [Algebra S U]
  [Fintype ι] [DecidableEq ι]
noncomputable def matri0 (T:Matrix ι ι S) :
    AdjoinRoot T.charpoly →ₐ[S] AdjoinRoot (T.map (algebraMap S U)).charpoly :=
  chang T.charpoly (T.map (algebraMap S U)).charpoly (T.charpoly_map _).symm
@[simp] theorem matrixRootChange_root (T:Matrix ι ι S) :
    matri0 (U:=U) T (AdjoinRoot.root T.charpoly) =
      AdjoinRoot.root (T.map (algebraMap S U)).charpoly:=changeRoot_root ..
theorem matad (T:Matrix ι ι S) :
    (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)).map
      (matri0 (U:=U) T) =
    (T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly):=by
  have h1:T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly) =
      (T.charmatrix.map (AdjoinRoot.mk T.charpoly)).adjugate :=
    (AdjoinRoot.mk T.charpoly).map_adjugate T.charmatrix
  have h2:(T.charmatrix.map (AdjoinRoot.mk T.charpoly)).adjugate.map
      (matri0 (U:=U) T) =
      ((T.charmatrix.map (AdjoinRoot.mk T.charpoly)).map
        (matri0 (U:=U) T)).adjugate :=
    (matri0 (U:=U) T).map_adjugate _
  have h3:(T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly) =
      ((T.map (algebraMap S U)).charmatrix.map
        (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly)).adjugate :=
    (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly).map_adjugate _
  rw [h1,h2,h3]
  congr 1
  have hc (x:S) : matri0 (U:=U) T (AdjoinRoot.of T.charpoly x) =
      AdjoinRoot.of (T.map (algebraMap S U)).charpoly (algebraMap S U x) :=
    (matri0 (U:=U) T).commutes x
  ext i j
  simp only [Matrix.map_apply,charmatrix,Matrix.sub_apply,map_sub,
    Matrix.scalar_apply,Matrix.diagonal_apply]
  split_ifs <;> simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_zero, AdjoinRoot.mk_X, matrixRootChange_root,
    AdjoinRoot.mk_C, hc]
omit [Fintype ι] [DecidableEq ι] in
theorem matma {B C:Type*} [CommRing B] [CommRing C]
    (f:B →+* C) (N:Matrix ι ι B) :
    (matri N).map f=matri (N.map f):=by
  rw [matri,Ideal.map_span,matri]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_range,exists_exists_eq_and,Matrix.map_apply]
theorem adjba (T:Matrix ι ι S) :
    (matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).map
      (matri0 (U:=U) T).toRingHom =
    matri ((T.map (algebraMap S U)).charmatrix.adjugate.map
      (AdjoinRoot.mk (T.map (algebraMap S U)).charpoly)):=by
  rw [matma]
  congr 1
  exact matad T
end
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Matrix Module RootLocalization
@[simp] theorem genericBaseChange_root {V Q:Type*} [CommRing V] [Field Q]
    [Algebra V Q] (f:V[X]) :
    gener (Q:=Q) f (AdjoinRoot.root f) =
      AdjoinRoot.root (f.map (algebraMap V Q)):=by
  simpa only [AdjoinRoot.root, Polynomial.map_X] using genericBaseChange_mk (Q:=Q) f X
section GenericTransport
variable {S U Q ι:Type*} [CommRing S] [CommRing U] [Field Q]
  [Algebra S U] [Algebra S Q] [Algebra U Q] [IsScalarTower S U Q]
  [Fintype ι] [DecidableEq ι]
theorem chmat (T:Matrix ι ι S) :
    T.charpoly.map (algebraMap S Q) =
      (T.map (algebraMap S U)).charpoly.map (algebraMap U Q):=by
  rw [charpoly_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
noncomputable def gener2 (T:Matrix ι ι S) :
    AdjoinRoot (T.charpoly.map (algebraMap S Q)) ≃ₐ[Q]
      AdjoinRoot ((T.map (algebraMap S U)).charpoly.map (algebraMap U Q)) :=
  AdjoinRoot.algEquivOfEq Q _ _ (chmat T)
theorem genco (T:Matrix ι ι S) :
    ((gener (Q:=Q) (T.map (algebraMap S U)).charpoly).restrictScalars S).comp
      (matri0 (U:=U) T) =
    ((gener2 (U:=U) (Q:=Q) T).restrictScalars S).toAlgHom.comp
      (gener (Q:=Q) T.charpoly):=by
  apply AdjoinRoot.algHom_ext
  change gener (Q:=Q) (T.map (algebraMap S U)).charpoly
      (matri0 (U:=U) T (AdjoinRoot.root T.charpoly)) =
    gener2 (U:=U) (Q:=Q) T
      (gener (Q:=Q) T.charpoly (AdjoinRoot.root T.charpoly))
  rw [matrixRootChange_root,genericBaseChange_root,genericBaseChange_root]
  exact (AdjoinRoot.algEquivOfEq_root _ _ _).symm
end GenericTransport
section LocalCondition
variable {K S Q ι:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S] [Algebra K S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q] [Fintype ι] [DecidableEq ι]
include K in
theorem incol (T:Matrix ι ι S)
    (hsep:(T.charpoly.map (algebraMap S Q)).Separable)
    (b:AdjoinRoot T.charpoly)
    (hb:∀ x:AdjoinRoot (T.charpoly.map (algebraMap S Q)), IsIntegral S x →
      ∃ a:AdjoinRoot T.charpoly,
        gener (Q:=Q) T.charpoly a =
          gener (Q:=Q) T.charpoly b*x) :
    b ∈ matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)):=by
  let:=(norma (Q:=Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  apply nocol0 (K:=K) T hsep
  intro x
  obtain ⟨a,ha⟩ := hb x.val x.property
  exact ⟨a,Subtype.ext ha⟩
end LocalCondition
section GlobalComparison
variable {K S ι:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]
include K in
theorem nocol (T:Matrix ι ι S)
    (hsep:(T.charpoly.map (algebraMap S (FractionRing S))).Separable) :
    letI:=(norma (Q:=FractionRing S) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
    algeb (AdjoinRoot T.charpoly)
      (integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S (FractionRing S))))) ≤
      matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)):=by
  let Q:=FractionRing S
  let:=(norma (Q:=Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  let J:=matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))
  intro b hb
  let U (P:Ideal S) [P.IsMaximal]:=Localization.AtPrime P
  let C (P:Ideal S) [P.IsMaximal]:=AdjoinRoot (T.map (algebraMap S (U P))).charpoly
  let j (P:Ideal S) [P.IsMaximal] : AdjoinRoot T.charpoly →ₐ[S] C P :=
    matri0 (U:=U P) T
  have hj (P:Ideal S) [P.IsMaximal] : IsLocalizedModule P.primeCompl (j P).toLinearMap :=
    chais _ _ _ _ T.charpoly_monic P.primeCompl_le_nonZeroDivisors
  apply @Submodule.mem_of_localization_maximal S (AdjoinRoot T.charpoly) _ _ _
    C _ _ (fun P _ => (j P).toLinearMap) hj b (J.restrictScalars S)
  intro P hP
  let:=hj P
  let T' := T.map (algebraMap S (U P))
  let e:=(gener2 (U:=U P) (Q:=Q) T).restrictScalars S
  let g:=e.toAlgHom.comp (gener (Q:=Q) T.charpoly)
  have hbg:∀ x:AdjoinRoot (T'.charpoly.map (algebraMap (U P) Q)),
      IsIntegral S x → ∃ a:AdjoinRoot T.charpoly, g a=g b*x:=by
    intro x hx
    obtain ⟨a,ha⟩ := hb (⟨e.symm x, IsIntegral.map e.symm.toAlgHom hx⟩ :
      integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q))))
    have ha0:gener (Q:=Q) T.charpoly a =
        gener (Q:=Q) T.charpoly b*e.symm x:=congrArg Subtype.val ha
    have ha' := congrArg e ha0
    refine ⟨a, ?_⟩
    simpa only [g,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,map_mul,AlgEquiv.apply_symm_apply] using ha'
  have hbP:=ConductorLocalization.incol0 P.primeCompl (j P) g
    (gener (Q:=Q) T'.charpoly) (genco T) b hbg
  have hsep' : (T'.charpoly.map (algebraMap (U P) Q)).Separable:=by
    rw [← chmat T]
    exact hsep
  have hbJ:=incol (K:=K) T' hsep' (j P b) hbP
  apply IdealLocalization.mamel P.primeCompl (j P) J
  rw [show j P=matri0 (U:=U P) T from rfl,adjba]
  exact hbJ
end GlobalComparison
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Module Polynomial
section CokernelEquiv
variable {S B A:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [CommRing B] [CommRing A] [Algebra S B] [Algebra S A] [Algebra B A]
  [IsScalarTower S B A] [NoZeroSMulDivisors S A] [Module.Finite S A]
theorem excoc
    (hi:Function.Injective (algebraMap B A))
    (hden:∀ x:A, ∃ s:S, s ≠ 0 ∧ ∃ b:B, s • x=algebraMap B A b)
    (lam:B →ₗ[S] S) (e:B ≃ₗ[S] Module.Dual S B)
    (he:∀ a b:B, e a b=lam (a*b)) :
    Nonempty ((B ⧸ (algeb B A).restrictScalars S) ≃ₗ[S]
      (A ⧸ LinearMap.range (IsScalarTower.toAlgHom S B A).toLinearMap)):=by
  classical
  let i:B →ₗ[S] A:=(IsScalarTower.toAlgHom S B A).toLinearMap
  have hr:Submodule.map e.toLinearMap ((algeb B A).restrictScalars S) =
      LinearMap.range i.dualMap:=by
    ext ℓ
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨L, hL⟩ := (indur hi hden lam e he a).mpr ha
      refine ⟨L, ?_⟩
      ext b
      exact (hL b).trans (he a b).symm
    · rintro ⟨L, rfl⟩
      refine ⟨e.symm (i.dualMap L), ?_, by simp⟩
      apply (indur hi hden lam e he _).mp
      refine ⟨L, ?_⟩
      intro b
      rw [← he, e.apply_symm_apply]
      rfl
  let eqv:=Submodule.Quotient.equiv _ _ e hr
  obtain ⟨d⟩ := exduc (Module.Free.chooseBasis S A) i hi
    (fieqo hi hden)
  exact ⟨eqv.trans d.symm⟩
end CokernelEquiv
section NormalizationCokernel
variable {S Q:Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
variable {f:S[X]} (hf:f.Monic)
theorem exnoc
    (hsep:(f.map (algebraMap S Q)).Separable) :
    letI:=(norma (Q:=Q) f hf).toRingHom.toAlgebra
    Nonempty ((AdjoinRoot f ⧸ (algeb (AdjoinRoot f) (integralClosure S (AdjoinRoot (f.map (algebraMap S Q))))).restrictScalars S) ≃ₗ[S]
      ((integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))) ⧸ LinearMap.range (norma (Q:=Q) f hf).toLinearMap)):=by
  let:=(norma (Q:=Q) f hf).toRingHom.toAlgebra
  have:Module.Finite S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))):=fiina (hf.map _) hsep
  have:NoZeroSMulDivisors S (integralClosure S (AdjoinRoot (f.map (algebraMap S Q)))):=norto (f:=f)
  exact excoc
    (norin (Q:=Q) f hf)
    (norde (Q:=Q) f hf)
    (topRe hf) (coeff0 hf) (coefficientPairingEquiv_apply hf)
end NormalizationCokernel
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial Module Matrix
section ScalarLength
variable {K S ι:Type*} [Field K] [Infinite K]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]
theorem noadl (T:Matrix ι ι S)
    (hsep:(T.charpoly.map (algebraMap S (FractionRing S))).Separable) :
    let R:=integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S (FractionRing S))))
    Module.length K (AdjoinRoot T.charpoly ⧸
      (matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S) ≤
    Module.length K (R ⧸ LinearMap.range
      (norma (Q:=FractionRing S) T.charpoly T.charpoly_monic).toLinearMap):=by
  let Q:=FractionRing S
  let R:=integralClosure S (AdjoinRoot (T.charpoly.map (algebraMap S Q)))
  let:=(norma (Q:=Q) T.charpoly T.charpoly_monic).toRingHom.toAlgebra
  let c:=(algeb (AdjoinRoot T.charpoly) R).restrictScalars S
  let J:=(matri
    (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S
  have h:c ≤ J:=nocol (K:=K) T hsep
  obtain ⟨e⟩ := exnoc T.charpoly_monic hsep
  calc
    _ ≤ Module.length K (AdjoinRoot T.charpoly ⧸ c) :=
      Module.length_le_of_surjective ((Submodule.factor h).restrictScalars K)
        (Submodule.factor_surjective h)
    _=_:=(e.restrictScalars K).length_eq
end ScalarLength
end PermanentBorder.Conductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.AdjugateAlgebra
open Matrix Polynomial
section Commutator
variable {K ι:Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
theorem trcoa0 (M Y:Matrix ι ι K) :
    ((M*Y - Y*M)*M.adjugate).trace=0:=by
  rw [sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle M Y M.adjugate,
    Matrix.adjugate_mul, Matrix.mul_assoc Y M M.adjugate, Matrix.mul_adjugate]
  simp
theorem trcoa (A Y:Matrix ι ι K) (s:K) :
    ((A*Y - Y*A)*(s • (1:Matrix ι ι K)+A).adjugate).trace=0:=by
  have he:(s • (1:Matrix ι ι K)+A)*Y - Y*(s • 1+A) =
      A*Y - Y*A:=by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    abel
  rw [← he]
  exact trcoa0 _ _
end Commutator
section DiagonalCommutator
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
theorem exdic (θ:ι→K) (hθ:Function.Injective θ)
    (Y:Matrix ι ι K) (hY:∀ i, Y i i=0) :
    ∃ Z:Matrix ι ι K, Matrix.diagonal θ*Z - Z*Matrix.diagonal θ=Y:=by
  let Z:Matrix ι ι K:=fun i j => Y i j / (θ i - θ j)
  refine ⟨Z, ?_⟩
  ext i j
  simp only [Matrix.sub_apply]
  rw [Matrix.diagonal_mul θ Z i j, Matrix.mul_diagonal θ Z i j]
  dsimp only [Z]
  by_cases hij:i=j
  · subst j
    simp [hY]
  · have hne:θ i - θ j ≠ 0:=sub_ne_zero.mpr (fun h => hij (hθ h))
    field_simp
end DiagonalCommutator
section PolynomialAdjugate
variable {R:Type*} [CommRing R] {k:ℕ}
theorem naadl
    (A B:Matrix (Fin (k+1)) (Fin (k+1)) R) (i j:Fin (k+1)) :
    (((X:R[X]) • A.map C+B.map C).adjugate i j).natDegree ≤ k:=by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub:((X:R[X]) • A.map C+B.map C).submatrix j.succAbove i.succAbove =
      (X:R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C:=by ext; rfl
  rw [hsub]
  calc
    _ ≤ ((-1:R[X])^(↑j + ↑i)).natDegree +
        ((X:R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C).det.natDegree:=natDegree_mul_le
    _ ≤ 0+k:=by
      gcongr
      · rw [show (-1:R[X])^(↑j + ↑i)=C ((-1:R)^(↑j + ↑i)) by simp]
        simp only [natDegree_C, le_refl]
      · simpa using natDegree_det_X_add_C_le
          (A.submatrix j.succAbove i.succAbove) (B.submatrix j.succAbove i.succAbove)
    _=k:=zero_add _
theorem coadl
    (A B:Matrix (Fin (k+1)) (Fin (k+1)) R) (i j:Fin (k+1)) :
    (((X:R[X]) • A.map C+B.map C).adjugate i j).coeff k=A.adjugate i j:=by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub:((X:R[X]) • A.map C+B.map C).submatrix j.succAbove i.succAbove =
      (X:R[X]) • (A.submatrix j.succAbove i.succAbove).map C +
        (B.submatrix j.succAbove i.succAbove).map C:=by ext; rfl
  rw [hsub, show (-1:R[X])^(↑j + ↑i)=C ((-1:R)^(↑j + ↑i)) by simp]
  rw [coeff_C_mul]
  congr 1
  simpa using coeff_det_X_add_C_card
    (A.submatrix j.succAbove i.succAbove) (B.submatrix j.succAbove i.succAbove)
end PolynomialAdjugate
section Slope
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
noncomputable def spect (θ:ι→K) : Matrix ι ι K[X] :=
  Matrix.diagonal (fun i => X+C (θ i))
theorem dizeo (θ:ι→K) (hθ:Function.Injective θ)
    (Y:Matrix ι ι K)
    (h:(Y.map C*(spect θ).adjugate).trace=0) : ∀ i, Y i i=0:=by
  intro i
  have he:=congrArg (Polynomial.eval (-θ i)) h
  simp only [spect, Matrix.adjugate_diagonal, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_diagonal, Matrix.map_apply,
    eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_zero] at he
  have heq:(∑ j:ι, Y j j * ∏ l ∈ Finset.univ.erase j, (-θ i+θ l)) =
      Y i i * ∏ l ∈ Finset.univ.erase i, (-θ i+θ l):=by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hf:(∏ l ∈ Finset.univ.erase j, (-θ i+θ l))=0:=by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
        simp
      simp [hf]
    · simp
  rw [heq] at he
  have hp:(∏ l ∈ Finset.univ.erase i, (-θ i+θ l)) ≠ 0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji:=Finset.ne_of_mem_erase hj
    intro hz
    apply hji
    apply hθ
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hz)
  exact (mul_eq_zero.mp he).resolve_right hp
end Slope
section Scaling
variable {K:Type*} [Field K] {k:ℕ}
noncomputable def penci0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    Matrix (Fin (k+1)) (Fin (k+1)) K[X] :=
  (X:K[X]) • (Matrix.diagonal θ).map C+A.map C
noncomputable def scale2 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    Matrix (Fin (k+1)) (Fin (k+1)) K[X][X] :=
  (X:K[X][X]) • (spect θ).map C+(A.map C).map C
noncomputable def liftC:K[X] →+* K[X][X]:=Polynomial.mapRingHom C
noncomputable def scale0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) : K[X][X] :=
  (Y.map liftC*(scale2 θ A).adjugate).trace
 theorem scaledPencil_eq (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    scale2 θ A=(C (X:K[X])*(X:K[X][X])) • (1:Matrix (Fin (k+1)) (Fin (k+1)) K[X][X]) +
      (penci0 θ A).map liftC:=by
  apply Matrix.ext
  intro i j
  simp only [scale2, penci0, spect, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply,
    liftC, map_add]
  (split_ifs <;> simp [Polynomial.mapRingHom]); ring
theorem scaco (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Z:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scale0 θ A (penci0 θ A*Z - Z*penci0 θ A)=0:=by
  unfold scale0
  rw [scaledPencil_eq]
  have hm:(penci0 θ A*Z - Z*penci0 θ A).map liftC =
      (penci0 θ A).map liftC*Z.map liftC -
        Z.map liftC*(penci0 θ A).map liftC:=by
    change (liftC (K:=K)).mapMatrix _=_
    rw [map_sub, map_mul, map_mul]
    rfl
  rw [hm]
  exact trcoa _ _ _
theorem cosct (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d:ℕ)
    (hY:∀ i j, (Y i j).natDegree ≤ d) :
    (scale0 θ A Y).coeff (d+k) =
      (Y.map (fun p => C (p.coeff d))*(spect θ).adjugate).trace:=by
  simp only [scale0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.map_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (Polynomial.map C (Y i j) *
    ((X:K[X][X]) • (spect θ).map C+(A.map C).map C).adjugate j i).coeff (d+k)=_
  rw [coeff_mul_add_eq_of_natDegree_le
    ((natDegree_map_le).trans (hY i j))
    (naadl (spect θ) (A.map C) j i)]
  simp only [coeff_map]
  rw [coadl]
theorem ditoz (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d:ℕ) (hd:0<d)
    (hY:∀ i j, (Y i j).natDegree ≤ d)
    (hT:(scale0 θ A Y).natDegree ≤ k) :
    ∀ i, (Y i i).coeff d=0:=by
  have hh:=coeff_eq_zero_of_natDegree_lt (hT.trans_lt (by omega:k < d+k))
  rw [cosct θ A Y d hY] at hh
  exact dizeo θ hθ
    (Y.map (fun p => p.coeff d)) hh
theorem scasu (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y Z:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scale0 θ A (Y-Z)=scale0 θ A Y - scale0 θ A Z:=by
  unfold scale0
  have hm:(Y-Z).map liftC=Y.map liftC - Z.map liftC :=
    (liftC (K:=K)).mapMatrix.map_sub Y Z
  rw [hm, sub_mul, Matrix.trace_sub]
theorem pecoe (θ:Fin (k+1)→K)
    (A Z:Matrix (Fin (k+1)) (Fin (k+1)) K) (d:ℕ) :
    penci0 θ A*((X:K[X])^d • Z.map C) -
      ((X:K[X])^d • Z.map C)*penci0 θ A =
      (X:K[X])^(d+1) • (Matrix.diagonal θ*Z - Z*Matrix.diagonal θ).map C +
        (X:K[X])^d • (A*Z - Z*A).map C:=by
  simp only [penci0, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.map_sub C (map_sub C), Matrix.map_mul, smul_sub, pow_succ]
  rw [mul_comm X (X^d)]
  module
theorem exlom (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d:ℕ)
    (hY:∀ i j, (Y i j).natDegree ≤ d+1)
    (hT:(scale0 θ A Y).natDegree ≤ k) :
    ∃ Y' : Matrix (Fin (k+1)) (Fin (k+1)) K[X],
      (∀ i j, (Y' i j).natDegree ≤ d)∧scale0 θ A Y' = scale0 θ A Y:=by
  let Ytop:Matrix (Fin (k+1)) (Fin (k+1)) K:=Y.map (fun p => p.coeff (d+1))
  have hz:∀ i, Ytop i i=0:=ditoz θ hθ A Y (d+1) (by omega) hY hT
  obtain ⟨Z, hZ⟩ := exdic θ hθ Ytop hz
  let W:=penci0 θ A*((X:K[X])^d • Z.map C) -
    ((X:K[X])^d • Z.map C)*penci0 θ A
  refine ⟨Y-W, ?_, ?_⟩
  · intro i j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hW:W=(X:K[X])^(d+1) • Ytop.map C +
        (X:K[X])^d • (A*Z - Z*A).map C:=by
      dsimp [W]
      rw [pecoe, hZ]
    rw [Matrix.sub_apply, coeff_sub, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      coeff_add, mul_comm (_^_) (C _), coeff_C_mul, coeff_X_pow]
    by_cases hnd:n=d+1
    · subst n
      simp [Ytop]
    · have hlt:d+1 < n:=by omega
      rw [coeff_eq_zero_of_natDegree_lt ((hY i j).trans_lt hlt)]
      simp [hnd, show n≠d by omega]
  · rw [scasu]
    have hzero:scale0 θ A W=0:=scaco θ A _
    rw [hzero, sub_zero]
theorem excom
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) (d:ℕ)
    (hY:∀ i j, (Y i j).natDegree ≤ d)
    (hT:(scale0 θ A Y).natDegree ≤ k) :
    ∃ Y₀:Matrix (Fin (k+1)) (Fin (k+1)) K,
      scale0 θ A (Y₀.map C)=scale0 θ A Y:=by
  induction d generalizing Y with
  | zero =>
      refine ⟨Y.map (fun p => p.coeff 0), ?_⟩
      have he:(Y.map (fun p => p.coeff 0)).map C=Y:=by
        apply Matrix.ext
        intro i j
        exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hY i j))).symm
      rw [he]
  | succ d ih =>
      obtain ⟨Y', hY', he⟩ := exlom θ hθ A Y d hY hT
      have hT' : (scale0 θ A Y').natDegree ≤ k:=by rw [he]; exact hT
      obtain ⟨Y₀, hY₀⟩ := ih Y' hY' hT'
      exact ⟨Y₀, hY₀.trans he⟩
end Scaling
section OuterVariableReduction
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
noncomputable def penci (A:Matrix ι ι R) : Matrix ι ι R[X] :=
  (X:R[X]) • (1:Matrix ι ι R[X])+A.map C
noncomputable def adjTrace (A Y:Matrix ι ι R) : R[X] :=
  (Y.map C*(penci A).adjugate).trace
@[simp] theorem adjTrace_zero (A:Matrix ι ι R) : adjTrace A 0=0:=by
  simp [adjTrace]
theorem adjad (A Y Z:Matrix ι ι R) :
    adjTrace A (Y+Z)=adjTrace A Y+adjTrace A Z:=by
  have hm:(Y+Z).map C=Y.map C+Z.map C:=C.mapMatrix.map_add Y Z
  simp only [adjTrace, hm, add_mul, Matrix.trace_add]
theorem adjne (A Y:Matrix ι ι R) : adjTrace A (-Y) = -adjTrace A Y:=by
  have hm:(-Y).map C = -Y.map C:=C.mapMatrix.map_neg Y
  simp only [adjTrace, hm, neg_mul, Matrix.trace_neg]
theorem adjsm (A Y:Matrix ι ι R) (a:R) :
    adjTrace A (a • Y)=C a*adjTrace A Y:=by
  have hm:(a • Y).map C=C a • Y.map C:=by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  simp only [adjTrace, hm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
theorem Xmuad (A Y:Matrix ι ι R) :
    X*adjTrace A Y=adjTrace A (-(Y*A))+C Y.trace*(penci A).det:=by
  have hM:(X:R[X]) • (penci A).adjugate =
      (penci A).det • (1:Matrix ι ι R[X]) -
        A.map C*(penci A).adjugate:=by
    have he:=Matrix.mul_adjugate (penci A)
    conv_lhs at he => rw [penci, add_mul, Matrix.smul_mul, one_mul]
    exact eq_sub_of_add_eq he
  calc
    _=(Y.map C*((X:R[X]) • (penci A).adjugate)).trace:=by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rfl
    _=(Y.map C*((penci A).det • 1 -
        A.map C*(penci A).adjugate)).trace:=by rw [hM]
    _=_:=by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, mul_one,
        Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
        ← Matrix.map_mul, adjne]
      have ht:(Y.map C).trace=C Y.trace:=(AddMonoidHom.map_trace (C:R →+* R[X]) Y).symm
      rw [ht]
      dsimp only [adjTrace]
      ring
def HasAd (A:Matrix ι ι R) (P:R[X]) : Prop :=
  ∃ (Y:Matrix ι ι R) (H:R[X]), P=adjTrace A Y+H*(penci A).det
namespace HasAd
variable {A:Matrix ι ι R} {P Q:R[X]}
theorem zero:HasAd A 0:=by
  exact ⟨0, 0, by simp⟩
theorem add (hP:HasAd A P) (hQ:HasAd A Q) :
    HasAd A (P+Q):=by
  obtain ⟨Y,H,rfl⟩ := hP
  obtain ⟨Z,J,rfl⟩ := hQ
  refine ⟨Y+Z,H+J,?_⟩
  rw [adjad]
  ring
theorem C_mul (hP:HasAd A P) (a:R) :
    HasAd A (C a*P):=by
  obtain ⟨Y,H,rfl⟩ := hP
  refine ⟨a • Y, C a*H, ?_⟩
  rw [adjsm]
  ring
theorem X_mul (hP:HasAd A P) :
    HasAd A (X*P):=by
  obtain ⟨Y,H,rfl⟩ := hP
  refine ⟨-(Y*A), C Y.trace+X*H, ?_⟩
  rw [mul_add, Xmuad]
  ring
theorem mul (hP:HasAd A P) (f:R[X]) :
    HasAd A (f*P):=by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [add_mul] using hf.add hg
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc]
      apply HasAd.C_mul
      induction n with
      | zero => simpa using hP
      | succ n ih => simpa only [pow_succ', mul_assoc] using ih.X_mul
end HasAd
noncomputable def cofac (A:Matrix ι ι R) : Ideal R[X] :=
  Ideal.span (Set.range fun ij:ι × ι => (penci A).adjugate ij.1 ij.2)
theorem noofm (A:Matrix ι ι R) (P:R[X])
    (hP:P ∈ cofac A) : HasAd A P:=by
  let J:Ideal R[X] :=
    {carrier := {P | HasAd A P},
      zero_mem' := HasAd.zero, add_mem' := fun h h' => h.add h',
      smul_mem' := fun f _ h => h.mul f}
  have hle:cofac A ≤ J:=by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change HasAd A ((penci A).adjugate i j)
    refine ⟨Matrix.single j i 1, 0, ?_⟩
    simp [adjTrace, Matrix.map_single, Matrix.trace_single_mul]
  exact hle hP
end OuterVariableReduction
section DegreeNormalForm
variable {R:Type*} [CommRing R] [IsDomain R] {k:ℕ}
omit [IsDomain R] in
theorem naadl0
    (A Y:Matrix (Fin (k+1)) (Fin (k+1)) R) :
    (adjTrace A Y).natDegree ≤ k:=by
  unfold adjTrace
  change (∑ i, (Y.map C*(penci A).adjugate) i i).natDegree ≤ k
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply le_trans (natDegree_C_mul_le _ _)
  have hm:(1:Matrix (Fin (k+1)) (Fin (k+1)) R).map C=1:=by
    exact C.mapMatrix.map_one
  simpa only [penci, hm] using naadl (1:Matrix (Fin (k+1)) (Fin (k+1)) R) A j i
theorem nadep
    (A:Matrix (Fin (k+1)) (Fin (k+1)) R) :
    (penci A).det.natDegree=k+1:=by
  have hm:(1:Matrix (Fin (k+1)) (Fin (k+1)) R).map C=1:=C.mapMatrix.map_one
  have hc:(penci A).det.coeff (k+1)=1:=by
    simpa only [penci, hm, Fintype.card_fin, Matrix.det_one] using
      coeff_det_X_add_C_card (1:Matrix (Fin (k+1)) (Fin (k+1)) R) A
  apply le_antisymm
  · simpa only [penci, hm, Fintype.card_fin] using
      natDegree_det_X_add_C_le (1:Matrix (Fin (k+1)) (Fin (k+1)) R) A
  · exact le_natDegree_of_ne_zero (hc ▸ one_ne_zero)
theorem exmuo
    (A:Matrix (Fin (k+1)) (Fin (k+1)) R) (P:R[X])
    (hP:P ∈ cofac A) (hdeg:P.natDegree ≤ k) :
    ∃ Y:Matrix (Fin (k+1)) (Fin (k+1)) R, P=adjTrace A Y:=by
  obtain ⟨Y,H,h⟩ := noofm A P hP
  have hH:H=0:=by
    by_contra hn
    have hF:(penci A).det ≠ 0:=by
      intro hzero
      have:=nadep A
      simp only [hzero, natDegree_zero] at this
      omega
    have hd:(H*(penci A).det).natDegree ≤ k:=by
      have he:H*(penci A).det=P - adjTrace A Y:=by rw [h]; ring
      rw [he]
      exact le_trans (natDegree_sub_le _ _) (max_le hdeg (naadl0 A Y))
    rw [natDegree_mul hn hF, nadep] at hd
    omega
  refine ⟨Y, ?_⟩
  simpa only [hH, zero_mul, add_zero] using h
end DegreeNormalForm
section BivariateScaling
variable {K:Type*} [Field K] {k:ℕ}
noncomputable def scaleHom:K[X][X] →+* K[X][X] :=
  Bivariate.swap.toRingHom.comp (compRingHom (C X*X))
@[simp] theorem scaleHom_C (p:K[X]) : scaleHom (C p)=liftC p:=by
  simp [scaleHom, Bivariate.swap_C, liftC]
@[simp] theorem scaleHom_X:scaleHom (X:K[X][X])=C X*X:=by
  change Bivariate.swap ((X:K[X][X]).comp (C X*X))=_
  rw [X_comp, map_mul, Bivariate.swap_X, Bivariate.swap_Y, mul_comm]
theorem scain:Function.Injective (scaleHom (K:=K)):=by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  have hc:p.comp (C X*X)=0:=by
    apply Bivariate.swap.injective
    change Bivariate.swap (p.comp (C X*X))=0 at hp
    simpa only [map_zero] using hp
  rcases comp_eq_zero_iff.mp hc with h | ⟨_, h⟩
  · exact h
  · have hn:=congrArg natDegree h
    rw [natDegree_C_mul_X X X_ne_zero, natDegree_C] at hn
    omega
theorem scape (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    (penci (penci0 θ A)).map scaleHom=scale2 θ A:=by
  rw [scaledPencil_eq]
  apply Matrix.ext
  intro i j
  simp only [penci, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_add, map_mul]
  split_ifs <;> simp
theorem scaad (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (Y:Matrix (Fin (k+1)) (Fin (k+1)) K[X]) :
    scaleHom (adjTrace (penci0 θ A) Y)=scale0 θ A Y:=by
  unfold adjTrace scale0
  have ha:(penci (penci0 θ A)).adjugate.map scaleHom =
      ((penci (penci0 θ A)).map scaleHom).adjugate :=
    RingHom.map_adjugate scaleHom _
  have hY:(Y.map (C:K[X] →+* K[X][X])).map scaleHom =
      Y.map (liftC:K[X] →+* K[X][X]):=by
    apply Matrix.ext
    intro i j
    exact scaleHom_C (Y i j)
  rw [AddMonoidHom.map_trace, Matrix.map_mul, ha, scape, hY]
theorem excom0
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (P:K[X][X])
    (hP:P ∈ cofac (penci0 θ A))
    (houter:P.natDegree ≤ k) (htotal:(scaleHom P).natDegree ≤ k) :
    ∃ Y:Matrix (Fin (k+1)) (Fin (k+1)) K,
      P=adjTrace (penci0 θ A) (Y.map C):=by
  obtain ⟨Y, hY⟩ := exmuo _ _ hP houter
  have hs:(scale0 θ A Y).natDegree ≤ k:=by
    simpa only [hY, scaad] using htotal
  obtain ⟨d, hd⟩ := (Set.finite_range (fun ij:Fin (k+1) × Fin (k+1) =>
    (Y ij.1 ij.2).natDegree)).bddAbove
  obtain ⟨Z, hZ⟩ := excom θ hθ A Y d
    (fun i j => hd ⟨(i,j), rfl⟩) hs
  refine ⟨Z, scain ?_⟩
  rw [hY, scaad, scaad]
  exact hZ.symm
theorem scmom (a b:ℕ) (c:K) :
    scaleHom (monomial a (monomial b c))=monomial (a+b) (monomial a c):=by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleHom_C,
    scaleHom_X, liftC, coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
  simp only [mul_pow, pow_add]
  ring
theorem coesc (P:K[X][X]) (d i:ℕ) :
    ((scaleHom P).coeff d).coeff i =
      if i ≤ d then (P.coeff i).coeff (d-i) else 0:=by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [map_add, coeff_add, hP, hQ]
      split_ifs <;> simp
  | monomial a p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simp only [map_add, coeff_add, hp, hq]
          split_ifs <;> simp
      | monomial b c =>
          rw [scmom]
          by_cases hai:a=i
          · subst a
            by_cases hib:i+b=d
            · have hi:i ≤ d:=by omega
              have hb:b=d-i:=by omega
              simp [hi, hb]
            · by_cases hi:i ≤ d
              · have hb:b ≠ d-i:=by omega
                simp [coeff_monomial, hi, hib, hb]
              · simp [coeff_monomial, hi, hib]
          · by_cases hab:a+b=d <;> simp [coeff_monomial, hai, hab]
def Total (P:K[X][X]) (d:ℕ) : Prop :=
  ∀ i j:ℕ, d < i+j→(P.coeff i).coeff j=0
theorem Total.outer {P:K[X][X]} {d:ℕ} (hP:Total P d) :
    P.natDegree ≤ d:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  simpa only [coeff_zero] using hP i j (by omega)
theorem Total.scaled {P:K[X][X]} {d:ℕ} (hP:Total P d) :
    (scaleHom P).natDegree ≤ d:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  ext i
  rw [coesc]
  split_ifs with hi
  · simpa only [coeff_zero] using hP i (n-i) (by omega)
  · simp
theorem adjge
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (P:K[X][X])
    (hP:P ∈ cofac (penci0 θ A)) (hdeg:Total P k) :
    ∃ Y:Matrix (Fin (k+1)) (Fin (k+1)) K,
      P=adjTrace (penci0 θ A) (Y.map C) :=
  excom0 θ hθ A P hP hdeg.outer hdeg.scaled
theorem toifs (P:K[X][X]) (d:ℕ) :
    Total P d↔(scaleHom P).natDegree ≤ d:=by
  refine ⟨Total.scaled, ?_⟩
  intro hd i j hij
  have hc:=coeff_eq_zero_of_natDegree_lt (hd.trans_lt hij)
  have hh:=congrArg (fun p:K[X] => p.coeff i) hc
  simpa only [coesc, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
    coeff_zero] using hh
theorem Total.mul {P Q:K[X][X]} {d e:ℕ}
    (hP:Total P d) (hQ:Total Q e) :
    Total (P*Q) (d+e):=by
  rw [toifs, map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hP.scaled hQ.scaled)
theorem Total.mono {P:K[X][X]} {d e:ℕ}
    (hP:Total P d) (hde:d ≤ e) : Total P e :=
  fun i j hij => hP i j (hde.trans_lt hij)
theorem totmo (a b:ℕ) (c:K) :
    Total (monomial a (monomial b c)) (a+b):=by
  rw [toifs, scmom]
  exact natDegree_monomial_le _
theorem coade
    (θ:Fin (k+1)→K) (A Y:Matrix (Fin (k+1)) (Fin (k+1)) K) (q:ℕ)
    (hcrit:∀ i j, (((penci (penci0 θ A)).adjugate i j).coeff q).coeff q=0) :
    ((adjTrace (penci0 θ A) (Y.map C)).coeff q).coeff q=0:=by
  simp only [adjTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.map_apply, finsetSum_coeff, coeff_C_mul, hcrit, mul_zero,
    Finset.sum_const_zero]
theorem cride
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (q:ℕ) (hq:3*q ≤ k)
    (hcrit:∀ i j, (((penci (penci0 θ A)).adjugate i j).coeff q).coeff q=0)
    {P:K[X][X]} (hP:P ∈ cofac (penci0 θ A))
    (hdeg:Total P q) : P=0:=by
  ext a b
  simp only [coeff_zero]
  by_cases hab:a+b ≤ q
  · have ha:a ≤ q:=by omega
    have hb:b ≤ q:=by omega
    let W:K[X][X]:=monomial (q-a) (monomial (q-b) 1)
    have hW:Total (W*P) k :=
      ((totmo (q-a) (q-b) (1:K)).mul hdeg).mono (by omega)
    have hWP:W*P ∈ cofac (penci0 θ A) :=
      Ideal.mul_mem_left _ W hP
    obtain ⟨Y, hY⟩ := adjge θ hθ A (W*P) hWP hW
    have hz:(((W*P).coeff q).coeff q)=0:=by
      rw [hY]
      exact coade θ A Y q hcrit
    have hca:=coeff_monomial_mul P (q-a) a (monomial (q-b) (1:K))
    have hcb:=coeff_monomial_mul (P.coeff a) (q-b) b (1:K)
    rw [Nat.add_sub_of_le ha] at hca
    rw [Nat.add_sub_of_le hb, one_mul] at hcb
    change (((monomial (q-a) (monomial (q-b) 1)*P).coeff q).coeff q)=0 at hz
    rw [hca, hcb] at hz
    exact hz
  · exact hdeg a b (by omega)
abbrev Plane0 (q:ℕ) := {p:Fin (q+2) × Fin (q+2) // p.1 < p.2}
theorem carpl (q:ℕ) : Fintype.card (Plane0 q)=(q+2).choose 2:=by
  rw [Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_product_filter_lt (α:=Fin (q+2)))
noncomputable def planeMap (q:ℕ) : (Plane0 q→K) →ₗ[K] K[X][X] where
  toFun f := ∑ i, monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) (f i))
  map_add' f g:=by simp [Finset.sum_add_distrib]
  map_smul' c f:=by simp [Finset.smul_sum, smul_monomial]
theorem coepl (q:ℕ) (f:Plane0 q→K) (i:Plane0 q) :
    (((planeMap q f).coeff i.val.1.val).coeff (i.val.2.val-i.val.1.val-1))=f i:=by
  classical
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases ha:j.val.1.val=i.val.1.val
    · have hb:j.val.2.val-j.val.1.val-1 ≠ i.val.2.val-i.val.1.val-1:=by
        intro h
        apply hji
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext ha
        · apply Fin.ext
          have hi:=i.property
          have hj:=j.property
          change i.val.1.val < i.val.2.val at hi
          change j.val.1.val < j.val.2.val at hj
          omega
      simp only [ha] at hb
      simp [coeff_monomial, ha, hb]
    · simp [coeff_monomial, ha]
  · simp
theorem totpl (q:ℕ) (f:Plane0 q→K) :
    Total (planeMap q f) q:=by
  classical
  intro a b hab
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hi:=i.property
  change i.val.1.val < i.val.2.val at hi
  have hbnd:=i.val.2.isLt
  by_cases ha:i.val.1.val=a
  · have hb:i.val.2.val-i.val.1.val-1 ≠ b:=by omega
    simp only [ha] at hb
    simp [coeff_monomial, ha, hb]
  · simp [coeff_monomial, ha]
theorem crcol
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (q:ℕ) (hq:3*q ≤ k)
    (hcrit:∀ i j, (((penci (penci0 θ A)).adjugate i j).coeff q).coeff q=0) :
    ((q+2).choose 2:ℕ∞) ≤ Module.length K (K[X][X] ⧸ cofac (penci0 θ A)):=by
  classical
  let I:=cofac (penci0 θ A)
  let f:(Plane0 q→K) →ₗ[K] (K[X][X] ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (planeMap q)
  have hf:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    have hmem:planeMap q P ∈ cofac (penci0 θ A) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hP
    have hz:=cride θ hθ A q hq hcrit hmem (totpl q P)
    funext i
    have hc:=congrArg (fun p:K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coepl, coeff_zero, Pi.zero_apply] using hc
  have h:=Module.length_le_of_injective (R:=K) f hf
  rw [Module.length_eq_finrank, Module.finrank_fintype_fun_eq_card, carpl] at h
  exact h
theorem totco (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (i j:Fin (k+1)) :
    Total ((penci (penci0 θ A)).adjugate i j) k:=by
  rw [toifs]
  have ha:(penci (penci0 θ A)).adjugate.map scaleHom =
      ((penci (penci0 θ A)).map scaleHom).adjugate :=
    RingHom.map_adjugate scaleHom _
  have hh:=congrArg (fun M => M i j) ha
  change scaleHom ((penci (penci0 θ A)).adjugate i j)=_ at hh
  rw [hh, scape]
  exact naadl (spect θ) (A.map C) i j
theorem Total.sub {P Q:K[X][X]} {d:ℕ}
    (hP:Total P d) (hQ:Total Q d) : Total (P-Q) d:=by
  intro i j hij
  simp only [coeff_sub, hP i j hij, hQ i j hij, sub_zero]
theorem Total.sum {ι:Type*} (s:Finset ι) (f:ι→K[X][X]) {d:ℕ}
    (h:∀ i ∈ s, Total (f i) d) : Total (∑ i ∈ s, f i) d:=by
  intro a b hab
  simp only [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi a b hab
noncomputable def diago0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (y:Fin (k+1)→K) : K[X][X] :=
  adjTrace (penci0 θ A) ((Matrix.diagonal y).map C)
noncomputable def slope1 (θ:Fin (k+1)→K) (y:Fin (k+1)→K) : K[X] :=
  ((Matrix.diagonal y).map C*(spect θ).adjugate).trace
theorem naads (θ:Fin (k+1)→K) (i j:Fin (k+1)) :
    ((spect θ).adjugate i j).natDegree ≤ k:=by
  have hs:spect θ=(X:K[X]) •
      (1:Matrix (Fin (k+1)) (Fin (k+1)) K).map C +
      (Matrix.diagonal θ).map C:=by
    ext i j
    simp only [spect, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hs]
  exact naadl 1 (Matrix.diagonal θ) i j
theorem nasll (θ:Fin (k+1)→K) (y:Fin (k+1)→K) :
    (slope1 θ y).natDegree ≤ k:=by
  simp only [slope1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.map_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (naads θ j i)
noncomputable def slope0 (θ:Fin (k+1)→K) :
    (Fin (k+1)→K) →ₗ[K] (Fin (k+1)→K) where
  toFun y i:=(slope1 θ y).coeff i
  map_add' y z:=by
    ext i
    simp [slope1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, finsetSum_coeff, coeff_C_mul, Finset.sum_add_distrib, add_mul]
  map_smul' c y:=by
    ext i
    simp [slope1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, finsetSum_coeff, coeff_C_mul, Finset.mul_sum, mul_assoc]
theorem sloin (θ:Fin (k+1)→K) (hθ:Function.Injective θ) :
    Function.Injective (slope0 θ):=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hz:slope1 θ y=0:=by
    ext n
    simp only [coeff_zero]
    by_cases hn:n < k+1
    · exact congrFun hy ⟨n,hn⟩
    · exact coeff_eq_zero_of_natDegree_lt ((nasll θ y).trans_lt (by omega))
  have h:=dizeo θ hθ (Matrix.diagonal y) hz
  funext i
  simpa only [Matrix.diagonal_apply_eq, Pi.zero_apply] using h i
theorem exdit (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (a:ℕ) (ha:a ≤ k) :
    ∃ y:Fin (k+1)→K,
      (scaleHom (diago0 θ A y)).coeff k=monomial a 1:=by
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (sloin θ hθ)
    (fun i => (monomial a (1:K)).coeff i)
  have hs:slope1 θ y=monomial a 1:=by
    ext n
    by_cases hn:n < k+1
    · exact congrFun hy ⟨n,hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((nasll θ y).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((natDegree_monomial_le (1:K) : (monomial a (1:K)).natDegree ≤ a).trans_lt (by omega))]
  refine ⟨y, ?_⟩
  have ht:=cosct θ A ((Matrix.diagonal y).map C) 0 (by simp)
  simp only [zero_add] at ht
  rw [diago0, scaad, ht]
  convert hs using 1
  simp [slope1]
theorem Total.pred_of_top_zero {P:K[X][X]} {d:ℕ}
    (hd:0 < d) (hP:Total P d) (hz:(scaleHom P).coeff d=0) :
    Total P (d-1):=by
  intro a b hab
  by_cases hlt:d < a+b
  · exact hP a b hlt
  · have he:a+b=d:=by omega
    have hc:=congrArg (fun p:K[X] => p.coeff a) hz
    rw [coesc] at hc
    simpa only [show a ≤ d by omega, ↓reduceIte, show d-a=b by omega,
      coeff_zero] using hc
theorem eqsub (P:K[X][X]) :
    P = ∑ a ∈ P.support, ∑ b ∈ (P.coeff a).support,
      monomial a (monomial b ((P.coeff a).coeff b)):=by
  calc
    P = ∑ a ∈ P.support, monomial a (P.coeff a):=(sum_monomial_eq P).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro a _
      rw [← map_sum]
      exact congrArg (monomial a) (sum_monomial_eq (P.coeff a)).symm
theorem mameo {V:Type*} [AddCommGroup V] [Module K V]
    (f:K[X][X] →ₗ[K] V) (W:Submodule K V) (P:K[X][X])
    (h:∀ a b, (P.coeff a).coeff b ≠ 0 →
      f (monomial a (monomial b ((P.coeff a).coeff b))) ∈ W) : f P ∈ W:=by
  rw [eqsub P, map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [map_sum]
  apply Submodule.sum_mem
  intro b hb
  apply h
  exact mem_support_iff.mp hb
end BivariateScaling
end PermanentBorder.AdjugateAlgebra
end OAI
end
section
namespace OAI
namespace PermanentBorder.AdjugateAlgebra
open Matrix Polynomial
section RowNormalForm
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def rowMu (v:ι→R) : Matrix ι ι R:=fun i _ => v i
noncomputable def rowPair (A:Matrix ι ι R) (v:ι→R) : R[X] :=
  adjTrace A (rowMu v)
noncomputable def rowEntry (A:Matrix ι ι R) (i:ι) : R[X] :=
  ∑ j, (penci A).adjugate j i
noncomputable def rowIdeal (A:Matrix ι ι R) : Ideal R[X] :=
  Ideal.span (Set.range (rowEntry A))
theorem roeqs (A:Matrix ι ι R) (v:ι→R) :
    rowPair A v = ∑ i, C (v i)*rowEntry A i:=by
  simp only [rowPair, adjTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.map_apply, rowMu, rowEntry, Finset.mul_sum]
theorem rowad (A:Matrix ι ι R) (v w:ι→R) :
    rowPair A (v+w)=rowPair A v+rowPair A w:=by
  exact adjad _ _ _
theorem rowsm (A:Matrix ι ι R) (a:R) (v:ι→R) :
    rowPair A (a • v)=C a*rowPair A v:=by
  exact adjsm _ _ _
theorem rowze (A:Matrix ι ι R) : rowPair A 0=0:=adjTrace_zero _
theorem admuc (A Y:Matrix ι ι R) :
    adjTrace A (Y*A)=adjTrace A (A*Y):=by
  have h:=trcoa (A.map C) (Y.map C) (X:R[X])
  simp only [sub_mul, Matrix.trace_sub, ← Matrix.map_mul] at h
  exact (sub_eq_zero.mp h).symm
theorem Xmuro (A:Matrix ι ι R) (v:ι→R) :
    X*rowPair A v=rowPair A (-(A.mulVec v)) +
      C (∑ i, v i)*(penci A).det:=by
  rw [rowPair, Xmuad, adjne, admuc]
  have h:A*rowMu v=rowMu (A.mulVec v):=by
    ext i j
    rfl
  rw [h]
  change -adjTrace A (rowMu (A.mulVec v))+_=_
  rw [← adjne]
  rfl
def HasRo (A:Matrix ι ι R) (P:R[X]) : Prop :=
  ∃ v:ι→R, ∃ H:R[X], P=rowPair A v+H*(penci A).det
namespace HasRo
variable {A:Matrix ι ι R} {P Q:R[X]}
theorem zero:HasRo A 0 := ⟨0, 0, by simp [rowze]⟩
theorem add (hP:HasRo A P) (hQ:HasRo A Q) :
    HasRo A (P+Q):=by
  obtain ⟨v,H,rfl⟩ := hP
  obtain ⟨w,J,rfl⟩ := hQ
  exact ⟨v+w,H+J, by rw [rowad]; ring⟩
theorem C_mul (hP:HasRo A P) (a:R) :
    HasRo A (C a*P):=by
  obtain ⟨v,H,rfl⟩ := hP
  exact ⟨a • v,C a*H, by rw [rowsm]; ring⟩
theorem X_mul (hP:HasRo A P) : HasRo A (X*P):=by
  obtain ⟨v,H,rfl⟩ := hP
  refine ⟨-(A.mulVec v),C (∑ i, v i)+X*H, ?_⟩
  rw [mul_add, Xmuro]
  ring
theorem mul (hP:HasRo A P) (f:R[X]) : HasRo A (f*P):=by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [add_mul] using hf.add hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc]
    apply HasRo.C_mul
    induction n with
    | zero => simpa using hP
    | succ n ih => simpa only [pow_succ', mul_assoc] using ih.X_mul
end HasRo
theorem noofm0 (A:Matrix ι ι R) (P:R[X])
    (hP:P ∈ rowIdeal A) : HasRo A P:=by
  let J:Ideal R[X] :=
    {carrier := {P | HasRo A P},
      zero_mem' := HasRo.zero, add_mem' := fun h h' => h.add h',
      smul_mem' := fun f _ h => h.mul f}
  have hle:rowIdeal A ≤ J:=by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change HasRo A (rowEntry A i)
    refine ⟨Pi.single i 1,0, ?_⟩
    simp [roeqs, Pi.single_apply]
  exact hle hP
end RowNormalForm
section RowDegree
variable {K:Type*} [Field K] {k:ℕ}
theorem rodel (A:Matrix (Fin (k+1)) (Fin (k+1)) K[X])
    (v:Fin (k+1)→K[X]) : (rowPair A v).natDegree ≤ k :=
  naadl0 _ _
theorem exrom (A:Matrix (Fin (k+1)) (Fin (k+1)) K[X])
    (P:K[X][X]) (hP:P ∈ rowIdeal A) (hdeg:P.natDegree ≤ k) :
    ∃ v:Fin (k+1)→K[X], P=rowPair A v:=by
  obtain ⟨v,H,h⟩ := noofm0 A P hP
  have hH:H=0:=by
    by_contra hn
    have hF:(penci A).det ≠ 0:=by
      intro hz
      have:=nadep A
      simp only [hz, natDegree_zero] at this
      omega
    have hd:(H*(penci A).det).natDegree ≤ k:=by
      have he:H*(penci A).det=P - rowPair A v:=by rw [h]; ring
      rw [he]
      exact (natDegree_sub_le _ _).trans (max_le hdeg (rodel A v))
    rw [natDegree_mul hn hF, nadep] at hd
    omega
  exact ⟨v, by simpa only [hH,zero_mul,add_zero] using h⟩
theorem romui (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (v:Fin (k+1)→K[X]) (d:ℕ)
    (hv:∀ i, (v i).natDegree ≤ d)
    (hdeg:(scaleHom (rowPair (penci0 θ A) v)).natDegree ≤ k) :
    ∀ i, v i=C ((v i).coeff 0):=by
  have hs:(scale0 θ A (rowMu v)).natDegree ≤ k:=by
    simpa only [rowPair, scaad] using hdeg
  induction d with
  | zero =>
    intro i
    have he:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hv i))
    simpa using he
  | succ d ih =>
    apply ih
    intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he:n=d+1
    · subst n
      exact ditoz θ hθ A (rowMu v) (d+1) (by omega)
        (fun i _ => hv i) hs i
    · exact coeff_eq_zero_of_natDegree_lt ((hv i).trans_lt (by omega))
theorem excor (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (P:K[X][X])
    (hP:P ∈ rowIdeal (penci0 θ A)) (ho:P.natDegree ≤ k)
    (ht:(scaleHom P).natDegree ≤ k) :
    ∃ v:Fin (k+1)→K, P=rowPair (penci0 θ A) (fun i => C (v i)):=by
  obtain ⟨v,hv⟩ := exrom _ P hP ho
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i => (v i).natDegree)).bddAbove
  have hc:=romui θ hθ A v d (fun i => hd ⟨i,rfl⟩) (hv ▸ ht)
  exact ⟨fun i => (v i).coeff 0, hv.trans (by congr 1; funext i; exact hc i)⟩
end RowDegree
end PermanentBorder.AdjugateAlgebra
namespace PermanentBorder.AdjugateAlgebra
open Matrix Polynomial
section RowLength
variable {K:Type*} [Field K] {k:ℕ}
noncomputable def rowCo (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (v:Fin (k+1)→K) : K[X][X] :=
  rowPair (penci0 θ A) (fun i => C (v i))
theorem rowme (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (v:Fin (k+1)→K) :
    rowCo θ A v ∈ rowIdeal (penci0 θ A):=by
  rw [rowCo, roeqs]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
theorem totro (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (i:Fin (k+1)) :
    Total (rowEntry (penci0 θ A) i) k:=by
  exact Total.sum _ _ (fun j _ => totco θ A j i)
theorem totro0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (v:Fin (k+1)→K) :
    Total (rowCo θ A v) k:=by
  rw [rowCo, roeqs]
  apply Total.sum
  intro i _
  simpa only [zero_add, monomial_zero_left] using
    (totmo 0 0 (v i)).mul (totro θ A i)
theorem rowto (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (v:Fin (k+1)→K) :
    (scaleHom (rowCo θ A v)).coeff k=slope1 θ v:=by
  have ht:=cosct θ A (rowMu (fun i => C (v i))) 0
    (fun _ _ => by simp [rowMu])
  simp only [zero_add] at ht
  rw [rowCo, rowPair, scaad, ht]
  simp [slope1, spect, Matrix.adjugate_diagonal, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_diagonal, Matrix.map_apply, rowMu]
theorem exrot (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (a:ℕ) (ha:a ≤ k) :
    ∃ v:Fin (k+1)→K,
      (scaleHom (rowCo θ A v)).coeff k=monomial a 1:=by
  obtain ⟨v,hv⟩ := exdit θ hθ A a ha
  refine ⟨v, ?_⟩
  rw [rowto]
  have ht:=cosct θ A ((Matrix.diagonal v).map C) 0 (by simp)
  simp only [zero_add] at ht
  rw [diago0, scaad, ht] at hv
  convert hv using 1
  simp [slope1]
theorem exlor
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k)
    (a b:ℕ) (hab:a+b=k) :
    ∃ R:K[X][X], Total R (k-1) ∧
      monomial a (monomial b 1) - R ∈ rowIdeal (penci0 θ A):=by
  obtain ⟨v,hv⟩ := exrot θ hθ A a (by omega)
  let R:=monomial a (monomial b (1:K)) - rowCo θ A v
  refine ⟨R, ?_, ?_⟩
  · apply Total.pred_of_top_zero hk
    · exact ((totmo a b (1:K)).mono hab.le).sub
        (totro0 θ A v)
    · simp only [R, map_sub, coeff_sub, scmom, hab,
        coeff_monomial_same, hv, sub_self]
  · simpa only [R, sub_sub_cancel] using rowme θ A v
theorem rolod (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k)
    {P:K[X][X]} (hP:P ∈ rowIdeal (penci0 θ A))
    (hd:Total P (k-1)) : P=0:=by
  obtain ⟨v,hv⟩ := excor θ hθ A P hP
    (hd.outer.trans (by omega))
    (hd.scaled.trans (by omega))
  change P=rowCo θ A v at hv
  have ht:slope1 θ v=0:=by
    rw [← rowto θ A v, ← hv]
    exact coeff_eq_zero_of_natDegree_lt
      (hd.scaled.trans_lt (by omega))
  have hv0:=dizeo θ hθ (Matrix.diagonal v) ht
  have he:v=0:=funext fun i => by simpa using hv0 i
  rw [hv, he]
  change rowPair (penci0 θ A) (fun i => C ((0:Fin (k+1)→K) i))=0
  convert rowze (penci0 θ A) using 1
  congr 1
  funext i
  exact map_zero C
theorem roqus
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    Submodule.span K (Set.range (fun i:Plane0 (k-1) =>
      (Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A)))
        (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1)))) = ⊤ := by
  classical
  let I:=rowIdeal (penci0 θ A)
  let f:=(Ideal.Quotient.mkₐ K I).toLinearMap
  let W:=Submodule.span K (Set.range (fun i:Plane0 (k-1) =>
    f (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1))))
  have hmon:∀ d a b:ℕ, a+b=d → ∀ c:K, f (monomial a (monomial b c)) ∈ W:=by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab c
      have hscalar:monomial a (monomial b c)=c • monomial a (monomial b (1:K)):=by
        simp only [smul_monomial, smul_eq_mul, mul_one]
      rw [hscalar, map_smul]
      apply W.smul_mem
      by_cases hd:d < k
      · let i:Plane0 (k-1) := ⟨(⟨a, by omega⟩, ⟨a+b+1, by omega⟩), by
          change a < a+b+1
          omega⟩
        apply Submodule.subset_span
        refine ⟨i, ?_⟩
        change f (monomial a (monomial (a+b+1-a-1) (1:K)))=_
        rw [show a+b+1-a-1=b by omega]
      · let α:=min a k
        let β:=k-α
        have hα:α ≤ a:=Nat.min_le_left _ _
        have hβ:β ≤ b:=by dsimp [β, α]; omega
        have hsum:α+β=k:=by dsimp [β, α]; omega
        obtain ⟨R, hR, hmem⟩ := exlor θ hθ A hk α β hsum
        let Q:K[X][X]:=monomial (a-α) (monomial (b-β) 1)
        have heq:f (monomial a (monomial b 1))=f (Q*R):=by
          apply sub_eq_zero.mp
          rw [← map_sub]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have hh:=I.mul_mem_left Q hmem
          convert hh using 1
          rw [mul_sub]
          congr 1
          simp only [Q, monomial_mul_monomial, one_mul]
          rw [Nat.sub_add_cancel hα, Nat.sub_add_cancel hβ]
        rw [heq]
        apply mameo f W (Q*R)
        intro u v huv
        have hde:Total (Q*R) ((a-α)+(b-β)+(k-1)) :=
          (totmo (a-α) (b-β) (1:K)).mul hR
        have hle:u+v ≤ (a-α)+(b-β)+(k-1):=by
          by_contra hn
          exact huv (hde u v (by omega))
        exact ih (u+v) (by omega) u v rfl _
  apply top_unique
  intro x _
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply mameo f W P
  intro a b _
  exact hmon (a+b) a b rfl _
theorem firoq
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    Module.Finite K (K[X][X] ⧸ rowIdeal (penci0 θ A)):=by
  classical
  let g:=fun i:Plane0 (k-1) =>
    (Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A)))
      (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1))
  have hg:=roqus θ hθ A hk
  change Submodule.span K (Set.range g) = ⊤ at hg
  exact Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range g, Set.finite_range g, hg⟩)
theorem roquf (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    Module.finrank K (K[X][X] ⧸ rowIdeal (penci0 θ A))=(k+1).choose 2:=by
  classical
  let I:=rowIdeal (penci0 θ A)
  let f:(Plane0 (k-1)→K) →ₗ[K] (K[X][X] ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (planeMap (k-1))
  have hf:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hmem:planeMap (k-1) v ∈ I:=Ideal.Quotient.eq_zero_iff_mem.mp hv
    have hz:=rolod θ hθ A hk hmem (totpl (k-1) v)
    funext i
    have hc:=congrArg (fun p:K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coepl, coeff_zero, Pi.zero_apply] using hc
  have:=firoq θ hθ A hk
  apply le_antisymm
  · have h:=finrank_le_of_span_eq_top (roqus θ hθ A hk)
    simpa only [carpl, show k-1+2=k+1 by omega] using h
  · have h:=LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_fintype_fun_eq_card, carpl] at h
    simpa only [show k-1+2=k+1 by omega] using h
end RowLength
end PermanentBorder.AdjugateAlgebra
namespace PermanentBorder.AdjugateAlgebra
open Matrix Polynomial
section RowRecovery
variable {K:Type*} [Field K] {k:ℕ}
theorem rowsi (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (i:Fin (k+1)) :
    rowCo θ A (Pi.single i 1)=rowEntry (penci0 θ A) i:=by
  classical
  simp [rowCo, roeqs, Pi.single_apply]
theorem rowto0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (i:Fin (k+1)) :
    (scaleHom (rowEntry (penci0 θ A) i)).coeff k =
      slope1 θ (Pi.single i 1):=by
  rw [← rowsi, rowto]
theorem rowne {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι R) (v:ι→R) : rowPair A (-v) = -rowPair A v:=by
  simp only [roeqs, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
end RowRecovery
end PermanentBorder.AdjugateAlgebra
end OAI
end
section
namespace OAI
namespace PermanentBorder.Conductor
open Matrix Polynomial
section
variable {K S ι:Type*} [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem chmea (T:Matrix ι ι S) :
    T.charpoly ∈ matri T.charmatrix.adjugate:=by
  classical
  rw [Matrix.charpoly, det_eq_sum_mul_adjugate_row _ (Classical.arbitrary ι)]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (enmem _ j _)
noncomputable def polyn (T:Matrix ι ι S) :
    (AdjoinRoot T.charpoly ⧸
      (matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly))).restrictScalars S)
      ≃ₗ[K] S[X] ⧸ matri T.charmatrix.adjugate:=by
  let J:=matri T.charmatrix.adjugate
  have h:Ideal.span {T.charpoly} ≤ J :=
    Ideal.span_le.mpr fun _ hx => Set.mem_singleton_iff.mp hx ▸ chmea T
  let e:=(DoubleQuot.quotQuotEquivQuotOfLEₐ K h).toLinearEquiv
  have hm:J.map (Ideal.Quotient.mkₐ K (Ideal.span {T.charpoly})) =
      matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)) :=
    matma (AdjoinRoot.mk T.charpoly) T.charmatrix.adjugate
  rw [hm] at e
  letI:IsScalarTower K (AdjoinRoot T.charpoly) (AdjoinRoot T.charpoly) :=
    AdjoinRoot.isScalarTower_right T.charpoly
  let e₀:=Submodule.Quotient.restrictScalarsEquiv K
    (matri (T.charmatrix.adjugate.map (AdjoinRoot.mk T.charpoly)))
  exact e₀.trans e
end
end PermanentBorder.Conductor
namespace PermanentBorder.PencilSeparability
open Polynomial Matrix
section Specialization
variable {R K L:Type*} [CommRing R] [Field K] [Field L]
theorem moges (f:R[X]) (hf:f.Monic)
    (σ:R →+* K) (φ:R →+* L) (hφ:Function.Injective φ)
    (hs:(f.map σ).Separable) : (f.map φ).Separable:=by
  let g:=f.derivative
  have hσd:(f.map σ).natDegree=f.natDegree:=hf.natDegree_map σ
  have hφd:(f.map φ).natDegree=f.natDegree:=hf.natDegree_map φ
  have hd:(g.map σ).natDegree ≤ g.natDegree:=natDegree_map_le
  have hσ:σ (resultant f g) ≠ 0:=by
    rw [← resultant_map_map f g f.natDegree g.natDegree, ← hσd]
    conv_lhs => rw [show g.natDegree=(g.map σ).natDegree +
      (g.natDegree - (g.map σ).natDegree) by omega]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
    have hc:(f.map σ).coeff (f.map σ).natDegree=1:=(hf.map σ).coeff_natDegree
    rw [hc, one_pow, one_mul]
    exact resultant_ne_zero _ _ (by simpa only [Separable, g, derivative_map] using hs)
  have hres:resultant f g ≠ 0:=fun h => hσ (h ▸ σ.map_zero)
  have hφg:(g.map φ).natDegree=g.natDegree:=natDegree_map_eq_of_injective hφ g
  apply (isUnit_resultant_iff_isCoprime (hf.map φ)).mp
  apply isUnit_iff_ne_zero.mpr
  rw [derivative_map, hφd, hφg, resultant_map_map]
  exact fun h => hres (hφ (h.trans φ.map_zero.symm))
end Specialization
section Scaling
variable {K:Type*} [Field K]
theorem secol (f:K[X]) (hf:f.Separable) (a:K) (ha:a ≠ 0) :
    (f.comp (C a*X)).Separable:=by
  obtain ⟨u,v,h⟩ := hf
  let p:K[X]:=C a*X
  refine ⟨u.comp p, C a⁻¹*v.comp p, ?_⟩
  have hc:=congrArg (fun z:K[X] => z.comp p) h
  simp only [add_comp, mul_comp, one_comp] at hc
  have hd:derivative p=C a:=by
    simp only [p, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add]
  change u.comp p*f.comp p+(C a⁻¹*v.comp p)*derivative (f.comp p)=1
  rw [derivative_comp, hd]
  have haC:C a⁻¹*C a=(1:K[X]):=by
    rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  calc
    _=u.comp p*f.comp p+(C a⁻¹*C a) *
        (v.comp p*f.derivative.comp p):=by ring
    _=1:=by rw [haC, one_mul]; exact hc
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem chsme (A:Matrix ι ι K) (a:K) (ha:a ≠ 0) :
    (a • A).charpoly=C (a^Fintype.card ι)*A.charpoly.comp (C a⁻¹*X):=by
  let φ:K[X] →+* K[X]:=eval₂RingHom C (C a⁻¹*X)
  have hm:(a • A).charmatrix=C a • A.charmatrix.map φ:=by
    apply Matrix.ext
    intro i j
    by_cases h:i=j
    · subst j
      simp only [charmatrix_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, φ, coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, map_mul]
      have hx:C a*C a⁻¹=(1:K[X]):=by
        rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      rw [mul_sub, ← mul_assoc, hx, one_mul]
    · simp only [charmatrix_apply, diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, zero_sub, φ, coe_eval₂RingHom, eval₂_neg,
        eval₂_C, map_mul, mul_neg]
  rw [Matrix.charpoly, hm, Matrix.det_smul]
  have hd:(A.charmatrix.map φ).det=φ A.charpoly:=(φ.map_det _).symm
  rw [hd]
  simp only [map_pow, φ, coe_eval₂RingHom, Polynomial.comp]
theorem sechs (A:Matrix ι ι K) (hA:A.charpoly.Separable)
    (a:K) (ha:a ≠ 0) : (a • A).charpoly.Separable:=by
  rw [chsme A a ha]
  exact (secol A.charpoly hA a⁻¹ (inv_ne_zero ha)).unit_mul
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)))
end Scaling
section Pencil
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
theorem dislp (θ:ι→K) (hθ:Function.Injective θ)
    (A:Matrix ι ι K) :
    ((-((X:K[X]) • (Matrix.diagonal θ).map C+A.map C)).charpoly.map
      (algebraMap K[X] (FractionRing K[X]))).Separable:=by
  let Q:=FractionRing K[X]
  let t:Q:=algebraMap K[X] Q X
  have ht:Transcendental K t :=
    (transcendental_algebraMap_iff (IsFractionRing.injective K[X] Q)).mpr
      (transcendental_X K)
  have hti:Transcendental K t⁻¹:=by
    simpa only [Transcendental, IsAlgebraic.inv_iff] using ht
  let φ:K[X] →+* Q:=(aeval t⁻¹).toRingHom
  have hφ:Function.Injective φ:=transcendental_iff_injective.mp hti
  let B:Matrix ι ι K[X] := -((Matrix.diagonal θ).map C+(X:K[X]) • A.map C)
  have hB:(B.charpoly.map (evalRingHom (0:K))).Separable:=by
    rw [← charpoly_map]
    have he:B.map (evalRingHom (0:K))=Matrix.diagonal (fun i => -θ i):=by
      apply Matrix.ext
      intro i j
      by_cases h:i=j <;> simp [B, h]
    rw [he, charpoly_diagonal, separable_prod_X_sub_C_iff]
    exact fun i j hij => hθ (neg_injective hij)
  have hs:=moges B.charpoly B.charpoly_monic
    (evalRingHom (0:K)) φ hφ hB
  rw [← charpoly_map] at hs
  have ht0:t ≠ 0:=fun h => ht (h ▸ isAlgebraic_zero)
  have hm:(-((X:K[X]) • (Matrix.diagonal θ).map C+A.map C)).map
      (algebraMap K[X] Q)=t • B.map φ:=by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_neg, map_add, map_mul, B]
    have hc (x:K) : algebraMap K[X] Q (C x)=algebraMap K Q x :=
      (IsScalarTower.algebraMap_apply K K[X] Q x).symm
    simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X, hc]
    change -(t*algebraMap K Q ((Matrix.diagonal θ) i j)+algebraMap K Q (A i j)) =
      t * -(algebraMap K Q ((Matrix.diagonal θ) i j)+t⁻¹*algebraMap K Q (A i j))
    rw [mul_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [← charpoly_map, hm]
  exact sechs (B.map φ) hs t ht0
end Pencil
end PermanentBorder.PencilSeparability
namespace PermanentBorder.AdjugateAlgebra
open Polynomial Matrix Conductor
section
variable {K:Type*} [Field K] [Infinite K] {k:ℕ}
theorem chnee {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B:Matrix ι ι R) : (-B).charmatrix=penci B:=by
  apply Matrix.ext
  intro i j
  by_cases h:i=j <;>
    simp [penci, h]
theorem coeqm {R ι:Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (B:Matrix ι ι R) :
    cofac B=matri (-B).charmatrix.adjugate:=by
  rw [chnee]
  rfl
theorem crnod
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (q:ℕ) (hq:3*q ≤ k)
    (hcrit:∀ i j, (((penci (penci0 θ A)).adjugate i j).coeff q).coeff q=0) :
    let T := -(penci0 θ A)
    let Q:=FractionRing K[X]
    let R:=integralClosure K[X] (AdjoinRoot (T.charpoly.map (algebraMap K[X] Q)))
    ((q+2).choose 2:ℕ∞) ≤ Module.length K (R ⧸ LinearMap.range
      (norma (Q:=Q) T.charpoly T.charpoly_monic).toLinearMap):=by
  let T := -(penci0 θ A)
  have hs:(T.charpoly.map (algebraMap K[X] (FractionRing K[X]))).Separable :=
    PencilSeparability.dislp θ hθ A
  have h:=crcol θ hθ A q hq hcrit
  rw [coeqm] at h
  have he:=(polyn (K:=K) T).length_eq
  rw [← he] at h
  exact h.trans (noadl (K:=K) T hs)
end
end PermanentBorder.AdjugateAlgebra
end OAI
end
section
namespace OAI
namespace PermanentBorder.GradientAlgebra
open Finset
section CharacteristicTwo
variable {ι R:Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CharP R 2]
theorem peeqd (M:Matrix ι ι R) : M.permanent=M.det:=by
  rw [Matrix.permanent, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]
end CharacteristicTwo
section Derivative
variable {R A ι:Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [DecidableEq ι]
theorem derpr (D:Derivation R A A) (s:Finset ι) (f:ι→A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j)*D (f i):=by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih]
    simp only [smul_eq_mul, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hai:a ≠ i:=by
      intro h
      exact ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert]
    · ring
    · exact Finset.notMem_mono (Finset.erase_subset _ _) ha
variable [Fintype ι]
theorem dedeu (D:Derivation R A A) (M:Matrix ι ι A) :
    D M.det = ∑ j, (M.updateCol j (fun i => D (M i j))).det:=by
  rw [Matrix.det_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, derpr]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [Matrix.updateCol_self]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm
theorem derde (D:Derivation R A A) (M:Matrix ι ι A) :
    D M.det = ∑ j, ∑ i, M.adjugate j i*D (M i j):=by
  rw [dedeu]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl
end Derivative
section Pencil
open MvPolynomial
variable {R ι σ τ:Type*} [CommRing R]
variable [Fintype ι] [DecidableEq ι]
end Pencil
section CoefficientCalculus
open MvPolynomial
variable {R σ τ:Type*} [CommRing R]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end CoefficientCalculus
section AffinePencil
open MvPolynomial
variable {R σ:Type*} [CommRing R]
noncomputable def biCoe (a b:ℕ) :
    MvPolynomial σ (Polynomial (Polynomial R)) →+ MvPolynomial σ R where
  toFun:=AddMonoidAlgebra.map
    ((Polynomial.lcoeff R b).toAddMonoidHom.comp
      (Polynomial.lcoeff (Polynomial R) a).toAddMonoidHom)
  map_zero' := by ext; simp
  map_add' := AddMonoidAlgebra.map_add _
@[simp] theorem coeff_biCoefficientPart (a b:ℕ)
    (P:MvPolynomial σ (Polynomial (Polynomial R))) (d:σ →₀ ℕ) :
    (biCoe a b P).coeff d=((P.coeff d).coeff a).coeff b:=rfl
theorem biCpd (a b:ℕ)
    (P:MvPolynomial σ (Polynomial (Polynomial R))) (i:σ) :
    biCoe a b (pderiv i P)=pderiv i (biCoe a b P):=by
  ext d
  simp only [coeff_biCoefficientPart, coeff_pderiv]
  simp only [← Nat.cast_add_one, Polynomial.coeff_mul_natCast]
@[simp] theorem biCoefficientPart_monomial (a b:ℕ) (d:σ →₀ ℕ)
    (c:Polynomial (Polynomial R)) :
    biCoe a b (monomial d c)=monomial d ((c.coeff a).coeff b):=by
  classical
  ext d'
  simp only [coeff_biCoefficientPart, coeff_monomial]
  split_ifs <;> simp_all
theorem evabi (a b:ℕ) (x:σ→R)
    (P:MvPolynomial σ (Polynomial (Polynomial R))) :
    eval x (biCoe a b P) =
      ((eval (fun i => Polynomial.C (Polynomial.C (x i))) P).coeff a).coeff b:=by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial d c =>
    simp only [biCoefficientPart_monomial, eval_monomial]
    have hp:d.prod (fun i n => (Polynomial.C (Polynomial.C (x i)))^n) =
        Polynomial.C (Polynomial.C (d.prod (fun i n => x i^n))):=by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [hp, mul_comm c, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, mul_comm]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def gener0 (θ:ι→R) :
    Matrix ι ι (MvPolynomial (ι × ι) (Polynomial (Polynomial R))) :=
  fun i j => C (if i=j then Polynomial.X+Polynomial.C
    (Polynomial.X*Polynomial.C (θ i)) else 0)+X (i,j)
noncomputable def fixed (θ:ι→R) (x:Matrix ι ι R) :
    Matrix ι ι (Polynomial (Polynomial R)):=fun i j =>
      (if i=j then Polynomial.X+Polynomial.C
        (Polynomial.X*Polynomial.C (θ i)) else 0)+Polynomial.C (Polynomial.C (x i j))
omit [Fintype ι] in
@[simp] theorem pderiv_genericAffinePencil (θ:ι→R) (i j a b:ι) :
    pderiv (a,b) (gener0 θ i j)=if (a,b)=(i,j) then 1 else 0:=by
  classical
  simp [gener0, pderiv_X, Pi.single_apply, eq_comm]
theorem pddeg (θ:ι→R) (a b:ι) :
    pderiv (a,b) (gener0 θ).det=(gener0 θ).adjugate b a:=by
  classical
  have hd:=derde (pderiv (a,b)) (gener0 θ)
  rw [hd]
  simp only [pderiv_genericAffinePencil, Prod.mk.injEq]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    simp [Ne.symm hj]
  · simp
theorem evage (θ:ι→R) (x:Matrix ι ι R) :
    (eval (fun ij:ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))).mapMatrix
      (gener0 θ)=fixed θ x:=by
  ext i j
  simp [gener0, fixed]
noncomputable def affin (θ:ι→R) (q:ℕ) : MvPolynomial (ι × ι) R :=
  biCoe q q (gener0 θ).permanent
theorem graaf [CharP R 2] (θ:ι→R)
    (x:Matrix ι ι R) (q:ℕ) (a b:ι) :
    eval (fun ij:ι × ι => x ij.1 ij.2) (pderiv (a,b) (affin θ q)) =
      (((fixed θ x).adjugate b a).coeff q).coeff q:=by
  classical
  have hp:=peeqd (gener0 θ)
  rw [affin, hp, ← biCpd,
    pddeg, evabi]
  have h:=congrArg (fun M:Matrix ι ι (Polynomial (Polynomial R)) => M b a)
    ((eval (fun ij:ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))).map_adjugate
      (gener0 θ))
  change eval (fun ij:ι × ι => Polynomial.C (Polynomial.C (x ij.1 ij.2)))
    ((gener0 θ).adjugate b a)=_ at h
  rw [h, evage]
end AffinePencil
end PermanentBorder.GradientAlgebra
namespace PermanentBorder.Selector
open MvPolynomial
section
variable {R σ:Type*} [CommRing R]
noncomputable def bivar:MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
  (Polynomial.mapRingHom (uniqueAlgEquiv R (Fin 1)).toRingHom).comp
    (finSuccEquiv R 1).toRingHom
lemma bivco (P:MvPolynomial (Fin 2) R) (q:ℕ) :
    ((bivar P).coeff q).coeff q=P.coeff (count q):=by
  change ((Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 P)).coeff q).coeff q=_
  rw [Polynomial.coeff_map]
  change ((uniqueAlgEquiv R (Fin 1)) ((finSuccEquiv R 1 P).coeff q)).coeff q=_
  rw [coeff_uniqueAlgEquiv, finSuccEquiv_coeff_coeff]
  congr 1
  ext i
  fin_cases i
  · simp [count]
  · change (Finsupp.cons q (Finsupp.single (0:Fin 1) q))
      (Fin.succ (0:Fin 1))=q
    change (Finsupp.single (0:Fin 1) q) 0=q
    simp
@[simp] lemma bivariateToNested_C (r:R) :
    bivar (C r)=Polynomial.C (Polynomial.C r):=by
  simp [bivar, finSuccEquiv_apply]
@[simp] lemma bivariateToNested_X_zero :
    bivar (X (0:Fin 2) : MvPolynomial (Fin 2) R)=Polynomial.X:=by
  change Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 (X 0))=_
  rw [finSuccEquiv_X_zero, Polynomial.map_X]
@[simp] lemma bivariateToNested_X_one :
    bivar (X (1:Fin 2) : MvPolynomial (Fin 2) R) =
      Polynomial.C Polynomial.X:=by
  change Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingHom
    (finSuccEquiv R 1 (X (Fin.succ (0:Fin 1))))=_
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp
lemma cococ (P:MvPolynomial (Fin 2) (MvPolynomial σ R))
    (a:Fin 2 →₀ ℕ) (b:σ →₀ ℕ) :
    ((commAlgEquiv R (Fin 2) σ P).coeff b).coeff a=(P.coeff a).coeff b:=by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP,hQ]
  | monomial d c =>
    induction c using MvPolynomial.induction_on' with
    | add c e hc he => simp [map_add, hc,he]
    | monomial e c =>
      change ((AddMonoidAlgebra.commAlgEquiv R
        (AddMonoidAlgebra.single d (AddMonoidAlgebra.single e c))).coeff b).coeff a=_
      rw [AddMonoidAlgebra.commAlgEquiv_single_single]
      change ((monomial e (monomial d c)).coeff b).coeff a=_
      simp only [coeff_monomial]
      split_ifs <;> simp_all
noncomputable def inter :
    MvPolynomial (Fin 2) (MvPolynomial σ R) →+*
      MvPolynomial σ (Polynomial (Polynomial R)) :=
  (map bivar).comp (commAlgEquiv R (Fin 2) σ).toRingHom
lemma biCin (P:MvPolynomial (Fin 2) (MvPolynomial σ R)) (q:ℕ) :
    GradientAlgebra.biCoe q q (inter P)=P.coeff (count q):=by
  ext d
  rw [GradientAlgebra.coeff_biCoefficientPart]
  change (((map bivar (commAlgEquiv R (Fin 2) σ P)).coeff d).coeff q).coeff q=_
  rw [coeff_map,bivco,cococ]
@[simp] lemma interchangeBivariate_C_X (i:σ) :
    inter (C (X i) : MvPolynomial (Fin 2) (MvPolynomial σ R))=X i:=by
  simp [inter]
@[simp] lemma interchangeBivariate_C_C (r:R) :
    inter (C (C r) : MvPolynomial (Fin 2) (MvPolynomial σ R)) =
      C (Polynomial.C (Polynomial.C r)):=by
  simp [inter]
@[simp] lemma interchangeBivariate_X_zero :
    inter (X (0:Fin 2) : MvPolynomial (Fin 2) (MvPolynomial σ R)) =
      C Polynomial.X:=by
  simp [inter]
@[simp] lemma interchangeBivariate_X_one :
    inter (X (1:Fin 2) : MvPolynomial (Fin 2) (MvPolynomial σ R)) =
      C (Polynomial.C (Polynomial.X:Polynomial R)):=by
  simp [inter]
end
lemma dieqa {R I:Type*} [CommRing R]
    [Fintype I] [DecidableEq I] (θ:I→R) (q:ℕ) :
    diago (Matrix.of fun i j => (X (i,j) : MvPolynomial (I×I) R))
      (fun i => C (θ i)) q=GradientAlgebra.affin θ q:=by
  classical
  unfold diago GradientAlgebra.affin
  rw [← biCin]
  congr 1
  unfold Matrix.permanent
  simp only [map_sum,map_prod]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.add_apply,Matrix.of_apply,Matrix.diagonal_apply,
    GradientAlgebra.gener0]
  split_ifs
  · simp only [map_add,map_mul,interchangeBivariate_C_X,interchangeBivariate_X_zero,
      interchangeBivariate_C_C,interchangeBivariate_X_one]
    simp only [← map_mul,← map_add]
    rw [add_comm]
    congr 2
    rw [mul_comm]
  · simp
end PermanentBorder.Selector
end OAI
end
section
namespace OAI
namespace PermanentBorder.Selector
open MvPolynomial Polynomial Matrix
open GradientAlgebra AdjugateAlgebra Conductor
lemma fieqp {K:Type*} [Field K] {k:ℕ}
    (θ:Fin (k+1)→K) (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    fixed θ A=penci (penci0 θ A):=by
  ext i j
  simp only [fixed, penci, penci0, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul, map_add, map_mul]
  split_ifs <;> simp
  ring
theorem grfon {K:Type*}
    [Field K] [Infinite K] [CharP K 2] {k q:ℕ} (hq:3*q ≤ k)
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K)
    (hcrit:∀ ij:Fin (k+1) × Fin (k+1), MvPolynomial.eval
      (fun ab:Fin (k+1) × Fin (k+1) => A ab.1 ab.2)
      (pderiv ij (diago
        (Matrix.of fun a b => (MvPolynomial.X (a,b) :
          MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q))=0) :
    let T := -(penci0 θ A)
    let Q:=FractionRing K[X]
    let R:=integralClosure K[X] (AdjoinRoot (T.charpoly.map (algebraMap K[X] Q)))
    ((q+2).choose 2:ℕ∞) ≤ Module.length K (R ⧸ LinearMap.range
      (norma (Q:=Q) T.charpoly T.charpoly_monic).toLinearMap):=by
  apply crnod θ hθ A q hq
  intro i j
  have h:=hcrit (j,i)
  rw [dieqa, graaf,
    fieqp] at h
  exact h
end PermanentBorder.Selector
namespace PermanentBorder.CentralizerDimension
open Matrix MvPolynomial
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
def centr0 (A:Matrix ι ι K) : Submodule K (Matrix ι ι K) :=
 {carrier := {B | A*B=B*A},
   zero_mem' := (by simp), add_mem' := by
     intro B C hB hC
     dsimp at hB hC ⊢
     simp only [mul_add, add_mul, hB, hC],
   smul_mem' := by
     intro c B hB
     dsimp at hB ⊢
     simp only [Matrix.mul_smul, Matrix.smul_mul, hB]}
@[simp] theorem mem_centralizer (A B:Matrix ι ι K) :
    B ∈ centr0 A↔A*B=B*A:=Iff.rfl
def centr3 (A:Matrix ι ι K) : centr0 A :=
  ⟨1, by simp⟩
noncomputable def centr (A:Matrix ι ι K) :
    Module.Basis (Fin (Module.finrank K (centr0 A))) K (centr0 A) :=
  Module.finBasis K (centr0 A)
noncomputable def coordinateMatrix (A:Matrix ι ι K) :
    Matrix ι ι (MvPolynomial (Fin (Module.finrank K (centr0 A))) K) :=
  fun i j => ∑ b, C ((centr A b).val i j)*X b
noncomputable def deter (A:Matrix ι ι K) :
    MvPolynomial (Fin (Module.finrank K (centr0 A))) K :=
  (coordinateMatrix A).det
theorem evaco (A:Matrix ι ι K) (B:centr0 A) :
    (coordinateMatrix A).map (eval (fun b => (centr A).repr B b))=B.val:=by
  classical
  ext i j
  have h:=congrArg (fun W:centr0 A => W.val i j)
    ((centr A).sum_repr B)
  simp only [coordinateMatrix, Matrix.map_apply, map_sum, map_mul, eval_C, eval_X]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using h
theorem evade (A:Matrix ι ι K) (B:centr0 A) :
    eval (fun b => (centr A).repr B b) (deter A) =
      B.val.det:=by
  rw [deter, RingHom.map_det]
  change ((coordinateMatrix A).map (eval (fun b => (centr A).repr B b))).det=_
  rw [evaco]
theorem denez (A:Matrix ι ι K) :
    deter A ≠ 0:=by
  intro h
  have he:=evade A (centr3 A)
  simp [h, centr3] at he
end PermanentBorder.CentralizerDimension
namespace PermanentBorder.MatrixFieldExtension
open Matrix
variable {K L ι:Type*} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
theorem rank_map (φ:K →+* L) (M:Matrix ι ι K) :
    (M.map φ).rank=M.rank:=by
  classical
  obtain ⟨U, V, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal M
  let P:=(U.map Matrix.TransvectionStruct.toMatrix).prod
  let Q:=(V.map Matrix.TransvectionStruct.toMatrix).prod
  have hP:P.det=1:=Matrix.TransvectionStruct.det_toMatrix_prod U
  have hQ:Q.det=1:=Matrix.TransvectionStruct.det_toMatrix_prod V
  have hP' : (P.map φ).det=1:=by
    change (φ.mapMatrix P).det=1
    rw [← φ.map_det, hP, map_one]
  have hQ' : (Q.map φ).det=1:=by
    change (φ.mapMatrix Q).det=1
    rw [← φ.map_det, hQ, map_one]
  have h' : P.map φ*M.map φ*Q.map φ=diagonal (φ ∘ d):=by
    simpa only [Matrix.map_mul, Matrix.diagonal_map (map_zero φ), Function.comp_def] using
      congrArg (fun X:Matrix ι ι K => X.map φ) h
  calc
    (M.map φ).rank=(P.map φ*M.map φ*Q.map φ).rank:=by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ' ▸ isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP' ▸ isUnit_one)]
    _=(diagonal (φ ∘ d)).rank:=congrArg Matrix.rank h'
    _=(diagonal d).rank:=by
      simp only [Matrix.rank_diagonal, Function.comp_apply, map_ne_zero]
    _=(P*M*Q).rank:=congrArg Matrix.rank h.symm
    _=M.rank:=by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ ▸ isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP ▸ isUnit_one)]
theorem fikem (φ:K →+* L) (M:Matrix ι ι K) :
    Module.finrank L (LinearMap.ker (M.map φ).mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin):=by
  have h:=M.mulVecLin.finrank_range_add_finrank_ker
  have h' := (M.map φ).mulVecLin.finrank_range_add_finrank_ker
  change M.rank+_=_ at h
  change (M.map φ).rank+_=_ at h'
  rw [rank_map] at h'
  simp only [Module.finrank_fintype_fun_eq_card] at h h'
  omega
variable [Algebra K L]
end PermanentBorder.MatrixFieldExtension
namespace PermanentBorder.CentralizerBaseChange
open Matrix CentralizerDimension MatrixFieldExtension
variable {K L ι:Type*} [Field K] [Field L]
  [Fintype ι] [DecidableEq ι]
def equat (A:Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K :=
  fun i j => (if i.2=j.2 then A i.1 j.1 else 0) -
    (if i.1=j.1 then A j.2 i.2 else 0)
theorem equmu (A B:Matrix ι ι K) :
    equat A *ᵥ Function.uncurry B=Function.uncurry (A*B - B*A):=by
  funext ij
  rcases ij with ⟨i,j⟩
  change (∑ a:ι × ι, ((if j=a.2 then A i a.1 else 0) -
    (if i=a.1 then A a.2 j else 0))*B a.1 a.2) =
    (∑ a, A i a*B a j) - ∑ a, B i a*A a j
  simp only [Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]
omit [Fintype ι] in
@[simp] theorem equationMatrix_map (A:Matrix ι ι K) (φ:K →+* L) :
    equat (A.map φ)=(equat A).map φ:=by
  ext i j
  simp only [equat, Matrix.map_apply, map_sub, apply_ite φ, map_zero]
def centr2 (A:Matrix ι ι K) :
    centr0 A ≃ₗ[K] LinearMap.ker (equat A).mulVecLin where
  toFun B := ⟨Function.uncurry B.val, by
    change equat A *ᵥ Function.uncurry B.val=0
    rw [equmu, sub_eq_zero.mpr B.property]
    rfl⟩
  invFun v := ⟨(fun i j => v.val (i,j)), by
    apply sub_eq_zero.mp
    have h:=equmu A (show Matrix ι ι K from fun i j => v.val (i,j))
    ext i j
    exact (congrFun h (i,j)).symm.trans (congrFun v.property (i,j))⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
variable [Algebra K L]
theorem ficem (A:Matrix ι ι K) :
    Module.finrank L (centr0 (A.map (algebraMap K L))) =
      Module.finrank K (centr0 A):=by
  calc
    _=Module.finrank L (LinearMap.ker (equat (A.map (algebraMap K L))).mulVecLin) :=
      (centr2 _).finrank_eq
    _=Module.finrank L (LinearMap.ker ((equat A).map (algebraMap K L)).mulVecLin):=by
      rw [equationMatrix_map]
    _=Module.finrank K (LinearMap.ker (equat A).mulVecLin) :=
      fikem _ _
    _=_:=(centr2 _).finrank_eq.symm
def flatten (F:Type*) [Field F] (ι:Type*) :
    Matrix ι ι F ≃ₗ[F] (ι × ι→F) where
  toFun:=Function.uncurry
  invFun:=Function.curry
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def mapCe (A:Matrix ι ι K) (B:centr0 A) :
    centr0 (A.map (algebraMap K L)) :=
  ⟨B.val.map (algebraMap K L), by
    change A.map _*B.val.map _=B.val.map _*A.map _
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.property]⟩
theorem mapli {κ:Type*}
    (A:Matrix ι ι K) (b:Module.Basis κ K (centr0 A)) :
    LinearIndependent L (fun i => mapCe (L:=L) A (b i)):=by
  have hb:LinearIndependent K (fun i => Function.uncurry (b i).val) :=
    (b.linearIndependent.map' (centr0 A).subtype (Submodule.ker_subtype _)).map'
      (flatten K ι).toLinearMap (LinearEquiv.ker _)
  have hm:LinearIndependent L (fun i => algebraMap K L ∘ Function.uncurry (b i).val) :=
    (linearIndependent_algebraMap_comp_iff (R:=K) (S:=L)).mpr hb
  exact hm.of_comp ((flatten L ι).toLinearMap.comp (centr0 (A.map (algebraMap K L))).subtype)
noncomputable def centr1 {κ:Type*} [Fintype κ]
    (A:Matrix ι ι K) (b:Module.Basis κ K (centr0 A)) :
    Module.Basis κ L (centr0 (A.map (algebraMap K L))) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => mapCe (L:=L) A (b i))
    (mapli A b)
    (by rw [ficem, Module.finrank_eq_card_basis b])
@[simp] theorem centralizerBasisMap_apply {κ:Type*} [Fintype κ]
    (A:Matrix ι ι K) (b:Module.Basis κ K (centr0 A)) (i:κ) :
    centr1 (L:=L) A b i=mapCe A (b i):=by
  simp only [centr1, coe_basisOfLinearIndependentOfCardEqFinrank']
end PermanentBorder.CentralizerBaseChange
namespace PermanentBorder.CoordinateGauge
open Module Submodule
variable {K ι:Type*} [Field K] [Fintype ι]
theorem excog (S:Submodule K (ι→K)) :
    ∃ a:Fin (Module.finrank K S)→ι, Function.Injective a ∧
      Function.Bijective (fun x:S => fun j => x.val (a j)):=by
  classical
  let q (i:ι) : Module.Dual K S:=(LinearMap.proj i).comp S.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K q
  let:Finite κ:=Finite.of_injective a ha
  let:Fintype κ:=Fintype.ofFinite κ
  let r:S →ₗ[K] (κ→K):=LinearMap.pi fun j => q (a j)
  have hri:Function.Injective r:=by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz:∀ j, q (a j) x=0:=congrFun (show r x=0 from hx)
    have hs:∀ g ∈ Submodule.span K (Set.range (q ∘ a)), g x=0:=by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem z hz' => obtain ⟨j, rfl⟩ := hz'; exact hz j
      | zero => rfl
      | add y z _ _ hy hz => simp only [LinearMap.add_apply, hy, hz, add_zero]
      | smul c y _ hy => simp only [LinearMap.smul_apply, hy, smul_zero]
    have hcoord (i:ι) : q i x=0:=by
      apply hs
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    change x=0
    apply Subtype.ext
    funext i
    exact hcoord i
  have hc:Fintype.card κ=Module.finrank K S:=by
    apply Nat.le_antisymm
    · simpa only [Subspace.dual_finrank_eq] using hli.fintype_card_le_finrank
    · simpa only [Module.finrank_fintype_fun_eq_card] using
        (LinearMap.finrank_le_finrank_of_injective hri)
  have hrs:Function.Surjective r :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [Module.finrank_fintype_fun_eq_card] using hc.symm)).mp hri
  let e:=Fintype.equivFinOfCardEq hc
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_, ?_⟩
  · intro x y h
    apply hri
    funext j
    have he:=congrFun h (e j)
    change x.val (a j)=y.val (a j)
    simpa only [Function.comp_apply, e.symm_apply_apply] using he
  · intro v
    obtain ⟨x, hx⟩ := hrs (v ∘ e)
    refine ⟨x, ?_⟩
    funext j
    have he:=congrFun hx (e.symm j)
    simpa only [r, LinearMap.pi_apply, q, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, Function.comp_apply, e.apply_symm_apply] using he
end PermanentBorder.CoordinateGauge
end OAI
end
section
namespace OAI
namespace PermanentBorder.CoordinateNormalization
open Matrix MvPolynomial CoordinateGauge
variable {K L ι:Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
  [Fintype ι] [DecidableEq ι]
theorem exbae {κ:Type*} (p:MvPolynomial κ L) (hp:p ≠ 0) :
    ∃ x:κ→K, MvPolynomial.eval (algebraMap K L ∘ x) p ≠ 0:=by
  classical
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K L))
    (fun _ => Set.infinite_range_of_injective (algebraMap K L).injective)
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ i)
  have he:algebraMap K L ∘ y=x:=funext hy
  simp only [← he, h, map_zero]
noncomputable def basis0 {κ:Type*} [Fintype κ]
    (S:Submodule L ((ι × ι)→L)) (b:Module.Basis κ L S) : MvPolynomial κ L :=
  Matrix.det (of fun i j => ∑ a, C ((b a).val (i,j))*X a)
theorem evaba {κ:Type*} [Fintype κ]
    (S:Submodule L ((ι × ι)→L)) (b:Module.Basis κ L S) (v:S) :
    MvPolynomial.eval (fun a => b.repr v a) (basis0 S b) =
      Matrix.det (Function.curry v.val):=by
  classical
  unfold basis0
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval (fun a => b.repr v a)
    (∑ a, C ((b a).val (i,j))*X a)=v.val (i,j)
  simp only [map_sum, map_mul, eval_C, eval_X]
  have h:=congrArg (fun z:S => z.val (i,j)) (b.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using h
theorem exinc
    (S:Submodule L ((ι × ι)→L))
    (hS:∃ v:S, Matrix.det (Function.curry v.val) ≠ 0) :
    ∃ (a:Fin (Module.finrank L S)→ι × ι) (v:S),
      Function.Injective a∧Matrix.det (Function.curry v.val) ≠ 0 ∧
      ∀ j, ∃ c:K, v.val (a j)=algebraMap K L c:=by
  classical
  obtain ⟨a, hai, hab⟩ := excog S
  let r:S →ₗ[L] (Fin (Module.finrank L S)→L) :=
    LinearMap.pi fun j => (LinearMap.proj (a j)).comp S.subtype
  let e:S ≃ₗ[L] (Fin (Module.finrank L S)→L):=LinearEquiv.ofBijective r hab
  let b:=Module.Basis.ofEquivFun e
  have hp:basis0 S b ≠ 0:=by
    obtain ⟨v, hv⟩ := hS
    intro h
    apply hv
    rw [← evaba S b v, h, map_zero]
  obtain ⟨x, hx⟩ := exbae (K:=K) (basis0 S b) hp
  let v:=e.symm (algebraMap K L ∘ x)
  have hre:(fun j => b.repr v j)=algebraMap K L ∘ x:=by
    funext j
    simp only [b, Module.Basis.ofEquivFun_repr_apply, v, LinearEquiv.apply_symm_apply]
  refine ⟨a, v, hai, ?_, ?_⟩
  · rwa [← hre, evaba] at hx
  · intro j
    refine ⟨x j, ?_⟩
    have h:=congrFun (e.apply_symm_apply (algebraMap K L ∘ x)) j
    exact h
end PermanentBorder.CoordinateNormalization
namespace PermanentBorder.OrbitNormalization
open Matrix CentralizerDimension CentralizerBaseChange CoordinateNormalization
variable {L ι:Type*} [Field L] [Fintype ι] [DecidableEq ι]
def inter1 (A C:Matrix ι ι L) : Submodule L (ι × ι→L) :=
 {carrier := {v | A*Matrix.of (Function.curry v)=Matrix.of (Function.curry v)*C},
   zero_mem' := (by change A*0=0*C; simp), add_mem' := by
     intro v w hv hw
     change A*(Matrix.of (Function.curry v)+Matrix.of (Function.curry w)) =
       (Matrix.of (Function.curry v)+Matrix.of (Function.curry w))*C
     rw [mul_add, add_mul, hv, hw],
   smul_mem' := by
     intro c v hv
     change A*(c • Matrix.of (Function.curry v)) =
       (c • Matrix.of (Function.curry v))*C
     rw [Matrix.mul_smul, hv, Matrix.smul_mul]}
def inter0 (A C:Matrix ι ι L)
    (P:(Matrix ι ι L)ˣ) (hP:A*(P:Matrix ι ι L)=(P:Matrix ι ι L)*C) :
    centr0 C ≃ₗ[L] inter1 A C:=by
  have hCP:C*(↑P⁻¹:Matrix ι ι L)=(↑P⁻¹:Matrix ι ι L)*A:=by
    have h:=congrArg (fun M:Matrix ι ι L => (↑P⁻¹:Matrix ι ι L)*M*(↑P⁻¹:Matrix ι ι L)) hP
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h.symm
  refine
    {toFun:=fun B => ⟨Function.uncurry ((P:Matrix ι ι L)*B.val), by
        change A*((P:Matrix ι ι L)*B.val)=((P:Matrix ι ι L)*B.val)*C
        rw [← mul_assoc, hP, mul_assoc, B.property, ← mul_assoc]⟩,
      invFun:=fun v => ⟨(↑P⁻¹:Matrix ι ι L)*Matrix.of (Function.curry v.val), by
        change C*((↑P⁻¹:Matrix ι ι L)*Matrix.of (Function.curry v.val)) =
          ((↑P⁻¹:Matrix ι ι L)*Matrix.of (Function.curry v.val))*C
        rw [← mul_assoc, hCP, mul_assoc, v.property, ← mul_assoc]⟩,
      left_inv:=fun B => by
        apply Subtype.ext
        change (↑P⁻¹:Matrix ι ι L)*((P:Matrix ι ι L)*B.val)=B.val
        rw [← mul_assoc, Units.inv_mul, one_mul],
      right_inv:=fun v => by
        apply Subtype.ext
        change Function.uncurry ((P:Matrix ι ι L) *
          ((↑P⁻¹:Matrix ι ι L)*Matrix.of (Function.curry v.val)))=v.val
        rw [← mul_assoc, Units.mul_inv, one_mul]
        rfl,
      map_add' := fun B D => by
        apply Subtype.ext
        change Function.uncurry ((P:Matrix ι ι L)*(B.val+D.val))=_
        rw [mul_add]
        rfl,
      map_smul' := fun c B => by
        apply Subtype.ext
        change Function.uncurry ((P:Matrix ι ι L)*(c • B.val))=_
        rw [Matrix.mul_smul]
        rfl}
variable {K:Type*} [Field K] [Algebra K L] [Infinite K]
theorem exnoi (A:Matrix ι ι L) (C:Matrix ι ι K)
    (P:(Matrix ι ι L)ˣ)
    (hP:A*(P:Matrix ι ι L)=(P:Matrix ι ι L)*C.map (algebraMap K L)) :
    ∃ (a:Fin (Module.finrank K (centr0 C))→ι × ι)
      (Q:(Matrix ι ι L)ˣ),
      Function.Injective a ∧
      A*(Q:Matrix ι ι L)=(Q:Matrix ι ι L)*C.map (algebraMap K L) ∧
      ∀ j, ∃ c:K, (Q:Matrix ι ι L) (a j).1 (a j).2=algebraMap K L c:=by
  classical
  let S:=inter1 A (C.map (algebraMap K L))
  have hd:Module.finrank L S=Module.finrank K (centr0 C) :=
    (inter0 A _ P hP).finrank_eq.symm.trans
      (ficem C)
  have hS:∃ v:S, Matrix.det (Function.curry v.val) ≠ 0:=by
    refine ⟨⟨Function.uncurry (P:Matrix ι ι L), hP⟩, ?_⟩
    exact (Matrix.isUnits_det_units P).ne_zero
  obtain ⟨a, v, hai, hv, hvK⟩ := exinc (K:=K) S hS
  obtain ⟨Q, hQ⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)
  let e:=finCongr hd
  refine ⟨a ∘ e.symm, Q, hai.comp e.symm.injective, ?_, ?_⟩
  · rw [hQ]
    exact v.property
  · intro j
    obtain ⟨c, hc⟩ := hvK (e.symm j)
    exact ⟨c, by simpa only [hQ, Function.comp_apply, Function.curry] using hc⟩
end PermanentBorder.OrbitNormalization
namespace PermanentBorder.CentralizerParameters
open Matrix MvPolynomial CentralizerDimension CentralizerBaseChange
variable {K L ι:Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
noncomputable def coeff2 (C:Matrix ι ι K)
    (B:centr0 (C.map (algebraMap K L))) :
    Fin (Module.finrank K (centr0 C))→L :=
  (centr1 C (centr C)).repr B
theorem entex (C:Matrix ι ι K)
    (B:centr0 (C.map (algebraMap K L))) (i j:ι) :
    B.val i j = ∑ a, coeff2 C B a*algebraMap K L ((centr C a).val i j):=by
  have h:=congrArg (fun D:centr0 (C.map (algebraMap K L)) => D.val i j)
    ((centr1 C (centr C)).sum_repr B)
  simpa only [coeff2, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, centralizerBasisMap_apply,
    mapCe, Matrix.map_apply] using h.symm
theorem evade0 (C:Matrix ι ι K)
    (B:centr0 (C.map (algebraMap K L))) :
    MvPolynomial.aeval (coeff2 C B) (deter C)=B.val.det:=by
  rw [deter, AlgHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.aeval (coeff2 C B)
    (∑ a, MvPolynomial.C ((centr C a).val i j)*X a)=B.val i j
  simp only [map_sum, map_mul, aeval_C, aeval_X]
  rw [entex C B i j]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _
theorem detre (C:Matrix ι ι K)
    (B:centr0 (C.map (algebraMap K L))) (hB:B.val.det=0) :
    deter C ≠ 0 ∧
      MvPolynomial.aeval (coeff2 C B) (deter C)=0 :=
  ⟨denez C, (evade0 C B).trans hB⟩
end PermanentBorder.CentralizerParameters
namespace PermanentBorder.MatrixSubfield
open Matrix
variable {K L ι:Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem mul_mem (F:IntermediateField K L) (A B:Matrix ι ι L)
    (hA:∀ i j, A i j ∈ F) (hB:∀ i j, B i j ∈ F) :
    ∀ i j, (A*B) i j ∈ F:=by
  intro i j
  exact F.sum_mem fun k _ => F.mul_mem (hA i k) (hB k j)
theorem uninm (F:IntermediateField K L) (P:(Matrix ι ι L)ˣ)
    (hP:∀ i j, (P:Matrix ι ι L) i j ∈ F) :
    ∀ i j, (↑P⁻¹:Matrix ι ι L) i j ∈ F:=by
  let A:Matrix ι ι F:=fun i j => ⟨(P:Matrix ι ι L) i j, hP i j⟩
  have hA:A.map (algebraMap F L)=(P:Matrix ι ι L):=rfl
  have hd:A.det ≠ 0:=by
    intro h
    have he:algebraMap F L A.det=(P:Matrix ι ι L).det :=
      (algebraMap F L).map_det A
    rw [h, map_zero] at he
    exact (Matrix.isUnits_det_units P).ne_zero he.symm
  have hi:=congrArg (fun M:Matrix ι ι F => M.map (algebraMap F L))
    (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd))
  simp only [Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)] at hi
  have he:A⁻¹.map (algebraMap F L)=(↑P⁻¹:Matrix ι ι L):=by
    calc
      _=(A⁻¹.map (algebraMap F L)*(P:Matrix ι ι L))*(↑P⁻¹:Matrix ι ι L):=by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _=_:=by rw [hi, one_mul]
  intro i j
  rw [← he]
  exact ((A⁻¹) i j).property
end PermanentBorder.MatrixSubfield
namespace PermanentBorder.ParameterBounds
open Algebra MvPolynomial
universe u
variable {K A:Type u} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem fiadt0 {L:Type u} [Field L] [Algebra K L]
    {κ:Type*} [Fintype κ] (x:κ→L) (p:MvPolynomial κ K) (hp:p ≠ 0)
    (hx:aeval x p=0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) < (Fintype.card κ:Cardinal):=by
  classical
  let e:=Fintype.equivFin κ
  let y:=x ∘ e.symm
  have hy:Set.range y=Set.range x:=e.symm.surjective.range_comp x
  rw [← hy]
  apply fiadt y (MvPolynomial.rename e p)
  · exact fun h => hp ((MvPolynomial.rename_injective e e.injective) (by simpa using h))
  · simpa only [MvPolynomial.aeval_rename, y, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] using hx
end PermanentBorder.ParameterBounds
namespace PermanentBorder.CommutingPairs
open Matrix CentralizerDimension CentralizerParameters OrbitNormalization
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem nopaf {n:ℕ}
    (A B:Matrix (Fin n) (Fin n) L) (C:Matrix (Fin n) (Fin n) K)
    (P:(Matrix (Fin n) (Fin n) L)ˣ)
    (hP:A*(P:Matrix (Fin n) (Fin n) L) =
      (P:Matrix (Fin n) (Fin n) L)*C.map (algebraMap K L))
    (hAB:A*B=B*A) (hB:B.det=0) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F < (n*n:ℕ) ∧
      (∀ i j, A i j ∈ F)∧(∀ i j, B i j ∈ F):=by
  classical
  obtain ⟨a, Q, hai, hQ, hQa⟩ := exnoi A C P hP
  let j:=Module.finrank K (centr0 C)
  let C' := C.map (algebraMap K L)
  have hC' : C' = (↑Q⁻¹:Matrix (Fin n) (Fin n) L)*A*(Q:Matrix (Fin n) (Fin n) L):=by
    calc
      _=(↑Q⁻¹:Matrix (Fin n) (Fin n) L)*((Q:Matrix (Fin n) (Fin n) L)*C'):=by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _=_:=by rw [← hQ, mul_assoc]
  let B' : centr0 C' := ⟨(↑Q⁻¹:Matrix (Fin n) (Fin n) L)*B*(Q:Matrix (Fin n) (Fin n) L), by
    change C' * _=_*C'
    rw [hC']
    simp only [mul_assoc]
    simp only [← mul_assoc (Q:Matrix (Fin n) (Fin n) L), Units.mul_inv, one_mul]
    simp only [← mul_assoc]
    rw [mul_assoc (↑Q⁻¹:Matrix (Fin n) (Fin n) L) A B, hAB, ← mul_assoc]⟩
  let κ := {p:Fin n × Fin n // p ∉ Set.range a} ⊕ Fin j
  let x:κ→L:=Sum.elim
    (fun p => (Q:Matrix (Fin n) (Fin n) L) p.val.1 p.val.2)
    (coeff2 C B')
  let F:=IntermediateField.adjoin K (Set.range x)
  have hx (i:κ) : x i ∈ F:=IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  have ha_card:Fintype.card {p:Fin n × Fin n // p ∈ Set.range a} = j:=by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofInjective a hai)).symm
  have hj:j ≤ n*n:=by
    simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_le_of_injective a hai
  have hκ:Fintype.card κ=n*n:=by
    simp only [κ, Fintype.card_sum, Fintype.card_subtype_compl, ha_card,
      Fintype.card_prod, Fintype.card_fin]
    exact Nat.sub_add_cancel hj
  have hB' : B'.val.det=0:=(Matrix.det_units_conj' Q B).trans hB
  obtain ⟨hp, hxp⟩ := detre C B' hB'
  have hFp:Algebra.trdeg K F < (Fintype.card κ:Cardinal):=by
    apply ParameterBounds.fiadt0 x
      (MvPolynomial.rename (Sum.inr:Fin j→κ) (deter C))
    · exact fun h => hp ((MvPolynomial.rename_injective _ Sum.inr_injective) (by simpa using h))
    · simpa only [MvPolynomial.aeval_rename, Function.comp_def, x, Sum.elim_inr] using hxp
  have hQF:∀ i j, (Q:Matrix (Fin n) (Fin n) L) i j ∈ F:=by
    intro i j
    by_cases h:(i,j) ∈ Set.range a
    · obtain ⟨b, hb⟩ := h
      obtain ⟨c, hc⟩ := hQa b
      rw [hb] at hc
      rw [hc]
      exact F.algebraMap_mem c
    · exact hx (Sum.inl ⟨(i,j), h⟩)
  have hQiF:=MatrixSubfield.uninm F Q hQF
  have hCF:∀ i j, C' i j ∈ F:=fun i j => F.algebraMap_mem (C i j)
  have hBF:∀ i j, B'.val i j ∈ F:=by
    intro i j
    rw [entex C B' i j]
    exact F.sum_mem fun b _ => F.mul_mem (hx (Sum.inr b)) (F.algebraMap_mem _)
  have hAeq:A=(Q:Matrix (Fin n) (Fin n) L)*C' * (↑Q⁻¹:Matrix (Fin n) (Fin n) L):=by
    rw [← hQ, mul_assoc, Units.mul_inv, mul_one]
  have hBeq:B=(Q:Matrix (Fin n) (Fin n) L)*B'.val*(↑Q⁻¹:Matrix (Fin n) (Fin n) L):=by
    change B=(Q:Matrix (Fin n) (Fin n) L) *
      ((↑Q⁻¹:Matrix (Fin n) (Fin n) L)*B*(Q:Matrix (Fin n) (Fin n) L)) *
      (↑Q⁻¹:Matrix (Fin n) (Fin n) L)
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa only [hκ] using hFp
  · rw [hAeq]
    exact MatrixSubfield.mul_mem F _ _ (MatrixSubfield.mul_mem F _ _ hQF hCF) hQiF
  · rw [hBeq]
    exact MatrixSubfield.mul_mem F _ _ (MatrixSubfield.mul_mem F _ _ hQF hBF) hQiF
end PermanentBorder.CommutingPairs
end OAI
end
section
namespace OAI
namespace PermanentBorder.NilpotentOrbits
open scoped DirectSum
open Submodule Module Polynomial Ideal Submodule.IsPrincipal Submodule.Quotient
section Decomposition
variable {R M:Type*} [CommRing R] [IsPrincipalIdealRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
theorem deofg {p:R} (hp:Irreducible p)
    (hM:Module.IsTorsion' M (Submonoid.powers p))
    (d:ℕ) (s:Fin d→M) (hs:Submodule.span R (Set.range s) = ⊤) :
    ∃ k:Fin d→ℕ, Nonempty (M ≃ₗ[R] ⨁ i:Fin d, R ⧸ R ∙ p^k i):=by
  classical
  induction d generalizing M with
  | zero =>
    use finZeroElim
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have:Unique M :=
      ⟨⟨0⟩, fun x => by dsimp; rw [← Submodule.mem_bot R, hs]; exact Submodule.mem_top⟩
    exact ⟨0⟩
  | succ d IH =>
    have:∀ x:M, Decidable (x=0):=fun _ => by classical infer_instance
    obtain ⟨j, hj⟩ := exists_isTorsionBy hM d.succ d.succ_ne_zero s hs
    let s' : Fin d→M ⧸ R ∙ s j:=Submodule.Quotient.mk ∘ s ∘ j.succAbove
    have:=IH ?_ s' ?_
    · obtain ⟨k, ⟨f⟩⟩ := this
      clear IH
      have:∀ i:Fin d,
          ∃ x:M, p^k i • x=0∧f (Submodule.Quotient.mk x)=DirectSum.lof R _ _ i 1:=by
        intro i
        let fi:=f.symm.toLinearMap.comp (DirectSum.lof _ _ _ i)
        obtain ⟨x, h0, h1⟩ := exists_smul_eq_zero_and_mk_eq hp hM hj fi; refine ⟨x, h0, ?_⟩; rw [h1]
        simp only [fi, LinearMap.coe_comp, f.symm.coe_toLinearMap, f.apply_symm_apply,
          Function.comp_apply]
      refine ⟨?_, ⟨?_⟩⟩
      · exact fun a => (fun i => (Option.rec (pOrder hM (s j)) k i:ℕ)) (finSuccEquiv d a)
      · refine
          (lequivProdOfRightSplitExact
            (g:=f.toLinearMap.comp <| mkQ _)
            (f:=(DirectSum.toModule _ _ _ fun i => (liftQSpanSingleton (p^k i)
                (LinearMap.toSpanSingleton _ _ _)
                (show (LinearMap.toSpanSingleton R M (this i).choose) (p^k i)=0 from
                  (this i).choose_spec.left) : R ⧸ _ →ₗ[R] _)))
              (R ∙ s j).injective_subtype ?_ ?_).symm ≪≫ₗ
          (((quotTorsionOfEquivSpanSingleton R M (s j)).symm ≪≫ₗ
            (quotEquivOfEq (torsionOf R M (s j)) _
              (Ideal.torsionOf_eq_span_pow_pOrder hp hM (s j)))).prodCongr (.refl _ _)) ≪≫ₗ
          (@DirectSum.lequivProdDirectSum R _ _
            (fun i => R ⧸ R ∙ p ^ @Option.rec _ (fun _ => ℕ) (pOrder hM <| s j) k i) _ _).symm ≪≫ₗ
          (DirectSum.lequivCongrLeft R (finSuccEquiv d).symm)
        · rw [range_subtype, LinearEquiv.ker_comp, ker_mkQ]
        · rw [LinearMap.comp_assoc]
          ext i:3
          simp only [LinearMap.coe_comp, Function.comp_apply, mkQ_apply]
          rw [LinearEquiv.coe_toLinearMap, LinearMap.id_apply, DirectSum.toModule_lof,
            liftQSpanSingleton_apply, LinearMap.toSpanSingleton_apply_one, Ideal.Quotient.mk_eq_mk,
            map_one (Ideal.Quotient.mk _), (this i).choose_spec.right]
    · exact (mk_surjective _).forall.mpr fun x =>
        ⟨(@hM x).choose, by rw [← Quotient.mk_smul, (@hM x).choose_spec, Quotient.mk_zero]⟩
    · have hs' := congr_arg (Submodule.map <| mkQ <| R ∙ s j) hs
      rw [Submodule.map_span, Submodule.map_top, range_mkQ] at hs'
      simp only [s']; rw [← Function.comp_assoc, Set.range_comp (_ ∘ s), Fin.range_succAbove]
      rw [← Set.range_comp, ← Set.insert_image_compl_eq_range _ j, Function.comp_apply,
        mkQ_apply, (Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _),
        Submodule.span_insert_zero] at hs'
      exact hs'
end Decomposition
section Nilpotent
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
abbrev Block (e:ℕ):=K[X] ⧸ Ideal.span {(X:K[X])^e}
theorem toofn (f:Module.End K V) (hf:IsNilpotent f) :
    Module.IsTorsion' (Module.AEval' f) (Submonoid.powers (X:K[X])):=by
  obtain ⟨e, he⟩ := hf
  intro x
  refine ⟨⟨X^e, ⟨e, rfl⟩⟩, ?_⟩
  change (X^e:K[X]) • x=0
  obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective x
  rw [Module.AEval'.X_pow_smul_of, he, zero_smul, map_zero]
theorem nilde {n:ℕ} (b:Module.Basis (Fin n) K V)
    (f:Module.End K V) (hf:IsNilpotent f) :
    ∃ e:Fin n→ℕ,
      Nonempty (Module.AEval' f ≃ₗ[K[X]] ⨁ i:Fin n, Block (K:=K) (e i)):=by
  let b' := b.map (Module.AEval'.of f)
  exact deofg Polynomial.irreducible_X
    (toofn f hf) n b'
    (Submodule.span_eq_top_of_span_eq_top K K[X] _ b'.span_eq)
theorem uncoo (f g:Module.End K V)
    (L:V ≃ₗ[K] V) (hL:∀ v, L (f v)=g (L v)) :
    ∃ U:(Module.End K V)ˣ, g=(U:Module.End K V)*f*(↑U⁻¹:Module.End K V):=by
  let U:=(LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm L
  have hu:(U:Module.End K V)=L.toLinearMap:=rfl
  have h:(U:Module.End K V)*f=g*(U:Module.End K V):=by
    ext v
    exact hL v
  refine ⟨U, ?_⟩
  rw [h, mul_assoc, Units.mul_inv, mul_one]
end Nilpotent
section Matrices
variable {K:Type*} [Field K]
end Matrices
end PermanentBorder.NilpotentOrbits
namespace PermanentBorder.NilpotentBlocks
open Polynomial Module
open scoped DirectSum
variable {K:Type*} [Field K]
abbrev Block (e:ℕ):=K[X] ⧸ Ideal.span {(X:K[X])^e}
noncomputable def block (e:ℕ) : Basis (Fin e) K (Block (K:=K) e) :=
  (AdjoinRoot.powerBasis' (monic_X_pow e)).basis.reindex (finCongr (natDegree_X_pow e))
@[simp] theorem blockBasis_apply (e:ℕ) (i:Fin e) :
    block (K:=K) e i=Ideal.Quotient.mk _ ((X:K[X])^i.val):=by
  change ((AdjoinRoot.powerBasis' (monic_X_pow e)).basis.reindex
    (finCongr (natDegree_X_pow e))) i=AdjoinRoot.mk _ (X^i.val)
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp only [AdjoinRoot.powerBasis'_gen]
  exact (map_pow (AdjoinRoot.mk _) X i.val).symm
theorem Xsmbl (e:ℕ) (i:Fin e) :
    (X:K[X]) • block (K:=K) e i =
      if h:i.val+1 < e then block e ⟨i.val+1, h⟩ else 0:=by
  rw [blockBasis_apply]
  change Ideal.Quotient.mk _ ((X:K[X])*X^i.val)=_
  rw [← pow_succ']
  split_ifs with h
  · exact (blockBasis_apply e ⟨i.val+1, h⟩).symm
  · have he:i.val+1=e:=by omega
    rw [he]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
noncomputable def sumBasis {n:ℕ} (e:Fin n→ℕ) :
    Basis (Σ i:Fin n, Fin (e i)) K (⨁ i:Fin n, Block (K:=K) (e i)) :=
  DFinsupp.basis (fun i => block (e i))
@[simp] theorem sumBasis_apply {n:ℕ} (e:Fin n→ℕ)
    (i:Fin n) (j:Fin (e i)) :
    sumBasis (K:=K) e ⟨i,j⟩ =
      DirectSum.lof K (Fin n) (fun i => Block (K:=K) (e i)) i (block (e i) j):=by
  classical
  simp [sumBasis, DFinsupp.basis, Basis.coe_ofRepr]
  rfl
noncomputable def action {n:ℕ} (e:Fin n→ℕ) :
    Module.End K (⨁ i:Fin n, Block (K:=K) (e i)) where
  toFun x:=(X:K[X]) • x
  map_add' := smul_add _
  map_smul' := by intro a x; exact smul_comm _ _ _
@[simp] theorem action_sumBasis {n:ℕ} (e:Fin n→ℕ)
    (i:Fin n) (j:Fin (e i)) :
    action (K:=K) e (sumBasis e ⟨i,j⟩) =
      if h:j.val+1 < e i then sumBasis e ⟨i,⟨j.val+1,h⟩⟩ else 0:=by
  classical
  rw [sumBasis_apply]
  change (X:K[X]) • DirectSum.lof K (Fin n) (fun i => Block (K:=K) (e i)) i (block (e i) j)=_
  have hmap:=(DirectSum.lof K[X] (Fin n) (fun i => Block (K:=K) (e i)) i).map_smul
    (X:K[X]) (block (e i) j)
  change DirectSum.lof K (Fin n) (fun i => Block (K:=K) (e i)) i ((X:K[X]) • block (e i) j) =
    (X:K[X]) • DirectSum.lof K (Fin n) (fun i => Block (K:=K) (e i)) i
      (block (e i) j) at hmap
  rw [← hmap, Xsmbl]
  split_ifs with h
  · exact (sumBasis_apply e i ⟨j.val+1,h⟩).symm
  · exact map_zero _
def shift0 {n:ℕ} (e:Fin n→ℕ) :
    Matrix (Σ i:Fin n, Fin (e i)) (Σ i:Fin n, Fin (e i)) K :=
  fun a b => if a.1=b.1∧a.2.val=b.2.val+1 then 1 else 0
theorem toMac {n:ℕ} (e:Fin n→ℕ) :
    LinearMap.toMatrix (sumBasis (K:=K) e) (sumBasis e) (action e)=shift0 e:=by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [LinearMap.toMatrix_apply, action_sumBasis]
  split_ifs with h
  · simp only [Basis.repr_self, Finsupp.single_apply]
    by_cases hab:a=b
    · subst b
      simp [shift0, Fin.ext_iff, eq_comm]
    · have hba:b ≠ a:=Ne.symm hab
      simp [shift0, hab, hba]
  · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [shift0]
    split_ifs with hab
    · obtain ⟨rfl, hij⟩ := hab
      omega
    · rfl
end PermanentBorder.NilpotentBlocks
namespace PermanentBorder.NilpotentBlocks
open Polynomial Module
open scoped DirectSum
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
theorem toofi {W ι:Type*} [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] (b:Basis ι K W) (f:Module.End K V)
    (g:Module.End K W) (L:V ≃ₗ[K] W) (hL:∀ v, L (f v)=g (L v)) :
    LinearMap.toMatrix (b.map L.symm) (b.map L.symm) f=LinearMap.toMatrix b b g:=by
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  congr 1
  apply LinearMap.ext
  intro x
  change L (f (L.symm x))=g x
  rw [hL, L.apply_symm_apply]
theorem shbao {n:ℕ} (e:Fin n→ℕ) (f:Module.End K V)
    (L:V ≃ₗ[K] ⨁ i:Fin n, Block (K:=K) (e i))
    (hL:∀ v, L (f v)=action e (L v)) :
    ∃ b:Basis (Σ i:Fin n, Fin (e i)) K V,
      LinearMap.toMatrix b b f=shift0 e:=by
  classical
  refine ⟨(sumBasis e).map L.symm, ?_⟩
  have ht:=toofi (K:=K) (V:=V)
    (W := ⨁ i:Fin n, Block (K:=K) (e i)) (ι:=Σ i:Fin n, Fin (e i))
    (sumBasis (K:=K) e) f (action (K:=K) e) L hL
  exact ht.trans (toMac (K:=K) e)
theorem exshb0 {n:ℕ} (b₀:Basis (Fin n) K V)
    (f:Module.End K V) (hf:IsNilpotent f) :
    ∃ e:Fin n→ℕ, (∑ i, e i)=n ∧
      ∃ b:Basis (Σ i:Fin n, Fin (e i)) K V,
        LinearMap.toMatrix b b f=shift0 e:=by
  classical
  obtain ⟨e, ⟨E⟩⟩ := NilpotentOrbits.nilde b₀ f hf
  let L:V ≃ₗ[K] ⨁ i:Fin n, Block (K:=K) (e i) :=
    (Module.AEval'.of f).trans (E.restrictScalars K)
  have hL (v:V) : L (f v)=action e (L v):=by
    change E (Module.AEval'.of f (f v))=(X:K[X]) • E (Module.AEval'.of f v)
    rw [← Module.AEval'.X_smul_of, E.map_smul]
  obtain ⟨b, hb⟩ := shbao e f L hL
  refine ⟨e, ?_, b, hb⟩
  have hc:=(Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_eq_card_basis b₀)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc
end PermanentBorder.NilpotentBlocks
namespace PermanentBorder.NilpotentBlocks
open Module
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
noncomputable def indexEquiv {n:ℕ} (e:Fin n→ℕ) (he:(∑ i, e i)=n) :
    (Σ i:Fin n, Fin (e i)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using he)
noncomputable def shape {n:ℕ} (e:Fin n→ℕ) (he:(∑ i, e i)=n) :
    Matrix (Fin n) (Fin n) K :=
  (shift0 (K:=K) e).reindex (indexEquiv e he) (indexEquiv e he)
@[simp] theorem shapeMatrix_map {L:Type*} [Field L] (φ:K →+* L)
    {n:ℕ} (e:Fin n→ℕ) (he:(∑ i, e i)=n) :
    (shape (K:=K) e he).map φ=shape (K:=L) e he:=by
  ext i j
  simp [shape, Matrix.reindex_apply, shift0]
theorem exshb {n:ℕ} (b₀:Basis (Fin n) K V)
    (f:Module.End K V) (hf:IsNilpotent f) :
    ∃ e:Fin n→ℕ, ∃ he:(∑ i, e i)=n,
      ∃ b:Basis (Fin n) K V, LinearMap.toMatrix b b f=shape e he:=by
  classical
  obtain ⟨e, he, b, hb⟩ := exshb0 b₀ f hf
  refine ⟨e, he, b.reindex (indexEquiv e he), ?_⟩
  ext i j
  simpa only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
    shape, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrArg (fun M => M ((indexEquiv e he).symm i) ((indexEquiv e he).symm j)) hb
theorem macoo {n:ℕ} (A:Matrix (Fin n) (Fin n) K)
    (b:Basis (Fin n) K (Fin n→K)) :
    ∃ U:(Matrix (Fin n) (Fin n) K)ˣ,
      LinearMap.toMatrix b b (Matrix.toLinAlgEquiv' A) =
        (U:Matrix (Fin n) (Fin n) K)*A*(↑U⁻¹:Matrix (Fin n) (Fin n) K):=by
  classical
  let E:Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n→K):=Matrix.toLinAlgEquiv'
  let B:=LinearMap.toMatrix b b (E A)
  have hL (v:Fin n→K) : b.equivFun (E A v)=E B (b.equivFun v):=by
    change b.repr (E A v)=B.mulVec (b.repr v)
    exact (LinearMap.toMatrix_mulVec_repr b b (E A) v).symm
  obtain ⟨U, hU⟩ := NilpotentOrbits.uncoo (E A) (E B) b.equivFun hL
  let W:=Units.map E.symm.toRingHom.toMonoidHom U
  refine ⟨W, ?_⟩
  change B=E.symm (U:Module.End K (Fin n→K))*A *
    E.symm (↑U⁻¹:Module.End K (Fin n→K))
  have h:=congrArg E.symm hU
  simpa only [map_mul, E.symm_apply_apply] using h
theorem canif (K:Type*) [Field K] {L:Type*} [Field L]
    (φ:K →+* L) {n:ℕ} (A:Matrix (Fin n) (Fin n) L) (hA:IsNilpotent A) :
    ∃ e:Fin n→ℕ, ∃ he:(∑ i, e i)=n,
      ∃ U:(Matrix (Fin n) (Fin n) L)ˣ,
        (shape (K:=K) e he).map φ =
          (U:Matrix (Fin n) (Fin n) L)*A*(↑U⁻¹:Matrix (Fin n) (Fin n) L):=by
  obtain ⟨e, he, b, hb⟩ := exshb (Pi.basisFun L (Fin n))
    (Matrix.toLinAlgEquiv' A) (hA.map Matrix.toLinAlgEquiv')
  obtain ⟨U, hU⟩ := macoo A b
  exact ⟨e, he, U, by rw [shapeMatrix_map, ← hb]; exact hU⟩
end PermanentBorder.NilpotentBlocks
end OAI
end
section
namespace OAI
namespace PermanentBorder.CommutingPairs
open Matrix CentralizerDimension CentralizerParameters OrbitNormalization
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem nipaf {n:ℕ} (hn:0 < n)
    (A B:Matrix (Fin n) (Fin n) L) (hA:IsNilpotent A) (hB:IsNilpotent B)
    (hAB:A*B=B*A) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ (n*n - 1:ℕ) ∧
      (∀ i j, A i j ∈ F)∧(∀ i j, B i j ∈ F):=by
  classical
  have:Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hBd:B.det=0:=by
    obtain ⟨r, hr⟩ := hB
    have hd:B.det^r=0:=by rw [← Matrix.det_pow, hr, Matrix.det_zero]
    by_contra h
    exact pow_ne_zero r h hd
  obtain ⟨e, he, U, hU⟩ := NilpotentBlocks.canif K (algebraMap K L) A hA
  have hP:A*(↑U⁻¹:Matrix (Fin n) (Fin n) L) =
      (↑U⁻¹:Matrix (Fin n) (Fin n) L) *
        (NilpotentBlocks.shape (K:=K) e he).map (algebraMap K L):=by
    rw [hU, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨F, hF, hAF, hBF⟩ := nopaf A B
    (NilpotentBlocks.shape e he) U⁻¹ hP hAB hBd
  refine ⟨F, ?_, hAF, hBF⟩
  have hpos:0 < n*n:=Nat.mul_pos hn hn
  have hc:n*n=(n*n - 1)+1:=by omega
  rw [hc, Nat.cast_add, Nat.cast_one] at hF
  exact Cardinal.lt_natCast_add_one_iff.mp hF
end PermanentBorder.CommutingPairs
namespace PermanentBorder.FieldParameters
open Algebra MvPolynomial
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
theorem adtrl0 {n:ℕ} (x:Fin n→L) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range x)) ≤ (n:Cardinal):=by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h:=trdeg_le_of_surjective (MvPolynomial.aeval (R:=K) x).rangeRestrict
    (AlgHom.rangeRestrict_surjective (MvPolynomial.aeval (R:=K) x))
  simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] using h
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem field_adjoin_trdeg_le {n:ℕ} (x:Fin n→L) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (n:Cardinal):=by
  rw [← trdeg_add_eq K (Algebra.adjoin K (Set.range x)),
    trdeg_eq_zero (R:=Algebra.adjoin K (Set.range x)), add_zero]
  exact adtrl0 x
theorem extfi {p n:ℕ} (F:IntermediateField K L)
    (hF:Algebra.trdeg K F ≤ (p:Cardinal)) (x:Fin n→L) :
    ∃ E:IntermediateField K L,
      F ≤ E∧Algebra.trdeg K E ≤ (p+n:ℕ)∧(∀ i, x i ∈ E):=by
  let T:=IntermediateField.adjoin F (Set.range x)
  let E:=T.restrictScalars K
  have:FaithfulSMul F T:=(faithfulSMul_iff_algebraMap_injective F T).mpr
    (algebraMap F T).injective
  have:FaithfulSMul K F:=(faithfulSMul_iff_algebraMap_injective K F).mpr
    (algebraMap K F).injective
  have hFE:F ≤ E:=by
    intro y hy
    exact T.algebraMap_mem ⟨y, hy⟩
  have hx:∀ i, x i ∈ E:=fun i => IntermediateField.subset_adjoin F _ (Set.mem_range_self i)
  refine ⟨E, hFE, ?_, hx⟩
  calc
    Algebra.trdeg K E=Algebra.trdeg K F+Algebra.trdeg F T:=(trdeg_add_eq K F (A:=T)).symm
    _ ≤ (p:Cardinal)+n:=add_le_add hF (field_adjoin_trdeg_le (K:=F) x)
    _=(p+n:ℕ):=by simp only [Nat.cast_add]
end PermanentBorder.FieldParameters
namespace PermanentBorder.GenericMatrix
open Matrix MvPolynomial
universe u
variable (L:Type u) [Field L] (n:ℕ)
abbrev CoordinateRing:=MvPolynomial (Fin n × Fin n) L
abbrev Funct:=FractionRing (CoordinateRing L n)
noncomputable def coordinateMatrix:Matrix (Fin n) (Fin n) (CoordinateRing L n) :=
  fun i j => X (i,j)
noncomputable def gener3:Matrix (Fin n) (Fin n) (Funct L n) :=
  (coordinateMatrix L n).map (algebraMap (CoordinateRing L n) (Funct L n))
theorem coden:(coordinateMatrix L n).det ≠ 0:=by
  intro h
  let f:CoordinateRing L n →ₐ[L] L:=aeval (fun ij => (1:Matrix (Fin n) (Fin n) L) ij.1 ij.2)
  have he:(coordinateMatrix L n).map f=(1:Matrix (Fin n) (Fin n) L):=by
    ext i j
    exact aeval_X _ _
  have hh:=congrArg f h
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he, Matrix.det_one, map_zero] at hh
  exact one_ne_zero hh
theorem geden:(gener3 L n).det ≠ 0:=by
  change ((algebraMap (CoordinateRing L n) (Funct L n)).mapMatrix
    (coordinateMatrix L n)).det ≠ 0
  rw [← RingHom.map_det]
  exact fun h => coden L n
    ((IsFractionRing.injective (CoordinateRing L n) (Funct L n)) (by simpa using h))
noncomputable def gener4:(Matrix (Fin n) (Fin n) (Funct L n))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (geden L n))).unit
@[simp] theorem genericUnit_val:(gener4 L n:Matrix (Fin n) (Fin n) (Funct L n)) =
    gener3 L n:=IsUnit.unit_spec _
theorem reltr:Algebra.trdeg L (Funct L n)=(n*n:ℕ):=by
  have:Algebra.IsAlgebraic (CoordinateRing L n) (Funct L n) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (CoordinateRing L n))
  have:FaithfulSMul (CoordinateRing L n) (Funct L n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsFractionRing.injective (CoordinateRing L n) (Funct L n))
  rw [← trdeg_add_eq L (CoordinateRing L n), trdeg_eq_zero (R:=CoordinateRing L n), add_zero]
  simp only [CoordinateRing, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_prod,
    Cardinal.mk_fin, Cardinal.lift_mul, Cardinal.lift_natCast, Nat.cast_mul]
theorem fieqt0 (K:Type u) [Field K] [Algebra K L]
    (E:IntermediateField K (Funct L n))
    (hc:∀ x:L, algebraMap L (Funct L n) x ∈ E)
    (hx:∀ i j, gener3 L n i j ∈ E) : E = ⊤ := by
  have hp:∀ p:CoordinateRing L n,
      algebraMap (CoordinateRing L n) (Funct L n) p ∈ E:=by
    intro p
    induction p using MvPolynomial.induction_on with
    | C x =>
      change algebraMap (CoordinateRing L n) (Funct L n)
        (algebraMap L (CoordinateRing L n) x) ∈ E
      rw [← IsScalarTower.algebraMap_apply]
      exact hc x
    | add p q hp hq =>
      rw [map_add]
      exact E.add_mem hp hq
    | mul_X p ij hp =>
      rw [map_mul]
      exact E.mul_mem hp (hx ij.1 ij.2)
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨p, q, _, hz⟩ := IsFractionRing.div_surjective (CoordinateRing L n) z
  rw [← hz]
  exact E.div_mem (hp p) (hp q)
end PermanentBorder.GenericMatrix
namespace PermanentBorder.CyclicFrames
open Matrix
variable {K L ι:Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
def Monom (r s:ι→ℕ) (A B:Matrix ι ι L) (v:ι→L) : Prop :=
  ∀ i, (A^r i*B^s i).mulVec v=Pi.single i 1
theorem recfr (r s:ι→ℕ) (A B A' B' Q:Matrix ι ι L)
    (v v' : ι→L) (hb:Monom r s A B v)
    (hA:A' * Q=Q*A) (hB:B' * Q=Q*B) (hv:v' = Q.mulVec v) :
    ∀ i j, Q i j=((A' ^ r j*B' ^ s j).mulVec v') i:=by
  intro i j
  have hpa:Q*A^r j=A' ^ r j*Q:=(SemiconjBy.pow_right hA.symm _)
  have hpb:Q*B^s j=B' ^ s j*Q:=(SemiconjBy.pow_right hB.symm _)
  have hm:(A' ^ r j*B' ^ s j)*Q=Q*(A^r j*B^s j):=by
    rw [mul_assoc, ← hpb, ← mul_assoc, ← hpa, mul_assoc]
  rw [hv, Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hb j,
    Matrix.mulVec_single]
  simp
theorem pow_mem (F:IntermediateField K L) (A:Matrix ι ι L)
    (hA:∀ i j, A i j ∈ F) (r:ℕ) : ∀ i j, (A^r) i j ∈ F:=by
  induction r with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ r hr =>
    rw [pow_succ]
    exact MatrixSubfield.mul_mem F _ _ hr hA
omit [DecidableEq ι] in
theorem mulVec_mem (F:IntermediateField K L) (A:Matrix ι ι L) (v:ι→L)
    (hA:∀ i j, A i j ∈ F) (hv:∀ i, v i ∈ F) : ∀ i, A.mulVec v i ∈ F:=by
  intro i
  exact F.sum_mem fun j _ => F.mul_mem (hA i j) (hv j)
theorem frame (F:IntermediateField K L) (r s:ι→ℕ)
    (A B A' B' Q:Matrix ι ι L) (v v' : ι→L)
    (hb:Monom r s A B v)
    (hA:A' * Q=Q*A) (hB:B' * Q=Q*B) (hv:v' = Q.mulVec v)
    (hAF:∀ i j, A' i j ∈ F) (hBF:∀ i j, B' i j ∈ F) (hvF:∀ i, v' i ∈ F) :
    ∀ i j, Q i j ∈ F:=by
  intro i j
  rw [recfr r s A B A' B' Q v v' hb hA hB hv i j]
  exact mulVec_mem F _ _ (MatrixSubfield.mul_mem F _ _
    (pow_mem F A' hAF (r j)) (pow_mem F B' hBF (s j))) hvF i
theorem orime (F:IntermediateField K L)
    (A B A' B' : Matrix ι ι L) (Q:(Matrix ι ι L)ˣ) (v v' : ι→L)
    (hA:A' * (Q:Matrix ι ι L)=(Q:Matrix ι ι L)*A)
    (hB:B' * (Q:Matrix ι ι L)=(Q:Matrix ι ι L)*B)
    (hv:v' = (Q:Matrix ι ι L).mulVec v)
    (hQF:∀ i j, (Q:Matrix ι ι L) i j ∈ F)
    (hAF:∀ i j, A' i j ∈ F) (hBF:∀ i j, B' i j ∈ F) (hvF:∀ i, v' i ∈ F) :
    (∀ i j, A i j ∈ F)∧(∀ i j, B i j ∈ F)∧(∀ i, v i ∈ F):=by
  have hQiF:=MatrixSubfield.uninm F Q hQF
  have he (M M' : Matrix ι ι L) (hM:M' * (Q:Matrix ι ι L)=(Q:Matrix ι ι L)*M) :
      M=(↑Q⁻¹:Matrix ι ι L)*(M' * (Q:Matrix ι ι L)):=by
    rw [hM, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [he A A' hA]
    exact MatrixSubfield.mul_mem F _ _ hQiF (MatrixSubfield.mul_mem F _ _ hAF hQF)
  · rw [he B B' hB]
    exact MatrixSubfield.mul_mem F _ _ hQiF (MatrixSubfield.mul_mem F _ _ hBF hQF)
  · have hev:v=(↑Q⁻¹:Matrix ι ι L).mulVec v' := by
      rw [hv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [hev]
    exact mulVec_mem F _ _ hQiF hvF
end PermanentBorder.CyclicFrames
namespace PermanentBorder.CyclicFrames
open Matrix
variable {K L ι:Type*} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
theorem Monom.map (f:K →+* L) {r s:ι→ℕ}
    {A B:Matrix ι ι K} {v:ι→K} (h:Monom r s A B v) :
    Monom r s (A.map f) (B.map f) (f ∘ v):=by
  intro i
  have hh:=congrArg (fun w:ι→K => f ∘ w) (h i)
  ext j
  have hj:=congrFun hh j
  change f (((A^r i*B^s i).mulVec v) j)=f ((Pi.single i (1:K) : ι→K) j) at hj
  rw [RingHom.map_mulVec, Matrix.map_mul] at hj
  have hpa:(A^r i).map f=(A.map f)^r i:=(f.mapMatrix.map_pow A _)
  have hpb:(B^s i).map f=(B.map f)^s i:=(f.mapMatrix.map_pow B _)
  rw [hpa, hpb] at hj
  rw [hj]
  by_cases hij:j=i
  · subst j
    simp
  · simp [hij]
def conju (Q:(Matrix ι ι L)ˣ) : Matrix ι ι L →+* Matrix ι ι L where
  toFun A:=(Q:Matrix ι ι L)*A*(↑Q⁻¹:Matrix ι ι L)
  map_zero' := by simp
  map_one' := by simp
  map_add' A B:=by simp only [mul_add, add_mul]
  map_mul' A B:=by
    simp only [mul_assoc]
    rw [← mul_assoc (↑Q⁻¹:Matrix ι ι L) (↑Q:Matrix ι ι L),
      Units.inv_mul, one_mul]
theorem conin (Q:(Matrix ι ι L)ˣ) (A:Matrix ι ι L) :
    conju Q A*(Q:Matrix ι ι L)=(Q:Matrix ι ι L)*A:=by
  change ((Q:Matrix ι ι L)*A*(↑Q⁻¹:Matrix ι ι L)) *
    (Q:Matrix ι ι L)=(Q:Matrix ι ι L)*A
  rw [mul_assoc, Units.inv_mul, mul_one]
end PermanentBorder.CyclicFrames
namespace PermanentBorder.PunctualCharts
open Matrix Algebra CyclicFrames
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
def tripl {n:ℕ} (A B:Matrix (Fin n) (Fin n) L) (v:Fin n→L) : Set L :=
  (Set.range fun ij:Fin n × Fin n => A ij.1 ij.2) ∪
  (Set.range fun ij:Fin n × Fin n => B ij.1 ij.2) ∪ Set.range v
theorem gechf {n:ℕ} (hn:0 < n)
    (r s:Fin n→ℕ) (A B:Matrix (Fin n) (Fin n) L) (v:Fin n→L)
    (hA:IsNilpotent A) (hB:IsNilpotent B) (hAB:A*B=B*A)
    (hb:Monom r s A B v)
    (hgen:IntermediateField.adjoin K (tripl A B v) = ⊤) :
    Algebra.trdeg K L ≤ (n - 1:ℕ):=by
  classical
  let T:=GenericMatrix.Funct L n
  let f:=algebraMap L T
  let Q:=GenericMatrix.gener4 L n
  let A₀:Matrix (Fin n) (Fin n) T:=A.map f
  let B₀:Matrix (Fin n) (Fin n) T:=B.map f
  let v₀:Fin n→T:=f ∘ v
  let A' := conju Q A₀
  let B' := conju Q B₀
  let v' := (Q:Matrix (Fin n) (Fin n) T).mulVec v₀
  have hA' : IsNilpotent A' := (hA.map f.mapMatrix).map (conju Q)
  have hB' : IsNilpotent B' := (hB.map f.mapMatrix).map (conju Q)
  have hAB' : A' * B' = B' * A' := by
    exact ((Commute.map (show Commute A B from hAB) f.mapMatrix).map (conju Q)).eq
  obtain ⟨F, hF, hAF, hBF⟩ := CommutingPairs.nipaf (K:=K) hn A' B'
    hA' hB' hAB'
  obtain ⟨E, hFE, hE, hvE⟩ := FieldParameters.extfi F hF v'
  have hAE:∀ i j, A' i j ∈ E:=fun i j => hFE (hAF i j)
  have hBE:∀ i j, B' i j ∈ E:=fun i j => hFE (hBF i j)
  have hb₀:Monom r s A₀ B₀ v₀:=hb.map f
  have hAQ:=conin Q A₀
  have hBQ:=conin Q B₀
  have hQE:∀ i j, (Q:Matrix (Fin n) (Fin n) T) i j ∈ E :=
    frame E r s A₀ B₀ A' B' Q v₀ v' hb₀ hAQ hBQ rfl hAE hBE hvE
  obtain ⟨hA₀E, hB₀E, hv₀E⟩ := orime E A₀ B₀ A' B' Q v₀ v' hAQ hBQ
    rfl hQE hAE hBE hvE
  have hc:∀ x:L, algebraMap L T x ∈ E:=by
    have hle:IntermediateField.adjoin K (tripl A B v) ≤
        IntermediateField.comap (IsScalarTower.toAlgHom K L T) E:=by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro x ((⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩) | ⟨i, rfl⟩)
      · exact hA₀E i j
      · exact hB₀E i j
      · exact hv₀E i
    rw [hgen] at hle
    exact fun x => hle (IntermediateField.mem_top)
  have htop:E = ⊤ := GenericMatrix.fieqt0 L n K E hc (by
    simpa only [Q, GenericMatrix.genericUnit_val] using hQE)
  have hT:Algebra.trdeg K T ≤ (n*n - 1+n:ℕ):=by
    rw [htop, (IntermediateField.topEquiv (F:=K) (E:=T)).trdeg_eq] at hE
    exact hE
  have:FaithfulSMul K L:=(faithfulSMul_iff_algebraMap_injective K L).mpr
    (algebraMap K L).injective
  have:FaithfulSMul L T:=(faithfulSMul_iff_algebraMap_injective L T).mpr
    (algebraMap L T).injective
  rw [← trdeg_add_eq K L, GenericMatrix.reltr] at hT
  have heq:n*n - 1+n=(n - 1)+n*n:=by
    have hp:0 < n*n:=Nat.mul_pos hn hn
    omega
  rw [heq, Nat.cast_add] at hT
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.natCast_lt_aleph0)).mp hT
end PermanentBorder.PunctualCharts
namespace PermanentBorder.PunctualCharts
open Matrix Algebra CyclicFrames
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
theorem chart_field_bound {n:ℕ} (hn:0 < n)
    (r s:Fin n→ℕ) (A B:Matrix (Fin n) (Fin n) L) (v:Fin n→L)
    (hA:IsNilpotent A) (hB:IsNilpotent B) (hAB:A*B=B*A)
    (hb:Monom r s A B v) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ (n - 1:ℕ) ∧
      (∀ i j, A i j ∈ F)∧(∀ i j, B i j ∈ F)∧(∀ i, v i ∈ F):=by
  classical
  let F:=IntermediateField.adjoin K (tripl A B v)
  have hAF:∀ i j, A i j ∈ F:=fun i j => IntermediateField.subset_adjoin K _
    (Or.inl (Or.inl (Set.mem_range_self (i,j))))
  have hBF:∀ i j, B i j ∈ F:=fun i j => IntermediateField.subset_adjoin K _
    (Or.inl (Or.inr (Set.mem_range_self (i,j))))
  have hvF:∀ i, v i ∈ F:=fun i => IntermediateField.subset_adjoin K _
    (Or.inr (Set.mem_range_self i))
  let A₀:Matrix (Fin n) (Fin n) F:=fun i j => ⟨A i j, hAF i j⟩
  let B₀:Matrix (Fin n) (Fin n) F:=fun i j => ⟨B i j, hBF i j⟩
  let v₀:Fin n→F:=fun i => ⟨v i, hvF i⟩
  let f:=(algebraMap F L).mapMatrix (m:=Fin n)
  have hf:Function.Injective f:=by
    intro P Q h
    ext i j
    exact congrFun (congrFun h i) j
  have hfA:f A₀=A:=rfl
  have hfB:f B₀=B:=rfl
  have hA₀:IsNilpotent A₀:=by
    obtain ⟨d, hd⟩ := hA
    refine ⟨d, hf ?_⟩
    rw [map_pow, hfA, map_zero, hd]
  have hB₀:IsNilpotent B₀:=by
    obtain ⟨d, hd⟩ := hB
    refine ⟨d, hf ?_⟩
    rw [map_pow, hfB, map_zero, hd]
  have hAB₀:A₀*B₀=B₀*A₀:=by
    apply hf
    rw [map_mul, map_mul, hfA, hfB, hAB]
  have hb₀:Monom r s A₀ B₀ v₀:=by
    intro i
    ext j
    have he:=congrFun (hb i) j
    have hh:=(algebraMap F L).map_mulVec (A₀^r i*B₀^s i) v₀ j
    have hp:(A₀^r i*B₀^s i).map (algebraMap F L)=A^r i*B^s i:=by
      change f (A₀^r i*B₀^s i)=_
      rw [map_mul, map_pow, map_pow, hfA, hfB]
    rw [hp] at hh
    change algebraMap F L ((A₀^r i*B₀^s i).mulVec v₀ j)=_
    rw [hh]
    change ((A^r i*B^s i).mulVec v) j=_
    rw [he]
    by_cases hij:j=i
    · subst j
      simp
    · simp [hij]
  have hgen:IntermediateField.adjoin K (tripl A₀ B₀ v₀) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have him:F.val '' tripl A₀ B₀ v₀=tripl A B v:=by
      simp only [tripl, Set.image_union, ← Set.range_comp]
      rfl
    rw [him]
    change F=(⊤ : IntermediateField K F).map F.val
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩, IntermediateField.mem_top, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact x.property
  exact ⟨F, gechf hn r s A₀ B₀ v₀ hA₀ hB₀ hAB₀ hb₀ hgen,
    hAF, hBF, hvF⟩
end PermanentBorder.PunctualCharts
end OAI
end
section
namespace OAI
namespace PermanentBorder.CurveParameters
open Matrix Algebra MvPolynomial CyclicFrames
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [Infinite K]
omit [Infinite K] in
theorem sufib (p:MvPolynomial (Fin 2) K) (hp:p ≠ 0)
    (x:Fin 2→L) (hx:aeval x p=0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (1:Cardinal):=by
  have h:=ParameterBounds.fiadt x p hp hx
  apply Cardinal.lt_natCast_add_one_iff.mp
  convert h using 1
  norm_num
theorem exbyc {p₀ n:ℕ} (F:IntermediateField K L)
    (hF:Algebra.trdeg K F ≤ (p₀:Cardinal))
    (p:MvPolynomial (Fin 2) K) (hp:p ≠ 0)
    (x:Fin 2→L) (hx:aeval x p=0) (hn:0 < n)
    (r s:Fin n→ℕ) (A B:Matrix (Fin n) (Fin n) L) (v:Fin n→L)
    (hA:IsNilpotent A) (hB:IsNilpotent B) (hAB:A*B=B*A)
    (hb:Monom r s A B v) :
    ∃ E:IntermediateField K L,
      F ≤ E∧Algebra.trdeg K E ≤ (p₀+n:ℕ) ∧
      (∀ i, x i ∈ E)∧(∀ i j, A i j ∈ E) ∧
      (∀ i j, B i j ∈ E)∧(∀ i, v i ∈ E):=by
  have:Infinite F:=Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
  let pF:=MvPolynomial.map (algebraMap K F) p
  have hpF:pF ≠ 0:=by
    exact fun h => hp ((MvPolynomial.map_injective _ (algebraMap K F).injective)
      (by simpa only [map_zero] using h))
  have hxF:aeval (R:=F) x pF=0:=by
    change eval₂ (algebraMap F L) x (MvPolynomial.map (algebraMap K F) p)=0
    rw [MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K F L]
    exact hx
  let T:=IntermediateField.adjoin F (Set.range x)
  have:IsScalarTower K T L:=IsScalarTower.of_algebraMap_eq' (by ext z; rfl)
  have:Infinite T:=Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  have hT:Algebra.trdeg F T ≤ (1:Cardinal):=sufib pF hpF x hxF
  obtain ⟨U,hU,hAU,hBU,hvU⟩ := PunctualCharts.chart_field_bound (K:=T)
    hn r s A B v hA hB hAB hb
  have:FaithfulSMul T U:=(faithfulSMul_iff_algebraMap_injective T U).mpr
    (algebraMap T U).injective
  let E:=U.restrictScalars K
  have:FaithfulSMul K F:=(faithfulSMul_iff_algebraMap_injective K F).mpr
    (algebraMap K F).injective
  have:FaithfulSMul F T:=(faithfulSMul_iff_algebraMap_injective F T).mpr
    (algebraMap F T).injective
  have:FaithfulSMul K T:=(faithfulSMul_iff_algebraMap_injective K T).mpr
    (algebraMap K T).injective
  have hFE:F ≤ E:=by
    intro z hz
    exact U.algebraMap_mem (algebraMap F T ⟨z,hz⟩)
  have hxE:∀ i, x i ∈ E:=fun i =>
    U.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩
  refine ⟨E,hFE,?_,hxE,hAU,hBU,hvU⟩
  calc
    Algebra.trdeg K E=Algebra.trdeg K T+Algebra.trdeg T U :=
      (trdeg_add_eq K T (A:=U)).symm
    _=(Algebra.trdeg K F+Algebra.trdeg F T)+Algebra.trdeg T U:=by
      rw [trdeg_add_eq K F (A:=T)]
    _ ≤ ((p₀:Cardinal)+1)+(n-1:ℕ):=add_le_add (add_le_add hF hT) hU
    _=(p₀+n:ℕ):=by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hn, ← Nat.cast_add]
end PermanentBorder.CurveParameters
namespace PermanentBorder.CurveParameters
open Matrix Algebra MvPolynomial CyclicFrames
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
structure LocalChart (p:MvPolynomial (Fin 2) K) where
  length:ℕ
  positive:0 < length
  support:Fin 2→L
  on_curve:aeval support p=0
  r:Fin length→ℕ
  s:Fin length→ℕ
  A:Matrix (Fin length) (Fin length) L
  B:Matrix (Fin length) (Fin length) L
  v:Fin length→L
  nilA:IsNilpotent A
  nilB:IsNilpotent B
  commutes:A*B=B*A
  basis_eq:Monom r s A B v
namespace LocalChart
variable {p:MvPolynomial (Fin 2) K}
def InField (D:LocalChart (L:=L) p) (F:IntermediateField K L) : Prop :=
  (∀ i, D.support i ∈ F)∧(∀ i j, D.A i j ∈ F) ∧
  (∀ i j, D.B i j ∈ F)∧(∀ i, D.v i ∈ F)
theorem InField.mono {D:LocalChart (L:=L) p} {F E:IntermediateField K L}
    (h:D.InField F) (hFE:F ≤ E) : D.InField E :=
  ⟨fun i => hFE (h.1 i),fun i j => hFE (h.2.1 i j),
    fun i j => hFE (h.2.2.1 i j),fun i => hFE (h.2.2.2 i)⟩
theorem extend [Infinite K] (D:LocalChart (L:=L) p) (hp:p ≠ 0)
    {b:ℕ} (F:IntermediateField K L) (hF:Algebra.trdeg K F ≤ (b:Cardinal)) :
    ∃ E:IntermediateField K L,
      F ≤ E∧Algebra.trdeg K E ≤ (b+D.length:ℕ)∧D.InField E :=
  exbyc F hF p hp D.support D.on_curve D.positive D.r D.s D.A D.B D.v
    D.nilA D.nilB D.commutes D.basis_eq
end LocalChart
theorem exbyf [Infinite K] {κ:Type*}
    {p:MvPolynomial (Fin 2) K} (hp:p ≠ 0)
    (D:κ→LocalChart (L:=L) p) (t:Finset κ)
    {b:ℕ} (F:IntermediateField K L) (hF:Algebra.trdeg K F ≤ (b:Cardinal)) :
    ∃ E:IntermediateField K L,
      F ≤ E∧Algebra.trdeg K E ≤ (b + ∑ i ∈ t, (D i).length:ℕ) ∧
      ∀ i ∈ t, (D i).InField E:=by
  classical
  induction t using Finset.induction_on generalizing b F with
  | empty =>
    exact ⟨F,le_rfl,by simpa using hF,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨T,hFT,hT,hDT⟩ := (D i).extend hp F hF
    obtain ⟨E,hTE,hE,hDE⟩ := ih T hT
    refine ⟨E,hFT.trans hTE,?_,?_⟩
    · simpa only [Finset.sum_insert hi, Nat.add_assoc] using hE
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjt
      · subst j
        exact hDT.mono hTE
      · exact hDE j hjt
end PermanentBorder.CurveParameters
namespace PermanentBorder.FiniteAlgebras
open Module
variable (L R:Type*) [Field L] [CommRing R] [Algebra L R] [Module.Finite L R]
include L in
theorem artinian:IsArtinianRing R:=isArtinian_of_tower L inferInstance
theorem mapon (m:MaximalSpectrum R) {e:ℕ} (he:0 < e) :
    m.asIdeal^e ≠ ⊤ := by
  intro h
  exact m.isMaximal.ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self he.ne'))
end PermanentBorder.FiniteAlgebras
namespace PermanentBorder.FiniteAlgebras
open Module MvPolynomial
variable (L R:Type*) [Field L] [CommRing R] [Algebra L R]
  [Module.Finite L R] [IsAlgClosed L]
noncomputable def resid (m:MaximalSpectrum R) :
    L ≃ₐ[L] R ⧸ m.asIdeal:=by
  have:m.asIdeal.IsMaximal:=m.isMaximal
  let _:Field (R ⧸ m.asIdeal):=Ideal.Quotient.field m.asIdeal
  exact AlgEquiv.ofBijective (Algebra.ofId L (R ⧸ m.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
noncomputable def residue (m:MaximalSpectrum R) : R →ₐ[L] L :=
  (resid L R m).symm.toAlgHom.comp (Ideal.Quotient.mkₐ L m.asIdeal)
theorem surem (m:MaximalSpectrum R) (x:R) :
    x - algebraMap L R (residue L R m x) ∈ m.asIdeal:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  change Ideal.Quotient.mk m.asIdeal x - resid L R m
    ((resid L R m).symm (Ideal.Quotient.mk m.asIdeal x))=0
  rw [AlgEquiv.apply_symm_apply, sub_self]
theorem resni (m:MaximalSpectrum R) (e:ℕ) (x:R) :
    IsNilpotent (Ideal.Quotient.mk (m.asIdeal^e) x -
      algebraMap L (R ⧸ m.asIdeal^e) (residue L R m x)):=by
  refine ⟨e,?_⟩
  change (Ideal.Quotient.mk (m.asIdeal^e)
    (x - algebraMap L R (residue L R m x)))^e=0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (surem L R m x) e
noncomputable def suppo (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) : Fin 2→L:=fun i => residue L R m (q (X i))
theorem suonc (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) (p:MvPolynomial (Fin 2) L) (hp:q p=0) :
    aeval (suppo L R q m) p=0:=by
  have h:(residue L R m).comp q=aeval (suppo L R q m):=by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, suppo]
  rw [← h, AlgHom.comp_apply, hp, map_zero]
end PermanentBorder.FiniteAlgebras
namespace PermanentBorder.PlaneTranslations
open MvPolynomial
variable {L:Type*} [CommRing L]
noncomputable def trans0 (a:Fin 2→L) :
    MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
  aeval fun i => X i+C (a i)
@[simp] theorem translate_X (a:Fin 2→L) (i:Fin 2) :
    trans0 a (X i)=X i+C (a i):=aeval_X _ _
@[simp] theorem translate_C (a:Fin 2→L) (c:L) :
    trans0 a (C c)=C c:=by exact (trans0 a).commutes c
theorem traco (a b:Fin 2→L) :
    (trans0 a).comp (trans0 b)=trans0 (a+b):=by
  ext i
  simp only [AlgHom.comp_apply, translate_X, map_add, translate_C, Pi.add_apply, map_add]
  simp only [add_assoc]
noncomputable def equivalence (a:Fin 2→L) :
    MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
  AlgEquiv.ofAlgHom (trans0 a) (trans0 (-a))
    (by rw [traco]; ext i; simp)
    (by rw [traco]; ext i; simp)
end PermanentBorder.PlaneTranslations
namespace PermanentBorder.FinitePlaneFrames
open MvPolynomial Module Matrix
variable {L S:Type*} [Field L] [CommRing S] [Algebra L S]
noncomputable def repre {n:ℕ} (b:Basis (Fin n) L S) :
    S →ₐ[L] Matrix (Fin n) (Fin n) L :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul L S)
noncomputable def unitV {n:ℕ} (b:Basis (Fin n) L S) : Fin n→L:=b.equivFun 1
theorem aconu {n:ℕ} (b:Basis (Fin n) L S) (x:S) :
    (repre b x).mulVec (unitV b)=b.equivFun x:=by
  change ((LinearMap.toMatrix b b) (Algebra.lmul L S x)).mulVec
    (fun i => b.repr 1 i)=_
  rw [LinearMap.toMatrix_mulVec_repr]
  simp only [Module.Basis.equivFun_apply]
  change (fun i => b.repr (x*1) i)=_
  rw [mul_one]
theorem exmob [Module.Finite L S]
    (q:MvPolynomial (Fin 2) L →ₐ[L] S) (hq:Function.Surjective q) :
    ∃ (b:Basis (Fin (finrank L S)) L S) (r s:Fin (finrank L S)→ℕ),
      ∀ i, b i=q (X 0^r i*X 1^s i):=by
  classical
  let μ:=q.toLinearMap ∘ (MvPolynomial.basisMonomials (Fin 2) L)
  have hsp:Submodule.span L (Set.range μ) = ⊤ := by
    rw [show Set.range μ=q.toLinearMap '' Set.range (MvPolynomial.basisMonomials (Fin 2) L) from
      Set.range_comp _ _]
    rw [← Submodule.map_span, (MvPolynomial.basisMonomials (Fin 2) L).span_eq,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hq
  have hdim:finrank L (Submodule.span L (Set.range μ))=finrank L S:=by
    rw [hsp, finrank_top]
  obtain ⟨f,hmem,hspan,hind⟩ : ∃ f:Fin (finrank L S)→S,
      (∀ i, f i ∈ Set.range μ)∧Submodule.span L (Set.range f) = ⊤ ∧
        LinearIndependent L f:=by
    have he:=Submodule.exists_fun_fin_finrank_span_eq L (Set.range μ)
    rw [hdim] at he
    simpa only [hsp] using he
  choose e he using hmem
  let b:=Basis.mk hind (le_of_eq hspan.symm)
  refine ⟨b,fun i => e i 0,fun i => e i 1,?_⟩
  intro i
  rw [show b i=f i from Basis.mk_apply hind (le_of_eq hspan.symm) i, ← he i]
  change q (monomial (e i) 1)=_
  congr 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_two]
  · simp
end PermanentBorder.FinitePlaneFrames
namespace PermanentBorder.FiniteAlgebras
open Module MvPolynomial Matrix FinitePlaneFrames
variable (L R:Type*) [Field L] [CommRing R] [Algebra L R]
  [Module.Finite L R] [IsAlgClosed L]
noncomputable def localHom (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) (e:ℕ) :
    MvPolynomial (Fin 2) L →ₐ[L] R ⧸ m.asIdeal^e :=
  (Ideal.Quotient.mkₐ L (m.asIdeal^e)).comp q
noncomputable def shift (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) (e:ℕ) :
    MvPolynomial (Fin 2) L →ₐ[L] R ⧸ m.asIdeal^e :=
  (localHom L R q m e).comp (PlaneTranslations.trans0 (-suppo L R q m))
theorem shiX (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) (e:ℕ) (i:Fin 2) :
    shift L R q m e (X i)=localHom L R q m e (X i) -
      algebraMap L (R ⧸ m.asIdeal^e) (suppo L R q m i):=by
  simp only [shift, AlgHom.comp_apply, PlaneTranslations.translate_X,
    map_add, Pi.neg_apply, map_neg]
  rw [show (localHom L R q m e) (C (suppo L R q m i)) =
    algebraMap L (R ⧸ m.asIdeal^e) (suppo L R q m i) from
      (localHom L R q m e).commutes _]
  exact (sub_eq_add_neg _ _).symm
theorem shisu (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (hq:Function.Surjective q) (m:MaximalSpectrum R) (e:ℕ) :
    Function.Surjective (shift L R q m e) :=
  Ideal.Quotient.mk_surjective.comp (hq.comp
    (PlaneTranslations.equivalence (-suppo L R q m)).surjective)
theorem shXni (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (m:MaximalSpectrum R) (e:ℕ) (i:Fin 2) :
    IsNilpotent (shift L R q m e (X i)):=by
  rw [shiX]
  exact resni L R m e (q (X i))
omit [IsAlgClosed L] in
theorem lolep (m:MaximalSpectrum R) {e:ℕ} (he:0 < e) :
    0 < finrank L (R ⧸ m.asIdeal^e):=by
  have:Nontrivial (R ⧸ m.asIdeal^e) :=
    Ideal.Quotient.nontrivial_iff.mpr (mapon R m he)
  exact finrank_pos
theorem lomoc0 (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (hq:Function.Surjective q) (m:MaximalSpectrum R) (e:ℕ) :
    ∃ (b:Basis (Fin (finrank L (R ⧸ m.asIdeal^e))) L (R ⧸ m.asIdeal^e))
      (r s:Fin (finrank L (R ⧸ m.asIdeal^e))→ℕ),
      CyclicFrames.Monom r s
        (repre b (shift L R q m e (X 0)))
        (repre b (shift L R q m e (X 1))) (unitV b):=by
  obtain ⟨b,r,s,hb⟩ := FinitePlaneFrames.exmob
    (shift L R q m e) (shisu L R q hq m e)
  refine ⟨b,r,s,?_⟩
  intro i
  have h:(repre b (shift L R q m e (X 0)))^r i *
      (repre b (shift L R q m e (X 1)))^s i =
      repre b (shift L R q m e (X 0^r i*X 1^s i)):=by
    simp only [map_mul, map_pow]
  rw [h, aconu, ← hb i]
  ext j
  simpa only [Pi.single_apply, eq_comm] using b.equivFun_self i j
end PermanentBorder.FiniteAlgebras
namespace PermanentBorder.FiniteAlgebras
open Module
variable (L R:Type*) [Field L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem excal :
    ∃ e:ℕ, 0 < e ∧ ∃ E:R ≃ₐ[L] ∀ m:MaximalSpectrum R, R ⧸ m.asIdeal^e,
      ∀ x m, E x m=Ideal.Quotient.mk (m.asIdeal^e) x:=by
  have:IsArtinianRing R:=artinian L R
  obtain ⟨e,he⟩ := IsArtinianRing.isNilpotent_nilradical (R:=R)
  have he' : nilradical R^(e+1) = ⊥ := by rw [pow_succ, he]; simp
  let E:=((AlgEquiv.quotientBot R R).symm.trans
    ((Ideal.quotientEquivAlgOfEq R he'.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R (e+1)))).restrictScalars L
  exact ⟨e+1, Nat.zero_lt_succ e, E, fun _ _ => rfl⟩
end PermanentBorder.FiniteAlgebras
namespace PermanentBorder.BasisFieldRecovery
open Module Matrix
variable {K L S ι κ:Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
omit [Fintype ι] in
theorem repr_mem (F:IntermediateField K L) (b:Basis ι L S) (c:Basis κ L S)
    (hbc:∀ i j, c.repr (b j) i ∈ F) (x:S) (hx:∀ i, c.repr x i ∈ F) :
    ∀ j, b.repr x j ∈ F:=by
  classical
  let e:=b.indexEquiv c
  let b' := b.reindex e
  let P:(Matrix κ κ L)ˣ :=
    ⟨c.toMatrix b', b'.toMatrix c,
      c.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip c⟩
  have hP:∀ i j, (P:Matrix κ κ L) i j ∈ F:=by
    intro i j
    simpa only [P, Units.val_mk, b', Basis.toMatrix_apply, Basis.reindex_apply] using hbc i (e.symm j)
  have hI:=MatrixSubfield.uninm F P hP
  have hb'x:∀ j, b'.repr x j ∈ F:=by
    intro j
    rw [← c.toMatrix_mulVec_repr b' x]
    exact F.sum_mem fun i _ => F.mul_mem (hI j i) (hx i)
  intro j
  have h:=hb'x (e j)
  simpa only [b', Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply] using h
end PermanentBorder.BasisFieldRecovery
namespace PermanentBorder.MatrixSubfield
open Matrix
variable {K L ι:Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
theorem pow_mem (F:IntermediateField K L) (A:Matrix ι ι L)
    (hA:∀ i j, A i j ∈ F) (r:ℕ) : ∀ i j, (A^r) i j ∈ F:=by
  induction r with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split <;> simp
  | succ r ih => simpa only [pow_succ] using mul_mem F (A^r) A ih hA
omit [DecidableEq ι] in
theorem mulVec_mem (F:IntermediateField K L) (A:Matrix ι ι L) (v:ι→L)
    (hA:∀ i j, A i j ∈ F) (hv:∀ i, v i ∈ F) :
    ∀ i, (A.mulVec v) i ∈ F:=by
  intro i
  exact F.sum_mem fun j _ => F.mul_mem (hA i j) (hv j)
end PermanentBorder.MatrixSubfield
end OAI
end
section
namespace OAI
namespace PermanentBorder.FinitePlaneFrames
open Module Matrix MvPolynomial
variable {K L S:Type*} [Field K] [Field L] [Algebra K L]
  [CommRing S] [Algebra L S]
theorem mocom {n:ℕ} (F:IntermediateField K L)
    (q:MvPolynomial (Fin 2) L →ₐ[L] S) (b:Basis (Fin n) L S)
    (hA:∀ i j, repre b (q (X 0)) i j ∈ F)
    (hB:∀ i j, repre b (q (X 1)) i j ∈ F)
    (hv:∀ i, unitV b i ∈ F) (r s:ℕ) :
    ∀ i, b.repr (q (X 0^r*X 1^s)) i ∈ F:=by
  have h:=MatrixSubfield.mulVec_mem F
    ((repre b (q (X 0)))^r*(repre b (q (X 1)))^s)
    (unitV b)
    (MatrixSubfield.mul_mem F _ _ (MatrixSubfield.pow_mem F _ hA r)
      (MatrixSubfield.pow_mem F _ hB s)) hv
  have he:(repre b (q (X 0)))^r*(repre b (q (X 1)))^s =
      repre b (q (X 0^r*X 1^s)):=by simp only [map_mul,map_pow]
  simpa only [he, aconu, Basis.equivFun_apply] using h
theorem unrem {n:ℕ} (F:IntermediateField K L)
    (b:Basis (Fin n) L S) (x:S) (a:L) (ha:a ∈ F)
    (h:∀ i j, repre b (x - algebraMap L S a) i j ∈ F) :
    ∀ i j, repre b x i j ∈ F:=by
  have he:repre b x=repre b (x - algebraMap L S a) +
      algebraMap L (Matrix (Fin n) (Fin n) L) a:=by
    rw [map_sub, AlgHom.commutes, sub_add_cancel]
  intro i j
  rw [he, Matrix.add_apply]
  refine F.add_mem (h i j) ?_
  change (Matrix.scalar (Fin n) a) i j ∈ F
  by_cases hij:i=j
  · subst j; simpa using ha
  · simp [Matrix.scalar, Matrix.diagonal, hij]
end PermanentBorder.FinitePlaneFrames
namespace PermanentBorder.FiniteAlgebras
open Module MvPolynomial Matrix FinitePlaneFrames CurveParameters
universe u
variable {K L:Type u} {R:Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R] [Module.Finite L R] [IsAlgClosed L]
noncomputable def local0 (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (p:MvPolynomial (Fin 2) K) (hpq:q (p.map (algebraMap K L))=0)
    (m:MaximalSpectrum R) (e:ℕ) (he:0 < e)
    (b:Basis (Fin (finrank L (R ⧸ m.asIdeal^e))) L (R ⧸ m.asIdeal^e))
    (r s:Fin (finrank L (R ⧸ m.asIdeal^e))→ℕ)
    (hb:CyclicFrames.Monom r s
      (repre b (shift L R q m e (X 0)))
      (repre b (shift L R q m e (X 1))) (unitV b)) :
    LocalChart (L:=L) p where
  length:=finrank L (R ⧸ m.asIdeal^e)
  positive:=lolep L R m he
  support:=suppo L R q m
  on_curve:=by
    have h:=suonc L R q m (p.map (algebraMap K L)) hpq
    simpa only [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp] using h
  r:=r
  s:=s
  A:=repre b (shift L R q m e (X 0))
  B:=repre b (shift L R q m e (X 1))
  v:=unitV b
  nilA:=(shXni L R q m e 0).map (repre b)
  nilB:=(shXni L R q m e 1).map (repre b)
  commutes:=by
    have h:=congrArg (repre b) (mul_comm
      (shift L R q m e (X 0)) (shift L R q m e (X 1)))
    simpa only [map_mul] using h
  basis_eq:=hb
theorem lomoc (F:IntermediateField K L)
    (q:MvPolynomial (Fin 2) L →ₐ[L] R)
    (p:MvPolynomial (Fin 2) K) (hpq:q (p.map (algebraMap K L))=0)
    (m:MaximalSpectrum R) (e:ℕ) (he:0 < e)
    (b:Basis (Fin (finrank L (R ⧸ m.asIdeal^e))) L (R ⧸ m.asIdeal^e))
    (r s:Fin (finrank L (R ⧸ m.asIdeal^e))→ℕ)
    (hb:CyclicFrames.Monom r s
      (repre b (shift L R q m e (X 0)))
      (repre b (shift L R q m e (X 1))) (unitV b))
    (hF:(local0 q p hpq m e he b r s hb).InField F) (r' s' : ℕ) :
    ∀ i, b.repr (localHom L R q m e (X 0^r' * X 1^s')) i ∈ F:=by
  apply mocom F (localHom L R q m e) b _ _ hF.2.2.2 r' s'
  · apply unrem F b _ (suppo L R q m 0) (hF.1 0)
    have h:∀ i j, repre b (shift L R q m e (X 0)) i j ∈ F:=hF.2.1
    simpa only [shiX] using h
  · apply unrem F b _ (suppo L R q m 1) (hF.1 1)
    have h:∀ i j, repre b (shift L R q m e (X 1)) i j ∈ F:=hF.2.2.1
    simpa only [shiX] using h
end PermanentBorder.FiniteAlgebras
namespace PermanentBorder.CurveQuotientParameters
open Module Matrix MvPolynomial FiniteAlgebras FinitePlaneFrames CurveParameters
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem chart_field_bound (p:MvPolynomial (Fin 2) K) (hp:p ≠ 0)
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (hq:Function.Surjective q)
    (hpq:q (p.map (algebraMap K L))=0)
    {n:ℕ} (b₀:Basis (Fin n) L R) (r₀ s₀:Fin n→ℕ)
    (hb₀:∀ i, b₀ i=q (X 0^r₀ i*X 1^s₀ i)) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ (finrank L R:Cardinal) ∧
      (∀ i j, repre b₀ (q (X 0)) i j ∈ F) ∧
      (∀ i j, repre b₀ (q (X 1)) i j ∈ F) ∧
      (∀ i, unitV b₀ i ∈ F):=by
  classical
  have:IsArtinianRing R:=artinian L R
  let _:Fintype (MaximalSpectrum R):=Fintype.ofFinite _
  obtain ⟨e, he, E, hE⟩ := excal L R
  choose b r s hb using fun m => lomoc0 L R q hq m e
  let D:MaximalSpectrum R→LocalChart (L:=L) p:=fun m =>
    local0 q p hpq m e he (b m) (r m) (s m) (hb m)
  have hbot:Algebra.trdeg K (⊥ : IntermediateField K L) ≤ (0:Cardinal):=by
    rw [trdeg_eq_zero]
  obtain ⟨F, _, hF, hDF⟩ := exbyf hp D Finset.univ
    (⊥ : IntermediateField K L) hbot
  have hdF:∀ m, (D m).InField F:=fun m => hDF m (Finset.mem_univ m)
  have hlen:finrank L R = ∑ m:MaximalSpectrum R, finrank L (R ⧸ m.asIdeal^e):=by
    rw [E.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hdeg:Algebra.trdeg K F ≤ (finrank L R:Cardinal):=by
    rw [hlen]
    simpa only [D, local0, Nat.zero_add] using hF
  let w:R ≃ₗ[L] ((m:MaximalSpectrum R) × Fin (finrank L (R ⧸ m.asIdeal^e)))→L :=
    E.toLinearEquiv.trans ((LinearEquiv.piCongrRight fun m => (b m).equivFun).trans
      (LinearEquiv.piCurry L (fun (m:MaximalSpectrum R) (_:Fin (finrank L (R ⧸ m.asIdeal^e))) => L)).symm)
  let c:=Basis.ofEquivFun w
  have hmon (a d:ℕ) : ∀ i, c.repr (q (X 0^a*X 1^d)) i ∈ F:=by
    intro i
    change (b i.1).repr (E (q (X 0^a*X 1^d)) i.1) i.2 ∈ F
    rw [hE]
    exact lomoc F q p hpq i.1 e he
      (b i.1) (r i.1) (s i.1) (hb i.1) (hdF i.1) a d i.2
  have hbc:∀ i j, c.repr (b₀ j) i ∈ F:=by
    intro i j
    rw [hb₀]
    exact hmon (r₀ j) (s₀ j) i
  have hmon₀ (a d:ℕ) : ∀ i, b₀.repr (q (X 0^a*X 1^d)) i ∈ F :=
    BasisFieldRecovery.repr_mem F b₀ c hbc _ (hmon a d)
  refine ⟨F,hdeg,?_,?_,?_⟩
  · intro i j
    rw [show repre b₀ (q (X 0)) i j=b₀.repr (q (X 0)*b₀ j) i from
      LinearMap.toMatrixAlgEquiv_apply b₀ (Algebra.lmul L R (q (X 0))) i j]
    have h:q (X 0)*b₀ j=q (X 0^(r₀ j+1)*X 1^s₀ j):=by
      rw [hb₀, ← map_mul]
      congr 1
      ring
    rw [h]
    exact hmon₀ (r₀ j+1) (s₀ j) i
  · intro i j
    rw [show repre b₀ (q (X 1)) i j=b₀.repr (q (X 1)*b₀ j) i from
      LinearMap.toMatrixAlgEquiv_apply b₀ (Algebra.lmul L R (q (X 1))) i j]
    have h:q (X 1)*b₀ j=q (X 0^r₀ j*X 1^(s₀ j+1)):=by
      rw [hb₀, ← map_mul]
      congr 1
      ring
    rw [h]
    exact hmon₀ (r₀ j) (s₀ j+1) i
  · intro i
    simpa only [pow_zero, one_mul, map_one, unitV, Basis.equivFun_apply] using hmon₀ 0 0 i
end PermanentBorder.CurveQuotientParameters
namespace PermanentBorder.AdjugateAlgebra
open Polynomial Matrix Module
variable {K:Type*} [Field K] {k:ℕ}
@[simp] theorem planeMap_single (d:ℕ) (i:Plane0 d) :
    planeMap d (Pi.single i (1:K)) =
      monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1):=by
  classical
  simp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp
noncomputable def rowCo0 (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) :
    (Plane0 (k-1)→K) →ₗ[K] (K[X][X] ⧸ rowIdeal (penci0 θ A)) :=
  (Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A))).toLinearMap.comp (planeMap (k-1))
theorem rowbi (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    Function.Bijective (rowCo0 θ A):=by
  classical
  have hinj:Function.Injective (rowCo0 θ A):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hmem:planeMap (k-1) v ∈ rowIdeal (penci0 θ A) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hv
    have hz:=rolod θ hθ A hk hmem (totpl (k-1) v)
    funext i
    have hc:=congrArg (fun p:K[X][X] => (p.coeff i.val.1.val).coeff
      (i.val.2.val-i.val.1.val-1)) hz
    simpa only [coepl, coeff_zero, Pi.zero_apply] using hc
  refine ⟨hinj, LinearMap.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← roqus θ hθ A hk]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  simp [rowCo0]
noncomputable def rowCo1 (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    (Plane0 (k-1)→K) ≃ₗ[K] (K[X][X] ⧸ rowIdeal (penci0 θ A)) :=
  LinearEquiv.ofBijective (rowCo0 θ A) (rowbi θ hθ A hk)
noncomputable def rowBasis (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) :
    Basis (Plane0 (k-1)) K (K[X][X] ⧸ rowIdeal (penci0 θ A)) :=
  Basis.ofEquivFun (rowCo1 θ hθ A hk).symm
@[simp] theorem rowBasis_apply (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k) (i:Plane0 (k-1)) :
    rowBasis θ hθ A hk i=(Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A)))
      (monomial i.val.1.val (monomial (i.val.2.val-i.val.1.val-1) 1)):=by
  classical
  rw [rowBasis, Basis.coe_ofEquivFun]
  change rowCo0 θ A (Pi.single i 1)=_
  simp [rowCo0]
theorem rowre (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (hk:0 < k)
    (P:K[X][X]) (hP:Total P (k-1)) (i:Plane0 (k-1)) :
    (rowBasis θ hθ A hk).repr ((Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A))) P) i =
      (P.coeff i.val.1.val).coeff (i.val.2.val-i.val.1.val-1):=by
  let E:=rowCo1 θ hθ A hk
  let q:=Ideal.Quotient.mkₐ K (rowIdeal (penci0 θ A))
  let v:=E.symm (q P)
  have he:q (planeMap (k-1) v)=q P:=E.apply_symm_apply (q P)
  have hm:planeMap (k-1) v - P ∈ rowIdeal (penci0 θ A):=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (planeMap (k-1) v - P)=0
    rw [map_sub, he, sub_self]
  have hz:=rolod θ hθ A hk hm
    ((totpl (k-1) v).sub hP)
  have hh:=congrArg (fun p:K[X][X] => (p.coeff i.val.1.val).coeff
    (i.val.2.val-i.val.1.val-1)) (sub_eq_zero.mp hz)
  change v i=_
  simpa only [coepl] using hh
end PermanentBorder.AdjugateAlgebra
namespace PermanentBorder.Bivariate
open Polynomial
variable (K:Type*) [CommSemiring K]
noncomputable def equivalence:MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))
@[simp] theorem equivalence_X_zero :
    equivalence K (MvPolynomial.X 0)=(X:K[X][X]):=by
  simp [equivalence, MvPolynomial.finSuccEquiv_X_zero]
@[simp] theorem equivalence_X_one :
    equivalence K (MvPolynomial.X 1)=C (X:K[X]):=by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (Fin.succ 0)))=_
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv]
@[simp] theorem equivalence_C (c:K) :
    equivalence K (MvPolynomial.C c)=C (C c):=(equivalence K).commutes c
variable {K} {L:Type*} [CommSemiring L]
noncomputable def map (f:K →+* L) : K[X][X] →+* L[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom f)
theorem equma (f:K →+* L) (p:MvPolynomial (Fin 2) K) :
    equivalence L (MvPolynomial.map f p)=map f (equivalence K p):=by
  have h:(equivalence L).toRingHom.comp (MvPolynomial.map f) =
      (map f).comp (equivalence K).toRingHom:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [map]
    · intro i
      fin_cases i <;> simp [map]
  exact RingHom.congr_fun h p
@[simp] theorem equivalence_monomial (a b:ℕ) :
    equivalence K (MvPolynomial.X 0^a*MvPolynomial.X 1^b) =
      monomial a (monomial b (1:K)):=by
  simp only [map_mul, map_pow, equivalence_X_zero, equivalence_X_one]
  rw [← Polynomial.C_pow]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  exact mul_comm _ _
end PermanentBorder.Bivariate
namespace PermanentBorder.Bivariate
open Polynomial
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
def InField (F:IntermediateField K L) (P:L[X][X]) : Prop :=
  ∀ a b, (P.coeff a).coeff b ∈ F
theorem inifl (F:IntermediateField K L) (P:L[X][X]) :
    InField F P ↔ ∃ Q:F[X][X], map F.val.toRingHom Q=P:=by
  change (∀ a b, (P.coeff a).coeff b ∈ F) ↔
    ∃ Q:F[X][X], Polynomial.map (Polynomial.mapRingHom F.val.toRingHom) Q=P
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h a
    have hp:P.coeff a ∈ Polynomial.lifts F.val.toRingHom:=by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro b
      exact ⟨⟨_,h a b⟩,rfl⟩
    exact (Polynomial.mem_lifts _).mp hp
  · intro h a b
    obtain ⟨Q,hQ⟩ := h a
    rw [← hQ]
    change (Polynomial.map F.val.toRingHom Q).coeff b ∈ F
    rw [Polynomial.coeff_map]
    exact (Q.coeff b).property
theorem InField.add {F:IntermediateField K L} {P Q:L[X][X]}
    (hP:InField F P) (hQ:InField F Q) : InField F (P+Q):=by
  intro a b
  simp only [coeff_add]
  exact F.add_mem (hP a b) (hQ a b)
theorem InField.sub {F:IntermediateField K L} {P Q:L[X][X]}
    (hP:InField F P) (hQ:InField F Q) : InField F (P-Q):=by
  intro a b
  simp only [coeff_sub]
  exact F.sub_mem (hP a b) (hQ a b)
theorem InField.mul {F:IntermediateField K L} {P Q:L[X][X]}
    (hP:InField F P) (hQ:InField F Q) : InField F (P*Q):=by
  obtain ⟨P',rfl⟩ := (inifl F P).mp hP
  obtain ⟨Q',rfl⟩ := (inifl F Q).mp hQ
  exact (inifl F _).mpr ⟨P'*Q', map_mul _ _ _⟩
theorem inField_map (F:IntermediateField K L) (P:K[X][X]) :
    InField F (map (algebraMap K L) P):=by
  intro a b
  simp only [map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact F.algebraMap_mem _
theorem inCC (F:IntermediateField K L) (a:L) (ha:a ∈ F) :
    InField F (C (C a)):=by
  apply (inifl F _).mpr
  exact ⟨C (C ⟨a,ha⟩), by simp [map]⟩
theorem inFX (F:IntermediateField K L) : InField F (X:L[X][X]):=by
  exact (inifl F _).mpr ⟨X, by simp [map]⟩
theorem inCX (F:IntermediateField K L) : InField F (C (X:L[X])):=by
  exact (inifl F _).mpr ⟨C X, by simp [map]⟩
theorem eval_mem (F:IntermediateField K L) (P:L[X])
    (hP:∀ a, P.coeff a ∈ F) (t:L) (ht:t ∈ F) : P.eval t ∈ F:=by
  rw [Polynomial.eval_eq_sum_range]
  exact F.sum_mem fun a _ => F.mul_mem (hP a) (pow_mem ht a)
end PermanentBorder.Bivariate
namespace PermanentBorder.AdjugateAlgebra
open Polynomial Module
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
theorem coome {R ι:Type*} [AddCommGroup R] [Module L R]
    (F:IntermediateField K L) (f:L[X][X] →ₗ[L] R) (b:Basis ι L R)
    (hmon:∀ a d i, b.repr (f (monomial a (monomial d 1))) i ∈ F)
    (P:L[X][X]) (hP:Bivariate.InField F P) (i:ι) :
    b.repr (f P) i ∈ F:=by
  rw [eqsub P, map_sum, map_sum, Finsupp.finsetSum_apply]
  apply F.sum_mem
  intro a _
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  apply F.sum_mem
  intro d _
  have he:monomial a (monomial d ((P.coeff a).coeff d)) =
      ((P.coeff a).coeff d) • monomial a (monomial d (1:L)):=by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact F.mul_mem (hP a d) (hmon a d i)
variable {k:ℕ}
theorem sccom (F:IntermediateField K L) (P:L[X][X])
    (hP:Bivariate.InField F P) (a d:ℕ) :
    ((scaleHom P).coeff a).coeff d ∈ F:=by
  rw [coesc]
  split_ifs
  · exact hP _ _
  · exact F.zero_mem
omit [Algebra K L] in
theorem mapro (f:K →+* L) (θ:Fin (k+1)→K)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) K) (i:Fin (k+1)) :
    Bivariate.map f (rowEntry (penci0 θ A) i) =
      rowEntry (penci0 (fun j => f (θ j)) (A.map f)) i:=by
  have hp:(penci (penci0 θ A)).map (Bivariate.map f) =
      penci (penci0 (fun j => f (θ j)) (A.map f)):=by
    apply Matrix.ext
    intro j l
    by_cases hjl:j=l <;> simp [penci, penci0, Bivariate.map,
      hjl]
  have ha:=(Bivariate.map f).map_adjugate (penci (penci0 θ A))
  change (penci (penci0 θ A)).adjugate.map (Bivariate.map f) =
    ((penci (penci0 θ A)).map (Bivariate.map f)).adjugate at ha
  rw [hp] at ha
  simp only [rowEntry, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (congrFun ha j) i
end PermanentBorder.AdjugateAlgebra
end OAI
end
section
namespace OAI
namespace PermanentBorder.AdjugateAlgebra
open Polynomial Matrix Module
variable {K L:Type*} [Field K] [Field L] [Algebra K L] {k:ℕ}
theorem locom (F:IntermediateField K L)
    (θ:Fin (k+1)→L) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) (hk:0 < k)
    (P:L[X][X]) (hP:Total P (k-1))
    (hcoord:∀ i, (rowBasis θ hθ A hk).repr
      ((Ideal.Quotient.mkₐ L (rowIdeal (penci0 θ A))) P) i ∈ F) :
    Bivariate.InField F P:=by
  intro a b
  by_cases hab:a+b ≤ k-1
  · let i:Plane0 (k-1) := ⟨(⟨a,by omega⟩,⟨a+b+1,by omega⟩),by
      change a < a+b+1
      omega⟩
    have h:=hcoord i
    rw [rowre θ hθ A hk P hP] at h
    change (P.coeff a).coeff (a+b+1-a-1) ∈ F at h
    rwa [show a+b+1-a-1=b by omega] at h
  · rw [hP a b (by omega)]
    exact F.zero_mem
theorem rowin (F:IntermediateField K L)
    (θ:Fin (k+1)→L) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) (hk:0 < k)
    (hθF:∀ i, θ i ∈ F)
    (hmon:∀ a d i, (rowBasis θ hθ A hk).repr
      ((Ideal.Quotient.mkₐ L (rowIdeal (penci0 θ A)))
        (monomial a (monomial d 1))) i ∈ F) (j:Fin (k+1)) :
    Bivariate.InField F (rowEntry (penci0 θ A) j):=by
  let q:=Ideal.Quotient.mkₐ L (rowIdeal (penci0 θ A))
  let P:=rowEntry (penci0 θ A) j
  let P₀:=rowEntry (penci0 θ 0) j
  have hP₀:Bivariate.InField F P₀:=by
    apply (Bivariate.inifl F _).mpr
    refine ⟨rowEntry (penci0 (fun i => (⟨θ i,hθF i⟩ : F)) 0) j,?_⟩
    rw [mapro]
    rfl
  have hdeg:Total (P-P₀) (k-1):=by
    apply Total.pred_of_top_zero hk
    · exact (totro θ A j).sub (totro θ 0 j)
    · simp only [P,P₀,map_sub,coeff_sub,rowto0,sub_self]
  have hzero:q P=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
  have hlow:Bivariate.InField F (P-P₀):=by
    apply locom F θ hθ A hk _ hdeg
    intro i
    change (rowBasis θ hθ A hk).repr (q (P-P₀)) i ∈ F
    rw [map_sub,hzero,zero_sub,map_neg,Finsupp.neg_apply]
    exact F.neg_mem (coome F q.toLinearMap (rowBasis θ hθ A hk) hmon P₀ hP₀ i)
  simpa only [sub_add_cancel] using hlow.add hP₀
theorem colco (θ:Fin (k+1)→L)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) (j:Fin (k+1)) :
    rowCo θ A (fun i => A i j)=(penci (penci0 θ A)).det -
      (X+C (X*C (θ j)))*rowEntry (penci0 θ A) j:=by
  classical
  let v : Fin (k+1) → Polynomial L := Pi.single j 1
  have hv:rowPair (penci0 θ A) v=rowEntry (penci0 θ A) j:=by
    simp [v,roeqs,Pi.single_apply,apply_ite]
  have hc:(penci0 θ A).mulVec v =
      (X*C (θ j)) • v+fun i => C (A i j):=by
    funext i
    by_cases hij:i=j
    · subst i
      simp [penci0,v,Matrix.mulVec_single]
    · simp [penci0,v,Matrix.mulVec_single,hij]
  have hh:=Xmuro (penci0 θ A) v
  rw [rowne,hc,rowad,rowsm,hv] at hh
  have hs:(∑ i, v i)=1:=by simp [v,Pi.single_apply]
  rw [hs,map_one,one_mul] at hh
  change X*rowEntry (penci0 θ A) j =
    -(C (X*C (θ j))*rowEntry (penci0 θ A) j +
      rowCo θ A (fun i => A i j))+_ at hh
  linear_combination hh
theorem demer (θ:Fin (k+1)→L)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) :
    (penci (penci0 θ A)).det ∈ rowIdeal (penci0 θ A):=by
  have h:=colco θ A 0
  have he:(penci (penci0 θ A)).det =
      rowCo θ A (fun i => A i 0) +
      (X+C (X*C (θ 0)))*rowEntry (penci0 θ A) 0:=by
    linear_combination -h
  rw [he]
  exact Ideal.add_mem _ (rowme θ A _) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0,rfl⟩))
end PermanentBorder.AdjugateAlgebra
namespace PermanentBorder.AdjugateAlgebra
open Polynomial Matrix Module
variable {K L:Type*} [Field K] [Field L] [Algebra K L] {k:ℕ}
theorem sloev (θ v:Fin (k+1)→L) (i:Fin (k+1)) :
    (slope1 θ v).eval (-θ i) =
      v i * ∏ l ∈ Finset.univ.erase i, (-θ i+θ l):=by
  classical
  simp only [slope1,spect,Matrix.adjugate_diagonal,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Matrix.map_apply,Matrix.diagonal_apply_eq,
    eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hp:∏ l ∈ Finset.univ.erase j, (-θ i+θ l)=0:=by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩)
      simp
    simp [hp]
  · simp
theorem maino (F:IntermediateField K L)
    (θ:Fin (k+1)→L) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L)
    (hθF:∀ i, θ i ∈ F)
    (hdet:Bivariate.InField F (penci (penci0 θ A)).det)
    (hrow:∀ j, Bivariate.InField F (rowEntry (penci0 θ A) j)) :
    ∀ i j, A i j ∈ F:=by
  classical
  intro i j
  have hlin:Bivariate.InField F (X+C (X*C (θ j))):=by
    rw [map_mul]
    exact (Bivariate.inFX F).add
      ((Bivariate.inCX F).mul (Bivariate.inCC F _ (hθF j)))
  have hc:Bivariate.InField F (rowCo θ A (fun l => A l j)):=by
    rw [colco]
    exact hdet.sub (hlin.mul (hrow j))
  have hs:∀ a, (slope1 θ (fun l => A l j)).coeff a ∈ F:=by
    intro a
    rw [← rowto θ A]
    exact sccom F _ hc k a
  have he:=Bivariate.eval_mem F _ hs (-θ i) (F.neg_mem (hθF i))
  rw [sloev] at he
  have hp:(∏ l ∈ Finset.univ.erase i, (-θ i+θ l)) ∈ F:=by
    exact F.prod_mem fun l _ => F.add_mem (F.neg_mem (hθF i)) (hθF l)
  have hn:(∏ l ∈ Finset.univ.erase i, (-θ i+θ l)) ≠ 0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl hz
    have hei:θ l=θ i:=by linear_combination hz
    exact (Finset.mem_erase.mp hl).1 (hθ hei)
  simpa only [mul_div_cancel_right₀ _ hn] using F.div_mem he hp
end PermanentBorder.AdjugateAlgebra
namespace PermanentBorder.Bivariate
open Module Polynomial
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] [CommRing R] [Algebra L R] [Module.Finite L R]
theorem qufib (p:K[X][X]) (hp:p ≠ 0)
    (q:L[X][X] →ₐ[L] R) (hq:Function.Surjective q)
    (hpq:q (map (algebraMap K L) p)=0)
    {n:ℕ} (b:Basis (Fin n) L R) (r s:Fin n→ℕ)
    (hb:∀ i, b i=q (monomial (r i) (monomial (s i) 1))) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ (finrank L R:Cardinal) ∧
      ∀ a d i, b.repr (q (monomial a (monomial d 1))) i ∈ F:=by
  let q' := q.comp (equivalence L).toAlgHom
  let p' := (equivalence K).symm p
  have hp' : p' ≠ 0:=fun h => hp ((equivalence K).symm.injective (h.trans (map_zero _).symm))
  have hq' : Function.Surjective q' := hq.comp (equivalence L).surjective
  have hpq' : q' (MvPolynomial.map (algebraMap K L) p')=0:=by
    change q (equivalence L (MvPolynomial.map (algebraMap K L) p'))=0
    rw [equma, AlgEquiv.apply_symm_apply]
    exact hpq
  have hb' : ∀ i, b i=q' (MvPolynomial.X 0^r i*MvPolynomial.X 1^s i):=by
    intro i
    change b i=q (equivalence L _)
    rw [equivalence_monomial, hb]
  obtain ⟨F,hF,hA,hB,hv⟩ := CurveQuotientParameters.chart_field_bound p' hp' q' hq' hpq' b r s hb'
  refine ⟨F,hF,?_⟩
  intro a d i
  have h:=FinitePlaneFrames.mocom F q' b hA hB hv a d i
  simpa only [q', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, equivalence_monomial] using h
end PermanentBorder.Bivariate
namespace PermanentBorder.DeterminantFibers
open Polynomial Module AdjugateAlgebra
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
  [Infinite K] [IsAlgClosed L] {k:ℕ}
theorem mafib0 (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) (hk:0 < k)
    (p:K[X][X]) (hp:p ≠ 0)
    (hdet:(penci (penci0 (fun i => algebraMap K L (θ i)) A)).det =
      Bivariate.map (algebraMap K L) p) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ ((k+1).choose 2:Cardinal) ∧ ∀ i j, A i j ∈ F:=by
  classical
  let θ' : Fin (k+1)→L:=fun i => algebraMap K L (θ i)
  have hθ' : Function.Injective θ' := (FaithfulSMul.algebraMap_injective K L).comp hθ
  let I:=rowIdeal (penci0 θ' A)
  let q:=Ideal.Quotient.mkₐ L I
  have:Module.Finite L (L[X][X] ⧸ I):=firoq θ' hθ' A hk
  let b:=rowBasis θ' hθ' A hk
  let e:=Fintype.equivFin (Plane0 (k-1))
  let b' := b.reindex e
  let r:Fin (Fintype.card (Plane0 (k-1)))→ℕ:=fun i => (e.symm i).val.1.val
  let s:Fin (Fintype.card (Plane0 (k-1)))→ℕ :=
    fun i => (e.symm i).val.2.val-(e.symm i).val.1.val-1
  have hb' : ∀ i, b' i=q (monomial (r i) (monomial (s i) 1)):=by
    intro i
    exact (b.reindex_apply e i).trans (rowBasis_apply θ' hθ' A hk (e.symm i))
  have hpq:q (Bivariate.map (algebraMap K L) p)=0:=by
    rw [← hdet]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (demer θ' A)
  obtain ⟨F,hF,hmon⟩ := Bivariate.qufib p hp q
    (Ideal.Quotient.mkₐ_surjective L I) hpq b' r s hb'
  have hmon' : ∀ a d i, b.repr (q (monomial a (monomial d 1))) i ∈ F:=by
    intro a d i
    have h:=hmon a d (e i)
    simpa only [b',Basis.repr_reindex_apply,Equiv.symm_apply_apply] using h
  refine ⟨F,?_,?_⟩
  · rw [roquf θ' hθ' A hk] at hF
    exact hF
  · apply maino F θ' hθ' A
    · intro i
      exact F.algebraMap_mem (θ i)
    · rw [hdet]
      exact Bivariate.inField_map F p
    · exact rowin F θ' hθ' A hk (fun i => F.algebraMap_mem (θ i)) hmon'
end PermanentBorder.DeterminantFibers
namespace PermanentBorder.AlgebraicDimension
open Order
variable {R S:Type*} [CommRing R] [CommRing S]
theorem krleo1 (f:R →+* S) (hf:f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R:=by
  let:Algebra R S:=f.toAlgebra
  let:Algebra.IsIntegral R S := ⟨hf⟩
  apply krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro I J hIJ
  exact Ideal.IsIntegral.under_lt_under hIJ
universe u
variable {K A:Type u} [Field K] [CommRing A] [Algebra K A]
end PermanentBorder.AlgebraicDimension
namespace PermanentBorder.AlgebraicDimension
universe u
variable {K A:Type u} [Field K] [CommRing A] [Algebra K A]
theorem krleo0 [Algebra.FiniteType K A] (n:ℕ)
    (h:∀ (L:Type u) [Field L] [Algebra K L] (f:A →ₐ[K] L),
      Algebra.trdeg K f.range ≤ (n:Cardinal)) :
    ringKrullDim A ≤ n:=by
  nontriviality A
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R:=MvPolynomial (Fin s) K
  let:Algebra R A:=g.toRingHom.toAlgebra
  let:Algebra.IsIntegral R A := ⟨hint⟩
  have hg' : (⊥ : Ideal A).comap (algebraMap R A) ≤ (⊥ : Ideal R):=by
    rw [← RingHom.ker_eq_comap_bot]
    exact le_of_eq ((RingHom.injective_iff_ker_eq_bot _).mp hg)
  obtain ⟨q, _, hq, hq0⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal R) (⊥ : Ideal A) hg'
  let:q.IsPrime:=hq
  let L:=FractionRing (A ⧸ q)
  let f:A →ₐ[K] L:=(IsScalarTower.toAlgHom K (A ⧸ q) L).comp (Ideal.Quotient.mkₐ K q)
  have hqgi:Function.Injective ((Ideal.Quotient.mk q).comp g.toRingHom):=by
    rw [RingHom.injective_iff_ker_eq_bot]
    change (⊥ : Ideal (A ⧸ q)).comap ((Ideal.Quotient.mk q).comp g.toRingHom) = ⊥
    rw [← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hq0
  have hfg:Function.Injective (f.comp g) :=
    (IsFractionRing.injective (A ⧸ q) L).comp hqgi
  have hrg:Function.Injective (f.rangeRestrict.comp g):=by
    intro x y he
    exact hfg (congrArg Subtype.val he)
  have hs:s ≤ n:=by
    have hc:=(trdeg_le_of_injective (f.rangeRestrict.comp g) hrg).trans (h L f)
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
      Nat.cast_le] using hc
  calc
    ringKrullDim A ≤ ringKrullDim R:=krleo1 g.toRingHom hint
    _=s:=by simp [R]
    _ ≤ n:=by exact_mod_cast hs
end PermanentBorder.AlgebraicDimension
end OAI
end
section
namespace OAI
namespace PermanentBorder.DeterminantFiberScheme
open Polynomial
universe u
variable {R S:Type*} [CommRing R] [CommRing S] {n:ℕ}
noncomputable def pencil (θ:Fin n→R) (A:Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R[X][X] :=
  (X:R[X][X]) • 1 +
    (((X:R[X]) • (Matrix.diagonal θ).map C+A.map C).map C)
theorem denez0 [Nontrivial R] (θ:Fin n→R)
    (A:Matrix (Fin n) (Fin n) R) : (pencil θ A).det ≠ 0:=by
  have hc:(pencil θ A).det.coeff n=1:=by
    have hm:(1:Matrix (Fin n) (Fin n) R[X]).map C=1:=C.mapMatrix.map_one
    simpa only [pencil, hm, Fintype.card_fin, Matrix.det_one] using
      coeff_det_X_add_C_card (1:Matrix (Fin n) (Fin n) R[X])
        ((X:R[X]) • (Matrix.diagonal θ).map C+A.map C)
  intro hz
  rw [hz, coeff_zero] at hc
  exact zero_ne_one hc
variable (K:Type u) [Field K]
variable {K}
theorem raleo {σ:Type*} {L:Type u} [Field L] [Algebra K L]
    (f:MvPolynomial σ K →ₐ[K] L) (F:IntermediateField K L)
    (h:∀ i, f (MvPolynomial.X i) ∈ F) : f.range ≤ F.toSubalgebra:=by
  rintro y ⟨p, rfl⟩
  change f p ∈ F
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.algHom_C] using F.algebraMap_mem c
  | add p q hp hq => simpa only [map_add] using F.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul] using F.mul_mem hp (h i)
end PermanentBorder.DeterminantFiberScheme
namespace PermanentBorder.DeterminantFibers
open Polynomial AdjugateAlgebra
universe u
variable {K L:Type u} [Field K] [Infinite K] [Field L] [Algebra K L]
  [IsAlgClosed L] {k:ℕ}
noncomputable def curve (P:L[X][X]) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (fun ab:ℕ × ℕ => (P.coeff ab.1).coeff ab.2))
omit [Infinite K] [IsAlgClosed L] in
lemma comec (P:L[X][X]) (a b:ℕ) :
    (P.coeff a).coeff b ∈ curve (K:=K) P :=
  IntermediateField.subset_adjoin K _ (Set.mem_range_self (a,b))
theorem mafib (θ:Fin (k+1)→K)
    (hθ:Function.Injective θ) (A:Matrix (Fin (k+1)) (Fin (k+1)) L)
    (hk:0 < k) (B:ℕ)
    (hB:Algebra.trdeg K (curve (K:=K)
      (penci (penci0 (fun i => algebraMap K L (θ i)) A)).det) ≤ (B:Cardinal)) :
    ∃ F:IntermediateField K L,
      Algebra.trdeg K F ≤ (B+(k+1).choose 2:ℕ) ∧ ∀ i j, A i j ∈ F:=by
  classical
  let P:=(penci (penci0 (fun i => algebraMap K L (θ i)) A)).det
  let E:=curve (K:=K) P
  let:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨p,hp⟩ := (Bivariate.inifl E P).mp
    (comec P)
  have hp0:p ≠ 0:=by
    intro hz
    rw [hz, map_zero] at hp
    exact DeterminantFiberScheme.denez0 _ _ hp.symm
  let θE:Fin (k+1)→E:=fun i => algebraMap K E (θ i)
  have hθE:Function.Injective θE:=(algebraMap K E).injective.comp hθ
  have hdet:(penci (penci0 (fun i => algebraMap E L (θE i)) A)).det =
      Bivariate.map (algebraMap E L) p:=by
    exact hp.symm
  obtain ⟨F,hF,hAF⟩ := mafib0 θE hθE A hk p hp0 hdet
  let:IsScalarTower K E F:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  let:FaithfulSMul E F:=(faithfulSMul_iff_algebraMap_injective E F).mpr
    (algebraMap E F).injective
  refine ⟨F.restrictScalars K, ?_, hAF⟩
  change Algebra.trdeg K F ≤ _
  rw [← trdeg_add_eq K E]
  exact (add_le_add hB hF).trans_eq (by simp)
end PermanentBorder.DeterminantFibers
namespace PermanentBorder.SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers
universe u
noncomputable def norma0 {L:Type u} [Field L] {k:ℕ}
    (θ:Fin (k+1)→L) (A:Matrix (Fin (k+1)) (Fin (k+1)) L) : ℕ∞ :=
  let T := -(penci0 θ A)
  let Q:=FractionRing L[X]
  let R:=integralClosure L[X] (AdjoinRoot (T.charpoly.map (algebraMap L[X] Q)))
  Module.length L (R ⧸ LinearMap.range
    (norma (Q:=Q) T.charpoly T.charpoly_monic).toLinearMap)
variable (K:Type u) [Field K]
noncomputable def gradientIdeal {k:ℕ} (θ:Fin (k+1)→K) (q:ℕ) :
    Ideal (MvPolynomial (Fin (k+1) × Fin (k+1)) K) :=
  Ideal.span (Set.range (fun ij => pderiv ij (Selector.diago
    (Matrix.of fun a b => (MvPolynomial.X (a,b) :
      MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q)))
variable {K}
theorem fipoc {L:Type u} [Field L] [Algebra K L] {k q:ℕ}
    (θ:Fin (k+1)→K)
    (f:(MvPolynomial (Fin (k+1) × Fin (k+1)) K ⧸ gradientIdeal K θ q) →ₐ[K] L) :
    let g:=f.comp (Ideal.Quotient.mkₐ K (gradientIdeal K θ q))
    ∀ ij, MvPolynomial.eval (fun ab => g (MvPolynomial.X (ab.1,ab.2)))
      (pderiv ij (Selector.diago
        (Matrix.of fun a b => (MvPolynomial.X (a,b) :
          MvPolynomial (Fin (k+1) × Fin (k+1)) L))
        (fun i => MvPolynomial.C (algebraMap K L (θ i))) q))=0:=by
  classical
  intro g ij
  let P:=Selector.diago
    (Matrix.of fun a b => (MvPolynomial.X (a,b) :
      MvPolynomial (Fin (k+1) × Fin (k+1)) K)) (fun i => MvPolynomial.C (θ i)) q
  have hP:MvPolynomial.map (algebraMap K L) P=Selector.diago
      (Matrix.of fun a b => (MvPolynomial.X (a,b) :
        MvPolynomial (Fin (k+1) × Fin (k+1)) L))
      (fun i => MvPolynomial.C (algebraMap K L (θ i))) q:=by
    dsimp [P]
    rw [Selector.diama]
    simp only [Matrix.of_apply, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  rw [← hP, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
  have hg:MvPolynomial.aeval (fun ab => g (MvPolynomial.X (ab.1,ab.2)))=g:=by
    ext ab
    simp only [MvPolynomial.aeval_X, Prod.mk.eta]
  change MvPolynomial.aeval _ (pderiv ij P)=0
  rw [hg]
  change f (Ideal.Quotient.mk _ (pderiv ij P))=0
  have hm:pderiv ij P ∈ gradientIdeal K θ q :=
    Ideal.subset_span (Set.mem_range_self ij)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
end PermanentBorder.SpectralDimension
end OAI
end
section
namespace OAI
namespace PermanentBorder.NormalizationMonogenic
open Polynomial
section Nilpotent
variable {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
lemma adeqt (u:A) (p:R[X])
    (hp:IsNilpotent (aeval u p))
    (h:∀ z:A, ∃ q:R[X], ∃ w:A, z=aeval u q+aeval u p*w) :
    Algebra.adjoin R {u} = ⊤ := by
  have hd (n:ℕ) (z:A) :
      ∃ q:R[X], ∃ w:A, z=aeval u q+(aeval u p)^n*w:=by
    induction n with
    | zero => exact ⟨0,z,by simp⟩
    | succ n ih =>
      obtain ⟨q,w,hw⟩ := ih
      obtain ⟨r,v,hv⟩ := h w
      refine ⟨q+p^n*r,v,?_⟩
      rw [hw,hv]
      simp only [map_add,map_mul,map_pow,pow_succ]
      ring
  rcases hp with ⟨n,hn⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
  intro z
  obtain ⟨q,w,hw⟩ := hd n z
  exact ⟨q,by simpa [hn] using hw.symm⟩
end Nilpotent
section Local
variable {K A:Type*} [Field K] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Module.Finite K A] [IsLocalRing A]
end Local
section Nakayama
variable {A:Type*} [CommRing A] [IsNoetherianRing A]
lemma nieqs
    (ρ v a:A) (hρ:Ideal.span {ρ} = nilradical A)
    (ha:a ∈ nilradical A) (hr:ρ - v*a ∈ (nilradical A)^2) :
    nilradical A=Ideal.span {a} := by
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian (nilradical A)) Ideal.radical_le_jacobson
    nth_rw 1 [← hρ]
    rw [Ideal.span_le]
    intro z hz
    have heq:z=ρ:=Set.mem_singleton_iff.mp hz
    subst z
    change ρ ∈ Ideal.span {a} ⊔ nilradical A • nilradical A
    have hr' : ρ - v*a ∈ Ideal.span {a} ⊔ nilradical A • nilradical A:=by
      apply Submodule.mem_sup_right
      simpa only [Ideal.smul_eq_mul, pow_two] using hr
    have hvp:v*a ∈ Ideal.span {a} ⊔ nilradical A • nilradical A :=
      Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    simpa using (Ideal.span {a} ⊔ nilradical A • nilradical A).add_mem hr' hvp
  · exact Ideal.span_le.mpr (by simpa using ha)
end Nakayama
section Global
variable {K A:Type*} [Field K] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Module.Finite K A] [IsPrincipalIdealRing A]
lemma exade1:∃ u:A, Algebra.adjoin K {u} = ⊤ := by
  classical
  have:IsArtinianRing A:=IsArtinianRing.of_finite K A
  have:IsNoetherianRing A:=IsNoetherianRing.of_finite K A
  let J:=nilradical A
  let ρ:=Submodule.IsPrincipal.generator J
  have hJρ:Ideal.span {ρ} = J:=Submodule.IsPrincipal.span_singleton_generator J
  have hρ:ρ ∈ J:=by rw [← hJρ]; exact Ideal.subset_span (by simp)
  let ι:=MaximalSpectrum A
  let:Fintype ι:=Fintype.ofFinite _
  let θ:ι→K:=fun i => Infinite.natEmbedding K ((Fintype.equivFin ι) i).val
  have hθ:Function.Injective θ:=(Infinite.natEmbedding K).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  have hcop:Pairwise (fun i j:ι => IsCoprime (i.asIdeal^2) (j.asIdeal^2)) :=
    fun i j hij => (i.isCoprime_of_ne hij).pow
  obtain ⟨u,hu⟩ := Ideal.pi_quotient_surjective hcop
    (fun i => Ideal.Quotient.mk (i.asIdeal^2) (algebraMap K A (θ i)+ρ))
  let p:K[X] := ∏ i:ι, (X - C (θ i))
  have hp0 (i:ι) : p.eval (θ i)=0:=by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hp' (i:ι) : p.derivative.eval (θ i) ≠ 0:=by
    simpa only [eval₂_id] using
      (separable_prod_X_sub_C_iff.mpr hθ).eval₂_derivative_ne_zero
        (RingHom.id K) (by simpa only [eval₂_id] using hp0 i)
  have hρi (i:ι) : ρ ∈ i.asIdeal:=by
    exact nilradical_le_prime i.asIdeal hρ
  have hut (i:ι) : Ideal.Quotient.mk i.asIdeal u =
      algebraMap K (A ⧸ i.asIdeal) (θ i):=by
    have h:=congrArg (Ideal.Quotient.factor (Ideal.pow_le_self (by decide:2 ≠ 0))) (hu i)
    change Ideal.Quotient.mk i.asIdeal u=Ideal.Quotient.mk i.asIdeal
      (algebraMap K A (θ i)+ρ) at h
    simpa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hρi i)] using h
  have hpu (i:ι) : Ideal.Quotient.mk (i.asIdeal^2) (aeval u p) =
      algebraMap K (A ⧸ i.asIdeal^2) (p.derivative.eval (θ i)) *
        Ideal.Quotient.mk (i.asIdeal^2) ρ:=by
    have hn:(Ideal.Quotient.mk (i.asIdeal^2) ρ)^2=0:=by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (hρi i) 2
    change (Ideal.Quotient.mkₐ K (i.asIdeal^2)) (aeval u p)=_
    rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hu i, map_add]
    change aeval (algebraMap K _ (θ i)+Ideal.Quotient.mk (i.asIdeal^2) ρ) p=_
    rw [aeval_add_of_sq_eq_zero _ _ _ hn]
    simp only [aeval_algebraMap_apply_eq_algebraMap_eval, hp0, map_zero, zero_add]
  obtain ⟨v,hv⟩ := Ideal.pi_quotient_surjective hcop
    (fun i => algebraMap K (A ⧸ i.asIdeal^2) ((p.derivative.eval (θ i))⁻¹))
  have hr:ρ - v*aeval u p ∈ J^2:=by
    rw [show J^2 = ⨅ i:ι, i.asIdeal^2 from IsArtinianRing.nilradical_pow_eq_iInf A 2]
    simp only [Ideal.mem_iInf]
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv i, hpu,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hp' i), map_one, one_mul, sub_self]
  have hpJ:aeval u p ∈ J:=by
    rw [show J = ⨅ i:ι, i.asIdeal from IsArtinianRing.nilradical_eq_iInf A]
    simp only [Ideal.mem_iInf]
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ K i.asIdeal) (aeval u p)=0
    rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hut,
      aeval_algebraMap_apply_eq_algebraMap_eval, hp0, map_zero]
  have hJp:J=Ideal.span {aeval u p} :=
    nieqs ρ v (aeval u p) hJρ hpJ hr
  refine ⟨u, adeqt u p ?_ ?_⟩
  · exact mem_nilradical.mp hpJ
  · intro z
    let (i:ι) : Field (A ⧸ i.asIdeal):=Ideal.Quotient.field _
    choose c hc using fun i:ι =>
      (IsAlgClosed.algebraMap_bijective_of_isIntegral
        (k:=K) (K:=A ⧸ i.asIdeal)).2 (Ideal.Quotient.mk i.asIdeal z)
    let q:=Lagrange.interpolate Finset.univ θ c
    have hq (i:ι) : q.eval (θ i)=c i :=
      Lagrange.eval_interpolate_at_node _ hθ.injOn (Finset.mem_univ i)
    have hz:z - aeval u q ∈ J:=by
      rw [show J = ⨅ i:ι, i.asIdeal from IsArtinianRing.nilradical_eq_iInf A]
      simp only [Ideal.mem_iInf]
      intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      change _=(Ideal.Quotient.mkₐ K i.asIdeal) (aeval u q)
      rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hut,
        aeval_algebraMap_apply_eq_algebraMap_eval, hq, hc]
    rw [hJp,Ideal.mem_span_singleton] at hz
    obtain ⟨w,hw⟩ := hz
    exact ⟨q,w,by linear_combination hw⟩
end Global
end PermanentBorder.NormalizationMonogenic
namespace PermanentBorder.NormalizationMonogenic
open Polynomial
section LocalLift
variable {S B:Type*} [CommRing S] [IsLocalRing S] [CommRing B]
  [Algebra S B] [Module.Finite S B]
lemma adeqt0 (u:B)
    (hu:Function.Surjective fun p:S[X] =>
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S).map (algebraMap S B)) (aeval u p)) :
    Algebra.adjoin S {u} = ⊤ := by
  let A:=Algebra.adjoin S {u}
  have him:(Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S).map (algebraMap S B))) ''
      (A:Set B)=Set.univ:=by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨p,hp⟩ := hu z
    refine ⟨aeval u p, ?_, hp⟩
    change aeval u p ∈ Algebra.adjoin S {u}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p,rfl⟩
  have hspan:=(IsLocalRing.quotient_span_eq_top_iff_span_eq_top (S:=B) (A:Set B)).mp
    (by rw [him]; exact Submodule.span_univ)
  apply Subalgebra.toSubmodule_injective
  change A.toSubmodule = ⊤
  change Submodule.span S (A.toSubmodule:Set B) = ⊤ at hspan
  simpa only [Submodule.span_eq] using hspan
lemma exade
    [IsAlgClosed (IsLocalRing.ResidueField S)]
    [IsPrincipalIdealRing (B ⧸ (IsLocalRing.maximalIdeal S).map (algebraMap S B))] :
    ∃ u:B, Algebra.adjoin S {u} = ⊤ := by
  let J:=(IsLocalRing.maximalIdeal S).map (algebraMap S B)
  let Q:=B ⧸ J
  let K:=IsLocalRing.ResidueField S
  let:Algebra K Q:=Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have:IsScalarTower S K Q:=IsScalarTower.of_algebraMap_eq fun x => rfl
  have:Module.Finite K Q:=Module.Finite.of_restrictScalars_finite S K Q
  obtain ⟨v,hv⟩ := exade1 (K:=K) (A:=Q)
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨u, adeqt0 u ?_⟩
  intro z
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hv
  obtain ⟨p,hp⟩ := hv z
  obtain ⟨p',hp'⟩ := Polynomial.map_surjective (IsLocalRing.residue S)
    Ideal.Quotient.mk_surjective p
  refine ⟨p', ?_⟩
  change (Ideal.Quotient.mkₐ S J) (aeval u p')=z
  rw [← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hu]
  rw [← hp, ← hp']
  exact (aeval_map_algebraMap K v p').symm
lemma exade0 [IsPrincipalIdealRing B]
    [IsAlgClosed (IsLocalRing.ResidueField S)] :
    ∃ u:B, Algebra.adjoin S {u} = ⊤ := by
  have:IsPrincipalIdealRing (B ⧸ (IsLocalRing.maximalIdeal S).map (algebraMap S B)) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact exade
end LocalLift
end PermanentBorder.NormalizationMonogenic
namespace PermanentBorder.NormalizationDerivation
open Polynomial TensorProduct
section Localization
variable {R S T:Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Algebra.FormallyEtale S T]
noncomputable def exten (d:Derivation R S S) : Derivation R T T :=
  ((TensorProduct.AlgebraTensorModule.rid S T T).toLinearMap.comp
    ((d.liftKaehlerDifferential.baseChange T).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap)).compDer
        (KaehlerDifferential.D R T)
@[simp] lemma extendEtale_algebraMap (d:Derivation R S S) (s:S) :
    exten (T:=T) d (algebraMap S T s)=algebraMap S T (d s):=by
  simp only [exten, Derivation.coe_comp, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Derivation.coeFn_coe,
    LinearEquiv.coe_coe, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.baseChange_tmul, Derivation.liftKaehlerDifferential_comp_D,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
end Localization
section Polynomial
variable {R S:Type*} [CommRing R] [CommRing S] [Algebra R S]
noncomputable def coeff3 (d:Derivation R S S) : Derivation R S[X] S[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
@[simp] lemma coeffDeriv_coeff (d:Derivation R S S) (p:S[X]) (i:ℕ) : (coeff3 d p).coeff i=d (p.coeff i):=rfl
@[simp] lemma coeffDeriv_C (d:Derivation R S S) (s:S) :
    coeff3 d (C s)=C (d s):=by
  ext i
  simp only [coeffDeriv_coeff, coeff_C]
  split_ifs <;> simp
noncomputable def hamil (d:Derivation R S S) (p:S[X]) :
    Derivation R S[X] S[X] :=
  p.derivative • coeff3 d - (coeff3 d p) • (derivative'.restrictScalars R)
lemma hamse (d:Derivation R S S) (p:S[X]) : hamil d p p=0:=by
  simp only [hamil, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul]
  ring
@[simp] lemma hamiltonian_C (d:Derivation R S S) (p:S[X]) (s:S) :
    hamil d p (C s)=p.derivative*C (d s):=by
  simp [hamil]
lemma hapre (d:Derivation R S S) (p q:S[X])
    (hq:p ∣ q) : p ∣ hamil d p q:=by
  obtain ⟨q,rfl⟩ := hq
  rw [Derivation.leibniz, hamse]
  simp only [smul_eq_mul, mul_zero, add_zero]
  exact dvd_mul_right _ _
end Polynomial
section Monogenic
variable {R S B:Type*} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
noncomputable def scale1 (d:Derivation R S S) (u:B) (p:S[X])
    (hu:Algebra.adjoin S {u} = ⊤)
    (hp:∀ q:S[X], aeval u q=0↔p ∣ q) : Derivation R B B :=
  Derivation.liftOfSurjective
    (f:=(aeval u).restrictScalars R)
    (by change Function.Surjective (aeval u:S[X] →ₐ[S] B)
        rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval])
    (d:=hamil d p)
    (fun q hq => (hp _).mpr (hapre d p q ((hp q).mp hq)))
lemma scaae (d:Derivation R S S) (u:B) (p q:S[X])
    (hu:Algebra.adjoin S {u} = ⊤)
    (hp:∀ q:S[X], aeval u q=0↔p ∣ q) :
    scale1 d u p hu hp (aeval u q)=aeval u (hamil d p q) :=
  by
    unfold scale1
    apply Derivation.liftOfSurjective_apply
@[simp] lemma scaledExtension_algebraMap (d:Derivation R S S) (u:B) (p:S[X])
    (hu:Algebra.adjoin S {u} = ⊤)
    (hp:∀ q:S[X], aeval u q=0↔p ∣ q) (s:S) :
    scale1 d u p hu hp (algebraMap S B s) =
      aeval u p.derivative*algebraMap S B (d s):=by
  rw [← aeval_C u s, scaae, hamiltonian_C, map_mul, aeval_C]
end Monogenic
end PermanentBorder.NormalizationDerivation
namespace PermanentBorder.NormalizationDerivation
open Polynomial
section FractionGenerator
variable {S Q L B:Type*} [CommRing S] [IsDomain S] [Field Q] [Field L] [CommRing B]
  [Algebra S Q] [IsFractionRing S Q] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [Algebra S B] [Algebra B L] [IsScalarTower S B L] [IsIntegralClosure B S L]
  [Algebra.IsAlgebraic Q L]
lemma adfrg {u:B} (hu:Algebra.adjoin S {u} = ⊤) :
    Algebra.adjoin Q {algebraMap B L u} = ⊤ := by
  have:=IsIntegralClosure.isLocalization S Q L B
  let A:=Algebra.adjoin Q {algebraMap B L u}
  have hb (b:B) : algebraMap B L b ∈ A:=by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hu
    obtain ⟨p,rfl⟩ := hu b
    change (IsScalarTower.toAlgHom S B L) (aeval u p) ∈ A
    rw [← aeval_algHom_apply]
    rw [← aeval_map_algebraMap Q]
    change aeval (algebraMap B L u) _ ∈ Algebra.adjoin Q {algebraMap B L u}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_,rfl⟩
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨⟨b,a⟩,he⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors S)) z
  obtain ⟨s,hs,ha⟩ := a.property
  have hs0:s ≠ 0:=mem_nonZeroDivisors_iff_ne_zero.mp hs
  have he' : z*algebraMap S L s=algebraMap B L b:=by
    rw [IsScalarTower.algebraMap_apply S B L, ha]
    exact he
  have hq0:algebraMap S Q s ≠ 0:=by simpa only [map_zero] using (IsFractionRing.injective S Q).ne hs0
  have hz:z=algebraMap Q L ((algebraMap S Q s)⁻¹)*algebraMap B L b:=by
    rw [← he', IsScalarTower.algebraMap_apply S Q L]
    rw [mul_comm z, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  rw [hz]
  exact A.mul_mem (A.algebraMap_mem _) (hb b)
end FractionGenerator
section Normalization
variable {R S Q L B:Type*} [CommRing R] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [Algebra.IsSeparable Q L]
  [CommRing B] [IsDedekindDomain B] [IsPrincipalIdealRing B]
  [Algebra S B] [Module.Finite S B] [Algebra B L] [IsScalarTower S B L]
  [IsIntegralClosure B S L] [Module.IsTorsionFree S B]
  [Algebra R S] [Algebra R B] [IsScalarTower R S B]
include Q L in
lemma exscn (d:Derivation R S S) :
    ∃ (g:B) (D:Derivation R B B),
      differentIdeal S B=Ideal.span {g} ∧
      ∀ s:S, D (algebraMap S B s)=g*algebraMap S B (d s):=by
  obtain ⟨u,hu⟩ := NormalizationMonogenic.exade0 (S:=S) (B:=B)
  have hi:IsIntegral S u:=IsIntegralClosure.isIntegral S L u
  let p:=minpoly S u
  have hp (q:S[X]) : aeval u q=0↔p ∣ q:=minpoly.isIntegrallyClosed_dvd_iff hi q
  refine ⟨aeval u p.derivative, scale1 d u p hu hp, ?_, ?_⟩
  · have h:=conductor_mul_differentIdeal S Q L u (adfrg (Q:=Q) hu)
    rw [conductor_eq_top_of_adjoin_eq_top hu, Ideal.top_mul] at h
    exact h
  · exact scaledExtension_algebraMap d u p hu hp
end Normalization
end PermanentBorder.NormalizationDerivation
end OAI
end
section
namespace OAI
namespace PermanentBorder.FrobeniusDVR
open IsDiscreteValuationRing
variable {K B:Type*} [CommRing K] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra K B]
lemma valed (D:Derivation K B B) (z:B) :
    (addVal B) z ≤ (addVal B) (D z)+1:=by
  obtain ⟨π,hπ⟩ := exists_irreducible B
  by_cases hz:z=0
  · simp [hz, map_zero]
  obtain ⟨n,hn⟩ := associated_pow_irreducible hz hπ
  obtain ⟨u,hu⟩ := hn.symm
  rw [← hu]
  cases n with
  | zero => simp [pow_zero, addVal_eq_zero_of_unit]
  | succ n =>
    have hdiv:π^(n+1) ∣ π*D (π^(n+1) * ↑u):=by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
      refine ⟨(n+1:B)*D π * ↑u+π*D ↑u, ?_⟩
      rw [pow_succ]
      push_cast
      ring
    have hv:=(addVal_le_iff_dvd (R:=B)).mpr hdiv
    rw [hπ.addVal_pow, addVal_mul, addVal_uniformizer hπ] at hv
    simpa only [addVal_mul, hπ.addVal_pow, addVal_eq_zero_of_unit, add_zero, add_comm (1:ℕ∞)] using hv
variable [CharP B 2]
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma derivation_square (D:Derivation K B B) (a:B) : D (a^2)=0:=by
  have htwo:(2:B)=0:=CharP.cast_eq_zero _ 2
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, htwo]
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma desqp (D:Derivation K B B) (x c d:B) :
    D (c^2+x*d^2)=D x*d^2:=by
  rw [map_add, derivation_square, Derivation.leibniz, derivation_square]
  simp only [smul_eq_mul, mul_zero, zero_add]
  exact mul_comm _ _
lemma vasqp (D:Derivation K B B) (x c d:B) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x)+2*(addVal B) d+1:=by
  have h:=valed D (c^2+x*d^2)
  simpa only [desqp, addVal_mul, addVal_pow,
    nsmul_eq_mul, Nat.cast_ofNat] using h
omit [IsDomain B] [IsDiscreteValuationRing B] in
lemma brach (D:Derivation K B B) (x y a b c d:B)
    (h:a^2+x*b^2+y*c^2+x*y*d^2=0) :
    (b^2+y*d^2)*D x+(c^2+x*d^2)*D y=0:=by
  have hh:=congrArg D h
  simp only [map_add, Derivation.leibniz, derivation_square, map_zero, zero_add] at hh
  convert hh using 1
  simp only [smul_eq_mul]
  ring
end PermanentBorder.FrobeniusDVR
namespace PermanentBorder.FrobeniusDVR
open IsDiscreteValuationRing
variable {B:Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
lemma meido {I:Ideal B} {g f z:B}
    (hg:g ≠ 0) (h:I*Ideal.span {g} = Ideal.span {f})
    (hv:addVal B f ≤ addVal B g+addVal B z) : z ∈ I:=by
  have hm:z*g ∈ I*Ideal.span {g} := by
    rw [h, Ideal.mem_span_singleton]
    apply (addVal_le_iff_dvd (R:=B)).mp
    simpa only [addVal_mul, add_comm (addVal B z)] using hv
  obtain ⟨v,hv,he⟩ := Ideal.mem_mul_span_singleton.mp hm
  have he' : v=z:=mul_right_cancel₀ hg he
  rwa [he'] at hv
end PermanentBorder.FrobeniusDVR
namespace PermanentBorder.PlaneConductorDVR
open Polynomial IsDiscreteValuationRing
variable {K S Q L B:Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed S] [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [Algebra.IsSeparable Q L]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra S B] [Module.Finite S B] [Algebra B L] [IsScalarTower S B L]
  [IsIntegralClosure B S L] [Module.IsTorsionFree S B]
  [Algebra K B] [CharP B 2]
end PermanentBorder.PlaneConductorDVR
namespace PermanentBorder.FrobeniusDVR
open IsDiscreteValuationRing
variable {K B:Type*} [CommRing K] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra K B] [CharP B 2]
lemma grava (D:Derivation K B B) (x y a b c d:B)
    (h:a^2+x*b^2+y*c^2+x*y*d^2=0) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x)+(addVal B) (b^2+y*d^2):=by
  by_cases hdy:D y=0
  · have hh:=brach D x y a b c d h
    rw [hdy,mul_zero,add_zero] at hh
    rcases mul_eq_zero.mp hh with hf|hx
    · simp [hf]
    · simp [hx]
  · have he:=congrArg (addVal B) (CharTwo.add_eq_zero.mp (brach D x y a b c d h))
    rw [addVal_mul,addVal_mul] at he
    calc
      (addVal B) (c^2+x*d^2) ≤ (addVal B) (c^2+x*d^2)+(addVal B) (D y):=le_add_of_nonneg_right zero_le
      _=(addVal B) (D x)+(addVal B) (b^2+y*d^2):=by rw [← he,add_comm]
lemma ragrv (D:Derivation K B B) (x y a b c d z:B)
    (h:a^2+x*b^2+y*c^2+x*y*d^2=0)
    (hz:z ∈ (Ideal.span {b^2+y*d^2,c^2+x*d^2}).radical) :
    (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x)+(addVal B) (d^2*z):=by
  by_cases hz1:1 ≤ (addVal B) z
  · have hh:=vasqp D x c d
    rw [addVal_mul,addVal_pow,nsmul_eq_mul]
    calc
      (addVal B) (c^2+x*d^2) ≤ (addVal B) (D x)+2*(addVal B) d+1:=hh
      _ ≤ (addVal B) (D x)+2*(addVal B) d+(addVal B) z:=add_le_add le_rfl hz1
      _=(addVal B) (D x)+(2*(addVal B) d+(addVal B) z):=by ac_rfl
  · have hz0:(addVal B) z=0:=by
      have hh:=lt_of_not_ge hz1
      exact le_antisymm (Order.le_of_lt_add_one hh) zero_le
    have hzu:IsUnit z:=(addVal_eq_zero_iff (R:=B)).mp hz0
    have hI:Ideal.span {b^2+y*d^2,c^2+x*d^2} = ⊤ := by
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hz
      exact (Ideal.span {b^2+y*d^2,c^2+x*d^2}).eq_top_of_isUnit_mem hn (hzu.pow n)
    have hu:IsUnit (b^2+y*d^2)∨IsUnit (c^2+x*d^2):=by
      by_contra! hh
      have hm:Ideal.span {b^2+y*d^2,c^2+x*d^2} ≤ IsLocalRing.maximalIdeal B:=by
        apply Ideal.span_le.mpr
        intro w hw
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with rfl|rfl
        · exact hh.1
        · exact hh.2
      rw [hI] at hm
      exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (top_le_iff.mp hm)
    rcases hu with hfx|hfy
    · have hh:=grava D x y a b c d h
      rw [(addVal_eq_zero_iff (R:=B)).mpr hfx,add_zero] at hh
      exact hh.trans (le_add_of_nonneg_right zero_le)
    · rw [(addVal_eq_zero_iff (R:=B)).mpr hfy]
      exact zero_le
theorem ragrc0 (D:Derivation K B B)
    (x y a b c d g:B) (C:Ideal B)
    (hx:D x=g) (hg:g ≠ 0)
    (hC:C*Ideal.span {g} = Ideal.span {c^2+x*d^2})
    (h:a^2+x*b^2+y*c^2+x*y*d^2=0) :
    b^2+y*d^2 ∈ C∧c^2+x*d^2 ∈ C ∧
      ∀ z ∈ (Ideal.span {b^2+y*d^2,c^2+x*d^2}).radical, d^2*z ∈ C:=by
  refine ⟨?_,?_,?_⟩
  · apply meido hg hC
    simpa only [hx] using grava D x y a b c d h
  · apply meido hg hC
    exact le_add_of_nonneg_left zero_le
  · intro z hz
    apply meido hg hC
    simpa only [hx] using ragrv D x y a b c d z h hz
end PermanentBorder.FrobeniusDVR
namespace PermanentBorder.FrobeniusDVR
open IsDiscreteValuationRing
variable {K B:Type*} [CommRing K] [CommRing B] [IsDedekindDomain B]
  [Algebra K B] [CharP B 2]
theorem ragrc (D:Derivation K B B)
    (x y a b c d g:B) (C:Ideal B)
    (hx:D x=g) (hg:g ≠ 0) (hC0:C ≠ ⊥)
    (hC:C*Ideal.span {g} = Ideal.span {c^2+x*d^2})
    (h:a^2+x*b^2+y*c^2+x*y*d^2=0) :
    b^2+y*d^2 ∈ C∧c^2+x*d^2 ∈ C ∧
      ∀ z ∈ (Ideal.span {b^2+y*d^2,c^2+x*d^2}).radical, d^2*z ∈ C:=by
  have hloc (P:Ideal B) [P.IsMaximal] (hP:P ≠ ⊥) :
      let φ:=algebraMap B (Localization.AtPrime P)
      φ (b^2+y*d^2) ∈ C.map φ∧φ (c^2+x*d^2) ∈ C.map φ ∧
        ∀ z ∈ (Ideal.span {b^2+y*d^2,c^2+x*d^2}).radical,
          φ (d^2*z) ∈ C.map φ:=by
    let T:=Localization.AtPrime P
    let φ:=algebraMap B T
    have:IsDiscreteValuationRing T :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP T
    have hinj:Function.Injective φ:=IsLocalization.injective T P.primeCompl_le_nonZeroDivisors
    have:CharP T 2:=charP_of_injective_algebraMap hinj 2
    let D' := NormalizationDerivation.exten (T:=T) D
    have hx' : D' (φ x)=φ g:=by
      simp only [D',φ,NormalizationDerivation.extendEtale_algebraMap,hx]
    have hC' : C.map φ*Ideal.span {φ g} = Ideal.span {(φ c)^2+φ x*(φ d)^2} := by
      have hh:=congrArg (Ideal.map φ) hC
      rw [Ideal.map_mul φ C (Ideal.span {g})] at hh
      simpa only [Ideal.map_span,Set.image_singleton,map_add,map_mul,map_pow] using hh
    have h' : (φ a)^2+φ x*(φ b)^2+φ y*(φ c)^2+φ x*φ y*(φ d)^2=0:=by
      simpa only [map_add,map_mul,map_pow,map_zero] using congrArg φ h
    obtain ⟨hfx,hfy,hz⟩ := ragrc0 D' (φ x) (φ y)
      (φ a) (φ b) (φ c) (φ d) (φ g) (C.map φ) hx' (by simpa only [map_zero] using hinj.ne hg) hC' h'
    refine ⟨by simpa only [map_add,map_mul,map_pow] using hfx,
      by simpa only [map_add,map_mul,map_pow] using hfy,?_⟩
    intro z hzm
    have hz' : φ z ∈ (Ideal.span {(φ b)^2+φ y*(φ d)^2,
        (φ c)^2+φ x*(φ d)^2}).radical:=by
      have hh:=Ideal.map_radical_le φ (Ideal.mem_map_of_mem φ hzm)
      simpa only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
        map_add,map_mul,map_pow] using hh
    simpa only [map_mul,map_pow] using hz (φ z) hz'
  have hmem (z:B)
      (hz:∀ (P:Ideal B) [P.IsMaximal], P ≠ ⊥ →
        algebraMap B (Localization.AtPrime P) z ∈
          C.map (algebraMap B (Localization.AtPrime P))) : z ∈ C:=by
    apply Ideal.mem_of_localization_maximal
    intro P hP
    by_cases hP0:P = ⊥
    · have hCt:C = ⊤ := by
        by_contra hCt
        exact hC0 ((hP.eq_of_le hCt (hP0 ▸ bot_le)).symm.trans hP0)
      exact Ideal.mem_map_of_mem _ (hCt ▸ Submodule.mem_top)
    · exact hz P hP0
  refine ⟨hmem _ (fun P _ hP => (hloc P hP).1),
    hmem _ (fun P _ hP => (hloc P hP).2.1),?_⟩
  intro z hz
  exact hmem _ (fun P _ hP => (hloc P hP).2.2 z hz)
end PermanentBorder.FrobeniusDVR
namespace PermanentBorder.ReducedBranchConductor
open Polynomial
section Branch
variable {K S Q L B:Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
  [Field L] [Algebra Q L] [Algebra S L] [IsScalarTower S Q L]
  [FiniteDimensional Q L] [Algebra.IsSeparable Q L]
  [CommRing B] [IsDedekindDomain B] [IsPrincipalIdealRing B]
  [Algebra S B] [Module.Finite S B] [Algebra B L] [IsScalarTower S B L]
  [IsIntegralClosure B S L] [Module.IsTorsionFree S B]
  [Algebra K S] [Algebra K B] [IsScalarTower K S B] [CharP B 2]
include Q L in
theorem braco (δ:Derivation K S S) (x:S) (hx:δ x=1)
    (y a b c d:B) (f w:S[X])
    (hygen:Algebra.adjoin Q {algebraMap B L y} = ⊤)
    (hfactor:f=minpoly S y*w)
    (hsep:(f.map (algebraMap S Q)).Separable)
    (hfy:aeval y f.derivative=c^2+algebraMap S B x*d^2)
    (h:a^2+algebraMap S B x*b^2+y*c^2+algebraMap S B x*y*d^2=0) :
    let J:=conductor S y*Ideal.span {aeval y w}
    b^2+y*d^2 ∈ J∧c^2+algebraMap S B x*d^2 ∈ J ∧
      ∀ z ∈ (Ideal.span {b^2+y*d^2,c^2+algebraMap S B x*d^2}).radical,
        d^2*z ∈ J:=by
  have hyf:aeval y f=0:=by
    rw [hfactor,map_mul,minpoly.aeval,zero_mul]
  have hder0:aeval y f.derivative ≠ 0:=by
    have hz:aeval (algebraMap B L y) (f.map (algebraMap S Q))=0:=by
      rw [aeval_map_algebraMap]
      change aeval ((IsScalarTower.toAlgHom S B L) y) f=0
      rw [aeval_algHom_apply,hyf,map_zero]
    have hh:=hsep.aeval_derivative_ne_zero hz
    intro he
    apply hh
    rw [derivative_map,aeval_map_algebraMap]
    change aeval ((IsScalarTower.toAlgHom S B L) y) f.derivative=0
    rw [aeval_algHom_apply,he,map_zero]
  obtain ⟨g,D,hgD,hD⟩ :=
    NormalizationDerivation.exscn (Q:=Q) (L:=L) (B:=B) δ
  have hd:conductor S y*Ideal.span {g} = Ideal.span {aeval y (minpoly S y).derivative} := by
    rw [← hgD]
    exact conductor_mul_differentIdeal S Q L y hygen
  have hJ:(conductor S y*Ideal.span {aeval y w})*Ideal.span {g} =
      Ideal.span {c^2+algebraMap S B x*d^2} := by
    rw [mul_right_comm,hd,Ideal.span_singleton_mul_span_singleton,← map_mul]
    rw [← hfy]
    congr 1
    simp only [hfactor,derivative_mul,map_add,map_mul,minpoly.aeval,zero_mul,add_zero]
  have hg:g ≠ 0:=by
    intro hg
    rw [hg,Ideal.span_singleton_zero,Ideal.mul_bot] at hJ
    have hz:c^2+algebraMap S B x*d^2=0:=Ideal.span_singleton_eq_bot.mp hJ.symm
    exact hder0 (hfy.trans hz)
  have hJ0:conductor S y*Ideal.span {aeval y w} ≠ ⊥ := by
    intro hJ0
    rw [hJ0,Ideal.bot_mul] at hJ
    exact hder0 (hfy.trans (Ideal.span_singleton_eq_bot.mp hJ.symm))
  apply FrobeniusDVR.ragrc D
    (algebraMap S B x) y a b c d g _ _ hg hJ0 hJ h
  rw [hD,hx,map_one,mul_one]
end Branch
end PermanentBorder.ReducedBranchConductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.ReducedBranchConductor
open Polynomial
section Ideal
variable {S:Type*} [CommRing S]
noncomputable def gradientIdeal (f b c d:S[X]) (x:S) : Ideal S[X] :=
  Ideal.span {f, b^2+X*d^2,c^2+C x*d^2}
noncomputable def enlar (f b c d:S[X]) (x:S) : Ideal S[X] :=
  gradientIdeal f b c d x ⊔ Ideal.span {d^2} * (gradientIdeal f b c d x).radical
variable {B:Type*} [CommRing B] [Algebra S B]
lemma maenl (f b c d:S[X]) (x:S) (y:B) (J:Ideal B)
    (hf:aeval y f=0)
    (hb:aeval y (b^2+X*d^2) ∈ J)
    (hc:aeval y (c^2+C x*d^2) ∈ J)
    (hr:∀ z ∈ (Ideal.span {aeval y (b^2+X*d^2),aeval y (c^2+C x*d^2)}).radical,
      (aeval y d)^2*z ∈ J) :
    enlar f b c d x ≤ Ideal.comap (aeval y) J:=by
  let H:Ideal B:=Ideal.span {aeval y (b^2+X*d^2),aeval y (c^2+C x*d^2)}
  have hi:gradientIdeal f b c d x ≤ Ideal.comap (aeval y) H:=by
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with hz|hz|hz
    · rw [hz]
      change aeval y f ∈ H
      rw [hf]; exact H.zero_mem
    · rw [hz]; exact Ideal.subset_span (by simp)
    · rw [hz]; exact Ideal.subset_span (by simp)
  have hir:(gradientIdeal f b c d x).radical ≤ Ideal.comap (aeval y) H.radical:=by
    rw [Ideal.comap_radical]
    exact Ideal.radical_mono hi
  apply sup_le
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with hz|hz|hz
    · rw [hz]
      change aeval y f ∈ J
      rw [hf]; exact J.zero_mem
    · rw [hz]; exact hb
    · rw [hz]; exact hc
  · rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    change aeval y (d^2*z) ∈ J
    rw [map_mul,map_pow]
    exact hr _ (hir hz)
end Ideal
section Field
variable {Q:Type*} [Field Q]
lemma rooge (p:Q[X]) : Algebra.adjoin Q {AdjoinRoot.root p} = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top]
  intro z
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective z
  exact ⟨q,by rw [AdjoinRoot.aeval_eq]; exact hq⟩
lemma roose (p:Q[X]) [Fact (Irreducible p)] (hsep:p.Separable) :
    Algebra.IsSeparable Q (AdjoinRoot p):=by
  have hp0:p ≠ 0:=(Fact.out:Irreducible p).ne_zero
  have hr:IsSeparable Q (AdjoinRoot.root p):=hsep.of_dvd
    (minpoly.dvd Q _ (AdjoinRoot.eval₂_root p))
  have hl:Algebra.adjoin Q {AdjoinRoot.root p} ≤ (separableClosure Q (AdjoinRoot p)).toSubalgebra :=
    Algebra.adjoin_le (by intro z hz; obtain rfl:=Set.mem_singleton_iff.mp hz; exact hr)
  rw [rooge] at hl
  exact ⟨fun z => hl (show z ∈ (⊤ : Subalgebra Q (AdjoinRoot p)) from trivial)⟩
end Field
section Realization
variable {K S Q:Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Algebra K S] [CharP S 2]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
include K in
theorem irrre (δ:Derivation K S S) (x:S) (hx:δ x=1)
    (f p w a b c d:S[X]) (hp:p.Monic)
    (hir:Irreducible (p.map (algebraMap S Q)))
    (hfactor:f=p*w) (hsep:(f.map (algebraMap S Q)).Separable)
    (hsq:f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder:f.derivative=c^2+C x*d^2)
    (z:S[X]) (hz:z ∈ enlar f b c d x)
    (t:AdjoinRoot (p.map (algebraMap S Q))) (ht:IsIntegral S t) :
    ∃ q:S[X], AdjoinRoot.mk (p.map (algebraMap S Q)) ((w*q).map (algebraMap S Q)) =
      AdjoinRoot.mk (p.map (algebraMap S Q)) (z.map (algebraMap S Q))*t:=by
  let pg:=p.map (algebraMap S Q)
  let:Fact (Irreducible pg) := ⟨hir⟩
  let L:=AdjoinRoot pg
  let B:=integralClosure S L
  let:Algebra K B:=Algebra.compHom B (algebraMap K S)
  let:IsScalarTower K S B:=IsScalarTower.of_algebraMap_eq' rfl
  have hps:pg.Separable:=hsep.of_dvd (Polynomial.map_dvd _ (hfactor ▸ dvd_mul_right p w))
  let:Algebra.IsSeparable Q L:=roose pg hps
  let:FiniteDimensional Q L:=(AdjoinRoot.powerBasis hir.ne_zero).finite
  let:IsDedekindDomain B:=integralClosure.isDedekindDomain S Q L
  let:Module.Finite S B:=IsIntegralClosure.finite S Q L B
  let:IsPrincipalIdealRing B:=Conductor.intis (S:=S) (Q:=Q) (L:=L)
  have hsL:Function.Injective (algebraMap S L):=by
    rw [IsScalarTower.algebraMap_eq S Q L]
    exact (algebraMap Q L).injective.comp (IsFractionRing.injective S Q)
  have hsB:Function.Injective (algebraMap S B):=by
    intro a b h
    apply hsL
    simpa only [IsScalarTower.algebraMap_apply S B L] using congrArg (algebraMap B L) h
  let:CharP B 2:=charP_of_injective_algebraMap hsB 2
  let:Module.IsTorsionFree S B:=(Module.isTorsionFree_iff_algebraMap_injective).mpr hsB
  have hyi:IsIntegral S (AdjoinRoot.root pg) := ⟨p,hp,by
    change aeval (AdjoinRoot.root pg) p=0
    rw [AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self⟩
  let y:B:=IsIntegralClosure.mk' B (AdjoinRoot.root pg) hyi
  have hy:algebraMap B L y=AdjoinRoot.root pg:=IsIntegralClosure.algebraMap_mk' B _ hyi
  have hyint:IsIntegral S y:=IsIntegralClosure.isIntegral S L y
  have hmin:minpoly S y=p:=by
    apply Polynomial.map_injective _ (IsFractionRing.injective S Q)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions Q L hyint,hy,
      AdjoinRoot.minpoly_root hir.ne_zero,(hp.map _).leadingCoeff,inv_one,C_1,mul_one]
  have hygen:Algebra.adjoin Q {algebraMap B L y} = ⊤ := by rw [hy]; exact rooge pg
  have hfy:aeval y f=0:=by rw [hfactor,← hmin,map_mul,minpoly.aeval,zero_mul]
  have hsq' : (aeval y a)^2+algebraMap S B x*(aeval y b)^2+y*(aeval y c)^2+
      algebraMap S B x*y*(aeval y d)^2=0:=by
    simpa only [hsq,map_add,map_mul,map_pow,aeval_C,aeval_X] using hfy
  obtain ⟨hb,hc,hr⟩ := braco (Q:=Q) (L:=L) δ x hx y
    (aeval y a) (aeval y b) (aeval y c) (aeval y d) f w hygen
    (by rw [hmin]; exact hfactor) hsep (by simp only [hder,map_add,map_mul,map_pow,aeval_C]) hsq'
  have hm:aeval y z ∈ conductor S y*Ideal.span {aeval y w} := by
    change z ∈ Ideal.comap (aeval y) (conductor S y*Ideal.span {aeval y w})
    apply maenl f b c d x y _ hfy ?_ ?_ ?_ hz
    · simpa only [map_add,map_mul,map_pow,aeval_X] using hb
    · simpa only [map_add,map_mul,map_pow,aeval_C] using hc
    · simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C] using hr
  obtain ⟨u,hu,he⟩ := Ideal.mem_mul_span_singleton.mp hm
  let t' : B:=IsIntegralClosure.mk' B t ht
  have hur:=mem_conductor_iff.mp hu t'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hur
  obtain ⟨q,hq⟩ := hur
  change aeval y q=u*t' at hq
  refine ⟨q,?_⟩
  have hzb:aeval y (w*q)=aeval y z*t' := by
    rw [map_mul,hq,← he]
    ring
  have hh:=congrArg (algebraMap B L) hzb
  have hev (v:S[X]) : algebraMap B L (aeval y v) =
      AdjoinRoot.mk pg (v.map (algebraMap S Q)):=by
    change (IsScalarTower.toAlgHom S B L) (aeval y v)=_
    rw [← aeval_algHom_apply]
    change aeval (algebraMap B L y) v=_
    rw [hy,AdjoinRoot.aeval_eq_of_algebra]
  rw [map_mul (algebraMap B L),hev,hev,IsIntegralClosure.algebraMap_mk'] at hh
  exact hh
end Realization
end PermanentBorder.ReducedBranchConductor
namespace PermanentBorder.FactorNormalization
open Polynomial UniqueFactorizationMonoid
variable {S Q:Type*} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
omit [IsDomain S] in
lemma limof {f:S[X]} (hf:f.Monic) {p:Q[X]}
    (hp:p.Monic) (hd:p ∣ (f).map (algebraMap S Q)) :
    ∃ q:S[X], q.Monic∧q.map (algebraMap S Q)=p:=by
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd Q hf hd
  rw [hp.leadingCoeff,C_1,mul_one] at hq
  exact ⟨q,Polynomial.monic_of_injective (IsFractionRing.injective S Q)
    (hq ▸ hp),hq⟩
omit [IsDomain S] in
theorem exifa {f:S[X]} (hf:f.Monic)
    (hsep:((f).map (algebraMap S Q)).Separable) :
    ∃ (s:Finset Q[X]) (p:s→S[X]),
      (∀ i, (p i).Monic∧(p i).map (algebraMap S Q)=i.val∧Irreducible i.val) ∧
      (∏ i, p i)=f:=by
  classical
  let g:=(f).map (algebraMap S Q)
  have hg:g.Monic:=hf.map _
  let s:Finset Q[X] := ⟨normalizedFactors g,
    (squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hsep.squarefree⟩
  have hi (i:s) : Irreducible i.val∧i.val.Monic∧i.val ∣ g :=
    (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp i.property
  choose p hpm hpe using fun i:s => limof hf (hi i).2.1 (hi i).2.2
  refine ⟨s,p,fun i => ⟨hpm i,hpe i,(hi i).1⟩,?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective S Q)
  rw [Polynomial.map_prod]
  simp_rw [hpe]
  have hp:=leadingCoeff_mul_prod_normalizedFactors g
  rw [hg.leadingCoeff,C_1,one_mul] at hp
  change (∏ i:s, id (i:Q[X]))=g
  rw [Finset.prod_coe_sort]
  change ((normalizedFactors g).map id).prod=g
  simpa using hp
section Cofactors
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable (p:ι→S[X])
noncomputable def cofactor (i:ι) : S[X] := ∏ j ∈ Finset.univ.erase i, p j
omit [IsDomain S] [IsIntegrallyClosed S] in
lemma famuc (i:ι) : p i*cofactor p i = ∏ j, p j:=by
  classical
  exact Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)
omit [IsDomain S] [IsIntegrallyClosed S] in
lemma codvo {i j:ι} (h:i ≠ j) : p j ∣ cofactor p i:=by
  classical
  apply Finset.dvd_prod_of_mem
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  exact h.symm
end Cofactors
end PermanentBorder.FactorNormalization
namespace PermanentBorder.FactorNormalization
open Polynomial
section Reconstruct
variable {S Q ι:Type*} [CommRing S] [Field Q] [Algebra S Q]
  [Fintype ι] [DecidableEq ι]
variable (p:ι→S[X])
noncomputable def compo (i:ι) :
    AdjoinRoot (((∏ i,p i)).map (algebraMap S Q)) →ₐ[Q] AdjoinRoot (((p i).map (algebraMap S Q))) :=
  AdjoinRoot.algHomOfDvd Q _ _ (map_dvd (algebraMap S Q)
    (Finset.dvd_prod_of_mem p (Finset.mem_univ i)))
omit [DecidableEq ι] in
@[simp] lemma component_mk (i:ι) (q:Q[X]) :
    compo p i (AdjoinRoot.mk (((∏ i,p i)).map (algebraMap S Q)) q) =
      AdjoinRoot.mk (((p i).map (algebraMap S Q))) q:=by
  change (AdjoinRoot.algHomOfDvd Q _ _ _) _=_
  rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply,AdjoinRoot.algHomOfDvd_root,AdjoinRoot.aeval_eq]
omit [DecidableEq ι] in
lemma comin
    (hcop:Pairwise (fun i j => IsCoprime (((p i).map (algebraMap S Q))) (((p j).map (algebraMap S Q))))) :
    Function.Injective (fun z => fun i => compo (Q:=Q) p i z):=by
  intro z w h
  have hz:∀ i, compo p i (z-w)=0:=by
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  suffices z-w=0 from sub_eq_zero.mp this
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective (z-w)
  rw [← hq,AdjoinRoot.mk_eq_zero]
  rw [Polynomial.map_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact hcop hij
  · intro i _
    apply AdjoinRoot.mk_eq_zero.mp
    simpa only [← hq,component_mk] using hz i
theorem recon (hcop:Pairwise (fun i j => IsCoprime (((p i).map (algebraMap S Q))) (((p j).map (algebraMap S Q)))))
    (z:AdjoinRoot (((∏ i,p i)).map (algebraMap S Q))) (q:ι→S[X])
    (hz:∀ i, compo p i z =
      AdjoinRoot.mk (((p i).map (algebraMap S Q))) ((cofactor p i*q i).map (algebraMap S Q))) :
    AdjoinRoot.mk (((∏ i,p i)).map (algebraMap S Q))
      ((∑ i, cofactor p i*q i).map (algebraMap S Q))=z:=by
  apply comin p hcop
  funext i
  dsimp only
  rw [component_mk,Polynomial.map_sum,map_sum]
  rw [Finset.sum_eq_single i]
  · exact (hz i).symm
  · intro j _ hji
    apply AdjoinRoot.mk_eq_zero.mpr
    exact Polynomial.map_dvd (algebraMap S Q)
      (dvd_mul_of_dvd_left (codvo p hji) (q j))
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
end Reconstruct
end PermanentBorder.FactorNormalization
namespace PermanentBorder.ReducedBranchConductor
open Polynomial FactorNormalization
section
variable {K S Q:Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [IsLocalRing S] [IsAlgClosed (IsLocalRing.ResidueField S)]
  [Algebra K S] [CharP S 2]
  [Field Q] [Algebra S Q] [IsFractionRing S Q]
include K in
theorem relor (δ:Derivation K S S) (x:S) (hx:δ x=1)
    (f a b c d:S[X]) (hf:f.Monic)
    (hsep:(f.map (algebraMap S Q)).Separable)
    (hsq:f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder:f.derivative=c^2+C x*d^2)
    (z:S[X]) (hz:z ∈ enlar f b c d x)
    (t:AdjoinRoot (f.map (algebraMap S Q))) (ht:IsIntegral S t) :
    ∃ q:S[X], AdjoinRoot.mk (f.map (algebraMap S Q)) (q.map (algebraMap S Q)) =
      AdjoinRoot.mk (f.map (algebraMap S Q)) (z.map (algebraMap S Q))*t:=by
  classical
  obtain ⟨s,p,hp,hprod⟩ := exifa hf hsep
  subst hprod
  have hfac (i:s) : (∏ j, p j)=p i*cofactor p i:=(famuc p i).symm
  have hcop:Pairwise (fun i j => IsCoprime
      ((p i).map (algebraMap S Q)) ((p j).map (algebraMap S Q))):=by
    intro i j hij
    have hh:=hsep
    rw [hfac i,Polynomial.map_mul] at hh
    exact hh.isCoprime.of_isCoprime_of_dvd_right (Polynomial.map_dvd _ (codvo p hij))
  have ht' (i:s) : IsIntegral S (compo (Q:=Q) p i t) :=
    ht.map ((compo (Q:=Q) p i).restrictScalars S)
  have hr (i:s):=irrre δ x hx (∏j,p j) (p i) (cofactor p i)
    a b c d (hp i).1 (by rw [(hp i).2.1]; exact (hp i).2.2)
    (hfac i) hsep hsq hder z hz (compo (Q:=Q) p i t) (ht' i)
  choose q hq using hr
  refine ⟨∑ i, cofactor p i*q i,?_⟩
  apply recon p hcop
  intro i
  rw [map_mul,component_mk]
  exact (hq i).symm
end
end PermanentBorder.ReducedBranchConductor
namespace PermanentBorder.ReducedBranchConductor
open Polynomial
section BaseChange
variable {S U:Type*} [CommRing S] [CommRing U] (ρ:S →+* U)
lemma grama (f b c d:S[X]) (x:S) :
    Ideal.map (Polynomial.mapRingHom ρ) (gradientIdeal f b c d x) =
      gradientIdeal (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x):=by
  simp only [gradientIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    coe_mapRingHom,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
lemma enmal (f b c d:S[X]) (x:S) :
    Ideal.map (Polynomial.mapRingHom ρ) (enlar f b c d x) ≤
      enlar (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x):=by
  rw [enlar,Ideal.map_sup,Ideal.map_mul,grama]
  apply sup_le_sup le_rfl
  apply Ideal.mul_mono
  · simp only [Ideal.map_span,Set.image_singleton,coe_mapRingHom,Polynomial.map_pow]
    exact le_rfl
  · exact (Ideal.map_radical_le (Polynomial.mapRingHom ρ)).trans_eq (congrArg Ideal.radical (grama ρ f b c d x))
end BaseChange
section LocalGlobal
variable {S Q:Type*} [CommRing S] [Field Q] [Algebra S Q]
lemma mapto (U:Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f:S[X]) :
    f.map (algebraMap S Q)=(f.map (algebraMap S U)).map (algebraMap U Q):=by
  rw [map_map,← IsScalarTower.algebraMap_eq]
noncomputable def gener1 (U:Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f:S[X]) :
    AdjoinRoot (f.map (algebraMap S Q)) ≃ₐ[Q]
      AdjoinRoot ((f.map (algebraMap S U)).map (algebraMap U Q)) :=
  AdjoinRoot.algEquivOfEq Q _ _ (mapto U f)
lemma genmk (U:Type*) [CommRing U] [Algebra S U] [Algebra U Q]
    [IsScalarTower S U Q] (f p:S[X]) :
    gener1 U f (AdjoinRoot.mk _ (p.map (algebraMap S Q))) =
      AdjoinRoot.mk _ ((p.map (algebraMap S U)).map (algebraMap U Q)):=by
  have he:(gener1 (Q:=Q) U f).toAlgHom.comp
      (AdjoinRoot.mkₐ (f.map (algebraMap S Q))) =
      AdjoinRoot.mkₐ ((f.map (algebraMap S U)).map (algebraMap U Q)):=by
    ext
    exact AdjoinRoot.algEquivOfEq_root _ _ (mapto U f)
  rw [← mapto U p]
  exact AlgHom.congr_fun he _
end LocalGlobal
section Lattice
variable {S:Type*} [CommRing S] [IsDomain S]
lemma polal (f:S[X])
    (t:AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    (hlocal:∀ (P:Ideal S) [P.IsMaximal],
      ∃ q:(Localization.AtPrime P)[X],
        AdjoinRoot.mk _ (q.map (algebraMap (Localization.AtPrime P) (FractionRing S))) =
          gener1 (Localization.AtPrime P) f t) :
    ∃ q:S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S)))=t:=by
  let E:=AdjoinRoot (f.map (algebraMap S (FractionRing S)))
  let j:S[X] →ₐ[S] E:=(AdjoinRoot.mkₐ _).restrictScalars S |>.comp
    (Polynomial.mapAlgHom (Algebra.ofId S (FractionRing S)))
  let N:Submodule S E:=LinearMap.range j.toLinearMap
  let D:Ideal S:=Submodule.comap (LinearMap.toSpanSingleton S E t) N
  have hD:D = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal D hn
    let:=hP
    let U:=Localization.AtPrime P
    obtain ⟨q,hq⟩ := hlocal P
    obtain ⟨s,hs,hsp⟩ := IsLocalization.integerNormalization_spec P.primeCompl q
    have hst:(s:S) • t ∈ N:=by
      refine ⟨IsLocalization.integerNormalization P.primeCompl q,?_⟩
      change j _=s • t
      apply (gener1 U f).injective
      change gener1 U f (AdjoinRoot.mk _ ((IsLocalization.integerNormalization P.primeCompl q).map (algebraMap S (FractionRing S))))=_
      rw [genmk,hsp]
      change ((AdjoinRoot.mkₐ _).restrictScalars S)
        (((Polynomial.mapAlgHom (Algebra.ofId U (FractionRing S))).restrictScalars S) (s • q)) =
        ((gener1 U f).restrictScalars S) (s • t)
      rw [map_smul,map_smul,map_smul]
      exact congrArg (fun u => s • u) hq
    have hsD:s ∈ D:=hst
    exact hs (hDP hsD)
  have ht:t ∈ N:=by
    have hh:(1:S) ∈ D:=by rw [hD]; trivial
    simpa only [D,Submodule.mem_comap,LinearMap.toSpanSingleton_apply,one_smul] using hh
  exact ht
end Lattice
section Residue
variable {K:Type*} [Field K] [IsAlgClosed K]
lemma porea (P:Ideal K[X]) [P.IsMaximal] :
    IsAlgClosed P.ResidueField:=by
  let:Algebra.FiniteType K P.ResidueField:=Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom K K[X] P.ResidueField) P.algebraMap_residueField_surjective
  let:Module.Finite K P.ResidueField:=finite_of_finite_type_of_isJacobsonRing K P.ResidueField
  exact IsAlgClosed.of_ringEquiv K _ (RingEquiv.ofBijective (algebraMap K P.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral)
end Residue
section Global
variable {K S:Type*} [CommRing K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [Algebra K S] [CharP S 2]
theorem reglr (δ:Derivation K S S) (x:S) (hx:δ x=1)
    (hres:∀ (P:Ideal S) [P.IsMaximal], IsAlgClosed P.ResidueField)
    (f a b c d:S[X]) (hf:f.Monic)
    (hsep:(f.map (algebraMap S (FractionRing S))).Separable)
    (hsq:f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder:f.derivative=c^2+C x*d^2)
    (z:S[X]) (hz:z ∈ enlar f b c d x)
    (t:AdjoinRoot (f.map (algebraMap S (FractionRing S)))) (ht:IsIntegral S t) :
    ∃ q:S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S))) =
      AdjoinRoot.mk _ (z.map (algebraMap S (FractionRing S)))*t:=by
  apply polal
  intro P hP
  let U:=Localization.AtPrime P
  let:IsAlgClosed (IsLocalRing.ResidueField U):=hres P
  let:CharP U 2:=charP_of_injective_algebraMap
    (IsLocalization.injective U P.primeCompl_le_nonZeroDivisors) 2
  let ρ:=algebraMap S U
  let δ' := NormalizationDerivation.exten (T:=U) δ
  have hx' : δ' (ρ x)=1:=by
    rw [NormalizationDerivation.extendEtale_algebraMap,hx,map_one]
  have ht' : IsIntegral U (gener1 U f t) :=
    (ht.map ((gener1 U f).restrictScalars S).toAlgHom).tower_top
  have hs' : (f.map ρ)= (a.map ρ)^2+C (ρ x)*(b.map ρ)^2+
      X*(c.map ρ)^2+C (ρ x)*X*(d.map ρ)^2:=by
    rw [hsq]
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X]
  have hd' : (f.map ρ).derivative=(c.map ρ)^2+C (ρ x)*(d.map ρ)^2:=by
    rw [Polynomial.derivative_map,hder]
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C]
  have hz' : z.map ρ ∈ enlar (f.map ρ) (b.map ρ) (c.map ρ) (d.map ρ) (ρ x) :=
    enmal ρ f b c d x (Ideal.mem_map_of_mem (Polynomial.mapRingHom ρ) hz)
  obtain ⟨q,hq⟩ := relor δ' (ρ x) hx' (f.map ρ) (a.map ρ)
    (b.map ρ) (c.map ρ) (d.map ρ) (hf.map ρ) (by rw [← mapto U f]; exact hsep)
    hs' hd' (z.map ρ) hz' (gener1 U f t) ht'
  refine ⟨q,?_⟩
  rw [map_mul,genmk]
  exact hq
end Global
end PermanentBorder.ReducedBranchConductor
end OAI
end
section
namespace OAI
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K:Type*} [Field K]
abbrev Plane:=MvPolynomial (Fin 2) K
abbrev weight:Fin 2→ℤ:=fun _ => 1
abbrev H (d:ℤ):=Piece (K:=K) weight d
noncomputable def piece (d:ℤ) : H (K:=K) d ≃ₗ[K] (Degre (Fin 2) d→K) where
  toFun p s:=p.val.coeff s.val
  invFun b := ⟨∑ s:Degre (Fin 2) d, monomial s.val (b s), sudeh d b⟩
  left_inv p:=Subtype.ext (hosud p.property).symm
  right_inv b:=funext (cosud d b)
  map_add' p q:=by ext s; rfl
  map_smul' c p:=by ext s; exact coeff_smul s.val c p.val
instance piece_finite (d:ℤ) : Module.Finite K (H (K:=K) d) :=
  Module.Finite.of_injective (piece d).toLinearMap (piece d).injective
lemma defit (s:Fin 2 →₀ ℕ) : s.degree=s 0+s 1:=by
  rw [Finsupp.degree_eq_sum]
  exact Fin.sum_univ_two s
noncomputable def degre (n:ℕ) : Degre (Fin 2) (n:ℤ) ≃ Fin (n+1) where
  toFun s := ⟨s.val 0, by
    have hs:s.val 0+s.val 1=n:=by exact_mod_cast defit s.val ▸ s.property
    omega⟩
  invFun i := ⟨Finsupp.equivFunOnFinite.symm (fun j => if j=0 then i.val else n-i.val), by
    rw [defit]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte, Fin.isValue]
    have hh:(1:Fin 2) ≠ 0:=by decide
    simp only [hh, ↓reduceIte]
    omega⟩
  left_inv s:=by
    apply Subtype.ext
    ext i
    have hs:s.val 0+s.val 1=n:=by exact_mod_cast defit s.val ▸ s.property
    fin_cases i
    · simp
    · simp only [Finsupp.coe_equivFunOnFinite_symm]
      change (if (1:Fin 2)=0 then s.val 0 else n - s.val 0)=s.val 1
      simp only [show (1:Fin 2) ≠ 0 by decide, ↓reduceIte]
      omega
  right_inv i:=by
    apply Fin.ext
    simp
lemma finpi (d:ℤ) : Module.finrank K (H (K:=K) d)=(d+1).toNat:=by
  rw [(piece d).finrank_eq, Module.finrank_pi]
  by_cases hd:0 ≤ d
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [Fintype.card_congr (degre n), Fintype.card_fin]
    omega
  · have:IsEmpty (Degre (Fin 2) d) := ⟨fun s => by
      have hs:(0:ℤ) ≤ s.val.degree:=by positivity
      exact hd (s.property ▸ hs)⟩
    have hc:Fintype.card (Degre (Fin 2) d)=0:=Fintype.card_eq_zero
    rw [hc]
    omega
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K:Type*} [Field K]
noncomputable def varMul (i:Fin 2) (n:ℕ) :
    H (K:=K) (n:ℤ) →ₗ[K] H (K:=K) ((n+1:ℕ) : ℤ) where
  toFun p := ⟨X i*p.val, by
    have hh:=(homin (isHomogeneous_X K i)).mul p.property
    change (X i*p.val).IsWeightedHomogeneous weight ((n+1:ℕ) : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hh⟩
  map_add' p q:=Subtype.ext (mul_add _ _ _)
  map_smul' c p:=Subtype.ext (mul_smul_comm _ _ _)
lemma varin (i:Fin 2) (n:ℕ) :
    Function.Injective (varMul (K:=K) i n):=by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ (X_ne_zero i) (congrArg Subtype.val h)
lemma pidel {n:ℕ} (p:H (K:=K) (n:ℤ)) (i:Fin 2) :
    p.val.degreeOf i ≤ n :=
  (degreeOf_le_totalDegree _ _).trans (intho p.property).totalDegree_le
theorem exvao {n:ℕ} (W:Submodule K (H (K:=K) (n:ℤ)))
    (hW:W ≠ ⊥) :
    ∃ p ∈ W, varMul 0 n p ∉ W.map (varMul 1 n):=by
  classical
  obtain ⟨p,hp,hp0⟩ := W.ne_bot_iff.mp hW
  have hpv:p.val ≠ 0:=fun h => hp0 (Subtype.ext h)
  let P:ℕ→Prop:=fun j => ∃ v ∈ W, v.val ≠ 0∧v.val.degreeOf 0=j
  have he:P (p.val.degreeOf 0) := ⟨p,hp,hpv,rfl⟩
  have hb:=pidel p 0
  obtain ⟨q,hq,hq0,hqm⟩ := Nat.findGreatest_spec hb he
  refine ⟨q,hq,?_⟩
  rintro ⟨z,hz,heq⟩
  have hz0:z.val ≠ 0:=by
    intro h
    have hh:=congrArg Subtype.val heq
    change X 1*z.val=X 0*q.val at hh
    rw [h,mul_zero] at hh
    exact (mul_ne_zero (X_ne_zero 0) hq0) hh.symm
  have hzm:z.val.degreeOf 0 ≤ Nat.findGreatest P n :=
    Nat.le_findGreatest (pidel z 0) ⟨z,hz,hz0,rfl⟩
  have hh:=congrArg (fun v:H (K:=K) ((n+1:ℕ) : ℤ) => v.val.degreeOf 0) heq
  change (X 1*z.val).degreeOf 0=(X 0*q.val).degreeOf 0 at hh
  rw [mul_comm (X 1), degreeOf_mul_X_of_ne _ (by decide:(0:Fin 2) ≠ 1),
    mul_comm (X 0), (degreeOf_mul_X_eq_degreeOf_add_one_iff 0 q.val).mpr hq0] at hh
  omega
lemma fivas {n:ℕ} (W:Submodule K (H (K:=K) (n:ℤ)))
    (hW:W ≠ ⊥) :
    Module.finrank K W+1 ≤
      Module.finrank K ↥(W.map (varMul 0 n) ⊔ W.map (varMul 1 n)):=by
  obtain ⟨p,hp,hnot⟩ := exvao W hW
  have hlt:W.map (varMul 1 n) < W.map (varMul 0 n) ⊔ W.map (varMul 1 n):=by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    apply hnot
    rw [heq]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hp)
  have hf:=Submodule.finrank_strictMono hlt
  dsimp only at hf
  rw [← (Submodule.equivMapOfInjective (varMul 1 n) (varin 1 n) W).finrank_eq] at hf
  omega
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K:Type*} [Field K]
lemma hofar {a b:Plane (K:=K)} {e t:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (h0:a ≠ 0)
    (hab:(a*b).IsWeightedHomogeneous weight t) :
    b.IsWeightedHomogeneous weight (t-e):=by
  have hh:=weightedHomogeneousComponent_eq_self hab
  rw [promu weight ha] at hh
  have hb:weightedHomogeneousComponent weight (t-e) b=b:=mul_left_cancel₀ h0 hh
  rw [← hb]
  exact weightedHomogeneousComponent_mem weight b (t-e)
lemma mulin0 {a:Plane (K:=K)} {e:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (ha0:a ≠ 0) (t:ℤ) :
    Function.Injective (mulPiece weight ha t):=by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ ha0 (congrArg Subtype.val h)
noncomputable abbrev multi {a:Plane (K:=K)} {e:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (t:ℤ) :=
  LinearMap.range (mulPiece weight ha t)
lemma finmu {a:Plane (K:=K)} {e:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (ha0:a ≠ 0) (t:ℤ) :
    Module.finrank K (multi ha t)=(t-e+1).toNat:=by
  rw [LinearMap.finrank_range_of_inj (mulin0 ha ha0 t), finpi]
lemma mulin {a b:Plane (K:=K)} {e f:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (hb:b.IsWeightedHomogeneous weight f)
    (hb0:b ≠ 0) (hab:IsRelPrime a b) (t:ℤ) :
    multi ha t ⊓ multi hb t =
      multi (ha.mul hb) t:=by
  ext p
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have huv:a*u.val=b*v.val:=congrArg Subtype.val (hu.trans hv.symm)
    have hd:b ∣ u.val:=hab.symm.dvd_of_dvd_mul_left ⟨v,huv⟩
    obtain ⟨w,hw⟩ := hd
    have hbw:(b*w).IsWeightedHomogeneous weight (t-e):=hw ▸ u.property
    have hwh:=hofar hb hb0 hbw
    have hh:(t-e)-f=t-(e+f):=by ring
    rw [hh] at hwh
    refine ⟨⟨w,hwh⟩,?_⟩
    apply Subtype.ext
    change (a*b)*w=p.val
    rw [mul_assoc, ← hw]
    exact congrArg Subtype.val hu
  · rintro ⟨w,hw⟩
    have hbw:(b*w.val).IsWeightedHomogeneous weight (t-e):=by
      convert hb.mul w.property using 1; ring
    have haw:(a*w.val).IsWeightedHomogeneous weight (t-f):=by
      convert ha.mul w.property using 1; ring
    constructor
    · refine ⟨⟨b*w.val,hbw⟩,?_⟩
      apply Subtype.ext
      change a*(b*w.val)=p.val
      rw [← mul_assoc]
      exact congrArg Subtype.val hw
    · refine ⟨⟨a*w.val,haw⟩,?_⟩
      apply Subtype.ext
      change b*(a*w.val)=p.val
      rw [← mul_assoc, mul_comm b a]
      exact congrArg Subtype.val hw
end PermanentBorder.PlaneHilbert
end OAI
end
section
namespace OAI
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K R:Type*} [Field K] [CommRing R] [Algebra K R]
noncomputable def filtered (q:Plane (K:=K) →ₐ[K] R) : ℕ→Submodule K R
  | 0 => ⊥
  | n+1 => (restrictTotalDegree (Fin 2) K n).map q.toLinearMap
instance filtered_finite (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    Module.Finite K (filtered q n):=by
  cases n with
  | zero => exact inferInstanceAs (Module.Finite K (⊥ : Submodule K R))
  | succ n => exact Module.Finite.map _ _
lemma mefis (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) (z:R) :
    z ∈ filtered q (n+1) ↔ ∃ p:Plane (K:=K), p.totalDegree ≤ n∧q p=z:=by
  simp only [filtered,Submodule.mem_map,mem_restrictTotalDegree,AlgHom.toLinearMap_apply]
lemma filmo (q:Plane (K:=K) →ₐ[K] R) : Monotone (filtered q):=by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact bot_le
  | succ n =>
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (mefis q n z).mp hz
    exact (mefis q (n+1) _).mpr ⟨p,by omega,rfl⟩
lemma homef (q:Plane (K:=K) →ₐ[K] R) {n:ℕ}
    (p:H (K:=K) (n:ℤ)) : q p.val ∈ filtered q (n+1):=by
  exact (mefis q n _).mpr
    ⟨p.val,(intho p.property).totalDegree_le,rfl⟩
lemma muXfi (q:Plane (K:=K) →ₐ[K] R) (i:Fin 2) {n:ℕ}
    {z:R} (hz:z ∈ filtered q n) : q (X i)*z ∈ filtered q (n+1):=by
  cases n with
  | zero =>
    have hz0:z=0:=hz
    simp [hz0]
  | succ n =>
    obtain ⟨p,hp,rfl⟩ := (mefis q n z).mp hz
    apply (mefis q (n+1) _).mpr
    refine ⟨X i*p,?_,map_mul _ _ _⟩
    have hx:(X i:Plane (K:=K)).totalDegree=1:=totalDegree_X i
    exact (totalDegree_mul _ _).trans (by rw [hx]; omega)
noncomputable def topCo (n:ℕ) : Plane (K:=K) →ₗ[K] H (K:=K) (n:ℤ) :=
  (homogeneousComponent n).codRestrict _ (fun p =>
    homin (homogeneousComponent_isHomogeneous n p))
lemma sutod0 {p:Plane (K:=K)} {n:ℕ}
    (hp:p.totalDegree ≤ n+1) : (p-(topCo (n+1) p).val).totalDegree ≤ n:=by
  classical
  apply Finset.sup_le
  intro s hs
  have hc:(p-(topCo (n+1) p).val).coeff s ≠ 0:=mem_support_iff.mp hs
  change s.degree ≤ n
  by_contra! hn
  apply hc
  change (p-homogeneousComponent (n+1) p).coeff s=0
  rw [coeff_sub,coeff_homogeneousComponent]
  by_cases he:s.degree=n+1
  · simp [he]
  · have hlt:p.totalDegree < s.degree:=by omega
    simp [he,coeff_eq_zero_of_totalDegree_lt hlt]
lemma sutom (q:Plane (K:=K) →ₐ[K] R)
    {p:Plane (K:=K)} {n:ℕ} (hp:p.totalDegree ≤ n) :
    q p - q (topCo n p).val ∈ filtered q n:=by
  cases n with
  | zero =>
    have he:p=(topCo 0 p).val:=by
      change p=homogeneousComponent 0 p
      rw [homogeneousComponent_zero]
      exact (totalDegree_eq_zero_iff_eq_C).mp (Nat.eq_zero_of_le_zero hp)
    rw [← he, sub_self]
    exact (filtered q 0).zero_mem
  | succ n =>
    exact (mefis q n _).mpr
      ⟨p-(topCo (n+1) p).val,sutod0 hp,map_sub _ _ _⟩
noncomputable def leadi0 (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    H (K:=K) (n:ℤ) →ₗ[K] R ⧸ filtered q n :=
  (filtered q n).mkQ.comp (q.toLinearMap.comp (H (K:=K) (n:ℤ)).subtype)
noncomputable abbrev leadi (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    Submodule K (H (K:=K) (n:ℤ)):=LinearMap.ker (leadi0 q n)
lemma memle (q:Plane (K:=K) →ₐ[K] R) (n:ℕ)
    (p:H (K:=K) (n:ℤ)) : p ∈ leadi q n↔q p.val ∈ filtered q n:=by
  simp only [leadi,LinearMap.mem_ker,leadi0,LinearMap.comp_apply,
    Submodule.subtype_apply,AlgHom.toLinearMap_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
lemma varle (q:Plane (K:=K) →ₐ[K] R) (i:Fin 2) (n:ℕ) :
    (leadi q n).map (varMul i n) ≤ leadi q (n+1):=by
  rintro _ ⟨p,hp,rfl⟩
  change p ∈ leadi q n at hp
  rw [memle] at hp ⊢
  change q (X i*p.val) ∈ _
  rw [map_mul]
  exact muXfi q i hp
lemma leara (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    LinearMap.range (leadi0 q n)=(filtered q (n+1)).map (filtered q n).mkQ:=by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨q p.val,homef q p,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (mefis q n r).mp hr
    refine ⟨topCo n p,?_⟩
    change Submodule.Quotient.mk (q (topCo n p).val)=Submodule.Quotient.mk (q p)
    apply (Submodule.Quotient.eq _).mpr
    simpa only [neg_sub] using (filtered q n).neg_mem (sutom q hp)
noncomputable def filte (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) : ℕ :=
  Module.finrank K (H (K:=K) (n:ℤ) ⧸ leadi q n)
lemma fiadr (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    filte q n+Module.finrank K (filtered q n)=Module.finrank K (filtered q (n+1)):=by
  let f:=(filtered q n).mkQ.domRestrict (filtered q (n+1))
  have hr:LinearMap.range f=LinearMap.range (leadi0 q n):=by
    rw [leara,LinearMap.range_domRestrict]
  have hk:LinearMap.ker f=(filtered q n).comap (filtered q (n+1)).subtype:=by
    simp only [f,LinearMap.domRestrict,LinearMap.ker_comp,Submodule.ker_mkQ]
  have hh:=f.finrank_range_add_finrank_ker
  rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (filmo q (Nat.le_succ n))).finrank_eq] at hh
  unfold filte
  rw [(leadi0 q n).quotKerEquivRange.finrank_eq]
  exact hh
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K:Type*} [Field K]
variable (W:(n:ℕ)→Submodule K (H (K:=K) (n:ℤ)))
noncomputable def quoti (n:ℕ) : ℕ:=Module.finrank K (H (K:=K) (n:ℤ) ⧸ W n)
lemma quadr (n:ℕ) : quoti W n+Module.finrank K (W n)=n+1:=by
  rw [quoti, Submodule.finrank_quotient_add_finrank, finpi]
  omega
lemma quole (n:ℕ) : quoti W n ≤ n+1:=by
  have:=quadr W n
  omega
variable (hW:∀ (i:Fin 2) (n:ℕ), (W n).map (varMul i n) ≤ W (n+1))
include hW in
lemma qusul {n:ℕ}
    (hn:quoti W n < n+1) : quoti W (n+1) ≤ quoti W n:=by
  have h0:W n ≠ ⊥ := by
    intro h
    have hh:=quadr W n
    rw [h, finrank_bot] at hh
    omega
  have hh:=fivas (W n) h0
  have hl:Module.finrank K ↥((W n).map (varMul 0 n) ⊔ (W n).map (varMul 1 n)) ≤
      Module.finrank K (W (n+1)):=Submodule.finrank_mono (sup_le (hW 0 n) (hW 1 n))
  have h1:=quadr W n
  have h2:=quadr W (n+1)
  omega
include hW in
lemma quleo {n m:ℕ}
    (hn:quoti W n < n+1) (hnm:n ≤ m) : quoti W m ≤ quoti W n:=by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    exact (qusul W hW (by omega:quoti W m < m+1)).trans ih
include hW in
lemma quono {n m:ℕ} (hnm:n ≤ m) :
    (n+1)*quoti W m ≤ (m+1)*quoti W n:=by
  rcases (quole W n).eq_or_lt with he|hl
  · rw [he]
    have:=quole W m
    nlinarith
  · have hh:=quleo W hW hl hnm
    nlinarith
theorem qucob
    {a b:Plane (K:=K)} {e f:ℤ}
    (ha:a.IsWeightedHomogeneous weight e) (hb:b.IsWeightedHomogeneous weight f)
    (ha0:a ≠ 0) (hb0:b ≠ 0) (hab:IsRelPrime a b) (n:ℕ)
    (haW:multi ha (n:ℤ) ≤ W n)
    (hbW:multi hb (n:ℤ) ≤ W n) :
    quoti W n+((n:ℤ)-e+1).toNat+((n:ℤ)-f+1).toNat ≤
      n+1+((n:ℤ)-(e+f)+1).toNat:=by
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq
    (multi ha (n:ℤ)) (multi hb (n:ℤ))
  rw [mulin ha hb hb0 hab,
    finmu ha ha0, finmu hb hb0,
    finmu (ha.mul hb) (mul_ne_zero ha0 hb0)] at hh
  have hl:Module.finrank K ↥(multi ha (n:ℤ) ⊔
      multi hb (n:ℤ)) ≤ Module.finrank K (W n) :=
    Submodule.finrank_mono (sup_le haW hbW)
  have heq:=quadr W n
  omega
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open Finset
variable (h:ℕ→ℕ)
noncomputable def hSum (n:ℕ) : ℕ := ∑ i ∈ range n, h i
lemma hSusu (n:ℕ) : hSum h (n+1)=hSum h n+h n:=sum_range_succ _ _
lemma hSdol
    (hnorm:∀ n m, n ≤ m→(n+1)*h m ≤ (m+1)*h n) (n:ℕ) :
    hSum h (2*n) ≤ 4*hSum h n:=by
  induction n with
  | zero => simp [hSum]
  | succ n ih =>
    have h1:=hnorm n (2*n) (by omega)
    have h2:=hnorm n (2*n+1) (by omega)
    have hh:h (2*n)+h (2*n+1) ≤ 4*h n:=by nlinarith
    rw [show 2*(n+1)=(2*n+1)+1 by omega, hSusu, hSusu, hSusu]
    omega
lemma hShal (B:ℕ)
    (hle:∀ n, h n ≤ n+1)
    (hdec:∀ n m, h n < n+1→n ≤ m→h m ≤ h n)
    (htail:∀ n, B ≤ n→h n ≤ 2*B-n) :
    hSum h (2*B) ≤ 2*hSum h B:=by
  have hp:∀ i ∈ range B, h (B+i) ≤ h (B-1-i):=by
    intro i hi
    have hiB:=mem_range.mp hi
    rcases (hle (B-1-i)).eq_or_lt with he|hl
    · rw [he]
      have ht:=htail (B+i) (by omega)
      omega
    · exact hdec (B-1-i) (B+i) hl (by omega)
  have hs:=sum_le_sum hp
  rw [sum_range_reflect] at hs
  have he:hSum h (2*B)=hSum h B + ∑ i ∈ range B, h (B+i):=by
    rw [show 2*B=B+B by omega, hSum, sum_range_add]
    rfl
  rw [he]
  dsimp only [hSum] at *
  omega
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.PlaneHilbert
open MvPolynomial SliceParameters Multigraded
variable {K R:Type*} [Field K] [CommRing R] [Algebra K R]
lemma mufib (q:Plane (K:=K) →ₐ[K] R) {n m:ℕ}
    {z:R} (hz:z ∈ filtered q n) (p:H (K:=K) (m:ℤ)) :
    z*q p.val ∈ filtered q (n+m):=by
  cases n with
  | zero =>
    have hz0:z=0:=hz
    simp [hz0]
  | succ n =>
    obtain ⟨a,ha,rfl⟩ := (mefis q n z).mp hz
    rw [show n+1+m=(n+m)+1 by omega]
    apply (mefis q (n+m) _).mpr
    refine ⟨a*p.val,?_,map_mul _ _ _⟩
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ha (intho p.property).totalDegree_le)
lemma mulel (q:Plane (K:=K) →ₐ[K] R)
    {a:Plane (K:=K)} {e:ℕ} (ha:a.IsWeightedHomogeneous weight (e:ℤ))
    (hqa:q a ∈ filtered q e) (n:ℕ) :
    multi ha (n:ℤ) ≤ leadi q n:=by
  rintro _ ⟨p,rfl⟩
  rw [memle]
  change q (a*p.val) ∈ _
  rw [map_mul]
  by_cases hen:e ≤ n
  · let p' : H (K:=K) ((n-e:ℕ) : ℤ) := ⟨p.val, by
      have hh:(n:ℤ)-e=((n-e:ℕ) : ℤ):=by omega
      exact hh ▸ p.property⟩
    have hh:=mufib q hqa p'
    simpa only [Nat.add_sub_of_le hen] using hh
  · have hr:Module.finrank K (H (K:=K) ((n:ℤ)-e))=0:=by
      rw [finpi]; omega
    obtain ⟨c,hc,hcp⟩ := Module.finrank_eq_zero_iff.mp hr p
    have hp0:p=0:=(smul_eq_zero.mp hcp).resolve_left hc
    rw [hp0]
    simp
lemma firae (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    Module.finrank K (filtered q n)=hSum (filte q) n:=by
  induction n with
  | zero =>
    change Module.finrank K (⊥ : Submodule K R)=0
    exact finrank_bot K R
  | succ n ih =>
    rw [hSusu,← ih]
    have:=fiadr q n
    omega
lemma fieqt (q:Plane (K:=K) →ₐ[K] R)
    (hq:Function.Surjective q) (N:ℕ)
    (hz:∀ n, N ≤ n→filte q n=0) : filtered q N = ⊤ := by
  have he:∀ n, N ≤ n→filtered q n=filtered q N:=by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh:=fiadr q n
      rw [hz n hn,zero_add] at hh
      exact (Submodule.eq_of_le_of_finrank_eq (filmo q (Nat.le_succ n)) hh).symm.trans ih
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := hq z
  have hm:q p ∈ filtered q (max N (p.totalDegree+1)) :=
    filmo q (le_max_right ..)
      ((mefis q p.totalDegree (q p)).mpr ⟨p,le_rfl,rfl⟩)
  rwa [he _ (le_max_left ..)] at hm
theorem fiinh (q:Plane (K:=K) →ₐ[K] R)
    (hq:Function.Surjective q) {a b:Plane (K:=K)} {e f B:ℕ}
    (ha:a.IsWeightedHomogeneous weight (e:ℤ))
    (hb:b.IsWeightedHomogeneous weight (f:ℤ))
    (ha0:a ≠ 0) (hb0:b ≠ 0) (hab:IsRelPrime a b)
    (hqa:q a ∈ filtered q e) (hqb:q b ∈ filtered q f)
    (he:e ≤ B+1) (hf:f ≤ B+1) (hef:e+f ≤ 2*B+1) :
    filtered q (2*B) = ⊤ ∧ Module.finrank K R ≤ 2*Module.finrank K (filtered q B):=by
  have ht:∀ n, B ≤ n→filte q n ≤ 2*B-n:=by
    intro n hn
    have hh:=qucob (leadi q) ha hb ha0 hb0 hab n
      (mulel q ha hqa n)
      (mulel q hb hqb n)
    change filte q n+_+_ ≤ _ at hh
    omega
  have htop:=fieqt q hq (2*B) (by
    intro n hn
    have hh:=ht n (by omega)
    omega)
  refine ⟨htop,?_⟩
  have hh:=hShal (filte q) B
    (quole (leadi q))
    (fun n m hn hnm => quleo (leadi q)
      (varle q) hn hnm) ht
  rw [← firae, ← firae, htop,finrank_top] at hh
  exact hh
lemma firad (q:Plane (K:=K) →ₐ[K] R) (n:ℕ) :
    Module.finrank K (filtered q (2*n)) ≤ 4*Module.finrank K (filtered q n):=by
  rw [firae, firae]
  exact hSdol (filte q)
    (fun n m hnm => quono (leadi q)
      (varle q) hnm) n
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.LowPlane
open MvPolynomial
variable {K:Type*} [Field K]
abbrev Index (B:ℕ) := {s:Fin 2 →₀ ℕ // s.degree < B}
instance index_finite (B:ℕ) : Finite (Index B):=by
  refine Set.Finite.to_subtype (s := {s:Fin 2 →₀ ℕ | s.degree < B}) ?_
  exact (Finsupp.finite_of_degree_le B).subset (fun _ h => Nat.le_of_lt h)
noncomputable instance index_fintype (B:ℕ) : Fintype (Index B):=Fintype.ofFinite _
lemma plade (s:Fin 2 →₀ ℕ) : s.degree=s 0+s 1:=by
  change s.sum (fun _ a => a)=_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_two]
noncomputable def indexEquiv (B:ℕ) : Index B ≃ {p:Fin (B+1) × Fin (B+1) // p.1 < p.2} where
  toFun s := ⟨(⟨s.val 0,by have h:=s.property; rw [plade] at h; omega⟩,
    ⟨s.val 0+s.val 1+1,by have h:=s.property; rw [plade] at h; omega⟩),by simp⟩
  invFun p := ⟨Finsupp.single 0 p.val.1.val+Finsupp.single 1 (p.val.2.val-p.val.1.val-1),by
    rw [plade]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (show (0:Fin 2) ≠ 1 from by decide),
      Finsupp.single_eq_of_ne (show (1:Fin 2) ≠ 0 from by decide),add_zero,zero_add]
    have h:=p.property; have h':=p.val.2.isLt
    change p.val.1.val < p.val.2.val at h
    omega⟩
  left_inv s:=by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp
    · simp; omega
  right_inv p:=by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp
    · simp only [Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0:Fin 2) ≠ 1 from by decide),
        Finsupp.single_eq_of_ne (show (1:Fin 2) ≠ 0 from by decide),add_zero,zero_add]
      have h:=p.property
      change p.val.1.val < p.val.2.val at h
      omega
lemma carin (B:ℕ) : Fintype.card (Index B)=(B+1).choose 2:=by
  rw [Fintype.card_congr (indexEquiv B),Fintype.card_subtype]
  simpa only [Fintype.card_fin] using Fintype.card_product_filter_lt (α:=Fin (B+1))
lemma expan3 {B:ℕ} (p:MvPolynomial (Fin 2) K)
    (hp:∀ s ∈ p.support, s.degree < B) :
    p = ∑ s:Index B, p.coeff s.val • monomial s.val (1:K):=by
  classical
  ext t
  rw [coeff_sum]
  by_cases ht:t.degree < B
  · rw [Finset.sum_eq_single (⟨t,ht⟩ : Index B)]
    · simp
    · intro s _ hs
      have he:s.val ≠ t:=fun h => hs (Subtype.ext h)
      simp [coeff_monomial,he]
    · simp
  · have hz:p.coeff t=0:=by
      by_contra hn
      exact ht (hp t (mem_support_iff.mpr hn))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro s _
    have he:s.val ≠ t:=fun he => ht (he ▸ s.property)
    simp [coeff_monomial,he]
lemma remex {B:ℕ} (p t:MvPolynomial (Fin 2) K)
    (hp:∀ s, B ≤ s.degree→p.coeff s=t.coeff s) :
    p=t + ∑ s:Index B, (p-t).coeff s.val • monomial s.val (1:K):=by
  have h:=expan3 (p-t) (by
    intro s hs
    have hc:=mem_support_iff.mp hs
    rw [coeff_sub,sub_ne_zero] at hc
    exact lt_of_not_ge (fun hh => hc (hp s hh)))
  rw [← h]
  abel
end PermanentBorder.LowPlane
namespace PermanentBorder.LinearParameters
open Module
variable {K L S ι κ:Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
lemma incom (F:IntermediateField K L) (c:Basis κ L S)
    (v:ι→S) (hv:LinearIndependent L v) (x:ι→L)
    (hvc:∀ i j, c.repr (v i) j ∈ F)
    (hx:∀ j, c.repr (∑ i, x i • v i) j ∈ F) : ∀ i, x i ∈ F:=by
  classical
  have ht:(⊤ : Submodule L S) ≤ Submodule.span L (Set.range v ∪ Set.range c):=by
    rw [← c.span_eq]
    exact Submodule.span_mono Set.subset_union_right
  let hs:Set.range v ⊆ Set.range v ∪ Set.range c:=Set.subset_union_left
  let b:=Basis.extendLe hv.linearIndepOn_id hs ht
  let j:ι→hv.linearIndepOn_id.extend hs :=
    fun i => ⟨v i,hv.linearIndepOn_id.subset_extend hs ⟨i,rfl⟩⟩
  have hj:Function.Injective j:=by
    intro i i' he
    exact hv.injective (congrArg Subtype.val he)
  have hb:∀ i, b (j i)=v i:=fun i => Basis.extendLe_apply_self ..
  have hbc:∀ i t, c.repr (b t) i ∈ F:=by
    intro i t
    have hh:=Basis.extendLe_subset hv.linearIndepOn_id hs ht
      (Set.mem_range_self t)
    rcases hh with ⟨a,ha⟩|⟨a,ha⟩
    · rw [← ha]; exact hvc a i
    · rw [← ha,c.repr_self]
      by_cases h:a=i <;> simp [h]
  have hh:=BasisFieldRecovery.repr_mem F b c hbc _ hx
  intro i
  have he:b.repr (∑ a, x a • v a) (j i)=x i:=by
    simp only [← hb,map_sum,map_smul,Basis.repr_self,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    simp only [hj.eq_iff]
    simp
  rw [← he]
  exact hh (j i)
end PermanentBorder.LinearParameters
end OAI
end
section
namespace OAI
namespace PermanentBorder.LinearParameters
open Module
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
  {S ι κ:Type*} [AddCommGroup S] [Module L S] [Fintype ι] [Fintype κ]
theorem adcop (F:IntermediateField K L) (n:ℕ)
    (hF:Algebra.trdeg K F ≤ (n:Cardinal)) (c:Basis κ L S)
    (v:ι→S) (x:ι→L) (hvc:∀ i j, c.repr (v i) j ∈ F)
    (hx:∀ j, c.repr (∑ i, x i • v i) j ∈ F) :
    ∃ E:IntermediateField K L, F ≤ E∧(∀ i, x i ∈ E) ∧
      Algebra.trdeg K E ≤
        (n+(Fintype.card ι - finrank L (Submodule.span L (Set.range v))) : ℕ):=by
  classical
  let:Module.Finite L S:=Module.Finite.of_basis c
  let r:=finrank L (Submodule.span L (Set.range v))
  obtain ⟨w,hw,_,hwi⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range v)
  choose j hj using hw
  have hji:Function.Injective j:=by
    intro a b h
    apply hwi.injective
    rw [← hj a,← hj b,h]
  let e:=Equiv.ofInjective j hji
  let t:=(Set.range j)ᶜ
  have ht:Fintype.card t=Fintype.card ι - r:=by
    rw [Fintype.card_compl_set,← Fintype.card_congr e]
    simp only [Fintype.card_fin,r]
  obtain ⟨E,hFE,hxE,hE⟩ := SliceParameters.addpa F n hF (fun i:t => x i)
  have hsum:(∑ a, x (j a) • v (j a)) =
      (∑ i, x i • v i) - ∑ i:t, x i • v i:=by
    have he:=Equiv.sum_comp e (fun a:Set.range j => x a • v a)
    change (∑ a, x (j a) • v (j a))=_ at he
    rw [he]
    apply eq_sub_of_add_eq
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Set.range j)
      (fun i => x i • v i) using 1
    congr 3
    exact Subsingleton.elim _ _
  have hpi:LinearIndependent L (fun a => v (j a)):=by
    simpa only [hj] using hwi
  have hpE:∀ a, x (j a) ∈ E:=incom E c
      (fun a => v (j a)) hpi (fun a => x (j a))
      (fun a k => hFE (hvc (j a) k)) (by
        intro k
        rw [hsum,map_sub]
        apply E.sub_mem (hFE (hx k))
        simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
        exact E.sum_mem (fun i _ => E.mul_mem (hxE i) (hFE (hvc i k))))
  refine ⟨E,hFE,?_,?_⟩
  · intro i
    by_cases hi:i ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hi
      exact hpE a
    · exact hxE ⟨i,hi⟩
  · simpa only [ht] using hE
end PermanentBorder.LinearParameters
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
def InField (F:IntermediateField K L) (p:MvPolynomial (Fin 2) L) : Prop :=
  ∀ s, p.coeff s ∈ F
lemma inFli (F:IntermediateField K L) {p:MvPolynomial (Fin 2) L}
    (hp:InField F p) : ∃ p₀:MvPolynomial (Fin 2) F, p₀.map F.val.toRingHom=p:=by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨s,_,rfl⟩ := mem_coeffs_iff.mp hc
  exact ⟨⟨_,hp s⟩,rfl⟩
lemma inofh {F:IntermediateField K L} {p:MvPolynomial (Fin 2) L}
    {B:ℕ} (hp:∀ s, B ≤ s.degree→p.coeff s ∈ F)
    (hlow:∀ s:Index B, p.coeff s.val ∈ F) : InField F p:=by
  intro s
  by_cases hs:s.degree < B
  · exact hlow ⟨s,hs⟩
  · exact hp s (by omega)
lemma span_low (q:MvPolynomial (Fin 2) L →ₐ[L] R) (B:ℕ) :
    Submodule.span L (Set.range (fun s:Index B => q (monomial s.val (1:L))))=filtered q B:=by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    cases B with
    | zero => exact False.elim (Nat.not_lt_zero _ s.property)
    | succ B =>
      apply (mefis q B _).mpr
      refine ⟨_,(totalDegree_monomial_le _ _).trans ?_,rfl⟩
      change s.val.degree ≤ B
      have h:=s.property
      omega
  · cases B with
    | zero => exact bot_le
    | succ B =>
      intro z hz
      obtain ⟨p,hp,rfl⟩ := (mefis q B z).mp hz
      rw [LowPlane.expan3 (B:=B+1) p (by
        intro s hs
        have hc:s.degree ≤ p.totalDegree:=le_totalDegree hs
        omega),map_sum]
      apply Submodule.sum_mem
      intro s _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
lemma repom {ι:Type*} [Fintype ι] (F:IntermediateField K L)
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (c:Basis ι L R)
    (hmon:∀ s i, c.repr (q (monomial s (1:L))) i ∈ F)
    (p:MvPolynomial (Fin 2) L) (hp:InField F p) :
    ∀ i, c.repr (q p) i ∈ F:=by
  classical
  intro i
  rw [p.as_sum]
  simp only [map_sum,Finsupp.finsetSum_apply]
  apply F.sum_mem
  intro s _
  have he:monomial s (p.coeff s)=p.coeff s • monomial s (1:L):=by rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact F.mul_mem (hp s) (hmon s i)
theorem advap {ι:Type*} [Fintype ι]
    (F:IntermediateField K L) (n B:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal))
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (c:Basis ι L R)
    (hmon:∀ s i, c.repr (q (monomial s (1:L))) i ∈ F)
    (p t:MvPolynomial (Fin 2) L) (ht:InField F t)
    (hhigh:∀ s, B ≤ s.degree→p.coeff s=t.coeff s) (hpq:q p=0) :
    ∃ E:IntermediateField K L, F ≤ E∧InField E p ∧
      Algebra.trdeg K E ≤ (n+(Fintype.card (Index B) - finrank L (filtered q B)) : ℕ):=by
  classical
  have he:=remex p t hhigh
  have hsum:∑ s:Index B, (p-t).coeff s.val • q (monomial s.val 1) = -q t:=by
    have hh:=congrArg q he
    rw [hpq,map_add,map_sum] at hh
    simp only [map_smul] at hh
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh.symm)
  obtain ⟨E,hFE,hxE,hE⟩ := LinearParameters.adcop F n hF c
    (fun s:Index B => q (monomial s.val 1)) (fun s => (p-t).coeff s.val)
    (fun s i => hmon s.val i) (by
      intro i
      rw [hsum,map_neg]
      exact F.neg_mem (repom F q c hmon t ht i))
  refine ⟨E,hFE,?_,?_⟩
  · intro s
    by_cases hs:s.degree < B
    · have hh:=hxE ⟨s,hs⟩
      rw [coeff_sub] at hh
      have ht' := hFE (ht s)
      simpa only [sub_add_cancel] using E.add_mem hh ht'
    · rw [hhigh s (by omega)]
      exact hFE (ht s)
  · rwa [span_low] at hE
end PermanentBorder.CurveFamily
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
lemma adjpo (F:IntermediateField K L) (n B:ℕ)
    (hF:Algebra.trdeg K F ≤ (n:Cardinal)) (p:MvPolynomial (Fin 2) L)
    (hhigh:∀ s, B ≤ s.degree→p.coeff s ∈ F) :
    ∃ E:IntermediateField K L, F ≤ E∧InField E p ∧
      Algebra.trdeg K E ≤ (n+Fintype.card (Index B) : ℕ):=by
  obtain ⟨E,hFE,hc,hE⟩ := SliceParameters.addpa F n hF
    (fun s:Index B => p.coeff s.val)
  exact ⟨E,hFE,inofh (fun s hs => hFE (hhigh s hs)) hc,hE⟩
lemma monpl (s:Fin 2 →₀ ℕ) :
    (monomial s 1:MvPolynomial (Fin 2) L)=X 0^s 0*X 1^s 1:=by
  rw [monomial_eq,C_1,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two]
theorem exbyq [Infinite K] [IsAlgClosed L] [Module.Finite L R]
    (F:IntermediateField K L) (n:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal))
    (p:MvPolynomial (Fin 2) L) (hp:p ≠ 0) (hpF:InField F p)
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (hq:Function.Surjective q) (hpq:q p=0)
    (c:Basis (Fin (finrank L R)) L R) (a b:Fin (finrank L R)→ℕ)
    (hc:∀ i, c i=q (X 0^a i*X 1^b i)) :
    ∃ E:IntermediateField K L, F ≤ E ∧
      (∀ s i, c.repr (q (monomial s (1:L))) i ∈ E) ∧
      Algebra.trdeg K E ≤ (n+finrank L R:ℕ):=by
  obtain ⟨p₀,hp₀⟩ := inFli F hpF
  have hp0:p₀ ≠ 0:=by intro hz; apply hp; rw [← hp₀,hz,map_zero]
  let:Infinite F:=Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
  obtain ⟨E,hE,hA,hB,hv⟩ := CurveQuotientParameters.chart_field_bound p₀ hp0 q hq
    (by change q (p₀.map F.val.toRingHom)=0; rw [hp₀,hpq]) c a b hc
  let:FaithfulSMul F E:=(faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let:IsScalarTower K F E:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨E.restrictScalars K,?_,?_,?_⟩
  · intro x hx
    exact E.algebraMap_mem ⟨x,hx⟩
  · intro s i
    rw [monpl]
    exact FinitePlaneFrames.mocom E q c hA hB hv (s 0) (s 1) i
  · change Algebra.trdeg K E ≤ _
    rw [← trdeg_add_eq K F]
    exact (add_le_add hF hE).trans_eq (by simp)
end PermanentBorder.CurveFamily
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
lemma firal (q:MvPolynomial (Fin 2) L →ₐ[L] R) (B:ℕ) :
    finrank L (filtered q B) ≤ Fintype.card (Index B):=by
  rw [← span_low]
  exact finrank_range_le_card _
lemma inField_map (F:IntermediateField K L) (p:MvPolynomial (Fin 2) K) :
    InField F (p.map (algebraMap K L)):=by
  intro s
  rw [coeff_map]
  exact F.algebraMap_mem _
lemma inFmo {F E:IntermediateField K L} (hFE:F ≤ E)
    {p:MvPolynomial (Fin 2) L} (hp:InField F p) : InField E p:=fun s => hFE (hp s)
theorem advaf {ι κ:Type*} [Fintype ι] [Fintype κ]
    (F:IntermediateField K L) (n:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal))
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (c:Basis ι L R)
    (hmon:∀ s i, c.repr (q (monomial s (1:L))) i ∈ F)
    (B:κ→ℕ) (p:κ→MvPolynomial (Fin 2) L) (t:κ→MvPolynomial (Fin 2) K)
    (hhigh:∀ i s, B i ≤ s.degree→(p i).coeff s=algebraMap K L ((t i).coeff s))
    (hpq:∀ i, q (p i)=0) (U:Finset κ) :
    ∃ E:IntermediateField K L, F ≤ E∧(∀ i ∈ U, InField E (p i)) ∧
      Algebra.trdeg K E ≤ (n + ∑ i ∈ U, (Fintype.card (Index (B i)) - finrank L (filtered q (B i))) : ℕ):=by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,by simp,by simpa using hF⟩
  | @insert i U hi ih =>
    obtain ⟨E,hFE,hpE,hE⟩ := ih
    obtain ⟨D,hED,hpD,hD⟩ := advap E _ (B i) hE q c
      (fun s j => hFE (hmon s j)) (p i) ((t i).map (algebraMap K L)) (inField_map E _)
      (by intro s hs; rw [coeff_map]; exact hhigh i s hs) (hpq i)
    refine ⟨D,hFE.trans hED,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hpD
      · exact inFmo hED (hpE j hj)
    · simpa only [Finset.sum_insert hi,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hD
theorem fopob [Infinite K] [IsAlgClosed L] [Module.Finite L R]
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (hq:Function.Surjective q)
    (B₀:ℕ) (B:Fin 3→ℕ)
    (p₀:MvPolynomial (Fin 2) L) (p:Fin 3→MvPolynomial (Fin 2) L)
    (t₀:MvPolynomial (Fin 2) K) (t:Fin 3→MvPolynomial (Fin 2) K)
    (hp₀:p₀ ≠ 0) (h₀:∀ s, B₀ ≤ s.degree→p₀.coeff s=algebraMap K L (t₀.coeff s))
    (h:∀ i s, B i ≤ s.degree→(p i).coeff s=algebraMap K L ((t i).coeff s))
    (hq₀:q p₀=0) (hqp:∀ i, q (p i)=0)
    (hrank:∀ i, finrank L R ≤ 2*finrank L (filtered q (B i))) :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E p₀∧(∀ i, InField E (p i)) ∧
      Algebra.trdeg K E ≤ (n:Cardinal) ∧
      2*n+finrank L R ≤ 2*(Fintype.card (Index B₀) + ∑ i, Fintype.card (Index (B i))):=by
  classical
  have hbot:Algebra.trdeg K (⊥ : IntermediateField K L) ≤ (0:Cardinal):=by rw [trdeg_eq_zero]
  obtain ⟨F,_,hpF,hF⟩ := adjpo (⊥ : IntermediateField K L) 0 B₀ hbot p₀
    (by intro s hs; rw [h₀ s hs]; exact IntermediateField.algebraMap_mem _ _)
  obtain ⟨c,a,b,hc⟩ := FinitePlaneFrames.exmob q hq
  obtain ⟨D,hFD,hmon,hD⟩ := exbyq F _ hF p₀ hp₀ hpF q hq hq₀ c a b hc
  obtain ⟨E,hDE,hpE,hE⟩ := advaf D _ hD q c hmon B p t h hqp Finset.univ
  refine ⟨E,_,inFmo (hFD.trans hDE) hpF,(fun i => hpE i (Finset.mem_univ i)),hE,?_⟩
  let N:=fun i => Fintype.card (Index (B i))
  let r:=fun i => finrank L (filtered q (B i))
  have hle (i) : r i ≤ N i:=firal q (B i)
  have he:∑ i, (N i-r i) + ∑ i, r i = ∑ i, N i:=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hle i)
  have hh:3*finrank L R ≤ 2*∑ i, r i:=by
    have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrank i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum] using hs
  change 2*(0+Fintype.card (Index B₀)+finrank L R+∑ i, (N i-r i))+finrank L R ≤ 2*(Fintype.card (Index B₀)+∑ i, N i)
  omega
end PermanentBorder.CurveFamily
namespace PermanentBorder.FrobeniusPlane
variable {K L:Type*} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma derivation_square {M:Type*} [AddCommGroup M] [Module K M]
    [Module L M] [IsScalarTower K L M] (D:Derivation K L M) (a:L) :
    D (a^2)=0:=by
  rw [D.leibniz_pow,← Nat.cast_smul_eq_nsmul L]
  simp only [CharP.cast_eq_zero L 2,zero_smul]
omit [CharP L 2] in
lemma dezeo {M:Type*} [AddCommGroup M] [Module K M]
    [Module L M] [IsScalarTower K L M] (D:Derivation K L M)
    (s:Set L) (hs:IntermediateField.adjoin K s = ⊤) (hD:∀ x ∈ s, D x=0) : D=0:=by
  let F:IntermediateField K L :=
    {carrier := {x | D x=0},
      zero_mem' := map_zero D,
      one_mem' := D.map_one_eq_zero, add_mem' := by
        intro x y hx hy
        change D x=0 at hx
        change D y=0 at hy
        change D (x+y)=0
        rw [map_add,hx,hy,add_zero],
      mul_mem' := by
        intro x y hx hy
        change D x=0 at hx
        change D y=0 at hy
        change D (x*y)=0
        rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero],
      inv_mem' := by
        intro x hx
        change D x=0 at hx
        change D x⁻¹=0
        rw [D.leibniz_inv,hx,smul_zero],
      algebraMap_mem' := fun r => D.map_algebraMap r}
  have hF:IntermediateField.adjoin K s ≤ F:=IntermediateField.adjoin_le_iff.mpr hD
  rw [hs] at hF
  ext x
  exact hF (show x ∈ (⊤ : IntermediateField K L) from trivial)
theorem fiofs (x:Fin 2→L)
    (hgen:IntermediateField.adjoin K (Set.range x) = ⊤)
    (b c d:L) (hd:d ≠ 0)
    (hb:b^2+x 1*d^2=0) (hc:c^2+x 0*d^2=0) : Module.Finite K L:=by
  classical
  let D:=KaehlerDifferential.D K L
  have hx (i:Fin 2) : D (x i)=0:=by
    have h (v a:L) (he:a^2+v*d^2=0) : D v=0:=by
      have hh:=congrArg D he
      simp only [map_add,D.leibniz,derivation_square,smul_zero,zero_add,map_zero] at hh
      exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hd)
    fin_cases i
    · exact h _ _ hc
    · exact h _ _ hb
  have hD:D=0:=dezeo D _ hgen (by
    rintro _ ⟨i,rfl⟩; exact hx i)
  have hbot:(⊤ : Submodule L (KaehlerDifferential K L)) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    change D a=0
    rw [hD]; rfl
  let:Algebra.FormallyUnramified K L := ⟨(subsingleton_iff_forall_eq 0).mpr (fun a => hbot trivial)⟩
  let:Algebra.EssFiniteType K L:=IntermediateField.fg_top_iff.mp
    ⟨Finset.univ.image x,by simpa using hgen⟩
  exact Algebra.FormallyUnramified.finite_of_free K L
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
theorem nocoa (x:Fin 2→L)
    (b c d:MvPolynomial (Fin 2) K) (hd:aeval x d ≠ 0)
    (hb:(aeval x b)^2+x 1*(aeval x d)^2=0)
    (hc:(aeval x c)^2+x 0*(aeval x d)^2=0) : ∀ i, IsAlgebraic K (x i):=by
  let E:=IntermediateField.adjoin K (Set.range x)
  let y:Fin 2→E:=fun i => ⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hgen:IntermediateField.adjoin K (Set.range y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map,← Set.range_comp,← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  let:CharP E 2:=(algebraMap E L).charP (algebraMap E L).injective 2
  have he (p:MvPolynomial (Fin 2) K) : E.val.toRingHom (aeval y p)=aeval x p:=by
    change E.val (aeval y p)=_
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    simp [y]
  have hy (i) : E.val.toRingHom (y i)=x i:=rfl
  let:Module.Finite K E:=fiofs y hgen
    (aeval y b) (aeval y c) (aeval y d) (by intro hz; apply hd; rw [← he d,hz,map_zero])
    (by apply E.val.injective; simpa only [map_add,map_mul,map_pow,AlgHom.coe_toRingHom,he,hy,map_zero] using hb)
    (by apply E.val.injective; simpa only [map_add,map_mul,map_pow,AlgHom.coe_toRingHom,he,hy,map_zero] using hc)
  intro i
  exact (IsAlgebraic.of_finite K (y i)).algHom E.val
end PermanentBorder.FrobeniusPlane
end OAI
end
section
namespace OAI
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L R:Type u} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra L R]
theorem adevp {ι:Type*} [Fintype ι]
    (F:IntermediateField K L) (n B:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal))
    (q:MvPolynomial (Fin 2) L →ₐ[L] R) (c:Basis ι L R)
    (hmon:∀ s i, c.repr (q (monomial s (1:L))) i ∈ F)
    (p t:MvPolynomial (Fin 2) L) (ht:InField F t)
    (hhigh:∀ s, B ≤ s.degree→p.coeff s=t.coeff s)
    (hpq:∀ i, c.repr (q p) i ∈ F) :
    ∃ E:IntermediateField K L, F ≤ E∧InField E p ∧
      Algebra.trdeg K E ≤ (n+(Fintype.card (Index B) - finrank L (filtered q B)) : ℕ):=by
  classical
  have he:=remex p t hhigh
  have hsum:∑ s:Index B, (p-t).coeff s.val • q (monomial s.val 1)=q p-q t:=by
    have hh:=congrArg q he
    rw [map_add,map_sum] at hh
    simp only [map_smul] at hh
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hh.symm)
  obtain ⟨E,hFE,hxE,hE⟩ := LinearParameters.adcop F n hF c
    (fun s:Index B => q (monomial s.val 1)) (fun s => (p-t).coeff s.val)
    (fun s i => hmon s.val i) (by
      intro i
      rw [hsum,map_sub]
      exact F.sub_mem (hpq i) (repom F q c hmon t ht i))
  refine ⟨E,hFE,?_,?_⟩
  · intro s
    by_cases hs:s.degree < B
    · have hh:=hxE ⟨s,hs⟩
      rw [coeff_sub] at hh
      simpa only [sub_add_cancel] using E.add_mem hh (hFE (ht s))
    · rw [hhigh s (by omega)]
      exact hFE (ht s)
  · rwa [span_low] at hE
lemma evame (F:IntermediateField K L) {p:MvPolynomial (Fin 2) L}
    (hp:InField F p) {x:Fin 2→L} (hx:∀ i, x i ∈ F) : eval x p ∈ F :=
  eval_mem (fun s _ => hp s) hx
lemma adalc (F:IntermediateField K L) (n:ℕ)
    (hF:Algebra.trdeg K F ≤ (n:Cardinal)) :
    let E:=(algebraicClosure F L).restrictScalars K
    F ≤ E∧Algebra.trdeg K E ≤ (n:Cardinal):=by
  let E:=algebraicClosure F L
  let:FaithfulSMul F E:=(faithfulSMul_iff_algebraMap_injective F E).mpr
    (algebraMap F E).injective
  let:IsScalarTower K F E:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨fun x hx => E.algebraMap_mem ⟨x,hx⟩,?_⟩
  change Algebra.trdeg K E ≤ _
  rw [← trdeg_add_eq K F,trdeg_eq_zero (R:=F),add_zero]
  exact hF
lemma novam [CharP L 2] (F:IntermediateField K L)
    (a b c d:MvPolynomial (Fin 2) L) (hbF:InField F b) (hcF:InField F c)
    (hdF:InField F d) (x:Fin 2→L) (hd:eval x d ≠ 0)
    (hb:(eval x b)^2+x 1*(eval x d)^2=0)
    (hc:(eval x c)^2+x 0*(eval x d)^2=0)
    (ha:(eval x a)^2+x 0*(eval x b)^2+x 1*(eval x c)^2+x 0*x 1*(eval x d)^2=0) :
    (∀ i, x i ∈ algebraicClosure F L)∧eval x a ∈ algebraicClosure F L:=by
  obtain ⟨b₀,hb₀⟩ := inFli F hbF
  obtain ⟨c₀,hc₀⟩ := inFli F hcF
  obtain ⟨d₀,hd₀⟩ := inFli F hdF
  have he (p:MvPolynomial (Fin 2) F) : aeval x p=eval x (p.map F.val.toRingHom):=by
    rw [eval_map]
    rfl
  have hx:=FrobeniusPlane.nocoa x b₀ c₀ d₀
    (by simpa only [he,hd₀] using hd) (by simpa only [he,hb₀,hd₀] using hb)
    (by simpa only [he,hc₀,hd₀] using hc)
  have hx' : ∀ i, x i ∈ algebraicClosure F L:=fun i => mem_algebraicClosure_iff.mpr (hx i)
  refine ⟨hx',mem_algebraicClosure_iff.mpr ?_⟩
  apply IsAlgebraic.of_pow (n:=2) (by omega)
  apply mem_algebraicClosure_iff.mp
  have hFE:F ≤ (algebraicClosure F L).restrictScalars K:=fun z hz =>
    (algebraicClosure F L).algebraMap_mem ⟨z,hz⟩
  have hb' := evame ((algebraicClosure F L).restrictScalars K) (inFmo hFE hbF) hx'
  have hc' := evame ((algebraicClosure F L).restrictScalars K) (inFmo hFE hcF) hx'
  have hd' := evame ((algebraicClosure F L).restrictScalars K) (inFmo hFE hdF) hx'
  have heq:(eval x a)^2 = -(x 0*(eval x b)^2+x 1*(eval x c)^2+x 0*x 1*(eval x d)^2):=by
    linear_combination ha
  rw [heq]
  exact neg_mem (add_mem (add_mem (mul_mem (hx' 0) (pow_mem hb' 2))
    (mul_mem (hx' 1) (pow_mem hc' 2))) (mul_mem (mul_mem (hx' 0) (hx' 1)) (pow_mem hd' 2)))
end PermanentBorder.CurveFamily
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
theorem adpof {κ:Type*} [Fintype κ]
    (F:IntermediateField K L) (n:ℕ) (hF:Algebra.trdeg K F ≤ (n:Cardinal))
    (B:κ→ℕ) (p:κ→MvPolynomial (Fin 2) L) (t:κ→MvPolynomial (Fin 2) K)
    (hhigh:∀ i s, B i ≤ s.degree→(p i).coeff s=algebraMap K L ((t i).coeff s))
    (U:Finset κ) :
    ∃ E:IntermediateField K L, F ≤ E∧(∀ i ∈ U, InField E (p i)) ∧
      Algebra.trdeg K E ≤ (n+∑ i ∈ U, Fintype.card (Index (B i)) : ℕ):=by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,by simp,by simpa using hF⟩
  | @insert i U hi ih =>
    obtain ⟨D,hFD,hpD,hD⟩ := ih
    obtain ⟨E,hDE,hpE,hE⟩ := adjpo D _ (B i) hD (p i) (by
      intro s hs; rw [hhigh i s hs]; exact D.algebraMap_mem ((t i).coeff s))
    refine ⟨E,hFD.trans hDE,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hpE
      · exact inFmo hDE (hpD j hj)
    · simpa only [Finset.sum_insert hi,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hE
noncomputable def point {ι:Type*} (x:ι→Fin 2→L) :
    MvPolynomial (Fin 2) L →ₐ[L] (ι→L):=AlgHom.pi (fun i => aeval (x i))
lemma poiap {ι:Type*} (x:ι→Fin 2→L)
    (p:MvPolynomial (Fin 2) L) (i:ι) : point x p i=eval (x i) p:=by
  simp [point,aeval_def]
theorem nopab [CharP L 2] {ι:Type u} [Fintype ι]
    (x:ι→Fin 2→L) (a b c d:MvPolynomial (Fin 2) L)
    (B₀:ℕ) (B:Fin 3→ℕ) (t₀:MvPolynomial (Fin 2) K)
    (t:Fin 3→MvPolynomial (Fin 2) K)
    (h₀:∀ s, B₀ ≤ s.degree→a.coeff s=algebraMap K L (t₀.coeff s))
    (h:∀ i s, B i ≤ s.degree→(![b,c,d] i).coeff s=algebraMap K L ((t i).coeff s))
    (hd:∀ i, eval (x i) d ≠ 0)
    (hb:∀ i, (eval (x i) b)^2+x i 1*(eval (x i) d)^2=0)
    (hc:∀ i, (eval (x i) c)^2+x i 0*(eval (x i) d)^2=0)
    (ha:∀ i, (eval (x i) a)^2+x i 0*(eval (x i) b)^2+
      x i 1*(eval (x i) c)^2+x i 0*x i 1*(eval (x i) d)^2=0) :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E a∧InField E b∧InField E c ∧
      InField E d∧Algebra.trdeg K E ≤ (n:Cardinal) ∧
      n+finrank L (filtered (point x) B₀) ≤
        Fintype.card (Index B₀)+∑ i, Fintype.card (Index (B i)):=by
  classical
  have hbot:Algebra.trdeg K (⊥ : IntermediateField K L) ≤ (0:Cardinal):=by rw [trdeg_eq_zero]
  obtain ⟨F,_,hpF,hF⟩ := adpof (⊥ : IntermediateField K L) 0 hbot
    B ![b,c,d] t h Finset.univ
  simp only [Finset.mem_univ,forall_const,zero_add] at hpF hF
  let D:=(algebraicClosure F L).restrictScalars K
  obtain ⟨hFD,hD⟩ := adalc F _ hF
  have hn:=fun i => novam F a b c d (hpF 0) (hpF 1) (hpF 2)
    (x i) (hd i) (hb i) (hc i) (ha i)
  obtain ⟨E,hDE,hpE,hE⟩ := adevp D _ B₀ hD (point x)
    (Pi.basisFun L ι) (by
      intro s i
      rw [Pi.basisFun_repr,poiap]
      apply evame D _ (hn i).1
      intro j
      rw [coeff_monomial]
      split_ifs <;> simp)
    a (t₀.map (algebraMap K L)) (inField_map D _) (by
      intro s hs; rw [coeff_map]; exact h₀ s hs)
    (by intro i; rw [Pi.basisFun_repr,poiap]; exact (hn i).2)
  refine ⟨E,_,hpE,inFmo (hFD.trans hDE) (hpF 0),
    inFmo (hFD.trans hDE) (hpF 1),inFmo (hFD.trans hDE) (hpF 2),hE,?_⟩
  have hr:=firal (point x) B₀
  omega
end PermanentBorder.CurveFamily
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K:Type*} [Field K] [CharP K 2]
abbrev Plane (K:Type*) [CommSemiring K]:=MvPolynomial (Fin 2) K
noncomputable def squar (a b c d:Plane K) : Plane K :=
  a^2+X 0*b^2+X 1*c^2+X 0*X 1*d^2
lemma squad (a b c d a' b' c' d' : Plane K) :
    squar (a+a') (b+b') (c+c') (d+d') =
      squar a b c d+squar a' b' c' d' := by
  have htwo:(2:Plane K)=0:=CharP.cast_eq_zero _ 2
  simp only [squar, add_sq, htwo, zero_mul, add_zero]
  ring
omit [CharP K 2] in
lemma sqmuz (a b c d:Plane K) :
    squar a b c d*X 0=squar (X 0*b) a (X 0*d) c:=by
  unfold squar
  ring
omit [CharP K 2] in
lemma sqmuo (a b c d:Plane K) :
    squar a b c d*X 1=squar (X 1*c) (X 1*d) a b:=by
  unfold squar
  ring
theorem exisq [PerfectRing K 2] (f:Plane K) :
    ∃ a b c d:Plane K, f=squar a b c d:=by
  induction f using MvPolynomial.induction_on with
  | C a =>
      refine ⟨C ((frobeniusEquiv K 2).symm a),0,0,0,?_⟩
      simp only [squar, zero_pow (by omega:2 ≠ 0), mul_zero, add_zero]
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
  | add f g hf hg =>
      obtain ⟨a,b,c,d,rfl⟩ := hf
      obtain ⟨a',b',c',d',rfl⟩ := hg
      exact ⟨a+a',b+b',c+c',d+d',(squad ..).symm⟩
  | mul_X f i hf =>
      obtain ⟨a,b,c,d,rfl⟩ := hf
      fin_cases i
      · exact ⟨X 0*b,a,X 0*d,c,sqmuz ..⟩
      · exact ⟨X 1*c,X 1*d,a,b,sqmuo ..⟩
lemma sqpaz (a b c d:Plane K) :
    pderiv 0 (squar a b c d)=b^2+X 1*d^2:=by
  have htwo:(2:Plane K)=0:=CharP.cast_eq_zero _ 2
  simp [squar, htwo, mul_comm]
lemma sqpao (a b c d:Plane K) :
    pderiv 1 (squar a b c d)=c^2+X 0*d^2:=by
  have htwo:(2:Plane K)=0:=CharP.cast_eq_zero _ 2
  simp [squar, htwo, mul_comm]
lemma squmi (a b c d:Plane K) :
    pderiv 1 (pderiv 0 (squar a b c d))=d^2:=by
  rw [sqpaz]
  have htwo:(2:Plane K)=0:=CharP.cast_eq_zero _ 2
  simp [htwo]
theorem wizei (a b c d:Plane K) (p:Fin 2→K) :
    (eval p (squar a b c d)=0 ∧
      eval p (pderiv 0 (squar a b c d))=0 ∧
      eval p (pderiv 1 (squar a b c d))=0 ∧
      eval p (pderiv 1 (pderiv 0 (squar a b c d)))=0) ↔
    eval p a=0∧eval p b=0∧eval p c=0∧eval p d=0:=by
  rw [squmi, sqpaz, sqpao]
  simp only [map_add, map_mul, map_pow, eval_X]
  constructor
  · rintro ⟨hf,hb,hc,hd⟩
    have hd' : eval p d=0:=(pow_eq_zero_iff (by omega:2 ≠ 0)).mp hd
    simp only [hd', zero_pow (by omega:2 ≠ 0), mul_zero, add_zero] at hb hc
    have hb' : eval p b=0:=(pow_eq_zero_iff (by omega:2 ≠ 0)).mp hb
    have hc' : eval p c=0:=(pow_eq_zero_iff (by omega:2 ≠ 0)).mp hc
    have ha' : eval p a=0:=by
      apply (pow_eq_zero_iff (by omega:2 ≠ 0)).mp
      simpa [squar,hb',hc',hd'] using hf
    exact ⟨ha',hb',hc',hd'⟩
  · rintro ⟨ha,hb,hc,hd⟩
    simp [squar,ha,hb,hc,hd]
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K:Type*} [Field K] [CharP K 2]
lemma sqeqz (a b c d:Plane K) :
    squar a b c d=0↔a=0∧b=0∧c=0∧d=0:=by
  constructor
  · intro hf
    have hd:d=0:=by
      have hh:=congrArg (fun f:Plane K => pderiv 1 (pderiv 0 f)) hf
      rw [squmi] at hh
      simpa using hh
    have hb:b=0:=by
      have hh:=congrArg (pderiv (0:Fin 2)) hf
      rw [sqpaz, hd] at hh
      simpa using hh
    have hc:c=0:=by
      have hh:=congrArg (pderiv (1:Fin 2)) hf
      rw [sqpao, hd] at hh
      simpa using hh
    have ha:a=0:=by simpa [squar, hb, hc, hd] using hf
    exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [squar]
lemma squin {a b c d a' b' c' d' : Plane K}
    (h:squar a b c d=squar a' b' c' d') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  have hz:squar (a+a') (b+b') (c+c') (d+d')=0:=by
    rw [squad,h]
    simpa using (CharTwo.add_self_eq_zero (squar a' b' c' d'))
  rcases (sqeqz ..).mp hz with ⟨ha,hb,hc,hd⟩
  exact ⟨CharTwo.add_eq_zero.mp ha, CharTwo.add_eq_zero.mp hb,
    CharTwo.add_eq_zero.mp hc, CharTwo.add_eq_zero.mp hd⟩
lemma wiide (a b c d:Plane K) :
    Ideal.span {squar a b c d,
      pderiv 0 (squar a b c d),
      pderiv 1 (squar a b c d),
      pderiv 1 (pderiv 0 (squar a b c d))} =
    Ideal.span {a^2,b^2,c^2,d^2} := by
  rw [squmi, sqpaz, sqpao]
  let J:Ideal (Plane K):=Ideal.span {a^2,b^2,c^2,d^2}
  let W:Ideal (Plane K):=Ideal.span
    {squar a b c d,b^2+X 1*d^2,c^2+X 0*d^2,d^2}
  change W=J
  have ha:a^2 ∈ J:=Ideal.subset_span (by simp)
  have hb:b^2 ∈ J:=Ideal.subset_span (by simp)
  have hc:c^2 ∈ J:=Ideal.subset_span (by simp)
  have hd:d^2 ∈ J:=Ideal.subset_span (by simp)
  have hwd:d^2 ∈ W:=Ideal.subset_span (by simp)
  have hwb:b^2 ∈ W:=by
    have hh:b^2+X 1*d^2 ∈ W:=Ideal.subset_span (by simp)
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh
  have hwc:c^2 ∈ W:=by
    have hh:c^2+X 0*d^2 ∈ W:=Ideal.subset_span (by simp)
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh
  have hwa:a^2 ∈ W:=by
    have hh:squar a b c d ∈ W:=Ideal.subset_span (by simp)
    dsimp only [squar] at hh
    exact (W.add_mem_iff_left (W.mul_mem_left _ hwb)).mp
      ((W.add_mem_iff_left (W.mul_mem_left _ hwc)).mp
        ((W.add_mem_iff_left (W.mul_mem_left _ hwd)).mp hh))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact J.add_mem (J.add_mem (J.add_mem ha (J.mul_mem_left _ hb))
        (J.mul_mem_left _ hc)) (J.mul_mem_left _ hd)
    · exact J.add_mem hb (J.mul_mem_left _ hd)
    · exact J.add_mem hc (J.mul_mem_left _ hd)
    · exact hd
  · apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hwa
    · exact hwb
    · exact hwc
    · exact hwd
end PermanentBorder.FrobeniusPlane
end OAI
end
section
namespace OAI
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K:Type*} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma parde {f:Plane K} {n:ℕ} (hf:f.totalDegree ≤ n+1) (i:Fin 2) :
    (pderiv i f).totalDegree ≤ n:=by
  classical
  apply Finset.sup_le
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hp:f.coeff (m+Finsupp.single i 1) ≠ 0:=(mul_ne_zero_iff.mp hc).1
  have hd:=le_totalDegree (mem_support_iff.mpr hp)
  change (m+Finsupp.single i 1).degree ≤ f.totalDegree at hd
  simp only [map_add,Finsupp.degree_single] at hd
  change m.degree ≤ n
  omega
omit [CharP K 2] in
lemma squde (p:Plane K) : (p^2).totalDegree=2*p.totalDegree:=by
  by_cases hp:p=0
  · simp [hp]
  · rw [pow_two,totalDegree_mul_of_isDomain hp hp]
    omega
lemma sqdeb {a b c d:Plane K} {n:ℕ}
    (h:(squar a b c d).totalDegree ≤ n+2) :
    2*a.totalDegree ≤ n+2∧2*b.totalDegree ≤ n+1 ∧
      2*c.totalDegree ≤ n+1∧2*d.totalDegree ≤ n:=by
  have hx:=parde h 0
  have hy:=parde h 1
  rw [sqpaz] at hx
  rw [sqpao] at hy
  have hd:=parde (parde h 0) 1
  rw [squmi,squde] at hd
  have hxd:(X (0:Fin 2)*d^2).totalDegree ≤ n+1:=by
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,squde]; omega)
  have hyd:(X (1:Fin 2)*d^2).totalDegree ≤ n+1:=by
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,squde]; omega)
  have hb:2*b.totalDegree ≤ n+1:=by
    rw [← squde]
    have he:b^2=(b^2+X 1*d^2)-X 1*d^2:=by ring
    rw [he]
    exact (totalDegree_sub _ _).trans (max_le hx hyd)
  have hc:2*c.totalDegree ≤ n+1:=by
    rw [← squde]
    have he:c^2=(c^2+X 0*d^2)-X 0*d^2:=by ring
    rw [he]
    exact (totalDegree_sub _ _).trans (max_le hy hxd)
  have ha:2*a.totalDegree ≤ n+2:=by
    rw [← squde]
    have he:a^2=squar a b c d-X 0*b^2-X 1*c^2-X 0*X 1*d^2:=by
      unfold squar; ring
    rw [he]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · apply (totalDegree_sub _ _).trans
        exact max_le h ((totalDegree_mul _ _).trans (by rw [totalDegree_X,squde]; omega))
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,squde]; omega)
    · have he' : X (0:Fin 2)*X 1*d^2=X 0*(X 1*d^2):=mul_assoc ..
      rw [he']
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  exact ⟨ha,hb,hc,hd⟩
omit [CharP K 2] in
lemma sqdel {a b c d:Plane K} {n:ℕ}
    (ha:2*a.totalDegree ≤ n) (hb:1+2*b.totalDegree ≤ n)
    (hc:1+2*c.totalDegree ≤ n) (hd:2+2*d.totalDegree ≤ n) :
    (squar a b c d).totalDegree ≤ n:=by
  unfold squar
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      exact max_le (by simpa only [squde] using ha)
        ((totalDegree_mul _ _).trans (by simpa only [totalDegree_X,squde] using hb))
    · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_X,squde] using hc)
  · have h:=(totalDegree_mul (X (0:Fin 2) : Plane K) (X 1))
    exact (totalDegree_mul _ _).trans (by simp only [totalDegree_X,squde] at *; omega)
omit [CharP K 2] in
lemma sutod {p:Plane K} {n:ℕ} (hp:p.totalDegree ≤ n+1) :
    (p-homogeneousComponent (n+1) p).totalDegree ≤ n:=by
  classical
  apply Finset.sup_le
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw [coeff_sub,coeff_homogeneousComponent] at hc
  change m.degree ≤ n
  by_contra! hn
  by_cases he:m.degree=n+1
  · exact hc (by simp [he])
  · have hz:p.coeff m=0:=coeff_eq_zero_of_totalDegree_lt (by change p.totalDegree < m.degree; omega)
    exact hc (by simp [he,hz])
lemma sqtoe {a b c d:Plane K} {r:ℕ} (hr:2 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r) :
    homogeneousComponent (2*r) (squar a b c d) =
      squar (homogeneousComponent r a) 0 0 (homogeneousComponent (r-1) d):=by
  let A:=homogeneousComponent r a
  let D:=homogeneousComponent (r-1) d
  have hdeg:=sqdeb (n:=2*r-2) (by omega :
    (squar a b c d).totalDegree ≤ (2*r-2)+2)
  have ha:2*(a-A).totalDegree ≤ 2*r-1:=by
    have hh:(a-homogeneousComponent ((r-1)+1) a).totalDegree ≤ r-1 :=
      sutod (by omega)
    have he:r-1+1=r:=by omega
    rw [he] at hh
    change (a-A).totalDegree ≤ r-1 at hh
    omega
  have hd:2+2*(d-D).totalDegree ≤ 2*r-1:=by
    have hh:(d-homogeneousComponent ((r-2)+1) d).totalDegree ≤ r-2 :=
      sutod (by omega)
    have he:r-2+1=r-1:=by omega
    rw [he] at hh
    change (d-D).totalDegree ≤ r-2 at hh
    omega
  have hlow:=sqdel ha (by omega:1+2*b.totalDegree ≤ 2*r-1)
    (by omega:1+2*c.totalDegree ≤ 2*r-1) hd
  have hz:homogeneousComponent (2*r) (squar (a-A) b c (d-D))=0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  have htop:(squar A 0 0 D).IsHomogeneous (2*r):=by
    simp only [squar,zero_pow (by omega:2 ≠ 0),mul_zero,add_zero]
    apply IsHomogeneous.add
    · convert (homogeneousComponent_isHomogeneous r a).pow 2 using 1; omega
    · convert ((isHomogeneous_X K (0:Fin 2)).mul (isHomogeneous_X K 1)).mul
        ((homogeneousComponent_isHomogeneous (r-1) d).pow 2) using 1; omega
  have he:squar a b c d=squar A 0 0 D+squar (a-A) b c (d-D):=by
    rw [← squad]
    simp only [add_sub_cancel,zero_add]
  rw [he,map_add,homogeneousComponent_eq_self htop,hz,add_zero]
lemma sqtoo {a b c d:Plane K} {r:ℕ} (hr:1 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r+1) :
    homogeneousComponent (2*r+1) (squar a b c d) =
      squar 0 (homogeneousComponent r b) (homogeneousComponent r c) 0:=by
  let B:=homogeneousComponent r b
  let C' := homogeneousComponent r c
  have hdeg:=sqdeb (n:=2*r-1) (by omega :
    (squar a b c d).totalDegree ≤ (2*r-1)+2)
  have hb:1+2*(b-B).totalDegree ≤ 2*r:=by
    have hh:(b-homogeneousComponent ((r-1)+1) b).totalDegree ≤ r-1 :=
      sutod (by omega)
    have he:r-1+1=r:=by omega
    rw [he] at hh
    change (b-B).totalDegree ≤ r-1 at hh
    omega
  have hc:1+2*(c-C').totalDegree ≤ 2*r:=by
    have hh:(c-homogeneousComponent ((r-1)+1) c).totalDegree ≤ r-1 :=
      sutod (by omega)
    have he:r-1+1=r:=by omega
    rw [he] at hh
    change (c-C').totalDegree ≤ r-1 at hh
    omega
  have hlow:=sqdel (by omega:2*a.totalDegree ≤ 2*r) hb hc
    (by omega:2+2*d.totalDegree ≤ 2*r)
  have hz:homogeneousComponent (2*r+1) (squar a (b-B) (c-C') d)=0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  have htop:(squar 0 B C' 0).IsHomogeneous (2*r+1):=by
    simp only [squar,zero_pow (by omega:2 ≠ 0),mul_zero,add_zero,zero_add]
    apply IsHomogeneous.add
    · convert (isHomogeneous_X K (0:Fin 2)).mul
        ((homogeneousComponent_isHomogeneous r b).pow 2) using 1; omega
    · convert (isHomogeneous_X K (1:Fin 2)).mul
        ((homogeneousComponent_isHomogeneous r c).pow 2) using 1; omega
  have he:squar a b c d=squar 0 B C' 0+squar a (b-B) (c-C') d:=by
    rw [← squad]
    simp only [add_sub_cancel,zero_add]
  rw [he,map_add,homogeneousComponent_eq_self htop,hz,add_zero]
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K:Type*} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma honou {p:Plane K} {n:ℕ} (hp:p.IsHomogeneous n)
    (hn:0 < n) : ¬ IsUnit p:=by
  intro hu
  have hz:=(isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have he:=hp.totalDegree hu.ne_zero
  omega
omit [CharP K 2] in
lemma sqevp {a d:Plane K}
    (h:Squarefree (squar a 0 0 d)) : IsRelPrime a d:=by
  intro g hga hgd
  apply h g
  simp only [squar,zero_pow (by omega:2 ≠ 0),mul_zero,add_zero]
  apply dvd_add
  · simpa only [pow_two] using mul_dvd_mul hga hga
  · exact dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgd hgd) _
omit [CharP K 2] in
lemma sqodp {b c:Plane K}
    (h:Squarefree (squar 0 b c 0)) : IsRelPrime b c:=by
  intro g hgb hgc
  apply h g
  simp only [squar,zero_pow (by omega:2 ≠ 0),mul_zero,add_zero,zero_add]
  exact dvd_add (dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgb hgb) _)
    (dvd_mul_of_dvd_right (by simpa only [pow_two] using mul_dvd_mul hgc hgc) _)
lemma sqevl {a b c d:Plane K} {r:ℕ} (hr:2 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r)
    (hs:Squarefree (homogeneousComponent (2*r) (squar a b c d))) :
    homogeneousComponent r a ≠ 0∧homogeneousComponent (r-1) d ≠ 0 ∧
      IsRelPrime (homogeneousComponent r a) (homogeneousComponent (r-1) d):=by
  rw [sqtoe hr hf] at hs
  have hp:=sqevp hs
  have ha:=honou (homogeneousComponent_isHomogeneous r a) (by omega:0 < r)
  have hd:=honou (homogeneousComponent_isHomogeneous (r-1) d) (by omega:0 < r-1)
  refine ⟨?_,?_,hp⟩
  · intro hz
    apply hd
    exact hp (by rw [hz]; exact dvd_zero _) dvd_rfl
  · intro hz
    apply ha
    exact hp dvd_rfl (by rw [hz]; exact dvd_zero _)
lemma sqodl {a b c d:Plane K} {r:ℕ} (hr:1 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r+1)
    (hs:Squarefree (homogeneousComponent (2*r+1) (squar a b c d))) :
    homogeneousComponent r b ≠ 0∧homogeneousComponent r c ≠ 0 ∧
      IsRelPrime (homogeneousComponent r b) (homogeneousComponent r c):=by
  rw [sqtoo hr hf] at hs
  have hp:=sqodp hs
  have hb:=honou (homogeneousComponent_isHomogeneous r b) (by omega:0 < r)
  have hc:=honou (homogeneousComponent_isHomogeneous r c) (by omega:0 < r)
  refine ⟨?_,?_,hp⟩
  · intro hz
    exact hc (hp (by rw [hz]; exact dvd_zero _) dvd_rfl)
  · intro hz
    exact hb (hp dvd_rfl (by rw [hz]; exact dvd_zero _))
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.BinaryLeading
open MvPolynomial
variable {K:Type*} [Field K]
noncomputable def linear (t:K) : MvPolynomial (Fin 2) K:=X 1+C t*X 0
lemma linir (t:K) : Irreducible (linear t):=by
  have h:=irreducible_mul_X_add (1:MvPolynomial (Fin 2) K) (C t*X 0) 1
    one_ne_zero (by simp) (by
      intro hh
      have:=vars_mul (C t:MvPolynomial (Fin 2) K) (X 0) hh
      simp at this) (isRelPrime_one_left)
  simpa only [one_mul,linear] using h
lemma linev (a t:K) : eval ![1,-a] (linear t)=t-a:=by
  simp [linear,sub_eq_add_neg,add_comm]
lemma linpa {a b:K} (hab:a ≠ b) : IsRelPrime (linear a) (linear b):=by
  apply (linir a).isRelPrime_iff_not_dvd.mpr
  intro h
  have hh:=map_dvd (eval ![1,-a]) h
  rw [linev,linev,sub_self,zero_dvd_iff,sub_eq_zero] at hh
  exact hab hh.symm
variable {ι:Type*} [Fintype ι]
lemma squpr (t:ι→K) (ht:Function.Injective t) :
    Squarefree (∏ i, linear (t i)):=by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact linpa (fun h => hij (ht h))
  · intro i _
    exact (linir (t i)).squarefree
lemma prpac (t:ι→K) (ht:Function.Injective t) :
    IsRelPrime (∏ i, linear (t i)) (pderiv 1 (∏ i, linear (t i))):=by
  classical
  apply IsRelPrime.prod_left
  intro i hi
  apply (linir (t i)).isRelPrime_iff_not_dvd.mpr
  intro hd
  let E:=eval ![1,-t i]
  have hprod:(∏ j, linear (t j))=linear (t i)*∏ j ∈ Finset.univ.erase i,linear (t j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => linear (t j)) hi).symm
  have he:E (pderiv 1 (∏ j, linear (t j))) = ∏ j ∈ Finset.univ.erase i, (t j-t i):=by
    rw [hprod,pderiv_mul]
    have hdlin:pderiv 1 (linear (t i))=1:=by simp [linear]
    rw [hdlin,one_mul,map_add,map_mul]
    simp only [E,linev,sub_self,zero_mul,add_zero,map_prod]
  have hh:=map_dvd E hd
  rw [show E (linear (t i))=0 by simp [E,linev],zero_dvd_iff,he] at hh
  obtain ⟨j,hj,hj0⟩ := Finset.prod_eq_zero_iff.mp hh
  have hji:=(Finset.mem_erase.mp hj).1
  exact hji (ht (sub_eq_zero.mp hj0))
lemma prono (t:ι→K) : (∏ i, linear (t i)) ≠ 0:=by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (linir _).ne_zero
lemma prpan [Nonempty ι] (t:ι→K) (ht:Function.Injective t) :
    pderiv 1 (∏ i, linear (t i)) ≠ 0:=by
  intro hz
  have hunit:=prpac t ht dvd_rfl (by rw [hz]; exact dvd_zero _)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi:linear (t i) ∣ ∏ j, linear (t j):=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact (linir (t i)).not_isUnit (isUnit_of_dvd_unit hi hunit)
end PermanentBorder.BinaryLeading
namespace PermanentBorder.PlaneHilbert
open MvPolynomial
variable {K R:Type*} [Field K] [CommRing R] [Algebra K R]
lemma levam (q:Plane (K:=K) →ₐ[K] R) {p:Plane (K:=K)} {e:ℕ}
    (hp:p.totalDegree ≤ e) (hq:q p=0) : q (homogeneousComponent e p) ∈ filtered q e:=by
  have hh:=sutom q hp
  change q p-q (homogeneousComponent e p) ∈ filtered q e at hh
  rw [hq,zero_sub] at hh
  exact (Submodule.neg_mem_iff _).mp hh
theorem fiofl (q:Plane (K:=K) →ₐ[K] R) (hq:Function.Surjective q)
    {p t:Plane (K:=K)} {e f B:ℕ} (hp:p.totalDegree ≤ e) (ht:t.totalDegree ≤ f)
    (hqp:q p=0) (hqt:q t=0) (hp0:homogeneousComponent e p ≠ 0)
    (ht0:homogeneousComponent f t ≠ 0)
    (hcop:IsRelPrime (homogeneousComponent e p) (homogeneousComponent f t))
    (he:e ≤ B+1) (hf:f ≤ B+1) (hef:e+f ≤ 2*B+1) :
    Module.Finite K R∧Module.finrank K R ≤ 2*Module.finrank K (filtered q B):=by
  have hh:=fiinh q hq
    (SliceParameters.homin (homogeneousComponent_isHomogeneous e p))
    (SliceParameters.homin (homogeneousComponent_isHomogeneous f t))
    hp0 ht0 hcop (levam q hp hqp) (levam q ht hqt) he hf hef
  refine ⟨?_,hh.2⟩
  apply Module.Finite.of_surjective (filtered q (2*B)).subtype
  intro z
  exact ⟨⟨z,by rw [hh.1]; trivial⟩,rfl⟩
end PermanentBorder.PlaneHilbert
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
noncomputable def halfI (a b c d:Plane L) : Ideal (Plane L):=Ideal.span {a,b,c,d}
omit [CharP L 2] in
lemma halme (a b c d:Plane L) :
    a ∈ halfI a b c d∧b ∈ halfI a b c d∧c ∈ halfI a b c d∧d ∈ halfI a b c d:=by
  exact ⟨Ideal.subset_span (by simp),Ideal.subset_span (by simp),
    Ideal.subset_span (by simp),Ideal.subset_span (by simp)⟩
lemma haevf {a b c d:Plane L} {r:ℕ} (hr:2 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r)
    (hs:Squarefree (homogeneousComponent (2*r) (squar a b c d))) :
    let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
    Module.Finite L (Plane L ⧸ halfI a b c d) ∧
      finrank L (Plane L ⧸ halfI a b c d) ≤ 2*finrank L (filtered q r):=by
  let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
  have hm:=halme a b c d
  have hdeg:=sqdeb (n:=2*r-2) (by simpa [show 2*r-2+2=2*r by omega] using hf)
  obtain ⟨ha0,hd0,hcop⟩ := sqevl hr hf hs
  exact fiofl q Ideal.Quotient.mk_surjective
    (show a.totalDegree ≤ r by omega) (show d.totalDegree ≤ r-1 by omega)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.1) (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    ha0 hd0 hcop (by omega) (by omega) (by omega)
lemma haodf {a b c d:Plane L} {r:ℕ} (hr:1 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r+1)
    (hs:Squarefree (homogeneousComponent (2*r+1) (squar a b c d))) :
    let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
    Module.Finite L (Plane L ⧸ halfI a b c d) ∧
      finrank L (Plane L ⧸ halfI a b c d) ≤ 2*finrank L (filtered q r):=by
  let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
  have hm:=halme a b c d
  have hdeg:=sqdeb (n:=2*r-1) (by simpa [show 2*r-1+2=2*r+1 by omega] using hf)
  obtain ⟨hb0,hc0,hcop⟩ := sqodl hr hf hs
  exact fiofl q Ideal.Quotient.mk_surjective
    (show b.totalDegree ≤ r by omega) (show c.totalDegree ≤ r by omega)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1) (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1)
    hb0 hc0 hcop (by omega) (by omega) (by omega)
end PermanentBorder.CurveFamily
end OAI
end
section
namespace OAI
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma twcht (n:ℕ) : 2*((n+1).choose 2)=n*(n+1):=by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith
lemma eveco (r:ℕ) :
    2*(Fintype.card (Index (r-1)) + ∑ _:Fin 3, Fintype.card (Index r))=(2*r)*(2*r+1):=by
  simp only [LowPlane.carin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  cases r with
  | zero => norm_num
  | succ s =>
    simp only [Nat.add_sub_cancel]
    have h1:=twcht s
    have h2:=twcht (s+1)
    nlinarith
lemma oddco (r:ℕ) :
    2*(Fintype.card (Index r) + ∑ i:Fin 3, Fintype.card (Index (![r+1,r,r] i))) =
      (2*r+1)*(2*r+2):=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,LowPlane.carin]
  have h1:=twcht r
  have h2:=twcht (r+1)
  nlinarith
theorem wipab [Infinite K] [IsAlgClosed L]
    {a b c d:Plane L} {r:ℕ} (hr:2 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r)
    (hs:Squarefree (homogeneousComponent (2*r) (squar a b c d)))
    (t:Fin 4→Plane K)
    (h:∀ i s, (![r,r,r,r-1] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s)) :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E a∧InField E b∧InField E c ∧
      InField E d∧Algebra.trdeg K E ≤ (n:Cardinal) ∧
      2*n+finrank L (Plane L ⧸ halfI a b c d) ≤ (2*r)*(2*r+1):=by
  classical
  let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
  obtain ⟨hfinite,hrank⟩ := haevf hr hf hs
  let:=hfinite
  have hm:=halme a b c d
  have hd0:d ≠ 0:=by
    intro hz
    have hh:=(sqevl hr hf hs).2.1
    exact hh (by rw [hz,map_zero])
  obtain ⟨E,n,hdE,hpE,hE,hn⟩ := fopob q Ideal.Quotient.mk_surjective
    (r-1) (fun _ => r) d ![a,b,c] (t 3) ![t 0,t 1,t 2] hd0
    (h 3) (by
      intro i
      fin_cases i
      · exact h 0
      · exact h 1
      · exact h 2)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    (by intro i; fin_cases i
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1)
    (fun _ => hrank)
  exact ⟨E,n,hpE 0,hpE 1,hpE 2,hdE,hE,(hn.trans_eq (eveco r))⟩
theorem wipab0 [Infinite K] [IsAlgClosed L]
    {a b c d:Plane L} {r:ℕ} (hr:1 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r+1)
    (hs:Squarefree (homogeneousComponent (2*r+1) (squar a b c d)))
    (t:Fin 4→Plane K)
    (h:∀ i s, (![r+1,r,r,r] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s)) :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E a∧InField E b∧InField E c ∧
      InField E d∧Algebra.trdeg K E ≤ (n:Cardinal) ∧
      2*n+finrank L (Plane L ⧸ halfI a b c d) ≤ (2*r+1)*(2*r+2):=by
  classical
  let q:=Ideal.Quotient.mkₐ L (halfI a b c d)
  obtain ⟨hfinite,hrank⟩ := haodf hr hf hs
  let:=hfinite
  have hm:=halme a b c d
  have hb0:b ≠ 0:=by
    intro hz
    have hh:=(sqodl hr hf hs).1
    exact hh (by rw [hz,map_zero])
  obtain ⟨E,n,hbE,hpE,hE,hn⟩ := fopob q Ideal.Quotient.mk_surjective
    r ![r+1,r,r] b ![a,c,d] (t 1) ![t 0,t 2,t 3] hb0 (h 1)
    (by intro i; fin_cases i
        exact h 0
        exact h 2
        exact h 3)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.1)
    (by intro i; fin_cases i
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.1
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm.2.2.2)
    (by intro i
        apply hrank.trans
        apply Nat.mul_le_mul_left 2
        apply Submodule.finrank_mono
        apply filmo
        fin_cases i <;> simp)
  exact ⟨E,n,hpE 0,hbE,hpE 1,hpE 2,hE,(hn.trans_eq (oddco r))⟩
end PermanentBorder.CurveFamily
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert
variable {L:Type*} [Field L]
lemma poisu {ι:Type*} [Fintype ι]
    (x:ι→Fin 2→L) (hx:Function.Injective x) :
    Function.Surjective (point x):=by
  classical
  have hp:∀ i j:ι, i ≠ j → ∃ p:MvPolynomial (Fin 2) L,
      eval (x i) p=1∧eval (x j) p=0:=by
    intro i j hij
    have hne:∃ k, x i k ≠ x j k:=by
      by_contra! h
      exact hij (hx (funext h))
    obtain ⟨k,hk⟩ := hne
    refine ⟨C (x i k-x j k)⁻¹*(X k-C (x j k)),?_,?_⟩
    · simp only [map_mul,map_sub,eval_C,eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hk)
    · simp
  choose p hp using hp
  let P (i:ι) := ∏ j:{j // j ≠ i}, p i j.val (Ne.symm j.property)
  have he (i j:ι) : eval (x j) (P i)=if i=j then 1 else 0:=by
    dsimp [P]
    rw [map_prod]
    split_ifs with hij
    · subst j
      exact Finset.prod_eq_one fun z _ => (hp i z.val (Ne.symm z.property)).1
    · exact Finset.prod_eq_zero (Finset.mem_univ ⟨j,Ne.symm hij⟩)
        (hp i j hij).2
  intro y
  refine ⟨∑ i, C (y i)*P i,?_⟩
  ext j
  simp only [poiap,map_sum,map_mul,eval_C,he]
  simp
lemma parle (p:MvPolynomial (Fin 2) L) (n:ℕ) (i:Fin 2) :
    homogeneousComponent n (pderiv i p)=pderiv i (homogeneousComponent (n+1) p):=by
  ext s
  simp only [coeff_homogeneousComponent,coeff_pderiv]
  have he:(s+Finsupp.single i 1).degree=s.degree+1:=by
    simp only [map_add,Finsupp.degree_single]
  rw [he]
  split_ifs <;> simp_all
theorem dicrp {ι:Type*} [Fintype ι]
    (x:ι→Fin 2→L) (hx:Function.Injective x)
    (f:MvPolynomial (Fin 2) L) (k R:ℕ) (hk:1 ≤ k) (hR:k-1 ≤ 2*R)
    (hf:f.totalDegree ≤ k)
    (hlead:homogeneousComponent k f ≠ 0)
    (hpartial:pderiv 1 (homogeneousComponent k f) ≠ 0)
    (hcop:IsRelPrime (homogeneousComponent k f) (pderiv 1 (homogeneousComponent k f)))
    (hzero:∀ i, eval (x i) f=0) (hderiv:∀ i, eval (x i) (pderiv 1 f)=0) :
    Fintype.card ι ≤ 8*finrank L (filtered (point x) R):=by
  let q:=point x
  have he:homogeneousComponent (k-1) (pderiv 1 f)=pderiv 1 (homogeneousComponent k f):=by
    simpa only [Nat.sub_add_cancel hk] using parle f (k-1) 1
  have hdeg:(pderiv 1 f).totalDegree ≤ k-1 :=
    FrobeniusPlane.parde (by rwa [Nat.sub_add_cancel hk]) 1
  have hh:=fiofl q (poisu x hx) hf hdeg
    (by ext i; exact hzero i) (by ext i; exact hderiv i) hlead
    (by rwa [he]) (by rwa [he]) (B:=k-1) (by omega) (by omega) (by omega)
  have hrank:finrank L (filtered q (k-1)) ≤ finrank L (filtered q (2*R)) :=
    Submodule.finrank_mono (filmo q hR)
  have hd:=firad q R
  change Fintype.card ι ≤ 8*finrank L (filtered q R)
  simpa only [Module.finrank_pi,finrank_self,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one] using (hh.2.trans (by omega))
end PermanentBorder.CurveFamily
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2] [Algebra K L]
omit [CharP K 2] [CharP L 2] in
lemma squma (a b c d:Plane K) :
    (squar a b c d).map (algebraMap K L) =
      squar (a.map (algebraMap K L)) (b.map (algebraMap K L))
        (c.map (algebraMap K L)) (d.map (algebraMap K L)):=by
  simp [squar]
omit [CharP K 2] [CharP L 2] in
lemma hicoo {p:Plane L} {t:Plane K} {n:ℕ}
    (hp:p.totalDegree ≤ n) (ht:t.IsHomogeneous n)
    (he:homogeneousComponent n p=t.map (algebraMap K L)) :
    ∀ s, n ≤ s.degree→p.coeff s=algebraMap K L (t.coeff s):=by
  intro s hs
  by_cases hsn:s.degree=n
  · have hh:=congrArg (fun polynomial:Plane L => polynomial.coeff s) he
    simpa only [coeff_homogeneousComponent,hsn,ite_true,coeff_map] using hh
  · have hz:p.coeff s=0:=coeff_eq_zero_of_totalDegree_lt (by change _ < s.degree; omega)
    rw [hz,ht.coeff_eq_zero (by exact fun h => hsn h),map_zero]
omit [CharP K 2] [CharP L 2] in
lemma hicoz {p:Plane L} {n:ℕ} (h:p.totalDegree < n) :
    ∀ s, n ≤ s.degree→p.coeff s=algebraMap K L ((0:Plane K).coeff s):=by
  intro s hs
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,map_zero]
  exact coeff_eq_zero_of_totalDegree_lt (by change _ < s.degree; omega)
theorem fihaf [PerfectRing K 2]
    {a b c d:Plane L} {r:ℕ} (hr:2 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r)
    (H:Plane K) (hH:H.IsHomogeneous (2*r))
    (he:homogeneousComponent (2*r) (squar a b c d)=H.map (algebraMap K L)) :
    ∃ t:Fin 4→Plane K, ∀ i s, (![r,r,r,r-1] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s):=by
  obtain ⟨A,B,C,D,hrep⟩ := exisq H
  have hHdeg:(squar A B C D).totalDegree ≤ 2*r:=by
    rw [← hrep]
    exact hH.totalDegree_le
  have htop:=sqtoe hr hHdeg
  rw [← hrep,homogeneousComponent_of_mem hH,ite_eq_left rfl] at htop
  rw [sqtoe hr hf,htop,squma] at he
  simp only [map_zero] at he
  obtain ⟨ha,_,_,hd⟩ := squin he
  have hdeg:=sqdeb (n:=2*r-2)
    (by simpa only [show 2*r-2+2=2*r by omega] using hf)
  refine ⟨![homogeneousComponent r A,0,0,homogeneousComponent (r-1) D],?_⟩
  intro i
  fin_cases i <;> dsimp
  · exact hicoo (by omega) (homogeneousComponent_isHomogeneous r A) ha
  · exact hicoz (by omega)
  · exact hicoz (by omega)
  · exact hicoo (by omega) (homogeneousComponent_isHomogeneous (r-1) D) hd
theorem fihaf0 [PerfectRing K 2]
    {a b c d:Plane L} {r:ℕ} (hr:1 ≤ r)
    (hf:(squar a b c d).totalDegree ≤ 2*r+1)
    (H:Plane K) (hH:H.IsHomogeneous (2*r+1))
    (he:homogeneousComponent (2*r+1) (squar a b c d)=H.map (algebraMap K L)) :
    ∃ t:Fin 4→Plane K, ∀ i s, (![r+1,r,r,r] i) ≤ s.degree →
      (![a,b,c,d] i).coeff s=algebraMap K L ((t i).coeff s):=by
  obtain ⟨A,B,C,D,hrep⟩ := exisq H
  have hHdeg:(squar A B C D).totalDegree ≤ 2*r+1:=by
    rw [← hrep]
    exact hH.totalDegree_le
  have htop:=sqtoo hr hHdeg
  rw [← hrep,homogeneousComponent_of_mem hH,ite_eq_left rfl] at htop
  rw [sqtoo hr hf,htop,squma] at he
  simp only [map_zero] at he
  obtain ⟨_,hb,hc,_⟩ := squin he
  have hdeg:=sqdeb (n:=2*r-1)
    (by simpa only [show 2*r-1+2=2*r+1 by omega] using hf)
  refine ⟨![0,homogeneousComponent r B,homogeneousComponent r C,0],?_⟩
  intro i
  fin_cases i <;> dsimp
  · exact hicoz (by omega)
  · exact hicoo (by omega) (homogeneousComponent_isHomogeneous r B) hb
  · exact hicoo (by omega) (homogeneousComponent_isHomogeneous r C) hc
  · exact hicoz (by omega)
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.IdealColength
open Module
variable {K R:Type*} [Field K] [CommRing R] [Algebra K R]
theorem quprl (I B:Ideal R) (z:R) :
    Module.length K (R ⧸ (I ⊔ Ideal.span {z}*B)) ≤
      Module.length K (R ⧸ (I ⊔ Ideal.span {z}))+Module.length K (R ⧸ B):=by
  let J:=I ⊔ Ideal.span {z}*B
  let H:=I ⊔ Ideal.span {z}
  have hJH:J ≤ H:=sup_le_sup_left (Ideal.mul_le_left) I
  let g:(R ⧸ J) →ₗ[K] (R ⧸ H):=(Ideal.Quotient.factorₐ K hJH).toLinearMap
  have hg:Function.Surjective g:=Ideal.Quotient.factor_surjective hJH
  let μ:R →ₗ[K] (R ⧸ J):=(Ideal.Quotient.mkₐ K J).toLinearMap.comp (LinearMap.mulLeft K z)
  have hμ:B.restrictScalars K ≤ LinearMap.ker μ:=by
    intro r hr
    change Ideal.Quotient.mk J (z*r)=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show Ideal.span {z} * B ≤ J from le_sup_right) (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hr)
  let v:(R ⧸ B) →ₗ[K] (R ⧸ J):=(B.restrictScalars K).liftQ μ hμ
  have hv:LinearMap.range v=LinearMap.ker g:=by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk H (z*r)=0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show Ideal.span {z} ≤ H from le_sup_right) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
    · intro a ha
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      have hr:r ∈ H:=Ideal.Quotient.eq_zero_iff_mem.mp ha
      obtain ⟨i,hi,j,hj,he⟩ := Submodule.mem_sup.mp hr
      obtain ⟨s,hs⟩ := Ideal.mem_span_singleton'.mp hj
      refine ⟨Ideal.Quotient.mk B s,?_⟩
      change Ideal.Quotient.mk J (z*s)=Ideal.Quotient.mk J r
      rw [← he,← hs,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ J from le_sup_left) hi),zero_add]
      congr 1
      ring
  have hlen:=Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) hg (LinearMap.exact_subtype_ker_map g)
  have hb:Module.length K (LinearMap.ker g) ≤ Module.length K (R ⧸ B):=by
    rw [← hv]
    exact Module.length_le_of_surjective v.rangeRestrict (by
      rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩)
  calc
    _=Module.length K (LinearMap.ker g)+Module.length K (R ⧸ H):=hlen
    _ ≤ Module.length K (R ⧸ B)+Module.length K (R ⧸ H):=add_le_add hb le_rfl
    _=_:=add_comm _ _
end PermanentBorder.IdealColength
namespace PermanentBorder.FrobeniusPlane
open MvPolynomial
variable {K:Type*} [Field K] [CharP K 2]
lemma sqmeo (s:Set (Plane K)) {p:Plane K}
    (hp:p ∈ Ideal.span s) : p^2 ∈ Ideal.span ((fun q:Plane K => q^2) '' s):=by
  have hs:Ideal.span s ≤ Ideal.comap (frobenius (Plane K) 2)
      (Ideal.span ((fun q:Plane K => q^2) '' s)):=by
    apply Ideal.span_le.mpr
    intro x hx
    exact Ideal.subset_span ⟨x,hx,rfl⟩
  exact hs hp
theorem frqub [PerfectRing K 2] (J H:Ideal (Plane K))
    [Module.Finite K (Plane K ⧸ J)]
    (hJ:∀ p ∈ J, p^2 ∈ H) :
    ∃ (_:Module.Finite K (Plane K ⧸ H)),
      Module.finrank K (Plane K ⧸ H) ≤ 4*Module.finrank K (Plane K ⧸ J):=by
  classical
  let b:=Module.finBasis K (Plane K ⧸ J)
  let q:=Ideal.Quotient.mkₐ K J
  let v:=Ideal.Quotient.mkₐ K H
  let r:Fin (Module.finrank K (Plane K ⧸ J))→Plane K :=
    fun i => Classical.choose (Ideal.Quotient.mk_surjective (b i))
  have hr:∀ i, q (r i)=b i:=fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (b i))
  let e:Fin 4→Plane K := ![1,X 0,X 1,X 0*X 1]
  let u:Fin 4 × Fin (Module.finrank K (Plane K ⧸ J))→(Plane K ⧸ H) :=
    fun i => v (e i.1*(r i.2)^2)
  let W:=Submodule.span K (Set.range u)
  have hsquare (p:Plane K) (j:Fin 4) : v (e j*p^2) ∈ W:=by
    let c:=b.repr (q p)
    let t:Plane K := ∑ i, c i • r i
    have ht:q t=q p:=by
      simp only [t,map_sum,map_smul,hr]
      exact b.sum_repr (q p)
    have hz:p-t ∈ J:=Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (p-t)=0
      rw [map_sub,ht,sub_self])
    have hpow:v (p^2)=v (t^2):=by
      have hh:=Ideal.Quotient.eq_zero_iff_mem.mpr (hJ _ hz)
      change v ((p-t)^2)=0 at hh
      rw [sub_pow_char,map_sub] at hh
      exact sub_eq_zero.mp hh
    have hsum:v (e j*p^2) = ∑ i, (c i)^2 • u (j,i):=by
      rw [map_mul,hpow,← map_mul]
      simp only [t,sum_pow_char,Finset.mul_sum,map_sum,smul_pow,mul_smul_comm,map_smul,u]
    rw [hsum]
    exact W.sum_mem (fun i _ => W.smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩))
  have htop:W = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,c,d,rfl⟩ := exisq p
    change v (squar a b c d) ∈ W
    simp only [squar,map_add]
    exact W.add_mem (W.add_mem (W.add_mem (by simpa [e] using hsquare a 0)
      (by simpa [e] using hsquare b 1)) (by simpa [e] using hsquare c 2))
      (by simpa [e] using hsquare d 3)
  have hfg:(⊤ : Submodule K (Plane K ⧸ H)).FG:=by
    rw [← htop]
    exact Submodule.fg_span (Set.finite_range u)
  let hfinite:Module.Finite K (Plane K ⧸ H):=Module.Finite.of_fg_top hfg
  refine ⟨hfinite,?_⟩
  simpa using finrank_le_of_span_eq_top htop
end PermanentBorder.FrobeniusPlane
namespace PermanentBorder.CurveFamily
open MvPolynomial Module
variable {K:Type*} [Field K]
noncomputable def zeroE (I:Ideal (MvPolynomial (Fin 2) K)) :
    (MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] (zeroLocus K I→K) :=
  Ideal.Quotient.liftₐ I (point (fun x:zeroLocus K I => x.val)) (by
    intro p hp
    ext x
    exact (mem_zeroLocus_iff.mp x.property) p hp)
lemma zersu (I:Ideal (MvPolynomial (Fin 2) K))
    [Fintype (zeroLocus K I)] : Function.Surjective (zeroE I):=by
  intro z
  obtain ⟨p,hp⟩ := poisu (fun x:zeroLocus K I => x.val)
    Subtype.val_injective z
  exact ⟨Ideal.Quotient.mk I p,hp⟩
lemma finze (I:Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] : Finite (zeroLocus K I):=by
  let v:zeroLocus K I→((MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] K):=fun x =>
    Ideal.Quotient.liftₐ I (aeval x.val) (mem_zeroLocus_iff.mp x.property)
  apply Finite.of_injective v
  intro x y hxy
  apply Subtype.ext
  funext i
  have h:=congrArg (fun g:(MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] K =>
    g (Ideal.Quotient.mk I (X i))) hxy
  simpa [v] using h
lemma zecal (I:Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] [Fintype (zeroLocus K I)] :
    Fintype.card (zeroLocus K I) ≤ finrank K (MvPolynomial (Fin 2) K ⧸ I):=by
  simpa only [Module.finrank_pi, finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul,mul_one] using
    LinearMap.finrank_le_finrank_of_surjective (f:=(zeroE I).toLinearMap)
      (zersu I)
lemma ralee [IsAlgClosed K] (I:Ideal (MvPolynomial (Fin 2) K))
    [Fintype (zeroLocus K I)] :
    Module.length K (MvPolynomial (Fin 2) K ⧸ I.radical)=Fintype.card (zeroLocus K I):=by
  let g:MvPolynomial (Fin 2) K →ₐ[K] (zeroLocus K I→K) :=
    point (fun x:zeroLocus K I => x.val)
  have hg:Function.Surjective g:=poisu _ Subtype.val_injective
  have hker:RingHom.ker g=I.radical:=by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K) I]
    ext p
    simp only [RingHom.mem_ker]
    constructor
    · intro hp x hx
      have hh:=congrFun hp ⟨x,hx⟩
      exact hh
    · intro hp
      ext x
      exact hp x.val x.property
  let e:=Ideal.quotientEquivAlgOfEq K hker.symm
  let e' := Ideal.quotientKerAlgEquivOfSurjective hg
  rw [(e.trans e').toLinearEquiv.length_eq]
  simp [Module.length_eq_finrank]
end PermanentBorder.CurveFamily
end OAI
end
section
namespace OAI
namespace PermanentBorder.CurveFamily
open MvPolynomial Module FrobeniusPlane
open scoped Classical
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def singularIdeal (f:Plane K) : Ideal (Plane K) :=
  Ideal.span {f,pderiv 0 f,pderiv 1 f}
omit [CharP K 2] in
lemma sizei (f:Plane K) (x:Fin 2→K) :
    x ∈ zeroLocus K (singularIdeal f) ↔
      eval x f=0∧eval x (pderiv 0 f)=0∧eval x (pderiv 1 f)=0:=by
  change singularIdeal f ≤ RingHom.ker (aeval x)↔_
  rw [singularIdeal,Ideal.span_le]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  rfl
lemma siads (a b c d:Plane K) :
    singularIdeal (squar a b c d) ⊔ Ideal.span {d^2} = Ideal.span {a^2,b^2,c^2,d^2} := by
  rw [← wiide, squmi,singularIdeal,← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto
lemma siwic (a b c d:Plane K)
    [Fintype (zeroLocus K (singularIdeal (squar a b c d)))]
    [Module.Finite K (Plane K ⧸ halfI a b c d)] :
    Fintype.card {x:zeroLocus K (singularIdeal (squar a b c d)) // eval x.val d=0} ≤
      finrank K (Plane K ⧸ halfI a b c d):=by
  classical
  let:=finze (halfI a b c d)
  let:=Fintype.ofFinite (zeroLocus K (halfI a b c d))
  let v:{x:zeroLocus K (singularIdeal (squar a b c d)) // eval x.val d=0} →
      zeroLocus K (halfI a b c d):=fun x => ⟨x.val.val,by
    have h:=(sizei _ _).mp x.val.property
    have h' := (wizei a b c d x.val.val).mp
      ⟨h.1,h.2.1,h.2.2,by rw [squmi,map_pow,x.property]; simp⟩
    change halfI a b c d ≤ RingHom.ker (aeval x.val.val)
    rw [halfI,Ideal.span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact h'⟩
  have hv:Function.Injective v:=by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z:zeroLocus K (halfI a b c d) => z.val) hxy
  exact (Fintype.card_le_of_injective v hv).trans (zecal _)
lemma sipoc (a b c d:Plane K)
    [Fintype (zeroLocus K (singularIdeal (squar a b c d)))]
    [Module.Finite K (Plane K ⧸ halfI a b c d)] :
    Fintype.card (zeroLocus K (singularIdeal (squar a b c d))) ≤
      finrank K (Plane K ⧸ halfI a b c d) +
        Fintype.card {x:zeroLocus K (singularIdeal (squar a b c d)) // eval x.val d≠0} := by
  classical
  have h:=siwic a b c d
  have he:=Fintype.card_congr (Equiv.sumCompl
    (fun x:zeroLocus K (singularIdeal (squar a b c d)) => eval x.val d=0))
  rw [Fintype.card_sum] at he
  simp only [ne_eq] at *
  omega
theorem sienl [IsAlgClosed K] [PerfectRing K 2]
    (a b c d:Plane K)
    [Fintype (zeroLocus K (singularIdeal (squar a b c d)))]
    [Module.Finite K (Plane K ⧸ halfI a b c d)] :
    let I:=singularIdeal (squar a b c d)
    Module.length K (Plane K ⧸ (I ⊔ Ideal.span {d^2}*I.radical)) ≤
      (5*finrank K (Plane K ⧸ halfI a b c d) +
        Fintype.card {x:zeroLocus K I // eval x.val d≠0} : ℕ):=by
  intro I
  have hF:=frqub (halfI a b c d) (I ⊔ Ideal.span {d^2}) (by
    intro p hp
    rw [siads]
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      sqmeo {a,b,c,d} hp)
  obtain ⟨hfinite,hbound⟩ := hF
  let:=hfinite
  have hrad:=ralee I
  have hpoint:=sipoc a b c d
  calc
    _ ≤ Module.length K (Plane K ⧸ (I ⊔ Ideal.span {d^2})) +
        Module.length K (Plane K ⧸ I.radical) :=
      IdealColength.quprl I I.radical (d^2)
    _=(finrank K (Plane K ⧸ (I ⊔ Ideal.span {d^2})) +
        Fintype.card (zeroLocus K I) : ℕ):=by rw [Module.length_eq_finrank,hrad]; simp
    _ ≤ _:=by exact_mod_cast (show finrank K (Plane K ⧸ (I ⊔ Ideal.span {d^2})) +
        Fintype.card (zeroLocus K I) ≤ _ by
          dsimp [I] at *
          omega)
end PermanentBorder.CurveFamily
namespace PermanentBorder.PlaneBivariate
open Polynomial MvPolynomial
variable (K:Type*) [Field K]
noncomputable def toBiv:MvPolynomial (Fin 2) K →ₐ[K] K[X][X] :=
  aeval ![Polynomial.C Polynomial.X,Polynomial.X]
noncomputable def fromB:K[X][X] →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (X 0)) (X 1) (fun _ => Commute.all _ _)
@[simp] lemma to_zero:toBiv K (X 0)=Polynomial.C Polynomial.X:=by simp [toBiv]
@[simp] lemma to_one:toBiv K (X 1)=Polynomial.X:=by simp [toBiv]
@[simp] lemma from_X:fromB K Polynomial.X=X 1:=by simp [fromB]
@[simp] lemma from_C_X:fromB K (Polynomial.C Polynomial.X)=X 0:=by simp [fromB]
lemma from_to:(fromB K).comp (toBiv K)=AlgHom.id K _:=by
  ext i
  fin_cases i <;> simp
lemma to_from:(toBiv K).comp (fromB K)=AlgHom.id K _:=by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    simp
  · simp
noncomputable def equiv:MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] :=
  AlgEquiv.ofAlgHom (toBiv K) (fromB K) (to_from K) (from_to K)
lemma equiv_ring_apply (p:MvPolynomial (Fin 2) K) : (equiv K).toRingHom p=toBiv K p:=rfl
lemma derto (p:MvPolynomial (Fin 2) K) :
    Polynomial.derivative (toBiv K p)=toBiv K (pderiv 1 p):=by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,pderiv_mul,map_add,map_mul]
    fin_cases i <;> simp [hp]
lemma map_to {L:Type*} [Field L] [Algebra K L] (p:MvPolynomial (Fin 2) K) :
    toBiv L (p.map (algebraMap K L)) =
      (toBiv K p).map (Polynomial.mapRingHom (algebraMap K L)):=by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Polynomial.map_mul,MvPolynomial.map_X,hp]
    fin_cases i <;> simp
end PermanentBorder.PlaneBivariate
namespace PermanentBorder.PlaneScaling
open Polynomial MvPolynomial
variable {K σ:Type*} [Field K]
noncomputable def scale:MvPolynomial σ K →ₐ[K] (MvPolynomial σ K)[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i)*Polynomial.X)
lemma scamo (s:σ →₀ ℕ) (c:K) :
    scale (MvPolynomial.monomial s c) =
      Polynomial.monomial s.degree (MvPolynomial.monomial s c):=by
  classical
  simp only [scale,MvPolynomial.aeval_def,MvPolynomial.eval₂_monomial,
    mul_pow,Finsupp.prod,Finset.prod_mul_distrib,← map_pow,← map_prod,
    Finset.prod_pow_eq_pow_sum,← Polynomial.C_mul_X_pow_eq_monomial]
  change Polynomial.C (MvPolynomial.C c)*(Polynomial.C _*Polynomial.X^s.degree)=_
  rw [← mul_assoc,← map_mul]
  simp only [MvPolynomial.monomial_eq,Finsupp.prod]
lemma coesc0 (p:MvPolynomial σ K) (n:ℕ) :
    (scale p).coeff n=homogeneousComponent n p:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [scamo,Polynomial.coeff_monomial]
    ext t
    by_cases h:s=t
    · subst t
      by_cases hd:s.degree=n <;> simp [coeff_homogeneousComponent, hd]
    · by_cases hs:s.degree=n <;>
        simp [coeff_homogeneousComponent, MvPolynomial.coeff_monomial, h, Ne.symm h, hs]
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]
lemma deleo (p:MvPolynomial σ K) (n:ℕ)
    (h:(scale p).natDegree ≤ n) : p.totalDegree ≤ n:=by
  classical
  apply Finset.sup_le
  intro s hs
  change s.degree ≤ n
  by_contra hn
  have hz:homogeneousComponent s.degree p=0:=by
    rw [← coesc0]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have he:=congrArg (fun polynomial:MvPolynomial σ K => polynomial.coeff s) hz
  simp only [coeff_homogeneousComponent,ite_true,AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at he
  exact (MvPolynomial.mem_support_iff.mp hs) he
end PermanentBorder.PlaneScaling
namespace PermanentBorder.Conductor
open Polynomial Module
variable {K S:Type*} [Field K] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [Algebra K S]
theorem nolel0 (f:S[X]) (hf:f.Monic)
    (hsep:(f.map (algebraMap S (FractionRing S))).Separable) (J:Ideal S[X])
    (hJ:∀ z ∈ J, ∀ t:AdjoinRoot (f.map (algebraMap S (FractionRing S))), IsIntegral S t →
      ∃ q:S[X], AdjoinRoot.mk _ (q.map (algebraMap S (FractionRing S))) =
        AdjoinRoot.mk _ (z.map (algebraMap S (FractionRing S)))*t) :
    let R:=integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    Module.length K (R ⧸ LinearMap.range
      (norma (Q:=FractionRing S) f hf).toLinearMap) ≤ Module.length K (S[X] ⧸ J):=by
  let R:=integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
  let:=(norma (Q:=FractionRing S) f hf).toRingHom.toAlgebra
  let c:=(algeb (AdjoinRoot f) R).restrictScalars S
  let g:S[X] →ₗ[K] (AdjoinRoot f ⧸ c) :=
    (c.mkQ.restrictScalars K).comp ((AdjoinRoot.mkₐ f).toLinearMap.restrictScalars K)
  have hg:Function.Surjective g:=c.mkQ_surjective.comp AdjoinRoot.mk_surjective
  have hker:J.restrictScalars K ≤ g.ker:=by
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change AdjoinRoot.mk f z ∈ algeb (AdjoinRoot f) R
    intro t
    obtain ⟨q,hq⟩ := hJ z hz t.val t.property
    refine ⟨AdjoinRoot.mk f q,?_⟩
    apply Subtype.ext
    change gener (Q:=FractionRing S) f (AdjoinRoot.mk f q) =
      gener (Q:=FractionRing S) f (AdjoinRoot.mk f z)*t.val
    simpa only [genericBaseChange_mk] using hq
  let v:=(J.restrictScalars K).liftQ g hker
  have hv:Function.Surjective v:=by
    intro y
    obtain ⟨z,hz⟩ := hg y
    exact ⟨Ideal.Quotient.mk J z,hz⟩
  obtain ⟨e⟩ := exnoc hf hsep
  calc
    _=Module.length K (AdjoinRoot f ⧸ c):=(e.restrictScalars K).length_eq.symm
    _ ≤ Module.length K (S[X] ⧸ J):=Module.length_le_of_surjective v hv
theorem nolel [CharP S 2]
    (δ:Derivation K S S) (x:S) (hx:δ x=1)
    (hres:∀ (P:Ideal S) [P.IsMaximal], IsAlgClosed P.ResidueField)
    (f a b c d:S[X]) (hf:f.Monic)
    (hsep:(f.map (algebraMap S (FractionRing S))).Separable)
    (hsq:f=a^2+C x*b^2+X*c^2+C x*X*d^2)
    (hder:f.derivative=c^2+C x*d^2) :
    let R:=integralClosure S (AdjoinRoot (f.map (algebraMap S (FractionRing S))))
    Module.length K (R ⧸ LinearMap.range
      (norma (Q:=FractionRing S) f hf).toLinearMap) ≤
      Module.length K (S[X] ⧸ ReducedBranchConductor.enlar f b c d x):=by
  apply nolel0 f hf hsep
  intro z hz t ht
  exact ReducedBranchConductor.reglr δ x hx hres f a b c d hf hsep
    hsq hder z hz t ht
end PermanentBorder.Conductor
namespace PermanentBorder.Conductor
open Polynomial MvPolynomial Module
open FrobeniusPlane CurveFamily PlaneBivariate
open scoped Classical
variable {K:Type*} [Field K] [CharP K 2]
lemma mapsi (a b c d:Plane K) :
    (singularIdeal (squar a b c d)).map (equiv K).toRingHom =
      ReducedBranchConductor.gradientIdeal (toBiv K (squar a b c d))
        (toBiv K b) (toBiv K c) (toBiv K d) Polynomial.X:=by
  rw [singularIdeal,Ideal.map_span]
  simp only [sqpaz,sqpao,
    Set.image_insert_eq,Set.image_singleton,equiv_ring_apply,map_add,map_mul,map_pow,to_zero,to_one,
    ReducedBranchConductor.gradientIdeal]
lemma mapen (a b c d:Plane K) :
    (singularIdeal (squar a b c d) ⊔ Ideal.span {d^2}*
      (singularIdeal (squar a b c d)).radical).map (equiv K).toRingHom =
      ReducedBranchConductor.enlar (toBiv K (squar a b c d))
        (toBiv K b) (toBiv K c) (toBiv K d) Polynomial.X:=by
  rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_radical_of_surjective
      (show Function.Surjective (equiv K).toRingHom from (equiv K).surjective)
      (by rw [(RingHom.injective_iff_ker_eq_bot (equiv K).toRingHom).mp (equiv K).injective]; exact bot_le),
    mapsi,ReducedBranchConductor.enlar,Ideal.map_span]
  simp only [Set.image_singleton,map_pow,equiv_ring_apply]
theorem nolel1 [IsAlgClosed K] [PerfectRing K 2]
    (a b c d:Plane K)
    (hf:(toBiv K (squar a b c d)).Monic)
    (hsep:((toBiv K (squar a b c d)).map
      (algebraMap K[X] (FractionRing K[X]))).Separable)
    [Fintype (zeroLocus K (singularIdeal (squar a b c d)))]
    [Module.Finite K (Plane K ⧸ halfI a b c d)] :
    let f:=toBiv K (squar a b c d)
    let R:=integralClosure K[X] (AdjoinRoot (f.map (algebraMap K[X] (FractionRing K[X]))))
    Module.length K (R ⧸ LinearMap.range
      (norma (Q:=FractionRing K[X]) f hf).toLinearMap) ≤
      (5*finrank K (Plane K ⧸ halfI a b c d) +
        Fintype.card {x:zeroLocus K (singularIdeal (squar a b c d)) // eval x.val d≠0} : ℕ):=by
  let f:=toBiv K (squar a b c d)
  let I:=singularIdeal (squar a b c d)
  let J:=I ⊔ Ideal.span {d^2}*I.radical
  let e:=Ideal.quotientEquivAlg (R₁:=K) J
    (ReducedBranchConductor.enlar f (toBiv K b) (toBiv K c)
      (toBiv K d) Polynomial.X) (equiv K) (mapen a b c d).symm
  have hu:=nolel (Polynomial.derivative' : Derivation K K[X] K[X]) Polynomial.X
    (by simp) (ReducedBranchConductor.porea (K:=K))
    f (toBiv K a) (toBiv K b) (toBiv K c) (toBiv K d) hf hsep
    (by simp [f,squar]) (by
      rw [derto,sqpao]
      simp)
  exact hu.trans (e.toLinearEquiv.length_eq.symm.le.trans (sienl a b c d))
end PermanentBorder.Conductor
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
open scoped Classical
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
lemma inFsq (E:IntermediateField K L) {a b c d:Plane L}
    (ha:InField E a) (hb:InField E b) (hc:InField E c) (hd:InField E d) :
    InField E (squar a b c d):=by
  obtain ⟨a₀,rfl⟩ := inFli E ha
  obtain ⟨b₀,rfl⟩ := inFli E hb
  obtain ⟨c₀,rfl⟩ := inFli E hc
  obtain ⟨d₀,rfl⟩ := inFli E hd
  intro s
  have he:squar (MvPolynomial.map E.val.toRingHom a₀) (MvPolynomial.map E.val.toRingHom b₀)
      (MvPolynomial.map E.val.toRingHom c₀) (MvPolynomial.map E.val.toRingHom d₀) =
      (squar a₀ b₀ c₀ d₀).map E.val.toRingHom:=by simp [squar]
  rw [he,coeff_map]
  exact ((squar a₀ b₀ c₀ d₀).coeff s).property
lemma sinfi (f:Plane L) {k:ℕ} (hk:1 ≤ k)
    (hf:f.totalDegree ≤ k) (hlead:homogeneousComponent k f ≠ 0)
    (hpartial:pderiv 1 (homogeneousComponent k f) ≠ 0)
    (hcop:IsRelPrime (homogeneousComponent k f) (pderiv 1 (homogeneousComponent k f))) :
    Module.Finite L (Plane L ⧸ singularIdeal f):=by
  let q:=Ideal.Quotient.mkₐ L (singularIdeal f)
  have he:homogeneousComponent (k-1) (pderiv 1 f)=pderiv 1 (homogeneousComponent k f):=by
    simpa only [Nat.sub_add_cancel hk] using parle f (k-1) 1
  have hfq:q f=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hdq:q (pderiv 1 f)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hdeg:(pderiv 1 f).totalDegree ≤ k-1 :=
    parde (by rwa [Nat.sub_add_cancel hk]) 1
  exact (fiofl q Ideal.Quotient.mk_surjective hf hdeg hfq hdq hlead
    (by rwa [he]) (by rwa [he]) (B:=k-1) (by omega) (by omega) (by omega)).1
variable [CharP L 2]
theorem orpab {a b c d:Plane L} {k R:ℕ}
    (hk:1 ≤ k) (hR:k-1 ≤ 2*R)
    (hf:(squar a b c d).totalDegree ≤ k)
    (hlead:homogeneousComponent k (squar a b c d) ≠ 0)
    (hpartial:pderiv 1 (homogeneousComponent k (squar a b c d)) ≠ 0)
    (hcop:IsRelPrime (homogeneousComponent k (squar a b c d))
      (pderiv 1 (homogeneousComponent k (squar a b c d))))
    (B:Fin 3→ℕ) (t:Fin 4→Plane K)
    (h₀:∀ s, R ≤ s.degree→a.coeff s=algebraMap K L ((t 0).coeff s))
    (h:∀ i s, B i ≤ s.degree→(![b,c,d] i).coeff s=algebraMap K L ((t i.succ).coeff s))
    [Fintype (zeroLocus L (singularIdeal (squar a b c d)))] :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E (squar a b c d) ∧
      Algebra.trdeg K E ≤ (n:Cardinal) ∧
      8*n+Fintype.card {x:zeroLocus L (singularIdeal (squar a b c d)) // eval x.val d≠0} ≤
        8*(Fintype.card (Index R)+∑ i, Fintype.card (Index (B i))):=by
  let ι := {x:zeroLocus L (singularIdeal (squar a b c d)) // eval x.val d≠0}
  let x:ι→Fin 2→L:=fun z => z.val.val
  have hx:Function.Injective x:=by
    intro z w hzw
    exact Subtype.ext (Subtype.ext hzw)
  have hsing (i:ι):=(sizei _ _).mp i.val.property
  obtain ⟨E,n,ha,hb,hc,hd,hE,hn⟩ := nopab x a b c d R B (t 0)
    (fun i => t i.succ) h₀ h (fun i => i.property)
    (fun i => by simpa only [sqpaz,map_add,map_mul,map_pow,eval_X] using (hsing i).2.1)
    (fun i => by simpa only [sqpao,map_add,map_mul,map_pow,eval_X] using (hsing i).2.2)
    (fun i => by simpa only [squar,map_add,map_mul,map_pow,eval_X] using (hsing i).1)
  have hcount:=dicrp x hx (squar a b c d) k R hk hR hf hlead
    hpartial hcop (fun i => (hsing i).1) (fun i => (hsing i).2.2)
  refine ⟨E,n,inFsq E ha hb hc hd,hE,?_⟩
  have hecard:Fintype.card {z:zeroLocus L (singularIdeal (squar a b c d)) // eval z.val d≠0} =
      Fintype.card ι:=Fintype.card_congr (Equiv.refl _)
  rw [hecard]
  calc
    _ ≤ 8*n+8*finrank L (filtered (point x) R):=Nat.add_le_add_left hcount _
    _=8*(n+finrank L (filtered (point x) R)):=by omega
    _ ≤ _:=Nat.mul_le_mul_left 8 hn
end PermanentBorder.CurveFamily
namespace PermanentBorder.CurveFamily
open MvPolynomial Module LowPlane PlaneHilbert FrobeniusPlane
open scoped Classical
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L] [CharP L 2]
lemma halfi {a b c d:Plane L} {k:ℕ} (hk:4 ≤ k)
    (hf:(squar a b c d).totalDegree ≤ k)
    (hs:Squarefree (homogeneousComponent k (squar a b c d))) :
    Module.Finite L (Plane L ⧸ halfI a b c d):=by
  have hrep:∃ r, k=2*r∨k=2*r+1 := ⟨k/2,by omega⟩
  obtain ⟨r,h|h⟩ := hrep
  · subst k
    exact (haevf (by omega) hf hs).1
  · subst k
    exact (haodf (by omega) hf hs).1
lemma orevc (r:ℕ) :
    2*(Fintype.card (Index r)+∑ i:Fin 3, Fintype.card (Index (![r,r,r-1] i))) =
      (2*r)*(2*r+1):=by
  have h:=eveco r
  simp only [LowPlane.carin,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h ⊢
  omega
lemma orodc (r:ℕ) :
    2*(Fintype.card (Index (r+1))+∑ _i:Fin 3, Fintype.card (Index (r))) =
      (2*r+1)*(2*r+2):=by
  have h:=oddco r
  simp only [LowPlane.carin,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero] at h ⊢
  omega
variable [CharP K 2] [PerfectRing K 2] [Infinite K] [IsAlgClosed L]
theorem hacup {a b c d:Plane L} {k:ℕ}
    (hk:4 ≤ k) (hf:(squar a b c d).totalDegree ≤ k)
    (hs:Squarefree (homogeneousComponent k (squar a b c d)))
    (hlead:homogeneousComponent k (squar a b c d) ≠ 0)
    (hpartial:pderiv 1 (homogeneousComponent k (squar a b c d)) ≠ 0)
    (hcop:IsRelPrime (homogeneousComponent k (squar a b c d))
      (pderiv 1 (homogeneousComponent k (squar a b c d))))
    (H:Plane K) (hH:H.IsHomogeneous k)
    (he:homogeneousComponent k (squar a b c d)=H.map (algebraMap K L))
    [Fintype (zeroLocus L (singularIdeal (squar a b c d)))] :
    ∃ (E:IntermediateField K L) (n:ℕ), InField E (squar a b c d) ∧
      Algebra.trdeg K E ≤ (n:Cardinal) ∧
      18*n+5*finrank L (Plane L ⧸ halfI a b c d) +
        Fintype.card {x:zeroLocus L (singularIdeal (squar a b c d)) // eval x.val d≠0} ≤
          9*(k*(k+1)):=by
  have hrep:∃ r, k=2*r∨k=2*r+1 := ⟨k/2,by omega⟩
  obtain ⟨r,h|h⟩ := hrep
  · subst k
    obtain ⟨t,ht⟩ := fihaf (by omega) hf H hH he
    obtain ⟨E,nw,ha,hb,hc,hd,hE,hw⟩ := wipab (by omega) hf hs t ht
    obtain ⟨F,nn,hfF,hF,hn⟩ := orpab (R:=r) (by omega) (by omega) hf hlead hpartial hcop
      ![r,r,r-1] t (ht 0) (by intro _i; fin_cases _i; exact ht 1; exact ht 2; exact ht 3)
    have hcount:=orevc r
    by_cases hmin:nw≤nn
    · exact ⟨E,nw,inFsq E ha hb hc hd,hE,by omega⟩
    · exact ⟨F,nn,hfF,hF,by omega⟩
  · subst k
    obtain ⟨t,ht⟩ := fihaf0 (by omega) hf H hH he
    obtain ⟨E,nw,ha,hb,hc,hd,hE,hw⟩ := wipab0 (by omega) hf hs t ht
    obtain ⟨F,nn,hfF,hF,hn⟩ := orpab (R:=r+1) (by omega) (by omega) hf hlead hpartial hcop
      (fun _:Fin 3 => r) t (ht 0) (by intro _i; fin_cases _i; exact ht 1; exact ht 2; exact ht 3)
    have hcount:=orodc r
    by_cases hmin:nw≤nn
    · exact ⟨E,nw,inFsq E ha hb hc hd,hE,by
        have hsimp:2*r+1+1=2*r+2:=by omega
        rw [hsimp]
        omega⟩
    · exact ⟨F,nn,hfF,hF,by
        have hsimp:2*r+1+1=2*r+2:=by omega
        rw [hsimp]
        omega⟩
end PermanentBorder.CurveFamily
end OAI
end
section
namespace OAI
namespace PermanentBorder.SpectralPlane
open Polynomial MvPolynomial Matrix
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
noncomputable def slope (θ:ι→K) : Matrix ι ι (MvPolynomial (Fin 2) K) :=
  Matrix.diagonal (fun i => BinaryLeading.linear (θ i))
noncomputable def matrix (θ:ι→K) (A:Matrix ι ι K) : Matrix ι ι (MvPolynomial (Fin 2) K) :=
  slope θ+A.map MvPolynomial.C
noncomputable def equation (θ:ι→K) (A:Matrix ι ι K) : MvPolynomial (Fin 2) K :=
  (matrix θ A).det
lemma scale_C (c:K) : PlaneScaling.scale (MvPolynomial.C c:MvPolynomial (Fin 2) K) =
    Polynomial.C (MvPolynomial.C c):=by
  simp only [PlaneScaling.scale,MvPolynomial.aeval_C]
  rfl
lemma scali (t:K) : PlaneScaling.scale (BinaryLeading.linear t) =
    Polynomial.C (BinaryLeading.linear t)*Polynomial.X:=by
  simp [PlaneScaling.scale,BinaryLeading.linear]
  ring
omit [Fintype ι] in
lemma scama (θ:ι→K) (A:Matrix ι ι K) :
    (matrix θ A).map PlaneScaling.scale =
      (Polynomial.X:(MvPolynomial (Fin 2) K)[X]) • (slope θ).map Polynomial.C +
        (A.map MvPolynomial.C).map Polynomial.C:=by
  apply Matrix.ext
  intro i j
  by_cases h:i=j
  · subst j
    simp only [Matrix.map_apply,matrix,slope,Matrix.add_apply,
      Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,map_add,scali,scale_C]
    change Polynomial.C (BinaryLeading.linear (θ i))*Polynomial.X +
      Polynomial.C (MvPolynomial.C (A i i)) =
      Polynomial.X*Polynomial.C (BinaryLeading.linear (θ i)) +
        Polynomial.C (MvPolynomial.C (A i i))
    rw [mul_comm (Polynomial.C _) Polynomial.X]
  · simp only [Matrix.map_apply,matrix,slope,Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h,Matrix.smul_apply,smul_eq_mul,map_zero,zero_add,mul_zero]
    exact scale_C _
lemma toteq (θ:ι→K) (A:Matrix ι ι K) :
    (equation θ A).totalDegree ≤ Fintype.card ι:=by
  apply PlaneScaling.deleo
  have hmap:=RingHom.map_det PlaneScaling.scale.toRingHom (matrix θ A)
  change PlaneScaling.scale (equation θ A)=((matrix θ A).map PlaneScaling.scale).det at hmap
  rw [hmap,scama]
  exact Polynomial.natDegree_det_X_add_C_le _ _
lemma leaeq (θ:ι→K) (A:Matrix ι ι K) :
    homogeneousComponent (Fintype.card ι) (equation θ A) = ∏ i, BinaryLeading.linear (θ i):=by
  have hmap:=RingHom.map_det PlaneScaling.scale.toRingHom (matrix θ A)
  change PlaneScaling.scale (equation θ A)=((matrix θ A).map PlaneScaling.scale).det at hmap
  rw [← PlaneScaling.coesc0,hmap,scama,Polynomial.coeff_det_X_add_C_card]
  exact Matrix.det_diagonal
lemma tocha (θ:ι→K) (A:Matrix ι ι K) :
    PlaneBivariate.toBiv K (equation θ A) =
      (-((Polynomial.X:K[X]) • (Matrix.diagonal θ).map Polynomial.C +
        A.map Polynomial.C)).charpoly:=by
  have hmap:=RingHom.map_det (PlaneBivariate.toBiv K).toRingHom (matrix θ A)
  change PlaneBivariate.toBiv K (equation θ A) =
    ((matrix θ A).map (PlaneBivariate.toBiv K)).det at hmap
  rw [hmap,Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h:i=j
  · subst j
    simp [matrix,slope,BinaryLeading.linear,Matrix.charmatrix]
    ring
  · simp [matrix,slope,BinaryLeading.linear,Matrix.charmatrix,h]
omit [DecidableEq ι] in
lemma homle (θ:ι→K) :
    (∏ i, BinaryLeading.linear (θ i)).IsHomogeneous (Fintype.card ι):=by
  classical
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => BinaryLeading.linear (θ i))
      (fun _:ι => 1) (fun i _ => (isHomogeneous_X K 1).add
        ((isHomogeneous_X K 0).C_mul (θ i)))
omit [DecidableEq ι] in
lemma maple {L:Type*} [Field L] [Algebra K L] (θ:ι→K) :
    (∏ i, BinaryLeading.linear (θ i)).map (algebraMap K L) =
      ∏ i, BinaryLeading.linear (algebraMap K L (θ i)):=by
  simp [BinaryLeading.linear]
end PermanentBorder.SpectralPlane
namespace PermanentBorder.SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers SpectralPlane FrobeniusPlane CurveFamily
open scoped Classical
universe u
variable {K L:Type u} [Field K] [Field L] [Algebra K L]
lemma culeo (E:IntermediateField K L) (f:Plane L)
    (hf:CurveFamily.InField E f) :
    curve (K:=K) (PlaneBivariate.toBiv L f) ≤ E:=by
  obtain ⟨f₀,hf₀⟩ := CurveFamily.inFli E hf
  have hb:Bivariate.InField E (PlaneBivariate.toBiv L f):=by
    apply (Bivariate.inifl E _).mpr
    refine ⟨PlaneBivariate.toBiv E f₀,?_⟩
    rw [← hf₀]
    change (PlaneBivariate.toBiv E f₀).map (Polynomial.mapRingHom (algebraMap E L)) =
      PlaneBivariate.toBiv L (MvPolynomial.map (algebraMap E L) f₀)
    exact (PlaneBivariate.map_to E f₀).symm
  apply IntermediateField.adjoin_le_iff.mpr
  rintro c ⟨⟨i,j⟩,rfl⟩
  exact hb i j
lemma toped {k:ℕ} (θ:Fin (k+1)→L)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) :
    PlaneBivariate.toBiv L (SpectralPlane.equation θ A) =
      (penci (penci0 θ A)).det:=by
  rw [SpectralPlane.tocha,Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij:i=j <;> simp [Matrix.charmatrix,penci,penci0,Matrix.scalar_apply,hij]
  ring
variable [CharP K 2] [CharP L 2] [PerfectRing K 2] [Infinite K] [IsAlgClosed L]
theorem spefb {k:ℕ} (hk:4 ≤ k+1)
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ)
    (A:Matrix (Fin (k+1)) (Fin (k+1)) L) (T:ℕ)
    (hT:(T:ℕ∞) ≤ norma0 (fun i => algebraMap K L (θ i)) A) :
    ∃ n:ℕ, Algebra.trdeg K (curve (K:=K)
      (penci (penci0 (fun i => algebraMap K L (θ i)) A)).det) ≤ (n:Cardinal) ∧
      18*n+T ≤ 9*((k+1)*(k+2)):=by
  let θL:Fin (k+1)→L:=fun i => algebraMap K L (θ i)
  have hθL:Function.Injective θL:=(algebraMap K L).injective.comp hθ
  let f:=SpectralPlane.equation θL A
  obtain ⟨a,b,c,d,he⟩ := exisq f
  have hdeg:(squar a b c d).totalDegree ≤ k+1:=by
    rw [← he]
    simpa only [f,Fintype.card_fin] using SpectralPlane.toteq θL A
  have hlead:homogeneousComponent (k+1) (squar a b c d) =
      ∏ i, BinaryLeading.linear (θL i):=by
    rw [← he]
    simpa only [f,Fintype.card_fin] using SpectralPlane.leaeq θL A
  have hsf:=BinaryLeading.squpr θL hθL
  have hnz:=BinaryLeading.prono θL
  have hpz:=BinaryLeading.prpan θL hθL
  have hcop:=BinaryLeading.prpac θL hθL
  have hs' : Squarefree (homogeneousComponent (k+1) (squar a b c d)):=hlead.symm ▸ hsf
  have hn' : homogeneousComponent (k+1) (squar a b c d) ≠ 0:=hlead.symm ▸ hnz
  have hp' : pderiv 1 (homogeneousComponent (k+1) (squar a b c d)) ≠ 0:=hlead.symm ▸ hpz
  have hc' : IsRelPrime (homogeneousComponent (k+1) (squar a b c d))
      (pderiv 1 (homogeneousComponent (k+1) (squar a b c d))):=hlead.symm ▸ hcop
  let:=CurveFamily.sinfi (squar a b c d) (by omega) hdeg hn' hp' hc'
  let:=CurveFamily.finze (singularIdeal (squar a b c d))
  let:=Fintype.ofFinite (zeroLocus L (singularIdeal (squar a b c d)))
  let:=CurveFamily.halfi hk hdeg hs'
  obtain ⟨E,n,hE,htr,hnum⟩ := CurveFamily.hacup hk hdeg hs' hn' hp' hc'
    (∏ i, BinaryLeading.linear (θ i)) (by simpa only [Fintype.card_fin] using SpectralPlane.homle θ)
    (hlead.trans (SpectralPlane.maple θ).symm)
  have hmon:(PlaneBivariate.toBiv L (squar a b c d)).Monic:=by
    rw [← he,SpectralPlane.tocha]
    exact Matrix.charpoly_monic _
  have hsep:((PlaneBivariate.toBiv L (squar a b c d)).map
      (algebraMap L[X] (FractionRing L[X]))).Separable:=by
    rw [← he,SpectralPlane.tocha]
    exact PencilSeparability.dislp θL hθL A
  have hnorm:=Conductor.nolel1 a b c d hmon hsep
  have hnorm' : norma0 θL A ≤
      (5*Module.finrank L (Plane L ⧸ halfI a b c d) +
        Fintype.card {x:zeroLocus L (singularIdeal (squar a b c d)) // eval x.val d≠0} : ℕ):=by
    let D (p:L[X][X]) (hp:p.Monic) : ℕ∞ :=
      let R:=integralClosure L[X] (AdjoinRoot (p.map (algebraMap L[X] (FractionRing L[X]))))
      Module.length L (R ⧸ LinearMap.range
        (norma (Q:=FractionRing L[X]) p hp).toLinearMap)
    have hD (p q:L[X][X]) (hp:p.Monic) (hq:q.Monic) (heq:p=q) :
        D p hp=D q hq:=by subst q; rfl
    have hp:PlaneBivariate.toBiv L (squar a b c d) =
        (-penci0 θL A).charpoly:=by rw [← he,SpectralPlane.tocha]; rfl
    change D _ hmon ≤ _ at hnorm
    change D _ (Matrix.charpoly_monic _) ≤ _
    rw [← hD _ _ hmon (Matrix.charpoly_monic _) hp]
    exact hnorm
  have hTN:T ≤ 5*Module.finrank L (Plane L ⧸ halfI a b c d) +
      Fintype.card {x:zeroLocus L (singularIdeal (squar a b c d)) // eval x.val d≠0} := by
    exact_mod_cast hT.trans hnorm'
  simp only [Nat.add_assoc,Nat.reduceAdd] at hnum
  refine ⟨n,?_,by omega⟩
  have hfE:CurveFamily.InField E f:=he.symm ▸ hE
  have hle:=culeo E f hfE
  rw [toped] at hle
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)).trans htr
end PermanentBorder.SpectralDimension
namespace PermanentBorder.SpectralDimension
open MvPolynomial Polynomial Matrix
open Conductor AdjugateAlgebra DeterminantFibers
universe u
lemma efmab {k n T:ℕ} (h:18*n+T ≤ 9*((k+1)*(k+2))) :
    n+(k+1).choose 2 ≤ (k+1)^2-T/18:=by
  have hc:2*((k+1).choose 2)=(k+1)*k:=by
    have heven:2 ∣ (k+1)*k:=by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_div_cancel' heven]
  have hdiv:=Nat.div_mul_le_self T 18
  have hsum:n+(k+1).choose 2+T/18 ≤ (k+1)^2:=by nlinarith
  omega
theorem crdie {K:Type u} [Field K] [Infinite K]
    [CharP K 2] [PerfectRing K 2] {k q:ℕ} (hk:4 ≤ k+1) (hq:3*q ≤ k)
    (θ:Fin (k+1)→K) (hθ:Function.Injective θ) :
    ringKrullDim (MvPolynomial (Fin (k+1) × Fin (k+1)) K ⧸ gradientIdeal K θ q) ≤
      (((k+1)^2-(q+2).choose 2/18:ℕ) : WithBot ℕ∞):=by
  classical
  apply AlgebraicDimension.krleo0 (K:=K)
  intro L _ _ f
  let Ω:=AlgebraicClosure L
  let:CharP Ω 2:=charP_of_injective_algebraMap (algebraMap K Ω).injective 2
  let ι:L →ₐ[K] Ω:=IsScalarTower.toAlgHom K L Ω
  let f' := ι.comp f
  let g:=f'.comp (Ideal.Quotient.mkₐ K (gradientIdeal K θ q))
  let A:Matrix (Fin (k+1)) (Fin (k+1)) Ω:=fun a b => g (MvPolynomial.X (a,b))
  have hc:=fipoc θ f'
  have hθΩ:Function.Injective (fun i => algebraMap K Ω (θ i)) :=
    (algebraMap K Ω).injective.comp hθ
  have hd:((q+2).choose 2:ℕ∞) ≤
      norma0 (fun i => algebraMap K Ω (θ i)) A :=
    Selector.grfon hq _ hθΩ A hc
  obtain ⟨n,hn,hnum⟩ := spefb hk θ hθ A ((q+2).choose 2) hd
  obtain ⟨F,hF,hAF⟩ := mafib θ hθ A (by omega) n hn
  have hg:g.range ≤ F.toSubalgebra:=by
    apply DeterminantFiberScheme.raleo
    rintro ⟨i,j⟩
    exact hAF i j
  let h:f.range →ₐ[K] Ω:=ι.comp f.range.val
  have hmem:∀ z, h z ∈ F.toSubalgebra:=by
    rintro ⟨z,x,hx⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply hg
    exact ⟨p, congrArg ι hx⟩
  let hFmap:=h.codRestrict F.toSubalgebra hmem
  have hinj:Function.Injective hFmap:=by
    intro x y heq
    apply Subtype.ext
    exact (FaithfulSMul.algebraMap_injective L Ω) (congrArg Subtype.val heq)
  refine ((trdeg_le_of_injective hFmap hinj).trans hF).trans ?_
  exact_mod_cast efmab hnum
end PermanentBorder.SpectralDimension
namespace PermanentBorder.EffectiveParameters
open PermanentBorder.Parameters
def secti0 (k:ℕ) : ℕ:=(selec9 k+2).choose 2 / 18
lemma secbo {k:ℕ} (hk:128 ≤ k) :
    2 ≤ secti0 k∧secti0 k ≤ k^2 ∧
      (k:ℝ)^2 / 330 ≤ ((secti0 k-1:ℕ) : ℝ):=by
  let q:=selec9 k
  let T:=(q+2).choose 2
  let d:=secti0 k
  have hq:3*q ≤ k-1∧k ≤ 3*(q+1):=by
    dsimp [q,selec9]
    omega
  have hq40:40 ≤ q:=by omega
  have hT:2*T=(q+2)*(q+1):=by
    dsimp [T]
    have heven:2 ∣ (q+2)*(q+1):=by
      simpa [Nat.add_assoc,mul_comm] using (Nat.even_mul_succ_self (q+1)).two_dvd
    rw [Nat.choose_two_right,show q+2-1=q+1 by omega,Nat.mul_div_cancel' heven]
  have hTlarge:36 ≤ T:=by nlinarith
  have hd2:2 ≤ d:=by dsimp [d,secti0]; change 2 ≤ T/18; omega
  have hTd:T < 18*(d+1):=by dsimp [T,d,secti0,q]; omega
  have hdT:d ≤ T:=by dsimp [T,d,secti0,q]; omega
  have hTk:T ≤ k^2:=by
    have hh:=Nat.mul_le_mul (show q+2≤k by omega) (show q+1≤k by omega)
    nlinarith
  have hdR:((d-1:ℕ) : ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hTkR:(k:ℝ) ≤ 3*((q:ℝ)+1):=by exact_mod_cast hq.2
  have hTdR:(T:ℝ) ≤ 18*((d:ℝ)+1):=by exact_mod_cast Nat.le_of_lt hTd
  have hTR:2*(T:ℝ)=((q:ℝ)+2)*((q:ℝ)+1):=by exact_mod_cast hT
  have hkR:(128:ℝ) ≤ k:=by exact_mod_cast hk
  have hTlower:(k:ℝ)*((k:ℝ)+3) ≤ 18*T:=by
    have hm:=mul_le_mul hTkR (by linarith:(k:ℝ)+3 ≤ 3*((q:ℝ)+2))
      (by positivity:(0:ℝ) ≤ (k:ℝ)+3) (by positivity:(0:ℝ) ≤ 3*((q:ℝ)+1))
    nlinarith
  refine ⟨hd2,hdT.trans hTk,?_⟩
  change (k:ℝ)^2/330 ≤ ((d-1:ℕ) : ℝ)
  rw [hdR]
  have hk2:(16384:ℝ) ≤ (k:ℝ)^2:=by nlinarith
  nlinarith
end PermanentBorder.EffectiveParameters
namespace PermanentBorder
open Parameters EffectiveParameters SpectralDimension MvPolynomial
theorem exefc {K:Type} [Field K] [Infinite K]
    [CharP K 2] [PerfectRing K 2] {d:ℕ} (hd:128 ≤ d) :
    ∃ θ:Fin d→K,
      ringKrullDim (MvPolynomial (Variables d) K ⧸
        Ideal.span (Set.range (fun i => pderiv i
          (Selector.diago
            (Matrix.of fun a b => (X (a,b) : MvPolynomial (Variables d) K))
            (fun i => C (θ i)) (selec9 d))))) ≤
        ((d^2-secti0 d:ℕ) : WithBot ℕ∞):=by
  classical
  cases d with
  | zero => omega
  | succ k =>
    let θ:Fin (k+1)→K:=fun i => Infinite.natEmbedding K i.val
    have hθ:Function.Injective θ:=by
      intro i j hij
      exact Fin.ext ((Infinite.natEmbedding K).injective hij)
    have hq:3*selec9 (k+1) ≤ k:=by dsimp [selec9]; omega
    exact ⟨θ,crdie (by omega) hq θ hθ⟩
end PermanentBorder
end OAI
end
section
namespace PrivateGCT026
open MvPolynomial Filter
open scoped BigOperators Topology
noncomputable def donorPerm (m:ℕ) : MvPolynomial (Fin m × Fin m) ℂ :=
  ∑ τ:Equiv.Perm (Fin m), ∏ i:Fin m, X (i,τ i)
theorem perm_agrees (m:ℕ) : donorPerm m=PEqualNP.Gct.permPoly ℂ m:=by
  let M:=Matrix.mvPolynomialX (Fin m) (Fin m) ℂ
  calc
    donorPerm m=(M.transpose).permanent:=by simp [donorPerm,Matrix.permanent,M]
    _=M.permanent:=Matrix.permanent_transpose _
    _=PEqualNP.Gct.permPoly ℂ m:=rfl
end PrivateGCT026
end
section
theorem gct026_weak_section (m k r d n:Nat)
    (hm:m ≤ 12*k) (hr:k ≤ 4*(r-1))
    (hd:k^2 ≤ 330*(d-1)) (h24:(r-1)*(d-1) ≤ 11*n) :
    m^3 ≤ 25090560*n:=by
  have hr' := hr
  have h:=Nat.mul_le_mul hd hr'
  have hk3:k^3 ≤ 1320*((r-1)*(d-1)):=by
    calc
      k^3=k^2*k:=by rw [Nat.pow_succ]
      _ ≤ (330*(d-1))*(4*(r-1)):=h
      _=1320*((r-1)*(d-1)):=by
        change _=(330*4)*_; ac_rfl
  calc
    m^3 ≤ (12*k)^3:=Nat.pow_le_pow_left hm 3
    _=1728*k^3:=by rw [Nat.mul_pow]
    _ ≤ 1728*(1320*((r-1)*(d-1))):=Nat.mul_le_mul_left _ hk3
    _ ≤ 1728*(1320*(11*n)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
    _=25090560*n:=by simp [← Nat.mul_assoc]
theorem gct026_source_scale (m:Nat) (hm:1408 ≤ m) :
    128 ≤ m/11∧m ≤ 12*(m/11)∧11*(m/11) ≤ m:=by omega
end
section
theorem weakSelectorParameters (m:Nat) (hm:1408 ≤ m) :
    let k:=m / 11
    let q:=(k - 1) / 3
    let r:=k - 2*q
    128 ≤ k∧0 < k∧q ≤ k∧11*k-2*q ≤ m∧2 ≤ r∧k ≤ 4*(r-1):=by
  dsimp
  omega
theorem weakSectionCriticalBudget (k d:Nat) (hd:2 ≤ d) (hdk:d ≤ k^2) :
    k^2 - d+(d - 1) < k^2:=by omega
end
section
open MvPolynomial
open scoped BigOperators
section
variable {R σ τ υ:Type*} [CommSemiring R] [Fintype τ]
private theorem sumDegreeOne (s:Finset τ) (f:τ→MvPolynomial υ R)
    (h:∀ j, (f j).totalDegree ≤ 1) : (∑ j ∈ s, f j).totalDegree ≤ 1:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (h a) ih)
theorem composeWeakProjection
    (b:σ→R) (B:σ→τ→R) (g:τ→MvPolynomial υ R)
    (hg:∀ j, (g j).totalDegree ≤ 1)
    (P:MvPolynomial σ R) (F:MvPolynomial τ R) (c:R)
    (h:bind₁ (fun i => C (b i) + ∑ j, C (B i j)*X j) P=C c*F) :
    let f:σ→MvPolynomial υ R:=fun i => C (b i) + ∑ j, C (B i j)*g j
    (∀ i, (f i).totalDegree ≤ 1)∧bind₁ f P=C c*bind₁ g F:=by
  dsimp only
  constructor
  · intro i
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [totalDegree_C]
    · apply sumDegreeOne
      intro j
      exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hg j)
  · have hp:=congrArg (bind₁ g) h
    simpa only [bind₁_bind₁, map_mul, map_add, map_sum, bind₁_X_right, bind₁_C_right] using hp
end
end
section
open MvPolynomial
namespace PrivateGCT025
theorem gradientOnlyOrigin (d r:ℕ) (G:MvPolynomial (Fin d) ℂ)
    (hom:G.IsHomogeneous r) (hr:r ≠ 0)
    (smooth:∀ x:Fin d→ℂ, eval x G=0 →
      (∀ i, eval x (pderiv i G)=0)→x=0) :
    ∀ x:Fin d→ℂ, (∀ i, eval x (pderiv i G)=0)→x=0:=by
  intro x hx
  apply smooth x _ hx
  have h:=congrArg (eval x) hom.sum_X_mul_pderiv
  have he:eval x (r • G)=0:=by
    simpa only [map_sum, map_mul, eval_X, hx, mul_zero,
      Finset.sum_const_zero] using h.symm
  rw [map_nsmul, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hr)
end PrivateGCT025
end
section
theorem weakSection_officialPermanent (m:ℕ) :
    OAI.PermanentBorder.perma m=PEqualNP.Gct.permPoly ℂ m:=by
  change PrivateGCT026.donorPerm m=PEqualNP.Gct.permPoly ℂ m
  exact PrivateGCT026.perm_agrees m
end
section
open MvPolynomial
namespace PrivateGCT026Weak
def WeakSectionAt (m:ℕ) : Prop :=
  ∃ (r d:ℕ) (G:MvPolynomial (Fin d) ℂ)
    (g:Fin m × Fin m→MvPolynomial (Fin d) ℂ),
    2 ≤ d∧2 ≤ r∧m / 11 ≤ 4*(r - 1) ∧
    (m / 11)^2 ≤ 330*(d - 1)∧G.IsHomogeneous r ∧
    (∀ x:Fin d→ℂ, (∀ i, eval x (pderiv i G)=0)→x=0) ∧
    (∀ i, (g i).totalDegree ≤ 1) ∧
    bind₁ g (PEqualNP.Gct.permPoly ℂ m)=G
theorem weakSection_to_exact026
    (hweak:∀ m:ℕ, 1408 ≤ m→WeakSectionAt m) :
    ∃ (c m0:ℕ), 0 < c ∧ ∀ m n:ℕ, m0 ≤ m →
      PEqualNP.Gct.HasBorderDetExpression (PEqualNP.Gct.permPoly ℂ m) n →
        m^3 ≤ c*n:=by
  refine ⟨25090560, 1408, by decide, ?_⟩
  intro m n hm h
  obtain ⟨r,d,G,g,hd,hr,hrb,hdb,hhom,hsmooth,hdeg,hproj⟩ := hweak m hm
  have hG:=PEqualNP.Gct.L023 _ _ _ g n hdeg h
  rw [hproj] at hG
  exact gct026_weak_section m (m / 11) r d n (gct026_source_scale m hm).2.1
    hrb hdb (PEqualNP.Gct.L024 d r n G hd hr hhom hsmooth hG)
end PrivateGCT026Weak
end
section
open MvPolynomial
open OAI.PermanentBorder
namespace PrivateGCT026Weak
set_option maxHeartbeats 2000000 in
theorem weakSectionAt_of_donor (m:ℕ) (hm:1408 ≤ m) : WeakSectionAt m:=by
  classical
  let k:=m / 11
  let q:=(k - 1) / 3
  let r:=k - 2*q
  let d:=EffectiveParameters.secti0 k
  have ⟨hk,hk0,hq,hmq,hr,hrb⟩ := weakSelectorParameters m hm
  have ⟨hd,hdk,hdR⟩ := EffectiveParameters.secbo hk
  have hdb:k^2 ≤ 330*(d-1):=by
    have hc:(0:ℝ) < 330:=by norm_num
    have ht:(k:ℝ)^2 ≤ ((d-1:ℕ) : ℝ)*330:=(div_le_iff₀ hc).mp hdR
    rw [mul_comm] at ht
    exact_mod_cast ht
  let K:=AlgebraicClosure (ZMod 2)
  obtain ⟨theta, hdim⟩ := exefc (K:=K) (d:=k) hk
  let F:=Selector.integ k q
  have hdim' : ringKrullDim (MvPolynomial (Variables k) K ⧸
      Ideal.span (Set.range (fun i => pderiv i
        (map (eval₂Hom (Int.castRingHom K) theta) F)))) ≤
        ((k^2-d:ℕ) : WithBot ℕ∞):=by
    rw [show map (eval₂Hom (Int.castRingHom K) theta) F =
      Selector.diago
        (Matrix.of fun a b => (X (a,b) : MvPolynomial (Variables k) K))
        (fun i => C (theta i)) q from
      Selector.intsp k q theta]
    exact hdim
  have hcard:Fintype.card (Variables k)=k^2:=by simp [Variables,pow_two]
  have hk2:0 < k^2:=Nat.pow_pos hk0
  have hv:Fintype.card (Variables k)=(k^2-1)+1:=by omega
  have hbudget:=weakSectionCriticalBudget k d hd hdk
  have hFne:=SliceParameters.noofg
    (map (eval₂Hom (Int.castRingHom K) theta) F) (k^2-d) hdim'
    (by rw [hcard]; omega)
  obtain ⟨t,H,hs⟩ := SliceParameters.excos hv F
    (Selector.intho0 k q) theta hFne hdim'
    (by omega:k^2-d+(d-1) < (k^2-1)+1)
  let D:=d-1+1
  have hD:D=d:=by dsimp [D]; omega
  let G:MvPolynomial (Fin D) ℂ :=
    SliceParameters.linea H (coefficientPolynomial k q t)
  have hs' : G ≠ 0∧G.IsHomogeneous r ∧
      (∀ y:Fin D→ℂ, eval y G=0 →
        (∀ j, eval y (pderiv j G)=0)→y=0):=by
    simpa only [G,F,Selector.intco,r] using hs
  obtain ⟨b,B,hproj⟩ := exists_selector_affine_projection k q m hq hmq t
  let g:Variables k→MvPolynomial (Fin D) ℂ:=fun i =>
    C 0 + ∑ j, C (H (i,j))*X j
  have hg:∀ i, (g i).totalDegree ≤ 1:=by
    intro i
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have hbind:bind₁ g (coefficientPolynomial k q t)=G:=by
    unfold G
    rw [SliceParameters.linearSection_eq_affineSubstitution]
    rfl
  have hproj' : bind₁ (fun i => C (b i) + ∑ j, C (B i j)*X j)
      (PEqualNP.Gct.permPoly ℂ m) =
        C (selec8 k q)*coefficientPolynomial k q t:=by
    rw [← weakSection_officialPermanent]
    simpa only [smul_eq_C_mul, affineSubstitution, bind₁] using hproj
  have hcomp:=composeWeakProjection b B g hg _ _ _ hproj'
  rcases hcomp with ⟨hdeg, he⟩
  rw [hbind] at he
  let S:=C (selec8 k q)*G
  have hr0:r ≠ 0:=by omega
  have hp:=PrivateGCT025.gradientOnlyOrigin D r G hs'.2.1 hr0 hs'.2.2
  have hS:∀ x:Fin D→ℂ, (∀ i, eval x (pderiv i S)=0)→x=0:=by
    intro x hx
    apply hp x
    intro i
    have hi:=hx i
    simp only [S,pderiv_C_mul,map_mul,eval_C] at hi
    exact (mul_eq_zero.mp hi).resolve_left (selectorScalar_ne_zero k q)
  exact ⟨r,D,S,_,by simpa [hD] using hd,hr,hrb,by simpa [hD] using hdb,
    hs'.2.1.C_mul _,hS,hdeg,he⟩
end PrivateGCT026Weak
end
end PEqualNP.Outside.L_gct_026_aux

theorem PEqualNP.Outside.L_gct_026:∃ (c m0:ℕ), 0 < c ∧ ∀ m n:ℕ, m0 ≤ m→PEqualNP.Gct.HasBorderDetExpression (PEqualNP.Gct.permPoly ℂ m) n→m^3 ≤ c*n :=
  PEqualNP.Outside.L_gct_026_aux.PrivateGCT026Weak.weakSection_to_exact026
    PEqualNP.Outside.L_gct_026_aux.PrivateGCT026Weak.weakSectionAt_of_donor
