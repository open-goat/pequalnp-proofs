import Mathlib
import PEqualNP.Defs

/-!
L-clb-852: extract bounded spread cores from the accepted clique family,
test each core on rainbow colourings, and compress by sunflower replacement.

The span reduction and sampling lemmas come from the checked L-clb-853.
The sunflower and recolouring lemmas come from L-lib-3458 through L-lib-3465.
The proof below specializes the partite reduction to one core with injective
trial placements and tracks a polynomial loss per sunflower replacement.
-/

namespace PEqualNP.Outside.L_clb_852.Span

def close {n : ℕ} (S : Finset (Fin n)) (x : Fin n) (d : ℕ) : Prop :=
  x.val + 1 ≤ d ∨ ∃ a ∈ S, a < x ∧ x.val ≤ a.val + d

def clears {n : ℕ} : ℕ → ℕ → Finset (Fin n) → Prop
  | 0, _, S => S = ∅
  | m + 1, f, S => ∃ x ∈ S, close S x (2 ^ f) ∧ clears m (f + 1) (S.erase x)

theorem near_erase {n d : ℕ} {S : Finset (Fin n)} {x p : Fin n}
    (hx : close S x d) (hp : close S p d) : close (S.erase p) x (d * 2) := by
  rcases hx with hx | ⟨a, ha, hax, hxa⟩
  · exact Or.inl (by omega)
  by_cases h : a = p
  · subst a
    rcases hp with hp | ⟨b, hb, hbp, hpb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨ne_of_lt hbp, hb⟩, lt_trans hbp hax, by omega⟩
  · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hax, by omega⟩

theorem clears_erase {n m f : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hc : clears (m+1) f S) (hp : p ∈ S) (hn : close S p (2^f)) :
    clears m (f+1) (S.erase p) := by
  induction m generalizing f S with
  | zero =>
    obtain ⟨x, _, _, h⟩ := hc
    change S.erase x = ∅ at h
    by_cases he : p = x
    · simpa [he, clears] using h
    · have hh := Finset.mem_erase.mpr ⟨he, hp⟩
      rw [h] at hh
      exact False.elim (Finset.notMem_empty _ hh)
  | succ m ih =>
    obtain ⟨x, hx, hnx, h⟩ := hc
    by_cases he : p = x
    · simpa [he] using h
    · refine ⟨x, Finset.mem_erase.mpr ⟨Ne.symm he, hx⟩, ?_, ?_⟩
      · simpa [pow_succ] using near_erase hnx hn
      · rw [Finset.erase_right_comm]
        apply ih h (Finset.mem_erase.mpr ⟨he, hp⟩)
        simpa [pow_succ] using near_erase hn hnx

theorem position_bound {n m f : ℕ} {S : Finset (Fin n)}
    (hc : clears m f S) (p : Fin n) (hp : p ∈ S) :
    p.val + 1 + 2^f ≤ 2^(f+m) := by
  induction m generalizing S p f with
  | zero =>
    change S = ∅ at hc
    simp [hc] at hp
  | succ m ih =>
    obtain ⟨x, hx, hn, h⟩ := hc
    have hpow : f + (m+1) = f+1+m := by omega
    rw [hpow]
    by_cases he : p = x
    · subst p
      rcases hn with hn | ⟨a, ha, hax, hxa⟩
      · have hle : 2^(f+1) ≤ 2^(f+1+m) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hle
        omega
      · have hi := ih h a (Finset.mem_erase.mpr ⟨ne_of_lt hax, ha⟩)
        rw [pow_succ] at hi
        omega
    · have hi := ih h p (Finset.mem_erase.mpr ⟨he, hp⟩)
      rw [pow_succ] at hi
      omega

def good {n : ℕ} (t : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card ≤ t ∧ clears S.card (t-S.card) S

theorem good_toggle {n t : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) (hc : S.card ≤ t) (hn : close S p 1) :
    good t S ↔ good t (S.erase p) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨p, hp⟩)
  have he : (S.erase p).card = m := by rw [Finset.card_erase_of_mem hp, hm]; omega
  have hf : t-m = (t-S.card)+1 := by omega
  have hn' : close S p (2^(t-S.card)) := by
    have h1 : 0 < 2^(t-S.card) := Nat.two_pow_pos _
    rcases hn with h | ⟨a, ha, hax, hxa⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a, ha, hax, by omega⟩
  simp only [good, he, hf]
  constructor
  · rintro ⟨_, hh⟩
    refine ⟨by omega, ?_⟩
    apply clears_erase (p := p) _ hp hn'
    exact hm ▸ hh
  · rintro ⟨_, hh⟩
    refine ⟨hc, ?_⟩
    rw [hm]
    exact ⟨p, hp, by simpa only [← hm] using hn', by simpa only [← hm] using hh⟩

noncomputable def weight (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (P : Finset (Fin n)) : F := by
  classical
  exact if good t P then (-1)^P.card else 0

noncomputable def kernelVal (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (Z : Finset (Fin n)) : F :=
  ∑ P : Finset (Fin n), if Z ⊆ P then weight F t P else 0

theorem weight_empty (F : Type) [Field F] {n : ℕ} (t : ℕ) :
    weight F t (∅ : Finset (Fin n)) = 1 := by
  simp [weight, good, clears]

theorem last_zero (F : Type) [Field F] {t : ℕ} {Z : Finset (Fin (2^t))}
    {p : Fin (2^t)} (hl : p.val + 1 = 2^t) (hp : p ∈ Z) :
    kernelVal F t Z = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  by_cases hs : Z ⊆ P
  · have hg : ¬ good t P := by
      rintro ⟨hh, h⟩
      have he := position_bound h p (hs hp)
      rw [Nat.sub_add_cancel hh, hl] at he
      have := Nat.two_pow_pos (t - P.card)
      omega
    simp [hs, weight, hg]
  · simp [hs]

theorem local_sum (F : Type) [Field F] {n t : ℕ} {Z : Finset (Fin n)}
    {p : Fin n} (hp : p ∉ Z) (hn : close Z p 1) :
    kernelVal F t Z = ∑ P ∈ (Finset.univ.erase p).powersetCard t,
      if Z ⊆ insert p P then weight F t P else 0 := by
  classical
  let A := (Finset.univ : Finset (Fin n)).erase p
  let term := fun P : Finset (Fin n) => if Z ⊆ P then weight F t P else 0
  have ha : p ∉ A := Finset.notMem_erase _ _
  have hall : Finset.univ = (insert p A).powerset := by simp [A]
  unfold kernelVal
  change ∑ P, term P = _
  rw [hall, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  change _ = ∑ P ∈ A.powersetCard t, _
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  have hpa : P ⊆ A := Finset.mem_powerset.mp hP
  have hnp : p ∉ P := fun h => ha (hpa h)
  have hi : (insert p P).card = P.card+1 := Finset.card_insert_of_notMem hnp
  have hsub : Z ⊆ insert p P ↔ Z ⊆ P := by
    constructor
    · intro h i hi'
      exact (Finset.mem_insert.mp (h hi')).resolve_left (fun hh => hp (hh ▸ hi'))
    · exact fun h => h.trans (Finset.subset_insert _ _)
  by_cases hz : Z ⊆ P
  · have hnear : close (insert p P) p 1 := by
      rcases hn with h | ⟨a, ha', hlt, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem (hz ha'), hlt, hle⟩
    by_cases hlt : P.card < t
    · have he := good_toggle (p := p) (Finset.mem_insert_self p P)
          (show (insert p P).card ≤ t by omega) hnear
      rw [Finset.erase_insert hnp] at he
      by_cases hg : good t P <;> simp [term, hz, hsub, weight, he, hi, pow_succ, Nat.ne_of_lt hlt, hg]
    · have hbad : ¬ good t (insert p P) := fun h => by have := h.1; omega
      by_cases he : P.card = t
      · simp [term, hz, hsub, he, weight, hbad]
      · have hb : ¬ good t P := fun h => by have := h.1; omega
        simp [term, hz, hsub, he, weight, hbad, hb]
  · simp [term, hz, hsub]

def misses {n b : ℕ} (y : Fin n → Finset (Fin b)) (x : Fin n → Fin b) :=
  Finset.univ.filter fun i => x i ∈ y i

theorem full_columns (F : Type) [Field F] {n b t : ℕ}
    (H : Submodule F ((Fin n → Fin b) → F))
    (hH : ∀ y : Fin n → Finset (Fin b), (fun x => kernelVal F t (misses y x)) ∈ H) :
    H = ⊤ := by
  classical
  have hdelta (a : Fin n → Fin b) : (fun x => if x = a then (1:F) else 0) ∈ H := by
    let z : Finset (Fin n) → (Fin n → Fin b) → F := fun Q x =>
      if ∀ i ∉ Q, x i = a i then weight F t Q else 0
    have hz (P : Finset (Fin n)) : z P ∈ H := by
      refine Finset.strongDownwardInductionOn (p := fun Q => z Q ∈ H) (n := n) P ?_ (by simpa using P.card_le_univ)
      intro P ih _
      let y : Fin n → Finset (Fin b) := fun i => if i ∈ P then Finset.univ else Finset.univ.erase (a i)
      have he (x) (Q : Finset (Fin n)) :
          misses y x ⊆ Q ↔ P ⊆ Q ∧ ∀ i ∉ Q, x i = a i := by
        simp only [misses, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, y]
        constructor
        · intro h
          refine ⟨fun i hi => h (by simp [hi]), ?_⟩
          intro i hi
          by_contra hne
          exact hi (h (by split_ifs <;> simp [hne]))
        · rintro ⟨h, h'⟩ i hi
          by_contra hn
          have hp : i ∉ P := fun hh => hn (h hh)
          simp [hp, h' i hn] at hi
      let A := Finset.univ.filter (fun Q : Finset (Fin n) => P ⊆ Q)
      have hsum : ∑ Q ∈ A, z Q ∈ H := by
        convert hH y using 1
        ext x
        simp only [kernelVal, Finset.sum_apply, A, Finset.sum_filter, he, z]
        apply Finset.sum_congr rfl
        intro Q _
        split_ifs <;> tauto
      have hp : P ∈ A := by simp [A]
      rw [← Finset.add_sum_erase A (fun Q => z Q) hp] at hsum
      exact (H.add_mem_iff_left (H.sum_mem (fun Q hQ => ih (by simpa using Q.card_le_univ) (by
        have h := Finset.mem_erase.mp hQ
        exact lt_of_le_of_ne (Finset.mem_filter.mp h.2).2 h.1.symm)))).mp hsum
    have he : (fun x => if x = a then (1:F) else 0) = z ∅ := by
      funext x
      simp [z, weight_empty, funext_iff]
    rw [he]
    exact hz ∅
  apply top_unique
  intro f _
  have hmem := H.sum_mem (t := Finset.univ) (fun a _ => H.smul_mem (f a) (hdelta a))
  convert hmem using 1
  ext x
  simp [Finset.sum_apply, mul_ite]

theorem gate_factors (F : Type) [Field F] {X Y : Type} {s d : ℕ}
    (v : Fin s → (Fin d → F)) (τ : Fin d → F)
    (pos : X → Fin s → Prop) (neg : Y → Fin s → Prop)
    (acc : ∀ x, τ ∈ Submodule.span F (v '' {j | pos x j}))
    (rej : ∀ y, τ ∉ Submodule.span F (v '' {j | neg y j})) :
    ∃ (a : X → Fin s → F) (c : Y → Fin s → F),
      (∀ x y, ∑ j, a x j * c y j = 1) ∧ (∀ x j, a x j ≠ 0 → pos x j) ∧
        (∀ y j, c y j ≠ 0 → ¬ neg y j) := by
  classical
  have hpos (x) : ∃ a : Fin s → F, (∑ j, a j • v j = τ) ∧ ∀ j, a j ≠ 0 → pos x j := by
    let S := Finset.univ.filter (pos x)
    have hm : τ ∈ Submodule.span F (v '' (S : Set (Fin s))) := by simpa [S] using acc x
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hm
    refine ⟨fun j => if j ∈ S then a j else 0, ?_, ?_⟩
    · simpa [ite_smul, ← Finset.sum_filter] using ha
    · intro j hj
      by_contra hn
      exact hj (by simp [S, hn])
  choose a ha hapos using hpos
  have hneg (y) : ∃ f : (Fin d → F) →ₗ[F] F, f τ = 1 ∧ ∀ j, neg y j → f (v j) = 0 := by
    let W := Submodule.span F (v '' {j | neg y j})
    have ht : W.mkQ τ ≠ 0 := fun h => rej y ((Submodule.Quotient.mk_eq_zero W).mp h)
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one F ht
    refine ⟨g.comp W.mkQ, hg, fun j hj => ?_⟩
    have hz : W.mkQ (v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, hj, rfl⟩)
    simp [hz]
  choose f hf hfzero using hneg
  refine ⟨a, fun y j => f y (v j), ?_, hapos, fun y j hn hj => hn (hfzero y j hj)⟩
  intro x y
  have he := congrArg (f y) (ha x)
  simpa [map_sum, hf] using he

def choices {n : ℕ} (t : ℕ) (p : Fin n) :=
  (Finset.univ.erase p).powersetCard t

def residual {n : ℕ} (p : Fin n) (P : Finset (Fin n)) :=
  (insert p P)ᶜ

theorem residual_size {n t : ℕ} (p : Fin n) (P : ↥(choices t p)) :
    (residual p P.val).card = n-(t+1) := by
  have ⟨hs, hc⟩ := Finset.mem_powersetCard.mp P.property
  have hp : p ∉ P.val := fun h => Finset.notMem_erase _ _ (hs h)
  rw [residual, Finset.card_compl, Finset.card_insert_of_notMem hp, hc, Fintype.card_fin]

theorem lift_bound (F : Type) [Field F] {n b t s : ℕ} (hb : 0 < b) (ht : t+1 ≤ n)
    (a : (Fin n → Fin b) → Fin s → F) (c : (Fin n → Finset (Fin b)) → Fin s → F)
    (p : Fin s → Fin n)
    (hsum : ∀ x y, ∑ j, a x j * c y j = 1)
    (hrect : ∀ j,
      (∀ x y, a x j * c y j ≠ 0 → kernelVal F t (misses y x) = 0) ∨
      (∀ x y, a x j * c y j ≠ 0 → p j ∉ misses y x ∧ close (misses y x) (p j) 1)) :
    b^(t+1) ≤ s * (n-1).choose t := by
  classical
  let I := (j : Fin s) × (P : ↥(choices t (p j))) × (↥(residual (p j) P.val) → Fin b)
  let gen : I → (Fin n → Fin b) → F := fun ⟨j, P, u⟩ x =>
    if (fun i : ↥(residual (p j) P.val) => x i) = u then a x j else 0
  let H := Submodule.span F (Set.range gen)
  have hlocal (j) (P : ↥(choices t (p j))) (y : Fin n → Finset (Fin b)) :
      (fun x => (if misses y x ⊆ insert (p j) P.val then weight F t P.val else 0) * a x j) ∈ H := by
    let R := residual (p j) P.val
    let g (u : ↥R → Fin b) : F := if ∀ i : ↥R, u i ∉ y i then weight F t P.val else 0
    have h := H.sum_mem (t := Finset.univ) (fun u _ => H.smul_mem (g u)
        (Submodule.subset_span (Set.mem_range_self (f := gen) ⟨j, P, u⟩)))
    convert h using 1
    ext x
    have he : misses y x ⊆ insert (p j) P.val ↔ ∀ i : ↥R, x i ∉ y i := by
      constructor
      · intro hs i hi
        exact (Finset.mem_compl.mp i.property) (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · intro hs i hi
        by_contra hn
        exact hs ⟨i, Finset.mem_compl.mpr hn⟩ (Finset.mem_filter.mp hi).2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
    rw [Finset.sum_eq_single (fun i : ↥R => x i)]
    · rw [ite_eq_left (show (fun i : ↥(residual (p j) P.val) => x i) = (fun i : ↥R => x i) by rfl)]
      simp only [he, g]
    · intro u _ hu
      rw [ite_eq_right (show (fun i : ↥(residual (p j) P.val) => x i) ≠ u from Ne.symm hu), mul_zero]
    · simp

  have hterm (j) (y : Fin n → Finset (Fin b)) :
      (fun x => a x j * c y j * kernelVal F t (misses y x)) ∈ H := by
    rcases hrect j with h | h
    · convert H.zero_mem using 1
      ext x
      by_cases hz : a x j * c y j = 0
      · simp [hz]
      · simp [h x y hz]
    · have h' := H.smul_mem (c y j) (H.sum_mem (t := Finset.univ)
          (fun P _ => hlocal j P y))
      convert h' using 1
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
      by_cases hz : a x j * c y j = 0
      · rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz]
      · obtain ⟨hp, hc⟩ := h x y hz
        rw [local_sum F hp hc]
        let B := fun P : Finset (Fin n) => if misses y x ⊆ insert (p j) P then weight F t P else 0
        change _ * (∑ P ∈ choices t (p j), B P) = c y j * ((∑ P : ↥(choices t (p j)), B P.val) * a x j)
        rw [Finset.sum_coe_sort (choices t (p j)) B]
        ring
  have htop : H = ⊤ := by
    apply full_columns F (t := t)
    intro y
    have h := H.sum_mem (t := Finset.univ) (fun j _ => hterm j y)
    convert h using 1
    ext x
    simp [Finset.sum_apply, ← Finset.sum_mul, hsum]
  have hdim := finrank_range_le_card (R := F) gen
  change Module.finrank F H ≤ Fintype.card I at hdim
  rw [htop] at hdim
  have hcard (j : Fin s) : Fintype.card (↥(choices t (p j))) = (n-1).choose t := by
    rw [Fintype.card_coe, choices, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [I, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    residual_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdim
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at hdim
  change b^n ≤ ∑ j : Fin s, (choices t (p j)).card * b^(n-(t+1)) at hdim
  simp only [← Fintype.card_coe, hcard, Finset.sum_const,
    nsmul_eq_mul, ← Nat.mul_assoc] at hdim
  apply Nat.le_of_mul_le_mul_right (c := b^(n-(t+1))) _ (Nat.pow_pos hb)
  rw [← pow_add, Nat.add_sub_of_le ht]
  simpa using hdim

theorem balance {k b h : ℕ} (base : Fin h) (D : Fin k → Fin b → Fin h) :
    ∃ χ : Fin k × Fin (b*h) → Fin h,
      (∀ i col, (Finset.univ.filter (fun u => χ (i,u) = col)).card = b) ∧
      ∀ i u, χ (i,finProdFinEquiv (u,base)) = D i u := by
  classical
  let e (i : Fin k) : Fin (b*h) ≃ Fin b × Fin h :=
    finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun u => Equiv.swap base (D i u))
  refine ⟨fun z => (e z.1 z.2).2, ?_, ?_⟩
  · intro i col
    trans (Finset.univ : Finset (Fin b)).card
    swap
    · simp
    apply Finset.card_bij' (fun u _ => (e i u).1) (fun a _ => (e i).symm (a,col))
    · simp
    · simp
    · intro u hu
      have he := (Finset.mem_filter.mp hu).2
      change (e i u).2 = col at he
      rw [← he, Prod.mk.eta, Equiv.symm_apply_apply]
    · simp
  · simp [e]

def hole {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ n then
    if (⟨i-1, by omega⟩ : Fin n) ∈ Z then i else i-1
  else i-1

theorem hole_bounds {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) :
    i-1 ≤ hole Z i ∧ hole Z i ≤ i := by
  unfold hole
  split_ifs <;> omega

def indexAt {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨min (j-1) (n-1), by omega⟩

theorem collision {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hlt : i < j) (he : hole Z i = hole Z j) :
    if j ≤ n then indexAt hn j ∉ Z ∧ close Z (indexAt hn j) 1
    else ∃ p ∈ Z, p.val + 1 = n := by
  obtain ⟨hi₁, hi₂⟩ := hole_bounds Z i
  obtain ⟨hj₁, hj₂⟩ := hole_bounds Z j
  have hj : j = i+1 := by omega
  have hi : hole Z i = i := by omega
  have hr : hole Z j = j-1 := by omega
  have leftMem (h : 0 < i) : ∃ q ∈ Z, q.val+1 = i := by
    unfold hole at hi
    split at hi
    · rename_i h'
      split at hi
      · rename_i hh
        exact ⟨⟨i-1, by omega⟩, hh, by dsimp; omega⟩
      · omega
    · omega
  split
  · rename_i hn'
    have hh : 0 < j ∧ j ≤ n := ⟨by omega, hn'⟩
    have hv : (indexAt hn j).val = j-1 := by simp [indexAt, Nat.min_eq_left (by omega : j-1 ≤ n-1)]
    have hp : indexAt hn j ∉ Z := by
      rw [hole, dite_eq_left hh] at hr
      have eqp : indexAt hn j = ⟨j-1, by omega⟩ := Fin.ext hv
      rw [eqp]
      split at hr
      · omega
      · assumption
    refine ⟨hp, ?_⟩
    by_cases h : i = 0
    · exact Or.inl (by omega)
    · obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
      exact Or.inr ⟨q, hq, (show q.val < (indexAt hn j).val by omega), by omega⟩
  · rename_i hh
    obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
    exact ⟨q, hq, by have := q.isLt; omega⟩

theorem encode {n k b : ℕ} (hk : n+2 ≤ k) (hb : 0 < b) :
    ∃ (C : (Fin n → Fin b) → Fin k → Fin (b*(k-1)))
      (χ : (Fin n → Finset (Fin b)) → Fin k × Fin (b*(k-1)) → Fin (k-1)),
      (∀ y i col, (Finset.univ.filter (fun u => χ y (i,u) = col)).card = b) ∧
      ∀ x y i, (χ y (i, C x i)).val = hole (misses y x) i.val := by
  classical
  let base : Fin (k-1) := ⟨0, by omega⟩
  let ptr (x : Fin n → Fin b) (i : Fin k) : Fin b :=
    if h : 0 < i.val ∧ i.val ≤ n then x ⟨i.val-1, by omega⟩ else ⟨0,hb⟩
  let D (y : Fin n → Finset (Fin b)) (i : Fin k) (u : Fin b) : Fin (k-1) :=
    ⟨hole (misses y (fun _ => u)) i.val, by
      unfold hole
      have := i.isLt
      split_ifs <;> omega⟩
  choose χ hbal hχ using fun y => balance base (D y)
  refine ⟨fun x i => finProdFinEquiv (ptr x i,base), χ, hbal, ?_⟩
  intro x y i
  rw [hχ]
  change hole (misses y (fun _ => ptr x i)) i.val = _
  by_cases hh : 0 < i.val ∧ i.val ≤ n
  · simp [hole, ptr, hh, misses]
  · simp [hole, hh]

theorem collide_both {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hne : i ≠ j) (he : hole Z i = hole Z j) :
    if max i j ≤ n then indexAt hn (max i j) ∉ Z ∧ close Z (indexAt hn (max i j)) 1
    else ∃ p ∈ Z, p.val+1 = n := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [max_eq_right h.le] using collision hn h he
  · simpa only [max_eq_left h.le] using collision hn h he.symm

theorem partiteFloor : ∀ (F : Type) [Field F] (t k b s d : ℕ) (v : Fin s → (Fin d → F)) (τ : Fin d → F)
  (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
  τ ≠ 0 → 2 ^ t + 2 ≤ k → 2 ≤ b →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (b * (k - 1)),
    τ ∈ Submodule.span F (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
    τ ∉ Submodule.span F (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  (b - 1) ^ (t + 1) ≤ s * (2 ^ t - 1).choose t := by
  classical
  intro F _ t k b s d v τ ℓ _ hk hb hdiff acc rej
  let n := 2^t
  have hn : 0 < n := Nat.two_pow_pos _
  obtain ⟨C, χ, hbal, hχ⟩ := encode (n := n) hk (show 0 < b by omega)
  let pos (x : Fin n → Fin b) (j : Fin s) :=
    C x (ℓ j).1.1 = (ℓ j).1.2 ∧ C x (ℓ j).2.1 = (ℓ j).2.2
  let neg (y : Fin n → Finset (Fin b)) (j : Fin s) := χ y (ℓ j).1 ≠ χ y (ℓ j).2
  obtain ⟨a, c, hsum, ha, hc⟩ := gate_factors F v τ pos neg
    (fun x => acc (C x)) (fun y => rej (χ y) (hbal y))
  let r (j : Fin s) := max (ℓ j).1.1.val (ℓ j).2.1.val
  apply le_trans (Nat.pow_le_pow_left (Nat.sub_le b 1) (t+1))
  apply lift_bound F (n := n) (by omega) Nat.lt_two_pow_self a c
    (fun j => indexAt hn (r j)) hsum
  intro j
  have geom (x y) (h : a x j * c y j ≠ 0) := by
    obtain ⟨h₁,h₂⟩ := ha x j (left_ne_zero_of_mul h)
    have he : χ y (ℓ j).1 = χ y (ℓ j).2 := not_ne_iff.mp (hc y j (right_ne_zero_of_mul h))
    have he' : (χ y ((ℓ j).1.1, C x (ℓ j).1.1)).val = (χ y ((ℓ j).2.1, C x (ℓ j).2.1)).val := by
      simpa only [h₁,h₂] using congrArg Fin.val he
    rw [hχ, hχ] at he'
    exact collide_both hn (fun hh => hdiff j (Fin.ext hh)) he'
  by_cases hh : r j ≤ n
  · right
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_left hh] at hg
    exact hg
  · left
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_right hh] at hg
    obtain ⟨q,hq,hv⟩ := hg
    exact last_zero F hv hq

open Finset

def degree {q : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q)) :=
  (A.filter (S ⊆ ·)).card

theorem spreadCore {q R : ℕ} (hR : 0 < R) (A : Finset (Finset (Fin q))) :
    ∃ S : Finset (Fin q), A.card ≤ R^S.card * degree A S ∧
      ∀ Y : Finset (Fin q), Disjoint S Y →
        R^Y.card * degree A (S ∪ Y) ≤ degree A S := by
  classical
  let weight (S : Finset (Fin q)) := R^S.card * degree A S
  obtain ⟨S,_,hmax⟩ := Finset.exists_max_image univ weight Finset.univ_nonempty
  refine ⟨S,?_,?_⟩
  · simpa [weight,degree] using hmax ∅ (mem_univ _)
  · intro Y hY
    have hh := hmax (S ∪ Y) (mem_univ _)
    simp only [weight,card_union_of_disjoint hY,pow_add,mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hR _)

theorem degreeBound {q k : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) :
    degree A S ≤ (q-S.card).choose (k-S.card) := by
  classical
  let T := A.filter (S ⊆ ·)
  have h := Finset.card_le_card_of_injOn (s := T) (t := Sᶜ.powersetCard (k-S.card))
    (fun K => K \ S) (by
      intro K hK
      obtain ⟨hK,hS⟩ := mem_filter.mp hK
      apply mem_powersetCard.mpr
      refine ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,?_⟩
      rw [card_sdiff_of_subset hS,hA K hK]) (by
      intro K hK L hL he
      have h₁ := sdiff_union_of_subset (mem_filter.mp hK).2
      have h₂ := sdiff_union_of_subset (mem_filter.mp hL).2
      exact h₁.symm.trans ((congrArg (· ∪ S) he).trans h₂))
  simpa [degree,T,card_compl] using h

theorem chooseRatio (q k s : ℕ) (hk : k ≤ q) (hs : s ≤ k) :
    q^s * (q - s).choose (k - s) ≤ k^s * q.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsk : s < k := by omega
    have hsq : s < q := by omega
    have hr : (q-s) = (q-(s+1))+1 := by omega
    have ht : (k-s) = (k-(s+1))+1 := by omega
    have he := Nat.choose_mul_succ_eq (q-(s+1)) (k-(s+1))
    have he' : (q-s) * (q-(s+1)).choose (k-(s+1)) = (k-s) * (q-s).choose (k-s) := by
      have hc := Nat.choose_succ_right_eq (q-s) (k-(s+1))
      have hx : q-s - (k-(s+1)) = q-(s+1)+1 - (k-(s+1)) := by omega
      rw [← ht] at hc
      rw [← hr] at he
      nlinarith only [he,hc,hx]
    have hscale : q*(k-s) ≤ k*(q-s) := by
      have hks := Nat.sub_add_cancel hsk.le
      have hqs := Nat.sub_add_cancel hsq.le
      have hh := Nat.mul_le_mul_right s hk
      nlinarith only [hks,hqs,hh]
    have hh := Nat.mul_le_mul_right ((q-s).choose (k-s)) hscale
    have hstep : q * (q-(s+1)).choose (k-(s+1)) ≤ k * (q-s).choose (k-s) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q-s by omega)
      · calc
          _ = q * ((q-s) * (q-(s+1)).choose (k-(s+1))) := by ring
          _ = q * ((k-s) * (q-s).choose (k-s)) := by rw [he']
          _ ≤ _ := by convert hh using 1 <;> ring
    calc
      _ = q^s * (q * (q-(s+1)).choose (k-(s+1))) := by ring
      _ ≤ q^s * (k * (q-s).choose (k-s)) := Nat.mul_le_mul_left _ hstep
      _ = k * (q^s * (q-s).choose (k-s)) := by ring
      _ ≤ k * (k^s * q.choose k) := Nat.mul_le_mul_left _ (ih hsk.le)
      _ = _ := by ring

theorem boundedCore {q k R b D : ℕ} (hk : k ≤ q) (hR : 0 < R)
    (hb : 1 < b) (hscale : b*(R*k) ≤ q) (hq : 0 < q)
    (A : Finset (Finset (Fin q))) (hA : ∀ K ∈ A, K.card = k)
    (hdensity : q.choose k ≤ b^D * A.card) :
    ∃ S : Finset (Fin q), S.card ≤ D ∧ 0 < degree A S ∧
      ∀ Y : Finset (Fin q), Disjoint S Y →
        R^Y.card * degree A (S ∪ Y) ≤ degree A S := by
  obtain ⟨S,hS,hs⟩ := spreadCore hR A
  have hpos : 0 < q.choose k := Nat.choose_pos hk
  have ha : 0 < A.card := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hdensity
    omega
  have hd : 0 < degree A S := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hS
    omega
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hd
  have hsk := Finset.card_le_card (mem_filter.mp hK).2
  rw [hA K (mem_filter.mp hK).1] at hsk
  have hcount := (Nat.mul_le_mul_left (q^S.card) (degreeBound A S hA)).trans
    (chooseRatio q k S.card hk hsk)
  refine ⟨S,?_,hd,hs⟩
  have hl : b^S.card * A.card ≤ b^D * A.card := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hq S.card)
    calc
      q^S.card*(b^S.card*A.card) ≤ q^S.card*(b^S.card*(R^S.card*degree A S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
      _ = (b*R)^S.card * (q^S.card * degree A S) := by rw [mul_pow]; ring
      _ ≤ (b*R)^S.card * (k^S.card * q.choose k) := Nat.mul_le_mul_left _ hcount
      _ = (b*(R*k))^S.card * q.choose k := by simp only [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hscale _) hdensity
  exact (Nat.pow_le_pow_iff_right hb).mp (Nat.le_of_mul_le_mul_right hl ha)

theorem overlapTail {q R i : ℕ} (A : Finset (Finset (Fin q))) (S K : Finset (Fin q))
    (hdis : Disjoint S K)
    (hs : ∀ Y : Finset (Fin q), Disjoint S Y →
      R^Y.card * degree A (S ∪ Y) ≤ degree A S) :
    R^i * (A.filter (fun L => S ⊆ L ∧ i ≤ (K ∩ L).card)).card ≤
      K.card.choose i * degree A S := by
  classical
  let H (Y : Finset (Fin q)) := A.filter (S ∪ Y ⊆ ·)
  have hcover : A.filter (fun L => S ⊆ L ∧ i ≤ (K ∩ L).card) ⊆
      (K.powersetCard i).biUnion H := by
    intro L hL
    obtain ⟨ha,hsL,hc⟩ := mem_filter.mp hL
    obtain ⟨Y,hY,hy⟩ := Finset.exists_subset_card_eq hc
    have hYK := hY.trans inter_subset_left
    have hYL := hY.trans inter_subset_right
    exact mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨hYK,hy⟩,
      mem_filter.mpr ⟨ha,union_subset hsL hYL⟩⟩
  calc
    _ ≤ R^i * ∑ Y ∈ K.powersetCard i, (H Y).card :=
      Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ Y ∈ K.powersetCard i, (R^i * (H Y).card) := Finset.mul_sum ..
    _ ≤ ∑ _Y ∈ K.powersetCard i, degree A S := by
      apply sum_le_sum
      intro Y hY
      obtain ⟨hyk,hy⟩ := mem_powersetCard.mp hY
      simpa only [hy,degree,H] using hs Y (hdis.mono_right hyk)
    _ = _ := by simp

noncomputable def fills {q n : ℕ} (K : Finset (Fin q)) (B : Finset (Fin n)) :
    Finset (Fin q → Fin n) := by
  classical
  exact univ.filter fun x => Set.BijOn x K B

theorem fills_mem {q n} {K : Finset (Fin q)} {B : Finset (Fin n)} {x : Fin q → Fin n} :
    x ∈ fills K B ↔ Set.BijOn x K B := by classical simp [fills]

noncomputable def joinMap {q n} (K : Finset (Fin q)) (B : Finset (Fin n))
    (e : ↥K ≃ ↥B) (f : ↥Kᶜ → Fin n) (v : Fin q) : Fin n :=
  if h : v ∈ K then e ⟨v,h⟩ else f ⟨v,mem_compl.mpr h⟩

theorem joinGood {q n} (K : Finset (Fin q)) (B : Finset (Fin n))
    (e : ↥K ≃ ↥B) (f : ↥Kᶜ → Fin n) : joinMap K B e f ∈ fills K B := by
  apply fills_mem.mpr
  refine ⟨?_,?_,?_⟩
  · intro v hv
    simp [joinMap,show v ∈ K from hv]
  · intro v hv u hu he
    have h : e ⟨v,hv⟩ = e ⟨u,hu⟩ := Subtype.ext (by
      simpa [joinMap,show v ∈ K from hv,show u ∈ K from hu] using he)
    exact congrArg Subtype.val (e.injective h)
  · intro b hb
    obtain ⟨u,hu⟩ := e.surjective ⟨b,hb⟩
    exact ⟨u.val,u.property,by simpa [joinMap,u.property] using congrArg Subtype.val hu⟩

noncomputable def fillsEquiv {q n} (K : Finset (Fin q)) (B : Finset (Fin n)) :
    ↥(fills K B) ≃ ((↥K ≃ ↥B) × (↥Kᶜ → Fin n)) where
  toFun x := ⟨(fills_mem.mp x.property).equiv _, fun v => x.val v.val⟩
  invFun p := ⟨joinMap K B p.1 p.2,joinGood K B p.1 p.2⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ K <;> simp [joinMap,hv,Set.BijOn.equiv]
  right_inv p := by
    apply Prod.ext
    · ext v
      simp [Set.BijOn.equiv,joinMap,v.property]
    · funext v
      simp [joinMap,mem_compl.mp v.property]

theorem fillsCard {q n} (K : Finset (Fin q)) (B : Finset (Fin n)) (hc : K.card = B.card) :
    (fills K B).card = K.card.factorial * n^(q-K.card) := by
  classical
  let e : ↥K ≃ ↥B := Fintype.equivOfCardEq (by simpa using hc)
  have he := Fintype.card_equiv e
  simpa [he,card_compl] using Fintype.card_congr (fillsEquiv K B)

theorem fiberBound {q n : ℕ} (K L : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Fin q → Fin n)) (hf : ∀ x ∈ F, x ∈ fills L B)
    (heq : ∀ x ∈ F, ∀ y ∈ F, ∀ v ∈ K, x v = y v) :
    F.card ≤ (L \ K).card.factorial * n^(q-(K ∪ L).card) := by
  classical
  by_cases hn : F.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let T := L \ K
    let C := T.image z
    have hzL := fills_mem.mp (hf z hz)
    have hh (x : ↥F) : Set.BijOn x.val (T : Set (Fin q)) (C : Set (Fin n)) := by
      obtain ⟨hm,hi,hs⟩ := fills_mem.mp (hf _ x.property)
      refine ⟨?_,hi.mono (fun _ h => (mem_sdiff.mp h).1),?_⟩
      · intro v hv
        obtain ⟨hvL,hvK⟩ := mem_sdiff.mp hv
        obtain ⟨u,hu,hux⟩ := hzL.surjOn (hm hvL)
        refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,hux⟩
        intro huk
        have he := (heq x.val x.property z hz u huk).trans hux
        exact hvK ((hi hu hvL he) ▸ huk)
      · intro b hb
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        obtain ⟨hvL,hvK⟩ := mem_sdiff.mp hv
        obtain ⟨u,hu,heu⟩ := hs (hzL.mapsTo hvL)
        refine ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,heu⟩
        intro huk
        have he := (heq z hz x.val x.property u huk).trans heu
        exact hvK ((hzL.injOn hu hvL he) ▸ huk)
    let code (x : ↥F) : (↥T ≃ ↥C) × (↥(K ∪ L)ᶜ → Fin n) :=
      ⟨(hh x).equiv _,fun v => x.val v.val⟩
    have hinj : Function.Injective code := by
      intro x y h
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ K
      · exact heq _ x.property _ y.property _ hv
      by_cases hl : v ∈ L
      · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst h) ⟨v,mem_sdiff.mpr ⟨hl,hv⟩⟩)
      · exact congrFun (congrArg Prod.snd h) ⟨v,by simp [hv,hl]⟩
    have h := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_prod] at h
    change Fintype.card ↥F ≤ Fintype.card (↥T ≃ ↥C) * _ at h
    let e : ↥T ≃ ↥C := (hh ⟨z,hz⟩).equiv _
    rw [Fintype.card_equiv e] at h
    simpa only [Fintype.card_coe,Fintype.card_fun,card_compl,Fintype.card_fin,T] using h
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem fillsInterBound {q n} (K L : Finset (Fin q)) (B : Finset (Fin n)) :
    (fills K B ∩ fills L B).card ≤
      K.card.factorial * (L \ K).card.factorial * n^(q-(K ∪ L).card) := by
  classical
  let T := fills K B ∩ fills L B
  by_cases hn : T.Nonempty
  · let code (x : Fin q → Fin n) : ↥K ≃ ↥B := if h : x ∈ fills K B then
      (fills_mem.mp h).equiv _ else (fills_mem.mp (mem_inter.mp hn.choose_spec).1).equiv _
    have hf : T.card ≤ ((L \ K).card.factorial * n^(q-(K ∪ L).card)) *
          (univ : Finset (↥K ≃ ↥B)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := code) (fun _ _ => mem_univ _) _
      intro e _
      apply fiberBound
      · intro x hx
        exact (mem_inter.mp (mem_filter.mp hx).1).2
      · intro x hx y hy v hv
        obtain ⟨hx,hex⟩ := mem_filter.mp hx
        obtain ⟨hy,hey⟩ := mem_filter.mp hy
        have he := hex.trans hey.symm
        simp only [code,dite_eq_left (mem_inter.mp hx).1,dite_eq_left (mem_inter.mp hy).1] at he
        exact congrArg Subtype.val (Equiv.congr_fun he ⟨v,hv⟩)
    rw [card_univ,Fintype.card_equiv (code hn.choose),Fintype.card_coe] at hf
    simpa only [T,mul_comm,mul_left_comm,mul_assoc] using hf
  · change T.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem relativePair {q n h} (K L : Finset (Fin q)) (B : Finset (Fin n))
    (hK : K.card = h) (hL : L.card = h) :
    h.choose (K ∩ L).card * (n^q * (fills K B ∩ fills L B).card) ≤
      (h.factorial * n^(q-h))^2 * n^(K ∩ L).card := by
  let i := (K ∩ L).card
  have hi : i ≤ h := hK ▸ card_le_card (inter_subset_left (s₁ := K) (s₂ := L))
  have hsub : (L \ K).card = h-i := by
    have hdis : Disjoint (L \ K) (K ∩ L) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).1
    have he : (L \ K) ∪ (K ∩ L) = L := by ext x; simp; tauto
    have hh := card_union_of_disjoint hdis
    rw [he,hL] at hh
    dsimp only [i]
    omega
  have hqu : (K ∪ L).card ≤ q := by simpa using (K ∪ L).card_le_univ
  have hqk : h ≤ q := by simpa [hK] using K.card_le_univ
  have hu := card_union_add_card_inter K L
  rw [hK,hL] at hu
  have he : q+(q-(K ∪ L).card) = ((q-h)*2)+(K ∩ L).card := by omega
  have hn : n^q*n^(q-(K ∪ L).card) = (n^(q-h))^2*n^i := by
    rw [← pow_add,he,pow_add,pow_mul]
  have hfac : h.choose i * (h-i).factorial ≤ h.factorial := calc
    _ ≤ (h.choose i * (h-i).factorial) * i.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = _ := by rw [mul_right_comm,Nat.choose_mul_factorial_mul_factorial hi]
  have H := fillsInterBound K L B
  rw [hK,hsub] at H
  calc
    _ ≤ h.choose i * (n^q * (h.factorial * (h-i).factorial * n^(q-(K ∪ L).card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ H)
    _ = (h.choose i*(h-i).factorial)*h.factorial*(n^q*n^(q-(K ∪ L).card)) := by ring
    _ ≤ h.factorial*h.factorial*(n^q*n^(q-(K ∪ L).card)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
    _ = _ := by rw [hn]; ring

theorem layerBound {q n h R b i} (K : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Finset (Fin q))) (hK : K.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hi : i ≤ h) :
    b^i * (∑ L ∈ F.filter (fun L => (K ∩ L).card = i),
      n^q * (fills K B ∩ fills L B).card) ≤ F.card*(h.factorial*n^(q-h))^2 := by
  classical
  let T := F.filter (fun L => (K ∩ L).card = i)
  let a := (h.factorial*n^(q-h))^2
  have ho := overlapTail (R := R) (i := i) F ∅ K (by simp)
    (fun Y _ => by simpa [degree] using hs Y)
  have hT : T ⊆ F.filter (fun L => ∅ ⊆ L ∧ i ≤ (K ∩ L).card) := by
    intro L hL
    obtain ⟨hL,he⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨hL,empty_subset _,he.ge⟩
  have hc := (Nat.mul_le_mul (Nat.pow_le_pow_left hR i) (card_le_card hT)).trans ho
  have hc' : (b*n)^i*T.card ≤ h.choose i * F.card := by simpa [degree,hK] using hc
  have hp := Nat.choose_pos hi
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = b^i * ∑ L ∈ T, (h.choose i * (n^q * (fills K B ∩ fills L B).card)) := by
      simp only [Finset.mul_sum,T]
      apply sum_congr rfl
      intro L _
      ring
    _ ≤ b^i * ∑ _L ∈ T, (a*n^i) := by
      apply Nat.mul_le_mul_left _ (sum_le_sum _)
      intro L hL
      obtain ⟨hL,he⟩ := mem_filter.mp hL
      simpa [he,a] using relativePair K L B hK (hF _ hL)
    _ = ((b*n)^i*T.card)*a := by simp [mul_pow]; ring
    _ ≤ (h.choose i * F.card)*a := Nat.mul_le_mul_right _ hc'
    _ = _ := by ring

theorem decay {b a : ℕ} (hb : 2 ≤ b) (l : ℕ) (f : ℕ → ℕ)
    (he : ∀ i < l, b^i*f i ≤ a) : ∑ i ∈ range l, f i ≤ 2*a := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    have h := ih (fun i => b*f (i+1)) (by
      intro i hi
      simpa only [pow_succ,mul_assoc] using he (i+1) (by omega))
    rw [← Finset.mul_sum] at h
    have htail := (Nat.mul_le_mul_right _ hb).trans h
    have h0 := he 0 (Nat.succ_pos _)
    simp only [pow_zero,one_mul] at h0
    rw [sum_range_succ']
    omega

theorem sumLayers {q n h R b} (K : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Finset (Fin q))) (hK : K.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hb : 2 ≤ b) :
    b*n^q*(∑ L ∈ F, (fills K B ∩ fills L B).card) ≤
      (b+2)*(F.card*(h.factorial*n^(q-h))^2) := by
  classical
  let f (i : ℕ) := ∑ L ∈ F.filter (fun L => (K ∩ L).card = i),
    n^q*(fills K B ∩ fills L B).card
  let a := F.card*(h.factorial*n^(q-h))^2
  have he (i) (hi : i ≤ h) : b^i*f i ≤ a := layerBound K B F hK hF hs hR hi
  have ht := decay hb h (fun i => b*f (i+1)) (by
    intro i hi
    simpa only [pow_succ,mul_assoc] using he (i+1) hi)
  rw [← Finset.mul_sum] at ht
  have hzero : f 0 ≤ a := by simpa using he 0 (Nat.zero_le _)
  have hmax (L : Finset (Fin q)) (_ : L ∈ F) : (K ∩ L).card ∈ range (h+1) :=
    mem_range.mpr (by have := card_le_card (inter_subset_left (s₁ := K) (s₂ := L)); omega)
  have heq := sum_fiberwise_of_maps_to hmax (fun L => n^q*(fills K B ∩ fills L B).card)
  change ∑ i ∈ range (h+1), f i = _ at heq
  rw [sum_range_succ', ← Finset.mul_sum] at heq
  change _ ≤ (b+2)*a
  have h₁ := Nat.mul_le_mul_left b hzero
  calc
    _ = b*(n^q*∑ L ∈ F, (fills K B ∩ fills L B).card) := by ring
    _ = _ := by rw [← heq]
    _ ≤ (b+2)*a := by nlinarith only [ht,h₁]

theorem cauchyCover {ι α : Type} [DecidableEq α] (F : Finset ι) (E : ι → Finset α) :
    (∑ K ∈ F, (E K).card)^2 ≤ (F.biUnion E).card * ∑ K ∈ F, ∑ L ∈ F, (E K ∩ E L).card := by
  classical
  let P := F.biUnion E
  let v (K : ι) (x : α) : ℕ := if x ∈ E K then 1 else 0
  have hone (K) (hK : K ∈ F) : ∑ x ∈ P, v K x = (E K).card := by
    rw [show (∑ x ∈ P, v K x) = (P.filter (· ∈ E K)).card from (card_filter ..).symm]
    congr 1
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => mem_biUnion.mpr ⟨K,hK,hx⟩
  have htwo (K L) (hK : K ∈ F) :
      ∑ x ∈ P, v K x * v L x = (E K ∩ E L).card := by
    have hh : ∑ x ∈ P, v K x * v L x = (P.filter (· ∈ E K ∩ E L)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ E K <;> by_cases hy : x ∈ E L <;> simp [v,hx,hy]
    rw [hh]
    congr 1
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => mem_biUnion.mpr ⟨K,hK,(mem_inter.mp hx).1⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun x => ∑ K ∈ F, v K x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [Finset.sum_comm] at h
  rw [sum_congr rfl hone] at h
  convert h using 2
  symm
  calc
    (∑ x ∈ P, (∑ K ∈ F, v K x)^2) =
        ∑ x ∈ P, ∑ K ∈ F, ∑ L ∈ F, v K x*v L x := by simp only [pow_two,Finset.sum_mul_sum]
    _ = ∑ K ∈ F, ∑ L ∈ F, ∑ x ∈ P, v K x*v L x := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro K _
      rw [Finset.sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro K hk
      exact sum_congr rfl (fun L _ => htwo K L hk)

theorem rainbowDensity {q n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hb : 2 ≤ b)
    (hn : 0 < n) (hne : F.Nonempty) :
    b * n^q ≤ (b+2) * (F.biUnion (fun K => fills K B)).card := by
  classical
  let E (K : Finset (Fin q)) := fills K B
  let w := h.factorial * n^(q-h)
  have hw : 0 < w := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hn _)
  have hf : 0 < F.card := card_pos.mpr hne
  have hcard K (hk : K ∈ F) : (E K).card = w := by
    rw [show E K = fills K B from rfl,fillsCard K B ((hF K hk).trans hB.symm),hF K hk]
  have h₁ := cauchyCover F E
  rw [sum_congr rfl hcard,sum_const,nsmul_eq_mul] at h₁
  have h₂ := sum_le_sum (s := F) (fun K hk => sumLayers K B F (hF K hk) hF hs hR hb)
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul] at h₂
  let z := (F.biUnion E).card
  have h₃ := (Nat.mul_le_mul_left (b*n^q) h₁).trans (show _ ≤ z*(F.card*((b+2)*(F.card*w^2))) from by
    change b*n^q*(z*_) ≤ _
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left z h₂)
  change _ ≤ (b+2)*z
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos hf hw) 2)
  convert h₃ using 1
  ring

noncomputable def badColors {q n} (F : Finset (Finset (Fin q))) (B : Finset (Fin n)) :
    Finset (Fin q → Fin n) := (F.biUnion (fun K => fills K B))ᶜ

theorem badColors_mem {q n} {F : Finset (Finset (Fin q))} {B : Finset (Fin n)}
    {x : Fin q → Fin n} : x ∈ badColors F B ↔ ∀ K ∈ F, ¬ Set.BijOn x K B := by
  classical simp [badColors,fills_mem]

theorem separateTrials {l q n} (φ : Fin q → Fin (l+1))
    (F : Finset (Finset (Fin q))) (B : Finset (Fin n)) :
    (badColors F B).card * (n^q)^l ≤
      ∏ i : Fin (l+1), (badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B).card := by
  classical
  let Q := Fin q → Fin n
  let D (i : Fin (l+1)) := if i = 0 then badColors F B else univ
  let T (i : Fin (l+1)) := badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  let flip (x : Fin (l+1) → Q) (i : Fin (l+1)) (v : Fin q) := x (Equiv.swap 0 (φ v) i) v
  have hi : Function.Injective flip := by
    intro x y h
    funext i v
    have hh := congrFun (congrFun h (Equiv.swap 0 (φ v) i)) v
    simpa [flip] using hh
  have hmap : Set.MapsTo flip (Fintype.piFinset D) (Fintype.piFinset T) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply badColors_mem.mpr
    intro K hK hh
    obtain ⟨hK,hφ⟩ := mem_filter.mp hK
    have hz : x 0 ∈ badColors F B := by
      simpa [D] using Fintype.mem_piFinset.mp hx 0
    apply badColors_mem.mp hz K hK
    apply hh.congr
    intro v hv
    simp [flip,hφ v hv]
  have H := card_le_card_of_injOn flip hmap hi.injOn
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Fin.prod_univ_succ] at H
  simpa [D,Q,T] using H

def channel {l n} (i : Fin l) (u : Fin n) : Fin (l*n) := finProdFinEquiv (i,u)

theorem channel_inj {l n} (i : Fin l) : Function.Injective (channel (n := n) i) :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem channelMatch {q l n} (K : Finset (Fin q)) (B : Finset (Fin n)) (i : Fin l)
    (φ : Fin q → Fin l) (x : Fin q → Fin n)
    (hh : Set.BijOn (fun v => channel (φ v) (x v)) K (B.image (channel i))) :
    (∀ v ∈ K, φ v = i) ∧ Set.BijOn x K B := by
  have hv v (h : v ∈ K) : φ v = i ∧ x v ∈ B := by
    obtain ⟨u,hu,he⟩ := mem_image.mp (hh.mapsTo h)
    have hpair := finProdFinEquiv.injective he
    have hx : u = x v := congrArg Prod.snd hpair
    exact ⟨(congrArg Prod.fst hpair).symm,hx ▸ hu⟩
  refine ⟨fun v h => (hv v h).1,fun v h => (hv v h).2,?_,?_⟩
  · intro v hv' u hu' he
    apply hh.injOn hv' hu'
    simp [(hv v hv').1,(hv u hu').1,he]
  · intro u hu
    obtain ⟨v,hv',he⟩ := hh.surjOn (mem_image_of_mem (channel i) hu)
    exact ⟨v,hv',congrArg Prod.snd (finProdFinEquiv.injective he)⟩

theorem channelTotal {q l n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*(l*n) ≤ R) (hb : 2 ≤ b)
    (hl : 0 < l) (hn : 0 < n) (hne : F.Nonempty) (i : Fin l) :
    b*(∑ φ : Fin q → Fin l,
      (badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B).card) ≤ 2*(l*n)^q := by
  classical
  let C := B.image (channel i)
  let D (φ : Fin q → Fin l) := badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  let P := F.biUnion (fun K => fills K C)
  have hC : C.card = h := (card_image_of_injective _ (channel_inj i)).trans hB
  have hp := rainbowDensity C F hC hF hs hR hb (Nat.mul_pos hl hn) hne
  have hu : P.card ≤ (l*n)^q := by simpa using P.card_le_univ
  change b*(l*n)^q ≤ (b+2)*P.card at hp
  let E := badColors F C
  have hE : E.card = (l*n)^q-P.card := by simp [E,badColors,P,card_compl]
  have bound : b*E.card ≤ 2*(l*n)^q := by
    have hh := Nat.sub_add_cancel hu
    rw [hE]
    nlinarith only [hp,hh,hu]
  let code (p : (φ : Fin q → Fin l) × ↥(D φ)) (v : Fin q) := channel (p.1 v) (p.2.val v)
  have hmap (p) : code p ∈ E := by
    apply badColors_mem.mpr
    intro K hK hk
    obtain ⟨hφ,hbij⟩ := channelMatch K B i p.1 p.2.val hk
    exact badColors_mem.mp p.2.property K (mem_filter.mpr ⟨hK,hφ⟩) hbij
  let f (p) : ↥E := ⟨code p,hmap p⟩
  have hi : Function.Injective f := by
    rintro ⟨φ,x⟩ ⟨ψ,y⟩ hh
    have he v := finProdFinEquiv.injective (congrFun (congrArg Subtype.val hh) v)
    have hφ : φ = ψ := funext fun v => congrArg Prod.fst (he v)
    subst ψ
    congr 1
    exact Subtype.ext (funext fun v => congrArg Prod.snd (he v))
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_sigma,Fintype.card_coe] at hc
  exact (Nat.mul_le_mul_left b hc).trans bound

theorem rainbowAmplified {q l n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*((l+1)*n) ≤ R) (hb : 2 ≤ b)
    (hn : 0 < n) (hne : F.Nonempty) :
    b^(l+1)*(badColors F B).card ≤ (2*(l+1))^(l+1)*n^q := by
  classical
  let T (φ : Fin q → Fin (l+1)) (i : Fin (l+1)) :=
    badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  have ht := sum_le_sum (s := univ) (fun (i : Fin (l+1)) _ =>
    channelTotal B F hB hF hs hR hb (Nat.succ_pos _) hn hne i)
  simp only [Finset.mul_sum] at ht
  rw [Finset.sum_comm] at ht
  have hav : ∑ φ, (∑ i, b*(T φ i).card) ≤
      ∑ _φ : Fin q → Fin (l+1), (2*(l+1)*n^q) := by
    convert ht using 1
    simp [mul_pow]
    ring
  obtain ⟨φ,_,hφ⟩ := Finset.exists_le_of_sum_le univ_nonempty hav
  have hx (i : Fin (l+1)) : b*(T φ i).card ≤ 2*(l+1)*n^q :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (b*(T φ j).card)) (mem_univ i)).trans hφ
  have hprod := Finset.prod_le_prod (s := univ) (fun i _ => hx i)
  rw [Finset.prod_mul_distrib] at hprod
  simp only [prod_const,card_univ,Fintype.card_fin,mul_pow] at hprod
  have hz := (Nat.mul_le_mul_left (b^(l+1)) (separateTrials φ F B)).trans hprod
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hn q) l)
  convert hz using 1
  · ring
  · rw [mul_pow,pow_succ (n^q) l]
    ring

def HasLink {q} (A : Finset (Finset (Fin q))) (k R : ℕ) (S : Finset (Fin q)) :=
  ∃ F : Finset (Finset (Fin q)), F.Nonempty ∧
    (∀ L ∈ F, L.card = k-S.card ∧ Disjoint S L ∧ S ∪ L ∈ A) ∧
    ∀ Y : Finset (Fin q), R^Y.card * degree F Y ≤ F.card

theorem extractLink {q k R} (A : Finset (Finset (Fin q))) (S : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) (hd : 0 < degree A S)
    (hs : ∀ Y : Finset (Fin q), Disjoint S Y → R^Y.card*degree A (S ∪ Y) ≤ degree A S) :
    HasLink A k R S := by
  classical
  let T := A.filter (S ⊆ ·)
  let f (K : Finset (Fin q)) := K \ S
  let F := T.image f
  have hi : Set.InjOn f T := by
    intro K hK L hL he
    have ht := sdiff_union_of_subset (mem_filter.mp hK).2
    have hu := sdiff_union_of_subset (mem_filter.mp hL).2
    exact ht.symm.trans ((congrArg (· ∪ S) he).trans hu)
  have hc : F.card = degree A S := card_image_of_injOn hi
  have hl L (hL : L ∈ F) : L.card = k-S.card ∧ Disjoint S L ∧ S ∪ L ∈ A := by
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hL
    obtain ⟨hK,hS⟩ := mem_filter.mp hK
    exact ⟨by simp only [f,card_sdiff_of_subset hS,hA K hK],disjoint_sdiff,by simpa only [f,union_sdiff_of_subset hS] using hK⟩
  refine ⟨F,card_pos.mp (hc ▸ hd),hl,?_⟩
  intro Y
  by_cases hdis : Disjoint S Y
  · have hb : degree F Y ≤ degree A (S ∪ Y) := by
      unfold degree
      apply card_le_card_of_injOn (fun L => S ∪ L)
      · intro L hL
        obtain ⟨hL,hY⟩ := mem_filter.mp hL
        exact mem_filter.mpr ⟨(hl L hL).2.2,Finset.union_subset_union_right hY⟩
      · intro L hL M hM he
        have h₁ := (hl L (mem_filter.mp hL).1).2.1
        have h₂ := (hl M (mem_filter.mp hM).1).2.1
        change S ∪ L = S ∪ M at he
        ext x
        by_cases hx : x ∈ S
        · have hL' := disjoint_left.mp h₁ hx
          have hM' := disjoint_left.mp h₂ hx
          simp [hL',hM']
        · simpa [hx] using (show x ∈ S ∪ L ↔ x ∈ S ∪ M from he ▸ Iff.rfl)
    rw [hc]
    exact (Nat.mul_le_mul_left _ hb).trans (hs Y hdis)
  · have he : degree F Y = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hL,hY⟩ := mem_filter.mp hL
      exact hdis ((hl L hL).2.1.mono_right hY)
    simp [he]

theorem trimSpread {q R : ℕ} (F : Finset (Finset (Fin q))) (T : Finset (Fin q))
    (hne : F.Nonempty) (hR : 0 < R) (hT : T.card ≤ R)
    (hs : ∀ Y, (2*R)^Y.card * degree F Y ≤ F.card) :
    let P := F.filter (Disjoint T)
    P.Nonempty ∧ ∀ Y, R^Y.card * degree P Y ≤ P.card := by
  classical
  let P := F.filter (Disjoint T)
  let J (v : Fin q) := F.filter ({v} ⊆ ·)
  have hsub : F.filter (fun L => ¬ Disjoint T L) ⊆ T.biUnion J := by
    intro L hL
    obtain ⟨hL,hn⟩ := mem_filter.mp hL
    obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hL,singleton_subset_iff.mpr hv'⟩⟩
  have hbound : (2*R)*(F.filter (fun L => ¬ Disjoint T L)).card ≤ R*F.card := calc
    _ ≤ (2*R)*∑ v ∈ T, (J v).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _v ∈ T, F.card := by
      exact sum_le_sum (fun v _ => by simpa only [card_singleton,pow_one,J,degree] using hs {v})
    _ ≤ _ := by simpa using Nat.mul_le_mul_right F.card hT
  rw [mul_assoc, mul_left_comm] at hbound
  have hh := Nat.le_of_mul_le_mul_left hbound hR
  have hc := card_filter_add_card_filter_not (s := F) (Disjoint T)
  have hP : F.card ≤ 2*P.card := by dsimp [P]; omega
  change P.Nonempty ∧ _
  refine ⟨card_pos.mp (by have := card_pos.mpr hne; omega),?_⟩
  intro Y
  by_cases hy : Y = ∅
  · simp [hy,degree]
  have hm : degree P Y ≤ degree F Y := card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₂ : 2 ≤ 2^Y.card := by
    simpa using Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (card_pos.mpr (nonempty_iff_ne_empty.mpr hy))
  have hh' := (Nat.mul_le_mul_right (R^Y.card*degree P Y) h₂).trans (show
    2^Y.card*(R^Y.card*degree P Y) ≤ 2*P.card from calc
      _ = (2*R)^Y.card*degree P Y := by rw [mul_pow]; ring
      _ ≤ (2*R)^Y.card*degree F Y := Nat.mul_le_mul_left _ hm
      _ ≤ _ := (hs Y).trans hP)
  exact Nat.le_of_mul_le_mul_left hh' (by decide)

def covered {q k c n} (A : Finset (Finset (Fin q))) (T : Finset (Fin q))
    (f : Fin c ↪ Fin k) (e : Fin k ↪ Fin n) (x : Fin q → Fin c) (z : Fin q → Fin n) :=
  ∃ K ∈ A, ∀ j : Fin k, ∃ v ∈ K, (v ∈ T ∧ f (x v) = j) ∨ (v ∉ T ∧ z v = e j)

open scoped Classical

theorem goodSlice {q k c n R l b} (A : Finset (Finset (Fin q))) (T S : Finset (Fin q))
    (f : Fin c ↪ Fin k) (e : Fin k ↪ Fin n) (x : Fin q → Fin c)
    (hc : Set.InjOn x S) (hst : S ⊆ T) (hs : HasLink A k (2*R) S)
    (hr : 0 < R) (ht : T.card ≤ R) (hR : b*((l+1)*n) ≤ R) (hb : 2 ≤ b) (hn : 0 < n) :
    b^(l+1)*(univ.filter (fun z => ¬covered A T f e x z)).card ≤ (2*(l+1))^(l+1)*n^q := by
  classical
  obtain ⟨F,hne,hF,hspread⟩ := hs
  obtain ⟨hP,hPspread⟩ := trimSpread F T hne hr ht hspread
  let P := F.filter (Disjoint T)
  let U := S.image (fun v => f (x v))
  let B := Uᶜ.image e
  have hU : U.card = S.card := card_image_of_injOn (fun _ hu _ hv h => hc hu hv (f.injective h))
  have hB : B.card = k-S.card := by
    rw [show B = Uᶜ.image e from rfl,card_image_of_injective _ e.injective,card_compl,Fintype.card_fin,hU]
  have hh := rainbowAmplified B P hB (fun L hL => (hF L (mem_filter.mp hL).1).1)
    hPspread hR hb hn hP
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hh
  intro z hz
  apply badColors_mem.mpr
  intro L hL hbij
  obtain ⟨hL,hdis⟩ := mem_filter.mp hL
  apply (mem_filter.mp hz).2
  refine ⟨S ∪ L,(hF _ hL).2.2,?_⟩
  intro j
  by_cases hj : j ∈ U
  · obtain ⟨v,hv,he⟩ := mem_image.mp hj
    exact ⟨v,mem_union_left _ hv,Or.inl ⟨hst hv,he⟩⟩
  · obtain ⟨v,hv,he⟩ := hbij.surjOn (mem_image_of_mem e (mem_compl.mpr hj))
    exact ⟨v,mem_union_right _ hv,Or.inr ⟨fun ht => (disjoint_left.mp hdis ht) hv,he⟩⟩

theorem fixedColourCount {q c : ℕ} (N : Finset (Fin q → Fin c))
    (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (i : Fin q) (j : Fin c) :
    c*(N.filter (fun x => x i = j)).card ≤ N.card := by
  classical
  let A := N.filter fun x => x i = j
  let f (p : ↥A × Fin c) : ↥N :=
    ⟨Equiv.swap j p.2 ∘ p.1.val,hN _ _ (mem_filter.mp p.1.property).1⟩
  have hi : Function.Injective f := by
    rintro ⟨x,m⟩ ⟨y,n⟩ he
    have hh := congrArg Subtype.val he
    change Equiv.swap j m ∘ x.val = Equiv.swap j n ∘ y.val at hh
    have hc : m = n := by
      simpa only [Function.comp_apply,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2,
        Equiv.swap_apply_left] using congrFun hh i
    subst n
    have hx : x = y := Subtype.ext (funext fun v => (Equiv.swap j m).injective (congrFun hh v))
    rw [hx]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm,A] using
    Fintype.card_le_of_injective f hi

theorem negativePalette {q c : ℕ} (N : Finset (Fin q → Fin c)) (T : Finset (Fin q))
    (H : Finset (Fin c)) (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (hsize : 2*(T.card*H.card) ≤ c) (hc : 0 < c) :
    N.card ≤ 2*(N.filter (fun x => ∀ v ∈ T, x v ∉ H)).card := by
  classical
  let J := T ×ˢ H
  let E (p : Fin q × Fin c) := N.filter fun x => x p.1 = p.2
  have hsub : N.filter (fun x => ¬∀ v ∈ T, x v ∉ H) ⊆ J.biUnion E := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    push Not at hn
    obtain ⟨v,hv,hh⟩ := hn
    exact mem_biUnion.mpr ⟨(v,x v),mem_product.mpr ⟨hv,hh⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hb : c*(N.filter (fun x => ¬∀ v ∈ T, x v ∉ H)).card ≤ (T.card*H.card)*N.card := calc
    _ ≤ c*∑ p ∈ J, (E p).card := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ J, N.card := sum_le_sum fun p _ => fixedColourCount N hN p.1 p.2
    _ = _ := by simp [J]
  have hh := (Nat.mul_le_mul_left 2 hb).trans (show 2*((T.card*H.card)*N.card) ≤ c*N.card by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hsize)
  rw [mul_left_comm] at hh
  have hbad := Nat.le_of_mul_le_mul_left hh hc
  have he := card_filter_add_card_filter_not (s := N) (fun x => ∀ v ∈ T, x v ∉ H)
  omega

theorem uniformFiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (U N : Finset Y) (J : ℕ) (hf : ∀ x, f x ∈ U)
    (hJ : ∀ y ∈ U, (univ.filter (fun x => f x = y)).card = J) :
    (univ.filter (fun x => f x ∈ N)).card * U.card = (N ∩ U).card * Fintype.card X := by
  classical
  have hsum (V : Finset Y) (hV : V ⊆ U) :
      (univ.filter (fun x => f x ∈ V)).card = V.card*J := by
    rw [← sum_card_fiberwise_eq_card_filter]
    rw [sum_congr rfl (fun y hy => hJ y (hV hy))]
    simp
  have hU : (univ.filter (fun x => f x ∈ U)) = univ := by ext x; simp [hf]
  have hx := hsum U Subset.rfl
  rw [hU,card_univ] at hx
  have he : univ.filter (fun x => f x ∈ N) = univ.filter (fun x => f x ∈ N ∩ U) := by
    ext x
    simp [hf]
  rw [he,hsum _ inter_subset_right,hx]
  ring

theorem liftedRejections {q c n u H : ℕ} (T : Finset (Fin q))
    (N : Finset (Fin q → Fin c)) (f : Fin u ↪ Fin c) (g : Fin n → Fin c)
    (hbal : ∀ j, (univ.filter (fun a => g a = j)).card = H)
    (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (hsize : 2*(T.card*(c-u)) ≤ c) (hc : 0 < c) :
    let mapColour (p : Fin q → Fin u × Fin n) (v : Fin q) :=
      if v ∈ T then f (p v).1 else g (p v).2
    N.card*(u*n)^q ≤ 2*(univ.filter (fun p => mapColour p ∈ N)).card*c^q := by
  classical
  intro col
  let L := univ.image f
  let U := univ.filter (fun y : Fin q → Fin c => ∀ v ∈ T, y v ∈ L)
  have him : ∀ p, col p ∈ U := by
    intro p
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro v hv
    simp only [col,ite_eq_left hv]
    exact mem_image_of_mem _ (mem_univ _)
  let J (v : Fin q) := if v ∈ T then n else u*H
  have hFib y (hy : y ∈ U) : (univ.filter (fun p => col p = y)).card = ∏ v, J v := by
    let B (v : Fin q) : Finset (Fin u × Fin n) := if v ∈ T then
      (univ.filter (fun a => f a = y v)) ×ˢ univ else univ ×ˢ (univ.filter (fun a => g a = y v))
    have he : univ.filter (fun p => col p = y) = Fintype.piFinset B := by
      ext p
      simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
      apply forall_congr'
      intro v
      by_cases hv : v ∈ T <;> simp [B,col,hv]
    rw [he,Fintype.card_piFinset]
    apply prod_congr rfl
    intro v _
    by_cases hv : v ∈ T
    · obtain ⟨a,_,ha⟩ := mem_image.mp ((mem_filter.mp hy).2 v hv)
      have hsmall : univ.filter (fun a => f a = y v) = {a} := by
        ext z
        simp [← ha]
      simp [J,B,hv,hsmall]
    · simp [J,B,hv,hbal]
  have hcount := uniformFiber col U N _ him hFib
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at hcount
  have hL : L.card = u := by simp [L,card_image_of_injective _ f.injective]
  have hs : 2*(T.card*Lᶜ.card) ≤ c := by simpa only [card_compl,Fintype.card_fin,hL] using hsize
  have hneg := negativePalette N T Lᶜ hN hs hc
  have he : N.filter (fun x => ∀ v ∈ T, x v ∉ Lᶜ) = N ∩ U := by ext x; simp [U]
  rw [he] at hneg
  have hu : U.card ≤ c^q := by simpa using U.card_le_univ
  calc
    _ ≤ (2*(N ∩ U).card)*(u*n)^q := Nat.mul_le_mul_right _ hneg
    _ = 2*((univ.filter (fun p => col p ∈ N)).card*U.card) := by rw [hcount]; ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hu

theorem allInputs {Ω P N : Type} [Fintype Ω] [Fintype P] [Fintype N]
    (A : P → Finset Ω) (B : N → Finset Ω) (J u v : ℕ)
    (hp : ∀ p, (A p)ᶜ.card ≤ u) (hn : ∀ y, (B y).card ≤ v)
    (hbudget : Fintype.card P*(J+1)*(u*(Fintype.card Ω)^J) + Fintype.card N*v^(J+1) <
        (Fintype.card Ω)^(J+1)) :
    ∃ f : Fin (J+1) → Ω, (∀ p i, f i ∈ A p) ∧ ∀ y, ∃ i, f i ∉ B y := by
  classical
  let ps (a : P × Fin (J+1)) := Fintype.piFinset
    (fun i => if i = a.2 then (A a.1)ᶜ else univ)
  let ns (y : N) := Fintype.piFinset (fun _i : Fin (J+1) => B y)
  have hc a : (ps a).card ≤ u*(Fintype.card Ω)^J := by
    dsimp only [ps]
    rw [Fintype.card_piFinset,← Finset.mul_prod_erase _ _ (mem_univ a.2)]
    have he : (∏ i ∈ univ.erase a.2,
        (if i = a.2 then (A a.1)ᶜ else univ).card) = (Fintype.card Ω)^J := calc
      _ = ∏ _i ∈ univ.erase a.2, Fintype.card Ω := by
        apply prod_congr rfl
        intro i hi
        simp [(mem_erase.mp hi).1]
      _ = _ := by simp
    rw [he,ite_eq_left rfl]
    exact Nat.mul_le_mul_right _ (hp _)
  let X := univ.biUnion ps
  let Y := univ.biUnion ns
  have hX : X.card ≤ Fintype.card P*(J+1)*(u*(Fintype.card Ω)^J) := calc
    _ ≤ ∑ a, (ps a).card := card_biUnion_le
    _ ≤ ∑ _a : P × Fin (J+1), u*(Fintype.card Ω)^J := sum_le_sum fun a _ => hc a
    _ = _ := by simp
  have hY : Y.card ≤ Fintype.card N*v^(J+1) := calc
    _ ≤ ∑ y, (ns y).card := card_biUnion_le
    _ ≤ ∑ _y : N, v^(J+1) := by
      apply sum_le_sum
      intro y _
      simpa [ns] using Nat.pow_le_pow_left (hn y) (J+1)
    _ = _ := by simp
  have ht := (card_union_le X Y).trans (Nat.add_le_add hX hY)
  have he : (X ∪ Y)ᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := he
  have hno := mem_compl.mp hf
  refine ⟨f,?_,?_⟩
  · intro p i
    by_contra hi
    apply hno (mem_union_left _ (mem_biUnion.mpr ⟨(p,i),mem_univ _,?_⟩))
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = i <;> simp [hj,hi]
  · intro y
    by_contra! hall
    exact hno (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_univ _,Fintype.mem_piFinset.mpr hall⟩))

theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

abbrev Vec (d : ℕ) := Fin d → ZMod 2
abbrev Inp (n : ℕ) := Fin n → Bool
abbrev Rows (n d : ℕ) := List (Fin n × Vec d)
def active {n d} (ls : Rows n d) (x : Inp n) : Set (Vec d) :=
  {y | ∃ e, (e,y) ∈ ls ∧ x e = true}
def Rep {n} (cost : ℕ) (f : Inp n → Prop) :=
  ∃ (d : ℕ) (ls : Rows n d) (t : Vec d), ls.length ≤ cost ∧
    ∀ x, t ∈ Submodule.span (ZMod 2) (active ls x) ↔ f x

theorem plug {d₁ d₂} (v₀ t : Vec d₁) (s : Vec d₂) :
    ∃ (d : ℕ) (l : Vec d₁ →ₗ[ZMod 2] Vec d) (r : Vec d₂ →ₗ[ZMod 2] Vec d),
    ∀ X Y, l t ∈ Submodule.span (ZMod 2) (l '' X ∪ r '' Y) ↔
      t ∈ Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Submodule.span (ZMod 2) Y}) := by
  classical
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, L.comp (LinearMap.inl _ A B), L.comp (LinearMap.inr _ A B),fun X Y => ?_⟩
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := product_span L X Y
  change L (t,0) ∈ Submodule.span (ZMod 2) ((fun a => L (a,0)) '' X ∪ (fun b => L (0,b)) '' Y) ↔ _
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht

def carry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) : Rows n e :=
  ls.map (fun p => (p.1,f p.2))

theorem activeCarry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) (x : Inp n) :
    active (carry f ls) x = f '' active ls x := by
  ext y
  simp only [active,carry,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨i,⟨⟨j,u⟩,hu,h⟩,hi⟩
    cases h
    exact ⟨u,⟨j,hu,hi⟩,rfl⟩
  · rintro ⟨u,⟨j,hu,hj⟩,rfl⟩
    exact ⟨j,⟨(j,u),hu,rfl⟩,hj⟩

theorem activeAppend {n d} (a b : Rows n d) (x : Inp n) :
    active (a++b) x = active a x ∪ active b x := by
  ext y
  simp only [active,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
  aesop

def held {n d} (ls : List (Vec d × (Inp n → Prop))) (x : Inp n) : Set (Vec d) :=
  {y | ∃ f, (y,f) ∈ ls ∧ f x}

theorem replaceRows {n C} (m : ℕ) {d} (ls : Rows n d)
    (todo : List (Vec d × (Inp n → Prop))) (hm : todo.length = m)
    (hc : ∀ q ∈ todo, Rep C q.2) (t : Vec d) :
    Rep (ls.length+m*C) (fun x => t ∈ Submodule.span (ZMod 2) (active ls x ∪ held todo x)) := by
  classical
  induction m generalizing d with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp hm
    exact ⟨d,ls,t,by simp,fun x => by simp [he,held]⟩
  | succ m ih =>
    cases todo with
    | nil => simp at hm
    | cons q qs =>
      obtain ⟨d',inner,s,hsize,hrep⟩ := hc q (by simp)
      obtain ⟨D,L,R,hLR⟩ := plug q.1 t s
      let rem := qs.map (fun a => (L a.1,a.2))
      let base := carry L ls ++ carry R inner
      obtain ⟨dd,out,u,hlen,hout⟩ := ih base rem (by simpa [rem] using hm)
        (fun a h => by
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          exact hc z (List.mem_cons_of_mem _ hz)) (L t)
      refine ⟨dd,out,u,?_,fun x => ?_⟩
      · simp only [base,carry,List.length_append,List.length_map] at hlen
        rw [Nat.succ_mul]
        omega
      · have hrem : held rem x = L '' held qs x := by
          ext y
          simp only [held,rem,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
          constructor
          · rintro ⟨f,⟨⟨v,g⟩,hv,he⟩,hh⟩
            cases he
            exact ⟨v,⟨g,hv,hh⟩,rfl⟩
          · rintro ⟨v,⟨g,hv,hg⟩,rfl⟩
            exact ⟨g,⟨(v,g),hv,rfl⟩,hg⟩
        rw [hout]
        dsimp only [base]
        rw [activeAppend,activeCarry,activeCarry,hrem,
          Set.union_right_comm,← Set.image_union,hLR,hrep]
        apply Iff.of_eq
        congr 2
        ext y
        simp only [Set.mem_union,held,Set.mem_ofPred_eq,List.mem_cons]
        rcases q with ⟨v,f⟩
        dsimp
        grind

theorem repCongr {n C C'} {f g : Inp n → Prop} (h : Rep C f) (hC : C ≤ C')
    (he : ∀ x, f x ↔ g x) : Rep C' g := by
  obtain ⟨d,ls,t,hl,ht⟩ := h
  exact ⟨d,ls,t,hl.trans hC,fun x => (ht x).trans (he x)⟩

theorem repSpan {n C d I} [Fintype I] (v : I → Vec d) (t : Vec d) (f : I → Inp n → Prop)
    (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => t ∈ Submodule.span (ZMod 2) (v '' {i | f i x})) := by
  classical
  let ls := Finset.univ.toList.map (fun i => (v i,f i))
  apply repCongr (replaceRows (Fintype.card I) ([] : Rows n d) ls (by simp [ls])
    (fun q hq => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i) t) (by simp)
  intro x
  have he : held ls x = v '' {i | f i x} := by
    ext y
    simp only [held,ls,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,
      Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  simp [active,he]

theorem repAll {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∀ i, f i x) := by
  classical
  let e := Fintype.equivFin I
  let v (i : I) : Vec (Fintype.card I) := Pi.single (e i) 1
  let t : Vec (Fintype.card I) := fun _ => 1
  apply repCongr (repSpan v t f h) le_rfl
  intro x
  let S := Submodule.span (ZMod 2) (v '' {i | f i x})
  constructor
  · intro ht i
    by_contra hi
    let L := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (Fintype.card I) => ZMod 2) (e i)
    have hs : S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      change Pi.single (M := fun _ => ZMod 2) (e j) 1 (e i) = 0
      simp [e.injective.ne hij]
    exact one_ne_zero (show t (e i) = 0 from hs ht)
  · intro hall
    have he : ∑ i, v i = t := by
      funext j
      rw [Finset.sum_apply]
      change ∑ i, Pi.single (M := fun _ => ZMod 2) (e i) 1 j = _
      rw [e.sum_comp (fun z => Pi.single (M := fun _ => ZMod 2) z 1 j)]
      simp [Pi.single_apply,t]
    rw [← he]
    exact S.sum_mem (fun i _ => Submodule.subset_span ⟨i,hall i,rfl⟩)

theorem repAtom {n} (e : Fin n) : Rep 1 (fun x => x e = true) := by
  let t : Vec 1 := fun _ => 1
  refine ⟨1,[(e,t)],t,by simp,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    have he : active [(e,t)] x = ∅ := by ext y; simp [active,hn]
    simp [he] at h
    exact one_ne_zero (congrFun h 0)
  · exact Submodule.subset_span ⟨e,by simp,h⟩

theorem repConst {n C} (b : Prop) : Rep C (fun _ : Inp n => b) := by
  classical
  by_cases hb : b
  · exact ⟨0,[],0,by simp,fun _ => ⟨fun _ => hb,fun _ => Submodule.zero_mem _⟩⟩
  · refine ⟨1,[],fun _ => 1,by simp,fun x => ?_⟩
    have hn : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    simp [active,hn,hb]

def rowOn {E : Type} (z : E → Bool) (e : Bool ⊕ E) : Bool :=
  Sum.elim id z e

theorem assembleRows {E I : Type} [Fintype E] [Fintype I] {a d : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (rows : I → Fin a → Bool ⊕ E) :
    ∃ (s n : ℕ) (v : Fin s → Vec n) (τ : Vec n) (lab : Fin s → E),
      s ≤ Fintype.card I*a ∧ ∀ z : E → Bool,
        τ ∈ Submodule.span (ZMod 2) (v '' {j | z (lab j) = true}) ↔
          ∀ i, t ∈ Submodule.span (ZMod 2) (w '' {j | rowOn z (rows i j) = true}) := by
  classical
  let e := Fintype.equivFin E
  let p (i : I) (j : Fin a) (x : Inp (Fintype.card E)) := rowOn (x ∘ e) (rows i j) = true
  have hr (i : I) (j : Fin a) : Rep 1 (p i j) := by
    unfold p rowOn
    cases rows i j with
    | inl b => exact repConst (b = true)
    | inr u => exact repAtom (e u)
  have hprogram (i : I) : Rep a (fun x => t ∈ Submodule.span (ZMod 2) (w '' {j | p i j x})) := by
    simpa only [Fintype.card_fin,mul_one] using repSpan w t (p i) (hr i)
  obtain ⟨n,ls,τ,hlen,hx⟩ := repAll _ hprogram
  let lab (j : Fin ls.length) := e.symm (ls.get j).1
  refine ⟨ls.length,n,fun j => (ls.get j).2,τ,lab,hlen,?_⟩
  intro z
  let x : Inp (Fintype.card E) := z ∘ e.symm
  have hset : (fun j : Fin ls.length => (ls.get j).2) '' {j | z (lab j) = true} = active ls x := by
    ext u
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(ls.get j).1,by simp,hj⟩
    · rintro ⟨i,hi,hh⟩
      obtain ⟨j,he⟩ := List.mem_iff_get.mp hi
      refine ⟨j,?_,congrArg Prod.snd he⟩
      change z (e.symm (ls.get j).1) = true
      rw [he]
      exact hh
  rw [hset,hx]
  simp [p,x,Function.comp_def]

abbrev Node (u h M : ℕ) := Fin u ⊕ (Fin h × Fin M)
abbrev Cross (h M : ℕ) := {p : (Fin h × Fin M) × (Fin h × Fin M) // p.1.1 ≠ p.2.1}

def substitute {u h M} : Node u h M → Node u h M → Bool ⊕ Cross h M
  | .inl x, .inl y => .inl (decide (x ≠ y))
  | .inr x, .inr y => if hh : x.1 ≠ y.1 then .inr ⟨(x,y),hh⟩ else .inl false
  | .inl _, .inr _ => .inl true
  | .inr _, .inl _ => .inl true

def selected {u h M} (P : Fin h → Fin M) : Node u h M → Prop
  | .inl _ => True
  | .inr v => v.2 = P v.1

def colour {u h M} (y : Fin h × Fin M → Fin (h-1)) : Node u h M → Fin u ⊕ Fin (h-1)
  | .inl x => .inl x
  | .inr v => .inr (y v)

theorem substitutePos {u h M} (P : Fin h → Fin M) (p q : Node u h M)
    (hp : selected P p) (hq : selected P q) (hne : p ≠ q) :
    rowOn (fun e : Cross h M => decide (e.val.1.2 = P e.val.1.1 ∧ e.val.2.2 = P e.val.2.1))
      (substitute p q) = true := by
  cases p with
  | inl x =>
    cases q with
    | inl y => simpa [rowOn,substitute] using hne
    | inr y => rfl
  | inr x =>
    cases q with
    | inl y => rfl
    | inr y =>
      have hd : x.1 ≠ y.1 := by
        intro he
        exact hne (congrArg Sum.inr (Prod.ext he (hp.trans ((congrArg P he).trans hq.symm))))
      simp [rowOn,substitute,hd,show x.2 = P x.1 from hp,show y.2 = P y.1 from hq]

theorem substituteNeg {u h M} (y : Fin h × Fin M → Fin (h-1)) (p q : Node u h M)
    (hh : rowOn (fun e : Cross h M => decide (y e.val.1 ≠ y e.val.2)) (substitute p q) = true) :
    colour y p ≠ colour y q := by
  cases p with
  | inl a =>
    cases q with
    | inl b => simpa [rowOn,substitute,colour] using hh
    | inr b => simp [colour]
  | inr a =>
    cases q with
    | inl b => simp [colour]
    | inr b =>
      by_cases he : a.1 = b.1
      · simp [rowOn,substitute,he] at hh
      · simpa [rowOn,substitute,he,colour] using hh

open Finset
open scoped Classical

abbrev alphabet (u h M : ℕ) := (u+(h-1))*(h*M)
abbrev Seeds (q u h M : ℕ) := Fin q → Fin u × Fin (alphabet u h M)
def seedEq {u h M} :
    ((Fin u ⊕ Fin (h-1)) × (Fin h × Fin M)) ≃ Fin (alphabet u h M) :=
  (finSumFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

def readSeed {u h M} (z : Fin (alphabet u h M)) : Node u h M :=
  match (seedEq.symm z).1 with
  | .inl i => .inl i
  | .inr _ => .inr (seedEq.symm z).2

def placed {q u h M} (T : Finset (Fin q)) (p : Seeds q u h M) (v : Fin q) : Node u h M :=
  if v ∈ T then .inl (p v).1 else readSeed (p v).2

def balanced {h b} (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) :=
  ∀ i c, (univ.filter (fun j => y (i,j) = c)).card = b

def fullCol {u h M} (y : Fin h × Fin M → Fin (h-1)) (z : Fin (alphabet u h M)) :=
  finSumFinEquiv (colour y (readSeed z))

theorem fullBalance {u h b} (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) (hy : balanced y)
    (j : Fin (u+(h-1))) :
    (univ.filter (fun z => fullCol y z = j)).card = h*(b*(h-1)) := by
  classical
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [card_filter, ← seedEq.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,fullCol,readSeed,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  cases j with
  | inl c => simp [colour]
  | inr c =>
    have hc i : (∑ j, if y (i,j) = c then 1 else 0) = b := by
      simpa only [card_filter] using hy i c
    simp [colour,hc]
    ring

def posNode {u h M} (P : Fin h → Fin M) : Fin (u+h) ↪ Node u h M :=
  finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _)
      ⟨fun i => (i,P i),fun _ _ e => congrArg Prod.fst e⟩)

def fbin {u h} : Fin u ↪ Fin (u+h) :=
  Function.Embedding.inl.trans finSumFinEquiv.toEmbedding

def chooseSeed {u h M} (hard : Fin (h-1)) (base : Fin h × Fin M) (v : Node u h M) :
    Fin (alphabet u h M) := seedEq (match v with
    | .inl i => (.inl i,base)
    | .inr j => (.inr hard,j))

theorem readChoose {u h M} (hard : Fin (h-1)) (base : Fin h × Fin M) (v : Node u h M) :
    readSeed (chooseSeed hard base v) = v := by
  cases v <;> simp [readSeed,chooseSeed]

def seedBin {u h M} (P : Fin h → Fin M) (hard : Fin (h-1)) (base : Fin h × Fin M) :
    Fin (u+h) ↪ Fin (alphabet u h M) :=
  (posNode P).trans ⟨chooseSeed hard base,fun _ _ e =>
    (Function.LeftInverse.injective (readChoose hard base)) e⟩

abbrev pass {a d} (w : Fin a → Vec d) (t : Vec d) (ok : Fin a → Prop) :=
  t ∈ Submodule.span (ZMod 2) (w '' {j | ok j})

def posTest {h M} (P : Fin h → Fin M) (e : Cross h M) :=
  decide (e.val.1.2 = P e.val.1.1 ∧ e.val.2.2 = P e.val.2.1)

def negTest {h M} (y : Fin h × Fin M → Fin (h-1)) (e : Cross h M) :=
  decide (y e.val.1 ≠ y e.val.2)

def rowMap {q u h M a} (lab : Fin a → Fin q × Fin q) (T : Finset (Fin q))
    (p : Seeds q u h M) (j : Fin a) :=
  substitute (placed T p (lab j).1) (placed T p (lab j).2)

noncomputable def accepted {a d q} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (k : ℕ) := univ.filter fun K : Finset (Fin q) => K.card = k ∧
      pass w t (fun j => (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2)

theorem fromCover {q u h M a d} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (T : Finset (Fin q)) (p : Seeds q u h M) (P : Fin h → Fin M)
    (hard : Fin (h-1)) (base : Fin h × Fin M)
    (hh : covered (accepted w t lab (u+h)) T fbin (seedBin P hard base)
      (fun v => (p v).1) (fun v => (p v).2)) :
    pass w t (fun j => rowOn (posTest P) (rowMap lab T p j) = true) := by
  classical
  obtain ⟨K,hK,hit⟩ := hh
  obtain ⟨hcard,hmem⟩ := (mem_filter.mp hK).2
  have him (j : Fin (u+h)) : ∃ v : K, placed T p v = posNode P j := by
    obtain ⟨v,hv,ha|ha⟩ := hit j
    · obtain ⟨ht,rfl⟩ := ha
      exact ⟨⟨v,hv⟩,by simp [placed,ht,posNode,fbin]⟩
    · obtain ⟨ht,he⟩ := ha
      exact ⟨⟨v,hv⟩,by simp only [placed,ite_eq_right ht,he]; exact readChoose hard base _⟩
  choose inv he using him
  have hinj : Function.Injective inv := fun x y hh =>
    (posNode P).injective (by rw [← he x,← he y,hh])
  have hs := ((Fintype.bijective_iff_injective_and_card inv).2
    ⟨hinj,by simpa only [Fintype.card_fin,Fintype.card_coe] using hcard.symm⟩).2
  apply Submodule.span_mono (Set.image_mono _ ) hmem
  intro j hj
  obtain ⟨ha,hb,hd⟩ := hj
  obtain ⟨i,hi⟩ := hs ⟨_,ha⟩
  obtain ⟨l,hl⟩ := hs ⟨_,hb⟩
  have ha' := he i
  have hb' := he l
  rw [hi] at ha'
  rw [hl] at hb'
  have sel (z : Fin (u+h)) : selected P (posNode P z) := by
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective z
    cases z <;> simp [posNode,selected]; rfl
  apply substitutePos
  · exact ha' ▸ sel i
  · exact hb' ▸ sel l
  · rw [ha',hb']
    exact fun e => hd (congrArg Subtype.val (hi.symm.trans
      ((congrArg inv ((posNode P).injective e)).trans hl)))

theorem trialGrowth (v d n : ℕ) :
    v^(n+1)+(n+1)*d*v^n ≤ (v+d)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (v^(n+1)+(n+1)*d*v^n)*(v+d) := by
        simp only [pow_succ]
        nlinarith only [Nat.zero_le ((n+1)*d*v^n*d)]
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans_eq (pow_succ _ _).symm

theorem halfTrials {Z v Q : ℕ} (hv : v ≤ Z) (hQ : 0 < Q) (h : Z ≤ (Z-v)*Q) :
    2*v^Q ≤ Z^Q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hQ)
  have hh := Nat.mul_le_mul_right (v^n) (hv.trans h)
  have ht := trialGrowth v (Z-v) n
  rw [Nat.add_sub_of_le hv] at ht
  simp only [Nat.succ_eq_add_one] at hh ⊢
  rw [pow_succ v n] at ht ⊢
  nlinarith only [ht,hh]

theorem pickTrials {Ω P N : Type} [Fintype Ω] [Fintype P] [Fintype N]
    (A : P → Finset Ω) (B : N → Finset Ω) (Q q : ℕ)
    (hz : 0 < Fintype.card Ω) (hQ : 0 < Q) (hq : 0 < q)
    (hp : ∀ p, 4*(Fintype.card P*(Q*q))*(A p)ᶜ.card ≤ Fintype.card Ω)
    (hn : ∀ y, Fintype.card Ω ≤ (B y)ᶜ.card*Q)
    (hnum : 4*Fintype.card N ≤ 2^q) :
    ∃ f : Fin (Q*q) → Ω, (∀ p i, f i ∈ A p) ∧ ∀ y, ∃ i, f i ∉ B y := by
  classical
  let Z := Fintype.card Ω
  let u := univ.sup (fun p => (A p)ᶜ.card)
  let v := univ.sup (fun y => (B y).card)
  have hu : 4*(Fintype.card P*(Q*q))*u ≤ Z := sup_mem
    {x : ℕ | 4*(Fintype.card P*(Q*q))*x ≤ Z} (by simp)
    (fun x hx y hy => (le_total x y).elim (fun h => (sup_of_le_right h).symm ▸ hy)
      (fun h => (sup_of_le_left h).symm ▸ hx))
    _ _ (fun p _ => hp p)
  have hv : 2*v^Q ≤ Z^Q := sup_mem {x : ℕ | 2*x^Q ≤ Z^Q} (by simp [Nat.ne_of_gt hQ])
    (fun x hx y hy => (le_total x y).elim (fun h => (sup_of_le_right h).symm ▸ hy)
      (fun h => (sup_of_le_left h).symm ▸ hx))
    _ _ (fun y _ => halfTrials (B y).card_le_univ hQ (by simpa [card_compl] using hn y))
  have hbig : 4*Fintype.card N*v^(Q*q) ≤ Z^(Q*q) := calc
    _ ≤ 2^q*v^(Q*q) := Nat.mul_le_mul_right _ hnum
    _ = (2*v^Q)^q := by rw [mul_pow,pow_mul]
    _ ≤ (Z^Q)^q := Nat.pow_le_pow_left hv q
    _ = _ := (pow_mul ..).symm
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hQ hq))
  rw [hj] at hu hbig ⊢
  apply allInputs A B j u v (fun p => le_sup (f := fun z => (A z)ᶜ.card) (mem_univ p)) (fun y => le_sup (f := fun z => (B z).card) (mem_univ y))
  have hsmall := Nat.mul_le_mul_right (Z^j) hu
  have hz' : 0 < Z^(j+1) := pow_pos hz _
  change _ < Z^(j+1)
  change Fintype.card P*(j+1)*(u*Z^j) + Fintype.card N*v^(j+1) < Z^(j+1)
  simp only [Nat.succ_eq_add_one] at hsmall hbig
  nlinarith only [hsmall,hbig,hz',pow_succ Z j]

open Finset
open scoped Classical

theorem rootBounds {q k B : ℕ} (hB : 2 ≤ B) (hq : (B^8+1)^3 ≤ q) (hk : q < (k+1)^3) :
    ∃ b, B ≤ b ∧ b^8 ≤ k ∧ q ≤ b^48 := by
  have hex : ∃ b : ℕ, k < (b+1)^8 := ⟨k,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  let b := Nat.find hex
  have high : k < (b+1)^8 := Nat.find_spec hex
  have low : b^8 ≤ k := by
    cases he : b with
    | zero => simp
    | succ n =>
      have hh := Nat.find_min hex (m := n) (show n < b by omega)
      simpa using Nat.le_of_not_gt hh
  have hkB := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).1 (hq.trans hk.le)
  have h := (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).1
    (show B^8 ≤ (b+1)^8 from by omega)
  have hBb : B ≤ b := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left (by omega : b+1 ≤ B) 8
    omega
  refine ⟨b,hBb,low,?_⟩
  have hb : b+1 ≤ b^2 := by nlinarith [show 2 ≤ b by omega]
  calc
    q ≤ (k+1)^3 := hk.le
    _ ≤ ((b+1)^8)^3 := Nat.pow_le_pow_left high 3
    _ ≤ ((b^2)^8)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _
    _ = _ := by ring

theorem posBudget {b h q G : ℕ} (hb : 8 ≤ b) (hh : h-1 ≤ b) (hq : q ≤ b^48) :
    8*((b*(h-1))^h*(q^(G+1)*q)) ≤ b^(2*h+48*(G+2)+1) := by
  have hm : b*(h-1) ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_left b hh
  calc
    _ ≤ b*(((b^2)^h)*((b^48)^(G+2))) := by
      rw [← pow_succ]
      exact Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_left hq _))
    _ = _ := by rw [pow_succ b (2*h+48*(G+2)),pow_add b (2*h),pow_mul b 2,pow_mul b 48]; ring

theorem negBudget {b h q : ℕ} (hb : 2 ≤ b) (hh : h^3 ≤ b) (hq : b^8 ≤ q) :
    4*(h-1)^(h*(b*(h-1))) ≤ 2^q := by
  have hh' : h-1 ≤ 2^h := (Nat.sub_le ..).trans Nat.lt_two_pow_self.le
  have hsmall : h*(h*(b*(h-1))) ≤ b^2 := calc
    _ ≤ h*(h*(b*h)) := by gcongr; exact Nat.sub_le ..
    _ = h^3*b := by ring
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right b hh
  have hpow : b^2+2 ≤ b^8 := by
    have hstep := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 8)
    have hmul := Nat.mul_le_mul_left (b^2) hb
    have htwo : 2 ≤ b^2 := (show 2 ≤ b from hb).trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ b 2] at hstep
    nlinarith only [hstep,hmul,htwo]
  calc
    _ ≤ 4*(2^h)^(h*(b*(h-1))) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh' _)
    _ = 2^(2+h*(h*(b*(h-1)))) := by rw [pow_add 2 2,pow_mul 2 h]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem costContradiction {b q a G g : ℕ} (hb : 3 ≤ b) (hq : q ≤ b^48) (ha : a ≤ q^G)
    (hg : 2*(48*(2*G+2)+1) ≤ g) (hcoeff : (2^g-1).choose g ≤ b)
    (H : (b-1)^(g+1) ≤ (q^(G+1)*q*a)*(2^g-1).choose g) : False := by
  have hcost : (q^(G+1)*q*a)*(2^g-1).choose g ≤ b^(48*(2*G+2)+1) := calc
    _ ≤ (q^(G+1)*q*q^G)*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hcoeff
    _ = q^(2*G+2)*b := by rw [show 2*G+2 = (G+1+1)+G by omega,pow_add q (G+1+1),pow_succ q (G+1)]
    _ ≤ ((b^48)^(2*G+2))*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ = _ := by rw [pow_succ b (48*(2*G+2)),pow_mul b 48]
  have hb' : b ≤ (b-1)^2 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ b)
    nlinarith [show 2 ≤ b-1 by omega]
  have H' := ((H.trans hcost).trans (Nat.pow_le_pow_left hb' _)).trans
    (show ((b-1)^2)^(48*(2*G+2)+1) ≤ (b-1)^g by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hg)
  have pos : 0 < (b-1)^g := pow_pos (by omega) _
  rw [pow_succ] at H'
  nlinarith [Nat.mul_le_mul_left ((b-1)^g) (show 2 ≤ b-1 by omega)]

def row {s d : ℕ} (a : Fin s → Fin d → ZMod 2) (b : Fin s → ZMod 2) (j : Fin s) :
    Fin (d + 1) → ZMod 2 :=
  Fin.snoc (a j) (b j)

def target (d : ℕ) : Fin (d + 1) → ZMod 2 :=
  Fin.snoc (fun _ => 0) 1

theorem solvable_notMem {s d : ℕ} (a : Fin s → Fin d → ZMod 2) (b : Fin s → ZMod 2)
    (S : Set (Fin s)) (y : Fin d → ZMod 2)
    (hy : ∀ j ∈ S, ∑ t : Fin d, a j t * y t = b j) :
    target d ∉ Submodule.span (ZMod 2) (Set.image (row a b) S) := by
  intro hmem
  let φ : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ t : Fin d, v t.castSucc * y t + v (Fin.last d)
      map_add' := by
        intro u v
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc] }
  have hker : Submodule.span (ZMod 2) (Set.image (row a b) S) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    show φ (row a b j) = 0
    show ∑ t : Fin d, row a b j t.castSucc * y t + row a b j (Fin.last d) = 0
    unfold row
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hy j hj]
    exact CharTwo.add_self_eq_zero (b j)
  have h0 : φ (target d) = 0 := hker hmem
  have h1 : φ (target d) = 1 := by
    show ∑ t : Fin d, target d t.castSucc * y t + target d (Fin.last d) = 1
    unfold target
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, Finset.sum_const_zero, zero_add]
  rw [h1] at h0
  exact one_ne_zero h0

theorem notMem_solvable {s d : ℕ} (a : Fin s → Fin d → ZMod 2) (b : Fin s → ZMod 2)
    (S : Set (Fin s))
    (h : target d ∉ Submodule.span (ZMod 2) (Set.image (row a b) S)) :
    ∃ y : Fin d → ZMod 2, ∀ j ∈ S, ∑ t : Fin d, a j t * y t = b j := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hval : ∀ v : Fin (d + 1) → ZMod 2,
      f v = ∑ i : Fin (d + 1), v i * f (fun j => if i = j then 1 else 0) := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    rfl
  have hlast : (fun j : Fin (d + 1) => if Fin.last d = j then (1 : ZMod 2) else 0) = target d := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [target]
    · simp [target, (Fin.castSucc_ne_last i).symm]
  have hone : f (target d) = 1 := by
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h2 _ hf
  refine ⟨fun t => f (fun j => if t.castSucc = j then 1 else 0), ?_⟩
  intro j hj
  have hz : f (row a b j) = 0 := by
    have hm : f (row a b j) ∈ Submodule.map f (Submodule.span (ZMod 2) (Set.image (row a b) S)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩)
    rw [hmap] at hm
    exact (Submodule.mem_bot (ZMod 2)).mp hm
  rw [hval, Fin.sum_univ_castSucc, hlast, hone] at hz
  unfold row at hz
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hz
  have := eq_neg_of_add_eq_zero_left hz
  rw [this, ZMod.neg_eq_self_mod_two]

end PEqualNP.Outside.L_clb_852.Span

namespace PEqualNP.Outside.L_clb_852.Core

open Finset PEqualNP.Outside.L_clb_852.Span
open scoped Classical

noncomputable def injectiveColours {q : ℕ} (u : ℕ) (S : Finset (Fin q)) :
    Finset (Fin q → Fin u) :=
  univ.filter (fun x => Set.InjOn x (↑S : Set (Fin q)))

/-- Restrict trial placements to those that separate every pair of vertices in the core. -/
abbrev Trial {q : ℕ} (u h M : ℕ) (S : Finset (Fin q)) :=
  ↥(injectiveColours u S) × (Fin q → Fin (alphabet u h M))

def toSeed {q u h M : ℕ} {S : Finset (Fin q)} (p : Trial u h M S) : Seeds q u h M :=
  fun i => (p.1.val i, p.2 i)

theorem toSeed_inj {q u h M : ℕ} {S : Finset (Fin q)} :
    Function.Injective (@toSeed q u h M S) := by
  intro p r h
  apply Prod.ext
  · apply Subtype.ext
    funext j
    exact congrArg Prod.fst (congrFun h j)
  · funext j
    exact congrArg Prod.snd (congrFun h j)

theorem trials_nonempty {q u h M : ℕ} {S : Finset (Fin q)} (hs : S.card ≤ u)
    (hu : 0 < u) (hn : 0 < alphabet u h M) : Nonempty (Trial u h M S) := by
  classical
  have hc : Fintype.card ↥S ≤ Fintype.card (Fin u) := by simpa using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (i : Fin q) : Fin u := if hi : i ∈ S then e ⟨i,hi⟩ else ⟨0,hu⟩
  have hf : Set.InjOn f (↑S : Set (Fin q)) := by
    intro i hi j hj he
    change i ∈ S at hi
    change j ∈ S at hj
    have hh : e ⟨i,hi⟩ = e ⟨j,hj⟩ := by simpa [f, hi, hj] using he
    exact congrArg Subtype.val (e.injective hh)
  exact ⟨⟨⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,fun _ => ⟨0,hn⟩⟩⟩

noncomputable def coreLive {q u h M a d : ℕ} (w : Fin a → Vec d) (t : Vec d)
    (lab : Fin a → Fin q × Fin q) (S : Finset (Fin q)) (z : Cross h M → Bool) :
    Finset (Trial u h M S) :=
  univ.filter (fun p => pass w t (fun j => rowOn z (rowMap lab S (toSeed p) j) = true))

noncomputable def coreReject {q c a d : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (S : Finset (Fin q)) : Finset (Fin q → Fin c) :=
  univ.filter (fun x => Set.InjOn x (↑S : Set (Fin q)) ∧
    ¬ pass w t (fun j => x (lab j).1 ≠ x (lab j).2))

theorem trialPos {q u h M a d R b l : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (S : Finset (Fin q)) (P : Fin h → Fin M) (hard : Fin (h-1)) (base : Fin h × Fin M)
    (hs : HasLink (accepted w t lab (u+h)) (u+h) (2*R) S)
    (hr : 0 < R) (hS : S.card ≤ R) (hR : b*((l+1)*alphabet u h M) ≤ R)
    (hb : 2 ≤ b) (hn : 0 < alphabet u h M) :
    b^(l+1)*(coreLive (u := u) w t lab S (posTest P))ᶜ.card ≤
      (2*(l+1))^(l+1)*Fintype.card (Trial u h M S) := by
  classical
  let A := accepted w t lab (u+h)
  let hit := covered (c := u) A S fbin (seedBin P hard base)
  let bad (x : ↥(injectiveColours u S)) :=
    (univ.filter (fun z => ¬ hit x.val z)).card
  have fact (x : ↥(injectiveColours u S)) :
      b^(l+1)*bad x ≤ (2*(l+1))^(l+1)*(alphabet u h M)^q :=
    goodSlice A S S fbin (seedBin P hard base) x.val
      (mem_filter.mp x.property).2 Subset.rfl hs hr hS hR hb hn
  have inc : (coreLive (u := u) w t lab S (posTest P))ᶜ ⊆
      univ.filter (fun p : Trial u h M S => ¬ hit p.1.val p.2) := by
    intro p hp
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro hh
    apply mem_compl.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact fromCover w t lab S (toSeed p) P hard base hh
  have count :
      (univ.filter (fun p : Trial u h M S => ¬ hit p.1.val p.2)).card =
        ∑ x : ↥(injectiveColours u S), bad x := by
    simp only [bad, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  calc
    _ ≤ b^(l+1)*_ := Nat.mul_le_mul_left _ (card_le_card inc)
    _ = ∑ x : ↥(injectiveColours u S), b^(l+1)*bad x := by
      rw [count, Finset.mul_sum]
    _ ≤ ∑ _x : ↥(injectiveColours u S), (2*(l+1))^(l+1)*(alphabet u h M)^q :=
      sum_le_sum (fun x _ => fact x)
    _ = _ := by
      simp only [sum_const,Nat.nsmul_eq_mul,card_univ,Trial,Fintype.card_prod,
        Fintype.card_fun,Fintype.card_fin]
      ring

/-- A rejecting pullback with a rainbow core already belongs to the restricted trial space. -/
theorem trialNeg {q u h b a d Q : ℕ} (w : Fin a → Vec d) (t : Vec d)
    (lab : Fin a → Fin q × Fin q) (S : Finset (Fin q))
    (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) (hy : balanced y)
    (hc : 0 < u+(h-1)) (hsize : 2*(S.card*(h-1)) ≤ u+(h-1))
    (hneg : 2*(u+(h-1))^q ≤
      (coreReject (c := u+(h-1)) w t lab S).card * Q) :
    Fintype.card (Trial u h (b*(h-1)) S) ≤
      (coreLive (u := u) w t lab S (negTest y))ᶜ.card * Q := by
  classical
  let c := u+(h-1)
  let n := alphabet u h (b*(h-1))
  let N := coreReject (c := u+(h-1)) w t lab S
  let f : Fin u ↪ Fin c := Function.Embedding.inl.trans finSumFinEquiv.toEmbedding
  have perm (π : Equiv.Perm (Fin c)) x (hx : x ∈ N) : π ∘ x ∈ N := by
    obtain ⟨hi, hn⟩ := (mem_filter.mp hx).2
    have same : (fun j : Fin a => (π ∘ x) (lab j).1 ≠ (π ∘ x) (lab j).2) =
        (fun j : Fin a => x (lab j).1 ≠ x (lab j).2) := by
      funext j
      exact propext (not_congr π.injective.eq_iff)
    refine mem_filter.mpr ⟨mem_univ _,fun i hi' j hj' he => hi hi' hj' (π.injective he),?_⟩
    change ¬ PEqualNP.Outside.L_clb_852.Span.pass w t (fun j => (π ∘ x) (lab j).1 ≠ (π ∘ x) (lab j).2)
    rwa [same]
  let col (p : Seeds q u h (b*(h-1))) (i : Fin q) :=
    if i ∈ S then f (p i).1 else fullCol y (p i).2
  let bad := univ.filter (fun p : Seeds q u h (b*(h-1)) => col p ∈ N)
  have pulled : N.card*(u*n)^q ≤ 2*bad.card*c^q :=
    liftedRejections S N f (fullCol y) (fullBalance y hy) perm (by simpa [c] using hsize) hc
  let dead := (coreLive (u := u) w t lab S (negTest y))ᶜ
  have mem' (p : Seeds q u h (b*(h-1))) (hp : p ∈ bad) :
      Set.InjOn (col p) (↑S : Set (Fin q)) ∧
        ¬ pass w t (fun j => col p (lab j).1 ≠ col p (lab j).2) :=
    (mem_filter.mp (mem_filter.mp hp).2).2
  let liftBad (p : ↥bad) : ↥dead := by
    have hp := mem' p.val p.property
    have hi : Set.InjOn (fun i => (p.val i).1) (↑S : Set (Fin q)) := by
      intro i hi j hj he
      apply hp.1 hi hj
      change i ∈ S at hi
      change j ∈ S at hj
      simp [col,hi,hj,he]
    let p' : Trial u h (b*(h-1)) S :=
      (⟨fun i => (p.val i).1,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,fun i => (p.val i).2)
    refine ⟨p',mem_compl.mpr ?_⟩
    intro hz
    apply hp.2
    apply Submodule.span_mono (Set.image_mono ?_) ((mem_filter.mp hz).2)
    intro j hj
    change rowOn (negTest y) (rowMap lab S (toSeed p') j) = true at hj
    have hh := finSumFinEquiv.injective.ne (substituteNeg y _ _ hj)
    have he (v : Fin q) :
        finSumFinEquiv (colour y (placed S (toSeed p') v)) = col p.val v := by
      by_cases hv : v ∈ S <;> simp [placed,hv,col,f,fullCol,colour,toSeed,p']
    simpa only [Set.mem_ofPred_eq,he] using hh
  have lift_inj : Function.Injective liftBad := by
    intro p p' heq
    apply Subtype.ext
    have he := congrArg Subtype.val heq
    have ht := congrArg (@toSeed q u h (b*(h-1)) S) he
    funext i
    exact Prod.ext (congrArg Prod.fst (congrFun ht i)) (congrArg Prod.snd (congrFun ht i))
  have countBad : bad.card ≤ dead.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective liftBad lift_inj
  have countTotal : Fintype.card (Trial u h (b*(h-1)) S) ≤ (u*n)^q := by
    have H := Fintype.card_le_of_injective (@toSeed q u h (b*(h-1)) S)
      toSeed_inj
    simpa only [Seeds,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using H
  have bound : 2*c^q ≤ N.card*Q := hneg
  have hbig := (Nat.mul_le_mul_right ((u*n)^q) bound).trans
    (show N.card*Q*(u*n)^q ≤ (2*c^q)*(bad.card*Q) by
      calc
        _ = (N.card*(u*n)^q)*Q := by ring
        _ ≤ _ := (Nat.mul_le_mul_right Q pulled).trans_eq (by ring))
  exact countTotal.trans ((Nat.le_of_mul_le_mul_left hbig (by positivity)).trans
    (Nat.mul_le_mul_right Q countBad))

theorem smallCoreLoss {b r W U V : ℕ} (hb : 0 < b) (hr : (2*(2*r))^2 ≤ b)
    (hW : 8*W ≤ b^r) (H : b^(2*r)*U ≤ (2*(2*r))^(2*r)*V) : 4*W*U ≤ V := by
  have hpow : (2*(2*r))^(2*r) ≤ b^r := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hr _
  have hx : 4*W*(2*(2*r))^(2*r) ≤ b^(2*r) := calc
    _ ≤ b^r*b^r := Nat.mul_le_mul (by omega) hpow
    _ = _ := by rw [← pow_add]; congr 1 <;> omega
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hb (2*r))
  calc
    b^(2*r)*(4*W*U) = (4*W)*(b^(2*r)*U) := by ring
    _ ≤ (4*W)*((2*(2*r))^(2*r)*V) := Nat.mul_le_mul_left _ H
    _ = (4*W*(2*(2*r))^(2*r))*V := by ring
    _ ≤ b^(2*r)*V := Nat.mul_le_mul_right _ hx


theorem hardFloorCore {q u h b a d R r Q g : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (S : Finset (Fin q))
    (hs : HasLink (accepted w t lab (u+h)) (u+h) (2*R) S)
    (hb : 2 ≤ b) (hu : b ≤ u) (hg : 2^g+2 ≤ h)
    (hR : 0 < R) (hS : S.card ≤ R) (hSu : S.card ≤ u) (hr : 0 < r)
    (hn : b*((2*r)*alphabet u h (b*(h-1))) ≤ R)
    (hsize : 2*(S.card*(h-1)) ≤ u+(h-1))
    (hrb : (2*(2*r))^2 ≤ b)
    (hpW : 8*((b*(h-1))^h*(Q*q)) ≤ b^r)
    (hnum : 4*(h-1)^(h*(b*(h-1))) ≤ 2^q) (hQ : 0 < Q) (hq : 0 < q)
    (hneg : 2*(u+(h-1))^q ≤ (coreReject (c := u+(h-1)) w t lab S).card*Q) :
    (b-1)^(g+1) ≤ ((Q*q)*a)*(2^g-1).choose g := by
  classical
  let M := b*(h-1)
  let N := {y : Fin h × Fin M → Fin (h-1) // balanced y}
  let A (P : Fin h → Fin M) := coreLive (u := u) w t lab S (posTest P)
  let B (y : N) := coreLive (u := u) w t lab S (negTest y.val)
  have hp2 := Nat.two_pow_pos g
  have hh : 0 < h-1 := by omega
  have hm : 0 < M := Nat.mul_pos (by omega) hh
  have hc : 0 < u+(h-1) := by omega
  have ha : 0 < alphabet u h M := Nat.mul_pos hc (Nat.mul_pos (by omega) hm)
  have ht := trials_nonempty (h := h) (M := M) hSu (by omega) ha
  have hz : 0 < Fintype.card (Trial u h M S) := Fintype.card_pos_iff.mpr ht
  have hsplit : 2*r = (2*r-1)+1 := by omega
  have hp P : 4*(Fintype.card (Fin h → Fin M)*(Q*q))*(A P)ᶜ.card ≤
      Fintype.card (Trial u h M S) := by
    have H := trialPos w t lab S P ⟨0,hh⟩ (⟨0,by omega⟩,⟨0,hm⟩) hs hR hS
      (l := 2*r-1) (by rwa [← hsplit]) hb ha
    rw [← hsplit] at H
    rw [show Fintype.card (Fin h → Fin M) = M^h by simp]
    exact smallCoreLoss (by omega) hrb hpW H
  have hnN : 4*Fintype.card N ≤ 2^q := by
    apply le_trans (Nat.mul_le_mul_left 4 (Fintype.card_subtype_le _))
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hnum
  obtain ⟨f,hp',hn'⟩ := pickTrials A B Q q hz hQ hq
    (fun P => by simpa only [card_compl] using hp P)
    (fun y => by simpa only [card_compl] using trialNeg w t lab S y.val y.property hc hsize hneg) hnN
  obtain ⟨s,d',v,τ,labels,hcost,hz'⟩ := assembleRows w t (fun i => rowMap lab S (toSeed (f i)))
  have hpGate P := (hz' (posTest P)).2 (fun i => (mem_filter.mp (hp' P i)).2)
  have hnGate (y : N) : ¬pass v τ (fun j => negTest y.val (labels j) = true) := by
    obtain ⟨i,hi⟩ := hn' y
    exact fun ha => hi (mem_filter.mpr ⟨mem_univ _,(hz' _ |>.1 ha) i⟩)
  obtain ⟨_,χ,hy,_⟩ := encode hg (by omega : 0 < b)
  have hτ : τ ≠ 0 := by
    intro he
    apply hnGate ⟨χ (fun _ => ∅),hy _⟩
    rw [he]
    exact Submodule.zero_mem _
  have hh' := partiteFloor (ZMod 2) g h b s d' v τ (fun j => (labels j).val)
      hτ hg hb (fun j => (labels j).property)
      (fun P => by
        have he : {j | posTest P (labels j) = true} =
            {j | P (labels j).val.1.1 = (labels j).val.1.2 ∧ P (labels j).val.2.1 = (labels j).val.2.2} := by
          ext j
          simp only [Set.mem_ofPred_eq,posTest,decide_eq_true_eq]
          exact and_congr eq_comm eq_comm
        rw [← he]
        exact hpGate P)
      (fun y hy => by simpa only [negTest,PEqualNP.Outside.L_clb_852.Span.pass,decide_eq_true_eq] using hnGate ⟨y,hy⟩)
  exact hh'.trans (Nat.mul_le_mul_right _ (by simpa only [Fintype.card_fin] using hcost))


def floorBlocks (G : ℕ) : ℕ := 2*(48*(2*G+2)+1)

def floorParts (G : ℕ) : ℕ := 2^(floorBlocks G)+2

def floorTrials (G : ℕ) : ℕ := 2*floorParts G+48*(G+2)+1

def floorBase (G D : ℕ) : ℕ :=
  let g := floorBlocks G
  let h := floorParts G
  let r := floorTrials G
  8+h^3+(2^g-1).choose g+(D^2)^2+(2*(2*r))^2+D+
    2*(D*(h-1))+(2*r)*h*(h-1)+h

set_option maxRecDepth 4096 in
theorem goodCoreLowReject {q k a d G D b : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (S : Finset (Fin q)) (hs : S.card ≤ D)
    (hlink : HasLink (accepted w t lab k) k (2*(k*b^3)) S)
    (hBb : floorBase G D ≤ b) (hbk : b^8 ≤ k) (hqb : q ≤ b^48)
    (hkq : k ≤ q) (ha : a ≤ q^G) :
    (coreReject (c := k-1) w t lab S).card*q^(G+1) < 2*(k-1)^q := by
  classical
  by_contra! hneg
  let g := floorBlocks G
  let h := floorParts G
  let r := floorTrials G
  have hB : 8+h^3+(2^g-1).choose g+(D^2)^2+(2*(2*r))^2+D+
      2*(D*(h-1))+(2*r)*h*(h-1)+h ≤ b := by
    simpa only [g,h,r,floorBase] using hBb
  clear hBb
  have hb : 8 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hhb : h ≤ b := by omega
  have hh : 2 ≤ h := Nat.le_add_left 2 _
  have hrb : (2*(2*r))^2 ≤ b := by omega
  have hDb : D ≤ b := by omega
  have hsize0 : 2*(D*(h-1)) ≤ b := by omega
  have hseed : (2*r)*h*(h-1) ≤ b := by omega
  have hcub : h^3 ≤ b := by omega
  have hcoeff : (2^g-1).choose g ≤ b := by omega
  have hb2 : b^2 ≤ k := (Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 8)).trans hbk
  have hbig : b+h ≤ k := by nlinarith [Nat.mul_le_mul_left b (show 2 ≤ b by omega)]
  let u := k-h
  have hku : u+h = k := Nat.sub_add_cancel (by omega)
  have hu : b ≤ u := by omega
  let R := k*b^3
  have hR : 0 < R := Nat.mul_pos (by omega) (pow_pos hb0 _)
  have hSR : S.card ≤ R := (hs.trans hDb).trans
    ((show b ≤ k by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hb0 _)))
  have hseed' : b*((2*r)*alphabet u h (b*(h-1))) ≤ R := calc
    _ = (u+(h-1))*((2*r)*h*(h-1))*b^2 := by unfold alphabet; ring
    _ ≤ k*b*b^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hseed)
    _ = R := by dsimp only [R]; ring
  have hsize : 2*(S.card*(h-1)) ≤ u+(h-1) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hs)).trans (hsize0.trans (by omega))
  have hQ : 0 < q^(G+1) := pow_pos (by omega) _
  have hc : u+(h-1) = k-1 := by omega
  have HH := hardFloorCore (g := g) w t lab S (by simpa only [hku] using hlink)
    (by omega) hu (by rfl : 2^g+2 ≤ h) hR hSR (hs.trans (hDb.trans hu))
    (by dsimp only [r, floorTrials]; omega) hseed' hsize hrb
    (posBudget hb (by omega : h-1 ≤ b) hqb)
    (negBudget (by omega) hcub (hbk.trans hkq)) hQ (by omega)
    (by rw [hc]; exact hneg)
  exact costContradiction (by omega) hqb ha (by rfl : 2*(48*(2*G+2)+1) ≤ g) hcoeff HH

end PEqualNP.Outside.L_clb_852.Core

namespace PEqualNP.Outside.L_clb_852

/-! L-lib-3458: a family of finite sets each of size at most ℓ has p pairwise
disjoint members or a set of at most (p-1)ℓ points meeting every nonempty member.
Proof: a pairwise disjoint subfamily of nonempty members of maximum size. -/

theorem L3458 : ∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)),
  (∀ A ∈ F, A.card ≤ ℓ) →
  (∃ G ⊆ F, G.card = p ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∨
  (∃ U : Finset α, U.card ≤ (p - 1) * ℓ ∧ ∀ A ∈ F, A.Nonempty → (A ∩ U).Nonempty) := by
  intro α _ ℓ p F h
  classical
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image
    (F.powerset.filter (fun G : Finset (Finset α) =>
      (∀ A ∈ G, A.Nonempty) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B))
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hGF, hne, hdisj⟩ := Finset.mem_filter.mp hG
  rw [Finset.mem_powerset] at hGF
  by_cases hp : p ≤ G.card
  · left
    obtain ⟨G', hG'G, hcard⟩ := Finset.exists_subset_card_eq hp
    exact ⟨G', hG'G.trans hGF, hcard,
      fun A hA B hB hAB => hdisj A (hG'G hA) B (hG'G hB) hAB⟩
  · right
    refine ⟨G.biUnion id, ?_, ?_⟩
    · calc (G.biUnion id).card ≤ ∑ A ∈ G, (id A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ G, ℓ := Finset.sum_le_sum (fun A hA => h A (hGF hA))
        _ = G.card * ℓ := by simp
        _ ≤ (p - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    · intro A hA hAne
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have hAU : Disjoint A (G.biUnion id) := Finset.disjoint_iff_inter_eq_empty.mpr hcon
      have hAG : A ∉ G := by
        intro hAG
        obtain ⟨x, hx⟩ := hAne
        exact Finset.disjoint_left.mp hAU hx (Finset.mem_biUnion.mpr ⟨A, hAG, hx⟩)
      have hdA : ∀ B ∈ G, Disjoint A B := fun B hB =>
        hAU.mono_right (Finset.subset_biUnion_of_mem id hB)
      have hins : insert A G ∈ F.powerset.filter (fun G : Finset (Finset α) =>
          (∀ A ∈ G, A.Nonempty) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hGF), ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with hBA | hB
          · rw [hBA]; exact hAne
          · exact hne B hB
        · intro B hB C hC hBC
          rcases Finset.mem_insert.mp hB with hBA | hB <;>
            rcases Finset.mem_insert.mp hC with hCA | hC
          · exact absurd (hBA.trans hCA.symm) hBC
          · rw [hBA]; exact hdA C hC
          · rw [hCA]; exact (hdA B hB).symm
          · exact hdisj B hB C hC hBC
      have hle := hmax _ hins
      have hc : (insert A G).card = G.card + 1 := by simp [hAG]
      omega


/-! L-lib-3459: heavy point. If a nonempty set U meets every nonempty member of a family F,
some point of U lies in at least a 1/|U| share of the nonempty members of F. -/

theorem L3459 : ∀ {α : Type} [DecidableEq α] (U : Finset α) (F : Finset (Finset α)),
  U.Nonempty → (∀ A ∈ F, A.Nonempty → (A ∩ U).Nonempty) →
  ∃ a ∈ U, (F.filter (fun A => A.Nonempty)).card ≤ U.card * (F.filter (fun A => a ∈ A)).card := by
  intro α _ U F hU h
  obtain ⟨a, haU, hmax⟩ :=
    Finset.exists_max_image U (fun a => (F.filter (fun A => a ∈ A)).card) hU
  refine ⟨a, haU, ?_⟩
  have hsub : F.filter (fun A => A.Nonempty) ⊆ U.biUnion (fun b => F.filter (fun A => b ∈ A)) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    obtain ⟨b, hb⟩ := h A hA.1 hA.2
    rw [Finset.mem_inter] at hb
    rw [Finset.mem_biUnion]
    exact ⟨b, hb.2, Finset.mem_filter.mpr ⟨hA.1, hb.1⟩⟩
  calc (F.filter (fun A => A.Nonempty)).card
      ≤ (U.biUnion (fun b => F.filter (fun A => b ∈ A))).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ U, (F.filter (fun A => b ∈ A)).card := Finset.card_biUnion_le
    _ ≤ U.card • (F.filter (fun A => a ∈ A)).card := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = U.card * (F.filter (fun A => a ∈ A)).card := smul_eq_mul _ _


/-! L-lib-3460: the Erdos-Rado sunflower lemma in a plain finite form (a known result rebuilt).
Proof: induction on ℓ. L3458 gives p pairwise disjoint members (core ∅) or a small hitting set;
L3459 then gives a heavy point a; erase a, apply the induction hypothesis, insert a into the core.
A member ∅ is handled apart: it joins p - 1 disjoint nonempty members. -/

namespace Floor3460

theorem small_p {α : Type} [DecidableEq α] (p : ℕ) (F : Finset (Finset α)) (hp : p ≤ 1)
    (hF : 0 < F.card) :
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hF
  interval_cases p
  · exact ⟨∅, ∅, Finset.empty_subset _, rfl, by simp⟩
  · refine ⟨∅, {A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, ?_⟩
    intro B hB C hC hBC
    rw [Finset.mem_singleton] at hB hC
    exact absurd (hB.trans hC.symm) hBC

theorem lift {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)) (a : α)
    (hF : ∀ A ∈ F, A.card ≤ ℓ + 1)
    (IH : ∀ (G : Finset (Finset α)), (∀ A ∈ G, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < G.card →
      ∃ Y : Finset α, ∃ P ⊆ G, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y)
    (hd : ℓ.factorial * (p - 1) ^ ℓ < (F.filter (fun A => a ∈ A)).card) :
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  have hinj : Set.InjOn (fun A : Finset α => A.erase a)
      ((F.filter (fun A => a ∈ A) : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA B hB hAB
    have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have h := congrArg (insert a) hAB
    simp only at h
    rwa [Finset.insert_erase hA', Finset.insert_erase hB'] at h
  have hHcard : ((F.filter (fun A => a ∈ A)).image (fun A => A.erase a)).card
      = (F.filter (fun A => a ∈ A)).card := Finset.card_image_of_injOn hinj
  have hHle : ∀ B ∈ (F.filter (fun A => a ∈ A)).image (fun A => A.erase a), B.card ≤ ℓ := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_filter] at hA
    have := hF A hA.1
    rw [Finset.card_erase_of_mem hA.2]
    omega
  have hHa : ∀ B ∈ (F.filter (fun A => a ∈ A)).image (fun A => A.erase a), a ∉ B := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.notMem_erase a A
  obtain ⟨Y, Q, hQH, hQc, hQ⟩ := IH _ hHle (by rw [hHcard]; exact hd)
  have hinj2 : Set.InjOn (insert a) (Q : Set (Finset α)) := by
    intro B hB C hC hBC
    have hB' := hHa B (hQH (Finset.mem_coe.mp hB))
    have hC' := hHa C (hQH (Finset.mem_coe.mp hC))
    have h := congrArg (fun S => S.erase a) hBC
    rwa [Finset.erase_insert hB', Finset.erase_insert hC'] at h
  refine ⟨insert a Y, Q.image (insert a), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp (hQH hB)
    rw [Finset.mem_filter] at hA0
    rw [Finset.insert_erase hA0.2]
    exact hA0.1
  · rw [Finset.card_image_of_injOn hinj2, hQc]
  · intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    have hne : A' ≠ B' := fun h => hAB (h ▸ rfl)
    rw [← Finset.insert_inter_distrib, hQ A' hA' B' hB' hne]

theorem main {α : Type} [DecidableEq α] (ℓ : ℕ) : ∀ (p : ℕ) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < F.card →
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  induction ℓ with
  | zero =>
    intro p F hF hc
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hF A hA))
    have h1 := Finset.card_le_card hsub
    simp only [Nat.factorial_zero, pow_zero, Nat.mul_one, Finset.card_singleton] at hc h1
    omega
  | succ ℓ IH =>
    intro p F hF hc
    by_cases hp : p ≤ 1
    · exact small_p p F hp (by omega)
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hq1 : q + 2 - 1 = q + 1 := by omega
    have hq2 : q + 2 - 1 - 1 = q := by omega
    have hMpos : 0 < ℓ.factorial * (q + 1) ^ ℓ :=
      Nat.mul_pos (Nat.factorial_pos ℓ) (pow_pos (by omega) ℓ)
    have hc' : (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) < F.card := by
      have e : (ℓ + 1).factorial * (q + 2 - 1) ^ (ℓ + 1)
          = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by
        rw [hq1, Nat.factorial_succ, pow_succ]; ring
      rw [← e]; exact hc
    have hprod : 0 < (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hMpos
    by_cases he : (∅ : Finset α) ∈ F
    · have hF'c : (F.erase ∅).card + 1 = F.card := Finset.card_erase_add_one he
      have hF'le : ∀ A ∈ F.erase ∅, A.card ≤ ℓ + 1 :=
        fun A hA => hF A (Finset.mem_of_mem_erase hA)
      rcases PEqualNP.Outside.L_clb_852.L3458 (ℓ + 1) (q + 2 - 1) (F.erase ∅) hF'le with
        ⟨G, hGF, hGc, hG⟩ | ⟨U, hUc, hU⟩
      · have hGe : (∅ : Finset α) ∉ G := fun h => Finset.notMem_erase ∅ F (hGF h)
        refine ⟨∅, insert ∅ G, ?_, ?_, ?_⟩
        · exact Finset.insert_subset he (hGF.trans (Finset.erase_subset _ _))
        · rw [Finset.card_insert_of_notMem hGe, hGc]; omega
        · intro A hA B hB hAB
          rcases Finset.mem_insert.mp hA with rfl | hA <;>
            rcases Finset.mem_insert.mp hB with rfl | hB
          · exact absurd rfl hAB
          · simp
          · simp
          · exact Finset.disjoint_iff_inter_eq_empty.mp (hG A hA B hB hAB)
      · have hF'pos : 0 < (F.erase ∅).card := by omega
        obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hF'pos
        have hA0ne : A0.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA0)
        have hUne : U.Nonempty := by
          obtain ⟨x, hx⟩ := hU A0 hA0 hA0ne
          exact ⟨x, (Finset.mem_inter.mp hx).2⟩
        obtain ⟨a, _, ha⟩ := PEqualNP.Outside.L_clb_852.L3459 U (F.erase ∅) hUne hU
        have hfil : (F.erase ∅).filter (fun A => A.Nonempty) = F.erase ∅ := by
          apply Finset.filter_true_of_mem
          intro A hA
          exact Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)
        have hfa : ((F.erase ∅).filter (fun A => a ∈ A)).card ≤ (F.filter (fun A => a ∈ A)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        rw [hfil] at ha
        apply lift ℓ (q + 2) F a hF (IH (q + 2))
        rw [hq1]
        by_contra hd
        push_neg at hd
        rw [hq2] at hUc
        have h1 : (F.erase ∅).card ≤ (q * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) :=
          ha.trans (Nat.mul_le_mul hUc (hfa.trans hd))
        have h2 : (q * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) + (ℓ + 1) * (ℓ.factorial * (q + 1) ^ ℓ)
            = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by ring
        have h3 : 0 < (ℓ + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := Nat.mul_pos (by omega) hMpos
        omega
    · rcases PEqualNP.Outside.L_clb_852.L3458 (ℓ + 1) (q + 2) F hF with ⟨G, hGF, hGc, hG⟩ | ⟨U, hUc, hU⟩
      · exact ⟨∅, G, hGF, hGc,
          fun A hA B hB hAB => Finset.disjoint_iff_inter_eq_empty.mp (hG A hA B hB hAB)⟩
      · have hFpos : 0 < F.card := by omega
        obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hFpos
        have hA0ne : A0.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hA0))
        have hUne : U.Nonempty := by
          obtain ⟨x, hx⟩ := hU A0 hA0 hA0ne
          exact ⟨x, (Finset.mem_inter.mp hx).2⟩
        obtain ⟨a, _, ha⟩ := PEqualNP.Outside.L_clb_852.L3459 U F hUne hU
        have hfil : F.filter (fun A => A.Nonempty) = F := by
          apply Finset.filter_true_of_mem
          intro A hA
          exact Finset.nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hA))
        rw [hfil] at ha
        apply lift ℓ (q + 2) F a hF (IH (q + 2))
        rw [hq1]
        by_contra hd
        push_neg at hd
        rw [hq1] at hUc
        have h1 : F.card ≤ ((q + 1) * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) :=
          ha.trans (Nat.mul_le_mul hUc hd)
        have h2 : ((q + 1) * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ)
            = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by ring
        omega

end Floor3460

theorem L3460 : ∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)),
  (∀ A ∈ F, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < F.card →
  ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  intro α _ ℓ p F
  exact PEqualNP.Outside.L_clb_852.Floor3460.main ℓ p F


/-! L-lib-3461: the pluck closure (a known result rebuilt; conjecture until checked).
Proof: induction on a bound n for |A|. If |A| ≤ ℓ!(p-1)^ℓ keep A with the empty list. Otherwise L3460
gives a sunflower P ⊆ A of p petals with core Y; pass to B = insert Y (A \ P), which is smaller since
p ≥ 2, apply the induction hypothesis to B and prepend (Y, P) to its list. The transfer clause composes:
a T-set of B is Y (then a petal has T, or (Y, P) is a witness) or a member of A. -/

namespace Floor3461

def Concl {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α)) : Prop :=
  ∃ (A' : Finset (Finset α)) (L : List (Finset α × Finset (Finset α))),
    A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ Z ∈ A, ∃ Z' ∈ A', Z' ⊆ Z) ∧ L.length ≤ A.card ∧
    (∀ q ∈ L, q.2.card = p ∧ (∀ Z ∈ q.2, Z.card ≤ ℓ) ∧
      ∀ Z₁ ∈ q.2, ∀ Z₂ ∈ q.2, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = q.1) ∧
    (∀ T : Finset α → Prop, (∃ Z' ∈ A', T Z') →
      (∃ Z ∈ A, T Z) ∨ ∃ q ∈ L, T q.1 ∧ ∀ Z ∈ q.2, ¬ T Z)

theorem base {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α))
    (hc : A.card ≤ ℓ.factorial * (p - 1) ^ ℓ) (hZ : ∀ Z ∈ A, Z.card ≤ ℓ) : Concl ℓ p A :=
  ⟨A, [], hc, hZ, fun Z hZA => ⟨Z, hZA, subset_refl Z⟩, by simp, by simp, fun _ hT => Or.inl hT⟩

theorem step {α : Type} [DecidableEq α] (ℓ p : ℕ) (hp : 2 ≤ p) : ∀ (n : ℕ) (A : Finset (Finset α)),
    A.card ≤ n → (∀ Z ∈ A, Z.card ≤ ℓ) → Concl ℓ p A := by
  intro n
  induction n with
  | zero =>
    intro A hA hZ
    exact base ℓ p A (by omega) hZ
  | succ n IH =>
    intro A hAn hZ
    by_cases hc : A.card ≤ ℓ.factorial * (p - 1) ^ ℓ
    · exact base ℓ p A hc hZ
    push_neg at hc
    obtain ⟨Y, P, hPA, hPc, hPY⟩ := PEqualNP.Outside.L_clb_852.L3460 ℓ p A hZ hc
    have hYsub : ∀ Z ∈ P, Y ⊆ Z := by
      intro Z hZP
      have hne : (P.erase Z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hZP]; omega
      obtain ⟨W, hW⟩ := hne
      rw [← hPY Z hZP W (Finset.mem_of_mem_erase hW) (Finset.ne_of_mem_erase hW).symm]
      exact Finset.inter_subset_left
    have hPne : P.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨Z0, hZ0⟩ := hPne
    have hYc : Y.card ≤ ℓ := (Finset.card_le_card (hYsub Z0 hZ0)).trans (hZ Z0 (hPA hZ0))
    have hBZ : ∀ Z ∈ insert Y (A \ P), Z.card ≤ ℓ := by
      intro Z hZB
      rcases Finset.mem_insert.mp hZB with h | h
      · rw [h]; exact hYc
      · exact hZ Z (Finset.mem_sdiff.mp h).1
    have hBc : (insert Y (A \ P)).card < A.card := by
      have h1 : (insert Y (A \ P)).card ≤ (A \ P).card + 1 := Finset.card_insert_le _ _
      have h2 : (A \ P).card + P.card = A.card := Finset.card_sdiff_add_card_eq_card hPA
      omega
    obtain ⟨A', L', h1, h2, h3, h4, h5, h6⟩ := IH (insert Y (A \ P)) (by omega) hBZ
    refine ⟨A', (Y, P) :: L', h1, h2, ?_, ?_, ?_, ?_⟩
    · intro Z hZA
      by_cases hZP : Z ∈ P
      · obtain ⟨Z', hZ', hZ'Y⟩ := h3 Y (Finset.mem_insert_self _ _)
        exact ⟨Z', hZ', hZ'Y.trans (hYsub Z hZP)⟩
      · exact h3 Z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hZA, hZP⟩))
    · simp only [List.length_cons]; omega
    · intro q hq
      rcases List.mem_cons.mp hq with h | h
      · rw [h]; exact ⟨hPc, fun Z hZ' => hZ Z (hPA hZ'), hPY⟩
      · exact h5 q h
    · intro T hT
      rcases h6 T hT with ⟨Z, hZB, hTZ⟩ | ⟨q, hq, hq'⟩
      · rcases Finset.mem_insert.mp hZB with h | h
        · by_cases hex : ∃ W ∈ P, T W
          · obtain ⟨W, hW, hTW⟩ := hex
            exact Or.inl ⟨W, hPA hW, hTW⟩
          · push_neg at hex
            rw [h] at hTZ
            exact Or.inr ⟨(Y, P), by simp, hTZ, hex⟩
        · exact Or.inl ⟨Z, (Finset.mem_sdiff.mp h).1, hTZ⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

end Floor3461

theorem L3461 :
∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α)),
  2 ≤ p → (∀ Z ∈ A, Z.card ≤ ℓ) →
  ∃ (A' : Finset (Finset α)) (L : List (Finset α × Finset (Finset α))),
    A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ Z ∈ A, ∃ Z' ∈ A', Z' ⊆ Z) ∧ L.length ≤ A.card ∧
    (∀ q ∈ L, q.2.card = p ∧ (∀ Z ∈ q.2, Z.card ≤ ℓ) ∧
      ∀ Z₁ ∈ q.2, ∀ Z₂ ∈ q.2, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = q.1) ∧
    (∀ T : Finset α → Prop, (∃ Z' ∈ A', T Z') →
      (∃ Z ∈ A, T Z) ∨ ∃ q ∈ L, T q.1 ∧ ∀ Z ∈ q.2, ¬ T Z)
 := by
  intro α _ ℓ p A hp hZ
  exact PEqualNP.Outside.L_clb_852.Floor3461.step ℓ p hp A.card A le_rfl hZ


/-!
Row L-lib-3464 (one-petal step): if membership in `E` does not depend on the colours of `Z \ Y`
and every member is injective on `Y`, at most half of `E` fails to be injective on `Z`.
Double counting: for a pair `(x, y)` with `x ∈ Z \ Y`, overwriting the colour at `x` is an
injection `Fin c × {f ∈ E | f x = f y} → E`; then a union bound over the pairs of `Z` that are
not inside `Y`, as in L-lib-3463.
-/

namespace Floor3464

/-- The members of `E` that agree on the two points of the pair `p`. -/
def S {n c : ℕ} (E : Finset (Fin n → Fin c)) (p : Fin n × Fin n) : Finset (Fin n → Fin c) :=
  E.filter (fun f => f p.1 = f p.2)

/-- Recolouring the free point `x` injects `Fin c × {f ∈ E | f x = f y}` into `E`. -/
theorem collision_le {n c : ℕ} (W : Finset (Fin n)) (E : Finset (Fin n → Fin c))
    (hE : ∀ f g : Fin n → Fin c, (∀ a, a ∉ W → f a = g a) → (f ∈ E ↔ g ∈ E))
    (x y : Fin n) (hx : x ∈ W) (hxy : x ≠ y) :
    c * (E.filter (fun f => f x = f y)).card ≤ E.card := by
  have hcard : ((Finset.univ : Finset (Fin c)) ×ˢ (E.filter (fun f => f x = f y))).card
      = c * (E.filter (fun f => f x = f y)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q => Function.update q.2 x q.1)
  · intro q hq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hq
    have hq2 : q.2 ∈ E := hq.2.1
    refine (hE q.2 (Function.update q.2 x q.1) ?_).mp hq2
    intro a ha
    have hax : a ≠ x := fun h => ha (h ▸ hx)
    rw [Function.update_of_ne hax]
  · intro q hq r hr h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hq hr
    have h' : Function.update q.2 x q.1 = Function.update r.2 x r.1 := h
    have hx1 : q.1 = r.1 := by
      have := congrFun h' x
      simpa using this
    have hy1 : q.2 y = r.2 y := by
      have := congrFun h' y
      rwa [Function.update_of_ne hxy.symm, Function.update_of_ne hxy.symm] at this
    have h2 : q.2 = r.2 := by
      funext a
      by_cases hax : a = x
      · subst hax
        rw [hq.2.2, hr.2.2, hy1]
      · have := congrFun h' a
        rwa [Function.update_of_ne hax, Function.update_of_ne hax] at this
    exact Prod.ext hx1 h2

end Floor3464



/-!
Row L-lib-3465 (sunflower negatives): induction over the petals with L-lib-3464 as the step.
`E Q` = colourings injective on the core `Y` and not injective on every petal of `Q`. Membership
in `E Q` depends only on colours on `Y` and the petals of `Q`; a new petal `Z ∉ Q` meets each of
them exactly in `Y`, so `E Q` is closed under recolouring `Z \ Y`, and L-lib-3464 halves it.
`Y ⊆ Z` for every petal comes from `2 ≤ p`: `Y = Z ∩ Z'` for any other petal `Z'`.
-/

namespace Floor3465

/-- Colourings injective on `Y` and not injective on any petal of `Q`. -/
def E {n : ℕ} (c : ℕ) (Y : Finset (Fin n)) (Q : Finset (Finset (Fin n))) :
    Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun f : Fin n → Fin c =>
    (∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) ∧
    ∀ Z ∈ Q, ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)

theorem injOn_congr {n c : ℕ} (S : Finset (Fin n)) (f g : Fin n → Fin c)
    (h : ∀ a ∈ S, f a = g a) :
    (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) ↔ (∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) := by
  constructor <;> intro H a ha b hb hab
  · exact H a ha b hb (by rw [h a ha, h b hb]; exact hab)
  · exact H a ha b hb (by rw [← h a ha, ← h b hb]; exact hab)

theorem E_insert {n c : ℕ} (Y Z : Finset (Fin n)) (Q : Finset (Finset (Fin n))) :
    E c Y (insert Z Q) = (E c Y Q).filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) := by
  ext f
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
  tauto

end Floor3465

namespace Petal

open Finset
open scoped Classical

/-- A fresh petal loses at most one colour's worth of probability per candidate pair. -/
theorem onePetal {n c D : ℕ} (Y Z : Finset (Fin n)) (E : Finset (Fin n → Fin c))
    (hZ : Z.card ≤ D)
    (hE : ∀ f g : Fin n → Fin c, (∀ a, a ∉ Z \ Y → f a = g a) → (f ∈ E ↔ g ∈ E))
    (hY : ∀ f ∈ E, ∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) :
    c * (E.filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card ≤ D^2 * E.card := by
  classical
  let Q := ((Z \ Y) ×ˢ Z).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let hit (p : Fin n × Fin n) := E.filter (fun f => f p.1 = f p.2)
  have incl : E.filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ⊆ Q.biUnion hit := by
    intro f hf
    obtain ⟨hfE,hbad⟩ := mem_filter.mp hf
    push_neg at hbad
    obtain ⟨x,hx,y,hy,he,hne⟩ := hbad
    apply mem_biUnion.mpr
    by_cases hxy : x ∈ Y
    · have hyy : y ∉ Y := fun hz => hne (hY f hfE x hxy y hz he)
      exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hy,hyy⟩,hx⟩,hne.symm⟩,
        mem_filter.mpr ⟨hfE,he.symm⟩⟩
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hxy⟩,hy⟩,hne⟩,
        mem_filter.mpr ⟨hfE,he⟩⟩
  have countHit p (hp : p ∈ Q) : c*(hit p).card ≤ E.card :=
    PEqualNP.Outside.L_clb_852.Floor3464.collision_le (Z \ Y) E hE _ _
      (mem_product.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
  have countQ : Q.card ≤ D^2 := calc
    _ ≤ ((Z \ Y) ×ˢ Z).card := card_filter_le _ _
    _ = (Z \ Y).card*Z.card := card_product ..
    _ ≤ D^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans hZ) hZ
  calc
    _ ≤ c*(Q.biUnion hit).card := Nat.mul_le_mul_left _ (card_le_card incl)
    _ ≤ c*∑ p ∈ Q, (hit p).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p ∈ Q, c*(hit p).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ Q, E.card := sum_le_sum countHit
    _ = Q.card*E.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ countQ

/-- The probability factors across the disjoint parts of the petals. -/
theorem petalLoss {n c D : ℕ} (Y : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hZ : ∀ Z ∈ P, Z.card ≤ D)
    (hsun : ∀ Z₁ ∈ P, ∀ Z₂ ∈ P, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = Y) :
    (PEqualNP.Outside.L_clb_852.Floor3465.E c Y P).card*c^P.card ≤ (D^2)^P.card*c^n := by
  classical
  open PEqualNP.Outside.L_clb_852.Floor3465 in
  suffices H : ∀ Q : Finset (Finset (Fin n)), Q ⊆ P →
      (E c Y Q).card*c^Q.card ≤ (D^2)^Q.card*c^n from H P Subset.rfl
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    simp only [card_empty,pow_zero,mul_one,one_mul]
    exact (card_le_card (filter_subset _ _)).trans_eq (by simp [Fintype.card_fun])
  | @insert Z Q hZQ ih =>
    intro hsub
    have hZP : Z ∈ P := hsub (mem_insert_self _ _)
    have hQP : Q ⊆ P := (subset_insert _ _).trans hsub
    have hclos : ∀ f g : Fin n → Fin c, (∀ a, a ∉ Z \ Y → f a = g a) →
        (f ∈ E c Y Q ↔ g ∈ E c Y Q) := by
      intro f g hfg
      have hY : ∀ a ∈ Y, f a = g a := fun a ha => hfg a (fun h => (mem_sdiff.mp h).2 ha)
      have hQ' : ∀ Z' ∈ Q, ∀ a ∈ Z', f a = g a := by
        intro Z' hZ' a ha
        apply hfg a
        obtain this := hsun Z hZP Z' (hQP hZ') (fun he => hZQ (he ▸ hZ'))
        exact fun h => (mem_sdiff.mp h).2 (this ▸ mem_inter.mpr ⟨(mem_sdiff.mp h).1,ha⟩)
      simp only [E,mem_filter,mem_univ,true_and]
      exact and_congr (injOn_congr Y f g hY)
        (forall₂_congr fun Z' hZ' => not_congr (injOn_congr Z' f g (hQ' Z' hZ')))
    have hstep := onePetal Y Z (E c Y Q) (hZ Z hZP) hclos
      (fun f hf => (mem_filter.mp hf).2.1)
    rw [E_insert,card_insert_of_notMem hZQ,pow_succ,pow_succ]
    calc
      _ = (c*((E c Y Q).filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card)*c^Q.card := by ring
      _ ≤ (D^2)*((E c Y Q).card*c^Q.card) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hstep
      _ ≤ (D^2)*((D^2)^Q.card*c^n) := Nat.mul_le_mul_left _ (ih hQP)
      _ = _ := by ring

end Petal

end PEqualNP.Outside.L_clb_852

namespace PEqualNP.Outside.L_clb_852.Approximation

open Finset PEqualNP.Outside.L_clb_852.Core PEqualNP.Outside.L_clb_852.Petal PEqualNP.Outside.L_clb_852.Span
open scoped Classical

noncomputable def cores {q : ℕ} (D k R : ℕ) (A : Finset (Finset (Fin q))) :
    Finset (Finset (Fin q)) :=
  univ.filter (fun S => S.card ≤ D ∧ HasLink A k R S)

noncomputable def uncovered {q : ℕ} (A L : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  A.filter (fun K => ∀ S ∈ L, ¬ S ⊆ K)

theorem weightedUnion {α β : Type} [DecidableEq β] (F : Finset α) (B : α → Finset β)
    {w z : ℕ} (h : ∀ i ∈ F, (B i).card*w ≤ z) :
    (F.biUnion B).card*w ≤ F.card*z := by
  calc
    _ ≤ (∑ i ∈ F, (B i).card)*w := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ F, (B i).card*w := Finset.sum_mul ..
    _ ≤ ∑ _i ∈ F, z := sum_le_sum h
    _ = _ := by simp

theorem coreCount {q D : ℕ} (hq : D+1 ≤ q) (L : Finset (Finset (Fin q)))
    (hL : ∀ S ∈ L, S.card ≤ D) : L.card ≤ q^(D+1) := by
  classical
  let A (i : ℕ) := (univ : Finset (Fin q)).powersetCard i
  have incl : L ⊆ (range (D+1)).biUnion A := by
    intro S hS
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (by have := hL S hS; omega),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have count i (hi : i ∈ range (D+1)) : (A i).card*1 ≤ q^D := by
    rw [mul_one,show (A i).card = q.choose i by simp [A]]
    exact (Nat.choose_le_pow q i).trans (Nat.pow_le_pow_right (by omega) (by
      have := mem_range.mp hi
      omega))
  calc
    _ ≤ ((range (D+1)).biUnion A).card := card_le_card incl
    _ ≤ (D+1)*q^D := by simpa using weightedUnion (range (D+1)) A count
    _ ≤ _ := by rw [pow_succ,mul_comm (q^D) q]; exact Nat.mul_le_mul_right _ hq

/-- If the uncovered accepted sets were too numerous, they would contain another spread core. -/
theorem positiveBound {q k b D G R : ℕ} (A : Finset (Finset (Fin q)))
    (hk : k ≤ q) (hR : 0 < R) (hb : 1 < b) (hq : 0 < q)
    (hscale : b*(R*k) ≤ q) (hqb : q^(G+1) ≤ b^D)
    (hA : ∀ K ∈ A, K.card = k) :
    (uncovered A (cores D k R A)).card*q^(G+1) ≤ q.choose k := by
  classical
  by_contra! hbad
  let E := uncovered A (cores D k R A)
  have he : q.choose k ≤ b^D*E.card := calc
    _ ≤ E.card*q^(G+1) := hbad.le
    _ ≤ _ := by rw [mul_comm (b^D)]; exact Nat.mul_le_mul_left _ hqb
  have he' : E ⊆ A := filter_subset ..
  obtain ⟨S,hS,hdegree,hspread⟩ := boundedCore hk hR hb hscale hq E (fun K hK => hA K (he' hK)) he
  obtain ⟨F,hF,hMem,hBound⟩ := extractLink E S (fun K hK => hA K (he' hK)) hdegree hspread
  have hlink : HasLink A k R S := ⟨F,hF,fun L hL =>
    ⟨(hMem L hL).1,(hMem L hL).2.1,he' (hMem L hL).2.2⟩,hBound⟩
  have hC : S ∈ cores D k R A := mem_filter.mpr ⟨mem_univ _,hS,hlink⟩
  obtain ⟨K,hK⟩ := card_pos.mp hdegree
  obtain ⟨hKE,hSK⟩ := mem_filter.mp hK
  exact (mem_filter.mp hKE).2 S hC hSK

def rainbow {q c : ℕ} (x : Fin q → Fin c) (S : Finset (Fin q)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j

theorem rainbow_iff_injOn {q c : ℕ} (x : Fin q → Fin c) (S : Finset (Fin q)) :
    rainbow x S ↔ Set.InjOn x (↑S : Set (Fin q)) :=
  ⟨fun h _ hi _ hj he => h _ hi _ hj he, fun h _ hi _ hj he => h hi hj he⟩

noncomputable def negatives {q c a d : ℕ} (w : Fin a → Vec d) (t : Vec d)
    (lab : Fin a → Fin q × Fin q) (L : Finset (Finset (Fin q))) : Finset (Fin q → Fin c) :=
  univ.filter (fun x => (∃ S ∈ L, rainbow x S) ∧
    ¬ pass w t (fun j => x (lab j).1 ≠ x (lab j).2))

/-- Share the negative error budget between the original cores and the sunflower replacements. -/
theorem negativeBound {q c a d D G p : ℕ} (w : Fin a → Vec d) (t : Vec d)
    (lab : Fin a → Fin q × Fin q) (L L' : Finset (Finset (Fin q)))
    (J : List (Finset (Fin q) × Finset (Finset (Fin q))))
    (hq : 2 ≤ q) (hc : 0 < c) (hL : L.card ≤ q^(D+1)) (hLen : J.length ≤ L.card)
    (hSun : ∀ z ∈ J, z.2.card = p ∧ (∀ Z ∈ z.2, Z.card ≤ D) ∧
      ∀ Z₁ ∈ z.2, ∀ Z₂ ∈ z.2, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = z.1)
    (hTransfer : ∀ T : Finset (Fin q) → Prop, (∃ Z' ∈ L', T Z') →
      (∃ Z ∈ L, T Z) ∨ ∃ z ∈ J, T z.1 ∧ ∀ Z ∈ z.2, ¬ T Z)
    (hCore : ∀ S ∈ L, (coreReject (c := c) w t lab S).card*q^((G+D+4)+1) ≤ 2*c^q)
    (hp : 2*q^(G+D+2)*(D^2)^p ≤ c^p) :
    (negatives (c := c) w t lab L').card*q^(G+1) ≤ c^q := by
  classical
  let A := L.biUnion (coreReject (c := c) w t lab)
  let B := J.toFinset.biUnion (fun z => PEqualNP.Outside.L_clb_852.Floor3465.E c z.1 z.2)
  have incl : negatives (c := c) w t lab L' ⊆ A ∪ B := by
    intro x h
    obtain ⟨hL', hpass⟩ := (mem_filter.mp h).2
    apply mem_union.mpr
    rcases hTransfer (rainbow x) hL' with ⟨S,hSL,hx⟩ | ⟨z,hz,hx,hn⟩
    · exact Or.inl (mem_biUnion.mpr ⟨S,hSL,mem_filter.mpr
        ⟨mem_univ _,(rainbow_iff_injOn x S).mp hx,hpass⟩⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,
        mem_filter.mpr ⟨mem_univ _,hx,hn⟩⟩)
  have const : 4*q^(G+D+2) ≤ q^((G+D+4)+1) := calc
    _ ≤ q^2*q^(G+D+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
    _ = q^(G+D+4) := by rw [← pow_add]; congr 1 <;> omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have powers : q^(D+1)*q^(G+1) = q^(G+D+2) := by rw [← pow_add]; congr 1 <;> omega
  have aCount := (weightedUnion L (coreReject (c := c) w t lab) hCore).trans
    (Nat.mul_le_mul_right _ hL)
  have aHalf : 2*A.card*q^(G+1) ≤ c^q := by
    have hm : 0 < 2*q^(D+1) := Nat.mul_pos (by decide) (pow_pos (by omega) _)
    refine Nat.le_of_mul_le_mul_right ?_ hm
    calc
      _ = A.card*(4*q^(G+D+2)) := by rw [← powers]; ring
      _ ≤ A.card*q^((G+D+4)+1) := Nat.mul_le_mul_left _ const
      _ ≤ q^(D+1)*(2*c^q) := aCount
      _ = _ := by ring
  have jCount : J.toFinset.card ≤ q^(D+1) := (List.toFinset_card_le J).trans (hLen.trans hL)
  have bCount :
      B.card*c^p ≤ q^(D+1)*((D^2)^p*c^q) := by
    apply (weightedUnion J.toFinset (fun z => PEqualNP.Outside.L_clb_852.Floor3465.E c z.1 z.2) ?_).trans
    · exact Nat.mul_le_mul_right _ jCount
    · intro z hz
      obtain ⟨he,hZ,hI⟩ := hSun z (List.mem_toFinset.mp hz)
      simpa only [he] using petalLoss (c := c) z.1 z.2 hZ hI
  have bHalf : 2*B.card*q^(G+1) ≤ c^q := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hc p)
    calc
      _ = (2*q^(G+1))*(B.card*c^p) := by ring
      _ ≤ (2*q^(G+1))*(q^(D+1)*((D^2)^p*c^q)) := Nat.mul_le_mul_left _ bCount
      _ = (2*q^(G+D+2)*(D^2)^p)*c^q := by rw [← powers]; ring
      _ ≤ c^p*c^q := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  have hSum :
      (negatives (c := c) w t lab L').card*q^(G+1) ≤
        A.card*q^(G+1)+B.card*q^(G+1) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card incl).trans (card_union_le A B))
  have ha' : 2*(A.card*q^(G+1)) ≤ c^q := by simpa only [Nat.mul_assoc] using aHalf
  have hb' : 2*(B.card*q^(G+1)) ≤ c^q := by simpa only [Nat.mul_assoc] using bHalf
  omega


theorem sunflowerBudget {q b c D G p : ℕ} (hb : 2 ≤ b) (hqb : q ≤ b^48)
    (hDb : D^2 ≤ b) (hbc : b^7 ≤ c) (hp : 1+48*(G+D+2)+p ≤ 7*p) :
    2*q^(G+D+2)*(D^2)^p ≤ c^p := calc
  _ ≤ b*(b^48)^(G+D+2)*b^p := Nat.mul_le_mul
    (Nat.mul_le_mul hb (Nat.pow_le_pow_left hqb _)) (Nat.pow_le_pow_left hDb _)
  _ = b^(1+48*(G+D+2)+p) := by
    rw [pow_add b (1+48*(G+D+2)) p, pow_add b 1 (48*(G+D+2)), pow_one, pow_mul]
  _ ≤ (b^7)^p := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hp
  _ ≤ _ := Nat.pow_le_pow_left hbc _

set_option maxRecDepth 4096 in
theorem spanApprox (G : ℕ) :
    ∃ D p q₀ : ℕ, ∀ {q k a d : ℕ}
      (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q),
      q₀ ≤ q → k^3 ≤ q → q < (k+1)^3 → a ≤ q^G →
      ∃ L : Finset (Finset (Fin q)),
        L.card ≤ D.factorial*(p-1)^D ∧ (∀ X ∈ L, X.card ≤ D) ∧
        (uncovered (accepted w t lab k) L).card*q^(G+1) ≤ q.choose k ∧
        (negatives (c := k-1) w t lab L).card*q^(G+1) ≤ (k-1)^q := by
  classical
  let D := 48*(G+1)
  let H := G+D+4
  let p := 8*(G+D+2)+1
  let B := floorBase H D
  refine ⟨D,p,(B^8+1)^3,?_⟩
  intro q k a d w t lab hq hkc hqk ha
  have Bform : 8+(D^2)^2+D ≤ B := by unfold B floorBase; dsimp only; omega
  have hB : 2 ≤ B := by omega
  obtain ⟨b,hBb,hbk,hqb⟩ := rootBounds hB hq hqk
  have hb : 8 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hDb : D^2 ≤ b := (Nat.le_self_pow (by decide : 2 ≠ 0) (D^2)).trans (by omega)
  have hkq : k ≤ q := (Nat.le_self_pow (by decide) _).trans hkc
  have hb2 := (Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 8)).trans hbk
  have hbd : b+1 ≤ b^2 := by nlinarith [Nat.mul_le_mul_left b (by omega : 2 ≤ b)]
  have hDq : D+1 ≤ q := (show D+1 ≤ b+1 by omega).trans (hbd.trans (hb2.trans hkq))
  have hq2 : 2 ≤ q := by omega
  have hc : 0 < k-1 := by omega
  have hha : a ≤ q^H := ha.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [H]; omega))
  let R := k*b^3
  have hR : 0 < R := Nat.mul_pos (by omega) (pow_pos hb0 _)
  have h4 : 2*b^4 ≤ k := calc
    _ ≤ b^4*b^4 := Nat.mul_le_mul_right _
      ((show 2 ≤ b by omega).trans (Nat.le_self_pow (by decide) _))
    _ = b^8 := by ring
    _ ≤ _ := hbk
  have hscale : b*(2*R*k) ≤ q := calc
    _ = (2*b^4)*k^2 := by dsimp only [R]; ring
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ h4
    _ ≤ _ := by simpa [pow_succ,mul_comm] using hkc
  have hbdens : q^(G+1) ≤ b^D := by
    rw [show D = 48*(G+1) by rfl,pow_mul]
    exact Nat.pow_le_pow_left hqb _
  have hb7 : b^7 ≤ k-1 := by
    have hh : b^7*2 ≤ b^8 := by
      rw [pow_succ b 7]
      exact Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < b^7 := pow_pos hb0 _
    omega
  have hbudget : 2*q^(G+D+2)*(D^2)^p ≤ (k-1)^p :=
    sunflowerBudget (by omega) hqb hDb hb7 (by dsimp only [p]; omega)
  let A := accepted w t lab k
  let C := cores D k (2*R) A
  have hCd : ∀ S ∈ C, S.card ≤ D := fun _ h => (mem_filter.mp h).2.1
  have hCa := coreCount hDq C hCd
  have hCpos : (uncovered A C).card*q^(G+1) ≤ q.choose k :=
    positiveBound A hkq (Nat.mul_pos (by decide) hR) (by omega) (by omega) hscale hbdens
      (fun _ h => (mem_filter.mp h).2.1)
  have hCneg : ∀ S ∈ C, (coreReject (c := k-1) w t lab S).card*q^(H+1) ≤ 2*(k-1)^q :=
    fun S hS => (goodCoreLowReject w t lab S (hCd S hS) (mem_filter.mp hS).2.2
      hBb hbk hqb hkq hha).le
  obtain ⟨L,J,hLc,hLd,hCover,hJ,hSun,hTransfer⟩ :=
    PEqualNP.Outside.L_clb_852.L3461 D p C (by dsimp only [p]; omega) hCd
  refine ⟨L,hLc,hLd,?_,negativeBound w t lab C L J hq2 hc hCa hJ hSun hTransfer hCneg hbudget⟩
  apply le_trans _ hCpos
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro K hK
  obtain ⟨hKA,hKL⟩ := mem_filter.mp hK
  refine mem_filter.mpr ⟨hKA,?_⟩
  intro S hS hSK
  obtain ⟨Z,hZ,hZS⟩ := hCover S hS
  exact hKL Z hZ (hZS.trans hSK)

end PEqualNP.Outside.L_clb_852.Approximation

open Finset PEqualNP.Outside.L_clb_852.Approximation PEqualNP.Outside.L_clb_852.Span


theorem PEqualNP.Outside.L_clb_852 : (
  ∀ G : ℕ, ∃ l p k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
    ∀ (s d : ℕ) (a : Fin s → Fin d → ZMod 2) (b : Fin s → ZMod 2)
      (ℓ : Fin s → Fin (k ^ 3) × Fin (k ^ 3)),
      s ≤ (k ^ 3) ^ G →
      (∀ j : Fin s, (ℓ j).1 ≠ (ℓ j).2) →
      ∃ L : Finset (Finset (Fin (k ^ 3))),
        L.card ≤ l.factorial * (p - 1) ^ l ∧ (∀ X ∈ L, X.card ≤ l) ∧
        {K : Finset (Fin (k ^ 3)) | K.card = k ∧ (∀ X ∈ L, ¬ X ⊆ K) ∧
          ¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin s, (ℓ j).1 ∈ K → (ℓ j).2 ∈ K →
            ∑ t : Fin d, a j t * y t = b j}.ncard * (k ^ 3) ^ (G + 1) ≤ (k ^ 3).choose k ∧
        {χ : Fin (k ^ 3) → Fin (k - 1) |
          (∃ X ∈ L, ∀ u ∈ X, ∀ w ∈ X, χ u = χ w → u = w) ∧
          ∃ y : Fin d → ZMod 2, ∀ j : Fin s, χ (ℓ j).1 ≠ χ (ℓ j).2 →
            ∑ t : Fin d, a j t * y t = b j}.ncard * (k ^ 3) ^ (G + 1) ≤ (k - 1) ^ (k ^ 3)
  ) := by
  classical
  intro G
  obtain ⟨D,p,q₀,approx⟩ := spanApprox G
  refine ⟨D,p,q₀,?_⟩
  intro k hk s d a b lab hs hdiag
  have hq : q₀ ≤ k^3 := hk.trans (Nat.le_self_pow (by decide) _)
  have hlt : k^3 < (k+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
  obtain ⟨L,hcard,hD,hpos,hneg⟩ := approx (row a b) (target d) lab hq le_rfl hlt hs
  refine ⟨L,hcard,hD,?_,?_⟩
  · apply le_trans _ hpos
    apply Nat.mul_le_mul_right
    rw [← Set.ncard_coe_finset (uncovered (accepted (row a b) (target d) lab k) L)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro K ⟨hK,hLK,hno⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hK,?_⟩,hLK⟩
    by_contra hn
    obtain ⟨y,hy⟩ := notMem_solvable a b _ hn
    exact hno ⟨y,fun j h1 h2 => hy j ⟨h1,h2,hdiag j⟩⟩
  · apply le_trans _ hneg
    apply Nat.mul_le_mul_right
    rw [← Set.ncard_coe_finset (negatives (c := k-1) (row a b) (target d) lab L)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x ⟨hX,⟨y,hy⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hX,solvable_notMem a b _ y (fun j hj => hy j hj)⟩
