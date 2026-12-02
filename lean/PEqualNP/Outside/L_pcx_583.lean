import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_583

lemma dual_weak_bound {R C : Type} [Fintype R] [Fintype C]
    (D : R → C → ℚ) (y : R → ℚ)
    (hy : ∀ s, |∑ r, y r * D r s| ≤ 1)
    (c : C → ℚ) (hc : ∀ r, ∑ s, c s * D r s = 1) :
    ∑ r, y r ≤ ∑ s, |c s| := by
  calc
    ∑ r, y r = ∑ r, y r * ∑ s, c s * D r s := by simp_rw [hc, mul_one]
    _ = ∑ s, c s * ∑ r, y r * D r s := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ∑ s, |c s| := Finset.sum_le_sum fun s _ => by
      calc
        c s * ∑ r, y r * D r s ≤ |c s * ∑ r, y r * D r s| := le_abs_self _
        _ = |c s| * |∑ r, y r * D r s| := abs_mul _ _
        _ ≤ |c s| * 1 := mul_le_mul_of_nonneg_left (hy s) (abs_nonneg _)
        _ = |c s| := mul_one _

lemma unit_mass_bound {R C : Type} [Fintype R] [Fintype C]
    (D : R → C → ℚ) (a : C → ℚ)
    (ha : ∀ r, ∑ s, a s * D r s = 1)
    (best : C)
    (hbest : ∀ s, |∑ r, D r s| ≤ |∑ r, D r best|) :
    (Fintype.card R : ℚ) ≤ (∑ s, |a s|) * |∑ r, D r best| := by
  have heq : ∑ s, a s * (∑ r, D r s) = (Fintype.card R : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [ha]
    simp
  calc
    (Fintype.card R : ℚ) = |(Fintype.card R : ℚ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
    _ = |∑ s, a s * ∑ r, D r s| := congrArg abs heq.symm
    _ ≤ ∑ s, |a s * ∑ r, D r s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, |a s| * |∑ r, D r s| := by simp_rw [abs_mul]
    _ ≤ ∑ s, |a s| * |∑ r, D r best| :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbest s) (abs_nonneg _)
    _ = (∑ s, |a s|) * |∑ r, D r best| := by rw [Finset.sum_mul]

open scoped BigOperators

/-- The only group-theoretic averaging identity needed below. -/
theorem symmetry_transitive_sum
    {G R : Type*} [Fintype G] [Group G] [Fintype R]
    [MulAction G R]
    (htrans : ∀ r s : R, ∃ g : G, g • r = s)
    (f : R → ℚ) (r : R) :
    (Fintype.card R : ℚ) * (∑ g : G, f (g • r)) =
      (Fintype.card G : ℚ) * ∑ s : R, f s := by
  classical
  have hconstant (x y : R) :
      (∑ g : G, f (g • x)) = ∑ g : G, f (g • y) := by
    obtain ⟨h, hh⟩ := htrans x y
    rw [← hh]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
    intro g
    change f (g • (h • x)) = f ((g * h) • x)
    rw [mul_smul]
  have hperm (g : G) : (∑ s : R, f (g • s)) = ∑ s : R, f s := by
    let e : R ≃ R :=
      { toFun := fun s => g • s
        invFun := fun s => g⁻¹ • s
        left_inv := by intro s; simp [smul_smul]
        right_inv := by intro s; simp [smul_smul] }
    exact e.sum_comp f
  calc
    (Fintype.card R : ℚ) * (∑ g : G, f (g • r)) =
        ∑ s : R, ∑ g : G, f (g • r) := by simp
    _ = ∑ s : R, ∑ g : G, f (g • s) := by
      apply Finset.sum_congr rfl
      intro s _
      exact hconstant r s
    _ = ∑ g : G, ∑ s : R, f (g • s) := Finset.sum_comm
    _ = ∑ g : G, ∑ s : R, f s := by
      apply Finset.sum_congr rfl
      intro g _
      exact hperm g
    _ = (Fintype.card G : ℚ) * ∑ s : R, f s := by simp

-- Push the signed orbit onto columns.
def symmetry_orbitCoefficients
    {G C : Type*} [Fintype G] [DecidableEq C]
    (q : G → C) (ε : G → ℚ) (c : C) : ℚ :=
  ∑ g : G, if q g = c then ε g else 0

theorem symmetry_orbit_pairing
    {G R C : Type*} [Fintype G] [Fintype C] [DecidableEq C]
    (D : R → C → ℚ) (q : G → C) (ε : G → ℚ) (r : R) :
    (∑ c : C, symmetry_orbitCoefficients q ε c * D r c) =
      ∑ g : G, ε g * D r (q g) := by
  classical
  unfold symmetry_orbitCoefficients
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp [ite_mul]

theorem symmetry_orbit_mass
    {G C : Type*} [Fintype G] [Fintype C] [DecidableEq C]
    (q : G → C) (ε : G → ℚ) (hε : ∀ g, |ε g| = 1) :
    (∑ c : C, |symmetry_orbitCoefficients q ε c|) ≤
      (Fintype.card G : ℚ) := by
  classical
  unfold symmetry_orbitCoefficients
  calc
    (∑ c : C, |∑ g : G, if q g = c then ε g else 0|) ≤
        ∑ c : C, ∑ g : G, |if q g = c then ε g else 0| := by
      apply Finset.sum_le_sum
      intro c _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ g : G, ∑ c : C, |if q g = c then ε g else 0| :=
      Finset.sum_comm
    _ = ∑ g : G, |ε g| := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [apply_ite, abs_zero]
      simp
    _ = (Fintype.card G : ℚ) := by simp [hε]

-- Average a nonzero signed column over a transitive finite group.
theorem symmetry_signedColumn_averaging
    {G R C : Type*} [Fintype G] [Group G] [Fintype R] [Nonempty R]
    [MulAction G R] [Fintype C] [DecidableEq C]
    (D : R → C → ℚ) (c₀ : C) (q : G → C) (ε : G → ℚ)
    (htrans : ∀ r s : R, ∃ g : G, g • r = s)
    (hε : ∀ g, |ε g| = 1)
    (htransport : ∀ (g : G) (r : R), ε g * D r (q g) = D (g • r) c₀)
    (hδ : (∑ r : R, D r c₀) ≠ 0) :
    ∃ a : C → ℚ,
      (∀ r : R, ∑ c : C, a c * D r c = 1) ∧
      (∑ c : C, |a c|) ≤
        (Fintype.card R : ℚ) / |∑ r : R, D r c₀| := by
  classical
  let B : C → ℚ := symmetry_orbitCoefficients q ε
  let δ : ℚ := ∑ r : R, D r c₀
  let nr : ℚ := Fintype.card R
  let ng : ℚ := Fintype.card G
  let k : ℚ := nr / (ng * δ)
  have hnr : 0 < nr := by
    dsimp [nr]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hng : 0 < ng := by
    dsimp [ng]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hδ' : δ ≠ 0 := hδ
  have hden : ng * δ ≠ 0 := mul_ne_zero (ne_of_gt hng) hδ'
  have hpair (r : R) : nr * (∑ c : C, B c * D r c) = ng * δ := by
    dsimp only [B]
    rw [symmetry_orbit_pairing]
    simp_rw [htransport]
    exact symmetry_transitive_sum htrans (fun s => D s c₀) r
  have hmass : (∑ c : C, |B c|) ≤ ng :=
    symmetry_orbit_mass q ε hε
  refine ⟨fun c => k * B c, ?_, ?_⟩
  · intro r
    calc
      (∑ c : C, (k * B c) * D r c) = k * ∑ c : C, B c * D r c := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = (nr * (∑ c : C, B c * D r c)) / (ng * δ) := by
        dsimp only [k]
        ring
      _ = 1 := by rw [hpair r, div_self hden]
  · have habsδ : |δ| ≠ 0 := abs_ne_zero.mpr hδ'
    calc
      (∑ c : C, |k * B c|) = |k| * ∑ c : C, |B c| := by
        simp_rw [abs_mul]
        rw [Finset.mul_sum]
      _ ≤ |k| * ng := mul_le_mul_of_nonneg_left hmass (abs_nonneg k)
      _ = nr / |δ| := by
        dsimp only [k]
        rw [abs_div, abs_mul, abs_of_pos hnr, abs_of_pos hng]
        field_simp [habsδ, ne_of_gt hng]
        <;> ring
      _ = (Fintype.card R : ℚ) / |∑ r : R, D r c₀| := rfl

open scoped BigOperators

/- The Fourier–Motzkin Farkas implementation below is ported unchanged from
   lean/PEqualNP/Outside/L_lib_1178.lean:21–191 at commit
   4ffe58726186eff02a17d8565a9b224886701881, with only its namespace changed. -/

theorem fm_farkas : ∀ (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Fin c → ℚ) (b : ι → ℚ),
    (∃ x : Fin c → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ u : ι → ℚ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j = 0) ∧ ∑ i, u i * b i < 0) := by
  intro c
  induction c with
  | zero =>
    intro ι _ _ A b
    by_cases h : ∀ i : ι, 0 ≤ b i
    · left
      exact ⟨Fin.elim0, fun i => by simpa using h i⟩
    · right
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> norm_num
      · intro j; exact j.elim0
      · simpa using hi0
  | succ c ih =>
    intro ι _ _ A b
    let a : ι → ℚ := fun i => A i 0
    let A' : ι → Fin c → ℚ := fun i j => A i j.succ
    let P := { i : ι // 0 < a i }
    let N := { i : ι // a i < 0 }
    let Z := { i : ι // a i = 0 }
    let ι' := Z ⊕ (P × N)
    let Anew : ι' → Fin c → ℚ := fun e j =>
      match e with
      | Sum.inl i => A' i.1 j
      | Sum.inr (i, k) => (-a k.1) * A' i.1 j + a i.1 * A' k.1 j
    let bnew : ι' → ℚ := fun e =>
      match e with
      | Sum.inl i => b i.1
      | Sum.inr (i, k) => (-a k.1) * b i.1 + a i.1 * b k.1
    rcases ih Anew bnew with ⟨x', hx'⟩ | ⟨u', hu'_nn, hu'_col, hu'_rhs⟩
    · left
      let U : P → ℚ := fun i => (b i.1 - ∑ j, A' i.1 j * x' j) / a i.1
      let L : N → ℚ := fun k => (b k.1 - ∑ j, A' k.1 j * x' j) / a k.1
      have hLU : ∀ (i : P) (k : N), L k ≤ U i := by
        intro i k
        have hpair := hx' (Sum.inr (i, k))
        simp only [Anew, bnew, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hpair
        have hai : 0 < a i.1 := i.2
        have hak : 0 < -a k.1 := by linarith [k.2]
        have hcross : (-a k.1) * (∑ j, A' i.1 j * x' j - b i.1) + a i.1 * (∑ j, A' k.1 j * x' j - b k.1) ≤ 0 := by
          linarith
        have h1 : L k = (∑ j, A' k.1 j * x' j - b k.1) / (-a k.1) := by
          dsimp [L]
          field_simp [ne_of_lt k.2, ne_of_gt hak]
          ring
        rw [h1]
        dsimp [U]
        rw [div_le_div_iff₀ hak hai]
        linarith
      have hx0 : ∃ x0 : ℚ, (∀ i : P, x0 ≤ U i) ∧ (∀ k : N, L k ≤ x0) := by
        by_cases hP : (Finset.univ : Finset P).Nonempty
        · obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset P) U hP
          exact ⟨U i0, fun i => hi0 i (Finset.mem_univ i), fun k => hLU i0 k⟩
        · by_cases hN : (Finset.univ : Finset N).Nonempty
          · obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset N) L hN
            refine ⟨L k0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => hk0 k (Finset.mem_univ k)⟩
          · exact ⟨0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => (hN ⟨k, Finset.mem_univ k⟩).elim⟩
      obtain ⟨x0, hx0U, hx0L⟩ := hx0
      refine ⟨Fin.cons x0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      change a i * x0 + ∑ j : Fin c, A' i j * x' j ≤ b i
      rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
      · have hle := hx0L ⟨i, hneg⟩
        dsimp [L] at hle
        have hmul := mul_le_mul_of_nonpos_left hle (le_of_lt hneg)
        have hne : a i ≠ 0 := ne_of_lt hneg
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
      · have hz := hx' (Sum.inl ⟨i, hzero⟩)
        dsimp [Anew, bnew] at hz
        rw [hzero, zero_mul, zero_add]
        exact hz
      · have hle := hx0U ⟨i, hpos⟩
        dsimp [U] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
        have hne : a i ≠ 0 := ne_of_gt hpos
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
    · right
      let u : ι → ℚ := fun i =>
        if h0 : a i = 0 then u' (Sum.inl ⟨i, h0⟩)
        else if hp : 0 < a i then ∑ k : N, (-a k.1) * u' (Sum.inr (⟨i, hp⟩, k))
        else ∑ p : P, a p.1 * u' (Sum.inr (p, ⟨i, lt_of_le_of_ne (not_lt.mp hp) h0⟩))
      have hu_nn : ∀ i, 0 ≤ u i := by
        intro i
        dsimp [u]
        split_ifs with h0 hp
        · exact hu'_nn _
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [k.2]) (hu'_nn _)
        · exact Finset.sum_nonneg fun p _ => mul_nonneg (le_of_lt p.2) (hu'_nn _)
      have hsplit : ∀ f : ι → ℚ,
          ∑ i : ι, u i * f i =
            (∑ i : Z, u' (Sum.inl i) * f i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1 + a p.1 * f k.1)) := by
        intro f
        have hpart :
            ∑ i : ι, u i * f i =
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
            (fun i => a i = 0) (fun i => u i * f i)).symm
          rw [h1]
          have h2 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : ι => ¬a i = 0))
            (fun i => 0 < a i) (fun i => u i * f i)).symm
          rw [h2, ← add_assoc]
          congr 1
          · congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_gt h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h2) h1, fun h => ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
        rw [hpart]
        have hZ : ∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i =
            ∑ i : Z, u' (Sum.inl i) * f i.1 := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i = 0))
            (p := fun i => a i = 0) (fun i => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, i.2, ↓reduceDIte]
        have hP : ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => 0 < a i))
            (p := fun i => 0 < a i) (fun i => by simp)]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [u, ne_of_gt p.2, p.2, ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hN : ∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * (a p.1 * f k.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i < 0))
            (p := fun i => a i < 0) (fun i => by simp), Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [u, ne_of_lt k.2, not_lt.mpr (le_of_lt k.2), ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hZ, hP, hN, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcol : ∀ j : Fin (c + 1), ∑ i : ι, u i * A i j = 0 := by
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [hsplit (fun i => A i 0)]
          have hz0 : ∑ i : Z, u' (Sum.inl i) * a i.1 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [i.2, mul_zero]
          have hpn0 : ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1) = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by ring
          change (∑ i : Z, u' (Sum.inl i) * a i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1)) = 0
          rw [hz0, hpn0, add_zero]
        · intro j'
          rw [hsplit (fun i => A i j'.succ)]
          have heq := hu'_col j'
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at heq
          exact heq
      have hrhs : ∑ i : ι, u i * b i < 0 := by
        rw [hsplit b]
        have hlt := hu'_rhs
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hlt
        exact hlt
      exact ⟨u, hu_nn, hcol, hrhs⟩

-- Farkas' lemma with an arbitrary finite coordinate type.
theorem finite_farkas {V I : Type} [Fintype V] [Fintype I]
    (A : I → V → ℚ) (b : I → ℚ) :
    (∃ x : V → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ u : I → ℚ, (∀ i, 0 ≤ u i) ∧
      (∀ j, ∑ i, u i * A i j = 0) ∧ ∑ i, u i * b i < 0) := by
  classical
  let e := Fintype.equivFin V
  rcases fm_farkas (Fintype.card V) (fun i j => A i (e.symm j)) b with
    ⟨x, hx⟩ | ⟨u, hu, hc, hb⟩
  · left
    refine ⟨fun j => x (e j), fun i => ?_⟩
    have he : ∑ j : V, A i j * x (e j) =
        ∑ j : Fin (Fintype.card V), A i (e.symm j) * x j :=
      Fintype.sum_equiv e _ _ (fun j => by rw [e.symm_apply_apply])
    rw [he]
    exact hx i
  · right
    refine ⟨u, hu, fun j => ?_, hb⟩
    simpa only [e.symm_apply_apply] using hc (e j)

-- Rational primal/dual feasibility follows from Farkas with zero gap.
theorem nonnegative_primal_dual {R K : Type} [Fintype R] [Fintype K]
    (B : R → K → ℚ) (x₀ : K → ℚ) (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hB₀ : ∀ r, ∑ k, B r k * x₀ k = 1) :
    ∃ (x : K → ℚ) (y : R → ℚ),
      (∀ k, 0 ≤ x k) ∧ (∀ r, ∑ k, B r k * x k = 1) ∧
      (∀ k, ∑ r, y r * B r k ≤ 1) ∧ ∑ k, x k = ∑ r, y r := by
  classical
  let I := R ⊕ R ⊕ K ⊕ K ⊕ Unit
  let A : I → (K ⊕ R) → ℚ := fun i =>
    match i with
    | Sum.inl r => Sum.elim (B r) (fun _ => 0)
    | Sum.inr (Sum.inl r) => Sum.elim (fun k => -B r k) (fun _ => 0)
    | Sum.inr (Sum.inr (Sum.inl k)) =>
        Sum.elim (fun j => if j = k then -1 else 0) (fun _ => 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
        Sum.elim (fun _ => 0) (fun r => B r k)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
        Sum.elim (fun _ => 1) (fun _ => -1)
  let b : I → ℚ := fun i =>
    match i with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
  rcases finite_farkas A b with ⟨q, hq⟩ | ⟨u, hu, hcol, hrhs⟩
  · let x : K → ℚ := fun k => q (Sum.inl k)
    let y : R → ℚ := fun r => q (Sum.inr r)
    have hxn : ∀ k, 0 ≤ x k := by
      intro k
      have h := hq (Sum.inr (Sum.inr (Sum.inl k)))
      simp only [A, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at h
      dsimp [x]
      linarith
    have hBx : ∀ r, ∑ k, B r k * x k = 1 := by
      intro r
      have hp := hq (Sum.inl r)
      have hn := hq (Sum.inr (Sum.inl r))
      simp only [A, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib] at hp hn
      dsimp [x]
      linarith
    have hy : ∀ k, ∑ r, y r * B r k ≤ 1 := by
      intro k
      have h := hq (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      simpa only [A, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, zero_add, y, mul_comm] using h
    have hgap : ∑ k, x k ≤ ∑ r, y r := by
      have h := hq (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      simp only [A, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        one_mul, neg_mul, Finset.sum_neg_distrib] at h
      dsimp [x, y]
      linarith
    have hweak : ∑ r, y r ≤ ∑ k, x k := by
      calc
        ∑ r, y r = ∑ r, y r * ∑ k, B r k * x k := by simp_rw [hBx, mul_one]
        _ = ∑ k, (∑ r, y r * B r k) * x k := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ ≤ ∑ k, x k := Finset.sum_le_sum fun k _ => by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hy k) (hxn k)
    exact ⟨x, y, hxn, hBx, hy, le_antisymm hgap hweak⟩
  · let d : R → ℚ := fun r => u (Sum.inl r) - u (Sum.inr (Sum.inl r))
    let w : K → ℚ := fun k => u (Sum.inr (Sum.inr (Sum.inl k)))
    let z : K → ℚ := fun k => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    let l : ℚ := u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    have hw : ∀ k, 0 ≤ w k := fun k => hu _
    have hz : ∀ k, 0 ≤ z k := fun k => hu _
    have hl : 0 ≤ l := hu _
    dsimp only [I] at hcol hrhs
    have hcK : ∀ k, (∑ r, d r * B r k) - w k + l = 0 := by
      intro k
      have h := hcol (Sum.inl k)
      simp only [A, Fintype.sum_sum_type, Sum.elim_inl, mul_ite,
        mul_neg, mul_one, mul_zero, Finset.sum_neg_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero, Fintype.sum_unique] at h
      dsimp [d, w, l]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hcR : ∀ r, (∑ k, z k * B r k) - l = 0 := by
      intro r
      have h := hcol (Sum.inr r)
      simpa only [A, Fintype.sum_sum_type, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, zero_add, Fintype.sum_unique,
        mul_neg, mul_one, sub_eq_add_neg, z, l] using h
    have hb : (∑ r, d r) + ∑ k, z k < 0 := by
      simp only [b, Fintype.sum_sum_type, mul_one, mul_neg, mul_zero,
        Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero] at hrhs
      dsimp [d, z]
      rw [Finset.sum_sub_distrib]
      linarith
    have hprod : l * ((∑ r, d r) + ∑ k, z k) = ∑ k, w k * z k := by
      have hsum : (∑ k, (∑ r, d r * B r k) * z k) + l * ∑ k, z k =
          ∑ k, w k * z k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          have h := hcK k
          have he : (∑ r, d r * B r k) + l = w k := by linarith
          calc
            (∑ r, d r * B r k) * z k + l * z k =
                ((∑ r, d r * B r k) + l) * z k := by ring
            _ = w k * z k := by rw [he]
      have hswap : (∑ k, (∑ r, d r * B r k) * z k) = l * ∑ r, d r := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc
          (∑ r, ∑ k, d r * B r k * z k) =
              ∑ r, d r * (∑ k, z k * B r k) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ r, d r * l := Finset.sum_congr rfl fun r _ => by
            rw [sub_eq_zero.mp (hcR r)]
          _ = l * ∑ r, d r := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [hswap] at hsum
      simpa only [mul_add] using hsum
    have hlzero : l = 0 := by
      have hn : 0 ≤ ∑ k, w k * z k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hz k)
      by_contra hne
      have hp : 0 < l := lt_of_le_of_ne hl (Ne.symm hne)
      have := mul_neg_of_pos_of_neg hp hb
      rw [hprod] at this
      linarith
    have hdn : 0 ≤ ∑ r, d r := by
      have heq : (∑ r, d r) = ∑ k, w k * x₀ k := by
        calc
          ∑ r, d r = ∑ r, d r * ∑ k, B r k * x₀ k := by simp_rw [hB₀, mul_one]
          _ = ∑ k, (∑ r, d r * B r k) * x₀ k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
          _ = ∑ k, w k * x₀ k := Finset.sum_congr rfl fun k _ => by
            have h := hcK k
            rw [hlzero] at h
            rw [show (∑ r, d r * B r k) = w k by linarith]
      rw [heq]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hx₀ k)
    have hzn : 0 ≤ ∑ k, z k := Finset.sum_nonneg fun k _ => hz k
    linarith

/-- Finite rational l1 minimization has rational attaining primal and dual witnesses. -/
theorem rational_l1_primal_dual {R C : Type} [Fintype R] [Fintype C]
    (D : R → C → ℚ) (a₀ : C → ℚ)
    (ha₀ : ∀ r, ∑ s, D r s * a₀ s = 1) :
    ∃ (a : C → ℚ) (y : R → ℚ),
      (∀ r, ∑ s, D r s * a s = 1) ∧
      (∀ s, |∑ r, y r * D r s| ≤ 1) ∧
      ∑ s, |a s| = ∑ r, y r := by
  classical
  let B : R → (C ⊕ C) → ℚ := fun r => Sum.elim (D r) (fun s => -D r s)
  let x₀ : (C ⊕ C) → ℚ := Sum.elim (fun s => max (a₀ s) 0) (fun s => max (-a₀ s) 0)
  have hxn : ∀ k, 0 ≤ x₀ k := by
    intro k
    cases k with
    | inl s => exact le_max_right _ _
    | inr s => exact le_max_right _ _
  have hBx : ∀ r, ∑ k, B r k * x₀ k = 1 := by
    intro r
    rw [Fintype.sum_sum_type]
    change (∑ s, D r s * max (a₀ s) 0) + (∑ s, -D r s * max (-a₀ s) 0) = 1
    rw [← Finset.sum_add_distrib, ← ha₀ r]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases le_total 0 (a₀ s) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  obtain ⟨x, y, hx, hB, hy, heq⟩ := nonnegative_primal_dual B x₀ hxn hBx
  let a : C → ℚ := fun s => x (Sum.inl s) - x (Sum.inr s)
  have hDa : ∀ r, ∑ s, D r s * a s = 1 := by
    intro r
    have h := hB r
    dsimp only [a]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    simpa only [B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      neg_mul, Finset.sum_neg_distrib, a, mul_sub, Finset.sum_sub_distrib,
      sub_eq_add_neg] using h
  have hyabs : ∀ s, |∑ r, y r * D r s| ≤ 1 := by
    intro s
    have hp := hy (Sum.inl s)
    have hn := hy (Sum.inr s)
    simp only [B, Sum.elim_inl, Sum.elim_inr, mul_neg,
      Finset.sum_neg_distrib] at hp hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  have hab : ∑ s, |a s| ≤ ∑ k, x k := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    dsimp [a]
    exact abs_le.mpr ⟨by linarith [hx (Sum.inl s), hx (Sum.inr s)],
      by linarith [hx (Sum.inl s), hx (Sum.inr s)]⟩
  have hweak : ∑ r, y r ≤ ∑ s, |a s| := by
    calc
      ∑ r, y r = ∑ r, y r * ∑ s, D r s * a s := by simp_rw [hDa, mul_one]
      _ = ∑ s, (∑ r, y r * D r s) * a s := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ ∑ s, |a s| := Finset.sum_le_sum fun s _ => by
        calc
          (∑ r, y r * D r s) * a s ≤ |(∑ r, y r * D r s) * a s| := le_abs_self _
          _ = |∑ r, y r * D r s| * |a s| := abs_mul _ _
          _ ≤ 1 * |a s| := mul_le_mul_of_nonneg_right (hyabs s) (abs_nonneg _)
          _ = |a s| := one_mul _
  exact ⟨a, y, hDa, hyabs, le_antisymm (hab.trans_eq heq) hweak⟩

lemma tensor_recovery {R C : Type} [Fintype R] [Fintype C]
    (D : R → C → ℚ) (a : C → ℚ)
    (ha : ∀ r, ∑ s, a s * D r s = 1)
    (t : ℕ) (p : Fin t → R) :
    ∑ z : Fin t → C, (∏ j, a (z j)) * (∏ j, D (p j) (z j)) = 1 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin t) (s : C) => a s * D (p j) s)]
  simp_rw [ha]
  exact Finset.prod_const_one

lemma tensor_dual_bound {R C : Type} [Fintype R] [Fintype C]
    (D : R → C → ℚ) (y : R → ℚ)
    (hy : ∀ s, |∑ r, y r * D r s| ≤ 1)
    (t : ℕ) (c : (Fin t → C) → ℚ)
    (hc : ∀ p : Fin t → R, ∑ z, c z * ∏ j, D (p j) (z j) = 1) :
    (∑ r, y r) ^ t ≤ ∑ z, |c z| := by
  classical
  let Y : C → ℚ := fun s => ∑ r, y r * D r s
  have hpair : ∑ z : Fin t → C, c z * ∏ j, Y (z j) = (∑ r, y r) ^ t := by
    calc
      _ = ∑ z : Fin t → C, c z * ∑ p : Fin t → R, ∏ j, y (p j) * D (p j) (z j) := by
        congr 1
        ext z
        dsimp only [Y]
        rw [Fintype.prod_sum (fun (j : Fin t) (r : R) => y r * D r (z j))]
      _ = ∑ p : Fin t → R, (∏ j, y (p j)) *
            ∑ z : Fin t → C, c z * ∏ j, D (p j) (z j) := by
        simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = ∑ p : Fin t → R, ∏ j, y (p j) := by simp_rw [hc, mul_one]
      _ = (∑ r, y r) ^ t := by
        rw [← Fintype.prod_sum (fun (_j : Fin t) (r : R) => y r)]
        simp
  rw [← hpair]
  apply Finset.sum_le_sum
  intro z _
  have hprod : |∏ j, Y (z j)| ≤ 1 := by
    have bound : ∀ S : Finset (Fin t), |∏ j ∈ S, Y (z j)| ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj, abs_mul]
        calc
          _ ≤ 1 * 1 := mul_le_mul (hy (z j)) ih (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
    exact bound Finset.univ
  calc
    c z * ∏ j, Y (z j) ≤ |c z * ∏ j, Y (z j)| := le_abs_self _
    _ = |c z| * |∏ j, Y (z j)| := abs_mul _ _
    _ ≤ |c z| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = |c z| := mul_one _

open scoped BigOperators

def host583T {n : ℕ} (H : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π => ∀ i, (i, π i) ∈ H)

abbrev host583R {n : ℕ} (H : Finset (Fin n × Fin n)) :=
  {π : Equiv.Perm (Fin n) // π ∈ host583T H}

/-- Existing subgroup machinery supplies the group and finite-type instances. -/
def host583Group {n : ℕ} (H : Finset (Fin n × Fin n)) :
    Subgroup (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) where
  carrier := {g | ∀ i j, (g.1 i, g.2 j) ∈ H ↔ (i, j) ∈ H}
  one_mem' := by intro i j; rfl
  mul_mem' := by
    intro g h hg hh i j
    exact (hg (h.1 i) (h.2 j)).trans (hh i j)
  inv_mem' := by
    intro g hg i j
    have h := hg (g.1⁻¹ i) (g.2⁻¹ j)
    simpa using h.symm

def host583Row {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) (π : host583R H) : host583R H := by
  refine ⟨g.val.2 * π.val * g.val.1⁻¹, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i
  have hπ := (Finset.mem_filter.mp π.property).2 (g.val.1⁻¹ i)
  have hg := (g.property (g.val.1⁻¹ i) (π.val (g.val.1⁻¹ i))).mpr hπ
  simpa [Equiv.Perm.mul_apply] using hg

theorem host583Row_one {n : ℕ} {H : Finset (Fin n × Fin n)} (π : host583R H) :
    host583Row (1 : host583Group H) π = π := by
  apply Subtype.ext
  change (1 : Equiv.Perm (Fin n)) * π.val * (1 : Equiv.Perm (Fin n))⁻¹ = π.val
  simp

theorem host583Row_mul {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g h : host583Group H) (π : host583R H) :
    host583Row (g * h) π = host583Row g (host583Row h π) := by
  apply Subtype.ext
  change (g.val.2 * h.val.2) * π.val * (g.val.1 * h.val.1)⁻¹ =
    g.val.2 * (h.val.2 * π.val * h.val.1⁻¹) * g.val.1⁻¹
  group

def host583RowPerm {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) : Equiv.Perm (host583R H) where
  toFun := host583Row g
  invFun := host583Row g⁻¹
  left_inv := by
    intro π
    rw [← host583Row_mul, inv_mul_cancel, host583Row_one]
  right_inv := by
    intro π
    rw [← host583Row_mul, mul_inv_cancel, host583Row_one]

def host583RowHom {n : ℕ} (H : Finset (Fin n × Fin n)) :
    host583Group H →* Equiv.Perm (host583R H) where
  toFun := host583RowPerm
  map_one' := by
    apply Equiv.ext
    intro π
    exact host583Row_one π
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro π
    exact host583Row_mul g h π

theorem host583_transitive {n : ℕ} {H : Finset (Fin n × Fin n)}
    (htrans : ∀ π ∈ host583T H, ∀ τ ∈ host583T H,
      ∃ r c : Equiv.Perm (Fin n),
        (∀ i j, (r i, c j) ∈ H ↔ (i, j) ∈ H) ∧
        ∀ i, c (π i) = τ (r i)) :
    ∀ π τ : host583R H, ∃ g : host583Group H, host583Row g π = τ := by
  intro π τ
  obtain ⟨r, c, hH, hrc⟩ := htrans π.val π.property τ.val τ.property
  let g : host583Group H := ⟨(r, c), hH⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change c (π.val (r⁻¹ i)) = τ.val i
  simpa using hrc (r⁻¹ i)

/-- Rationalized permutation sign, matching the determinant expansion. -/
def host583Sign {n : ℕ} (π : Equiv.Perm (Fin n)) : ℚ :=
  ((Equiv.Perm.sign π : ℤ) : ℚ)

theorem host583Sign_mul {n : ℕ} (π τ : Equiv.Perm (Fin n)) :
    host583Sign (π * τ) = host583Sign π * host583Sign τ := by
  simp [host583Sign]

theorem host583Sign_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    host583Sign π⁻¹ = host583Sign π := by
  simp [host583Sign]

theorem host583Sign_abs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    |host583Sign π| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simp [host583Sign, h]
  · simp [host583Sign, h]

def host583D {n : ℕ} {H : Finset (Fin n × Fin n)}
    (π : host583R H) (s : Finset (Fin n × Fin n)) : ℚ :=
  host583Sign π.val * ∏ i : Fin n, if (i, π.val i) ∈ s then -1 else 1

def host583Epsilon {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) : ℚ :=
  host583Sign g.val.2 * host583Sign g.val.1

/-- This is precisely `g⁻¹ • s` on masks, expressed without another action. -/
def host583Pullback {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) (s : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => (g.val.1 e.1, g.val.2 e.2) ∈ s)

theorem host583_epsilon_abs {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) : |host583Epsilon g| = 1 := by
  simp only [host583Epsilon, abs_mul, host583Sign_abs, one_mul]

/-- The exact signed-column transport identity, in the posted row orientation. -/
theorem host583_transport {n : ℕ} {H : Finset (Fin n × Fin n)}
    (g : host583Group H) (π : host583R H) (s : Finset (Fin n × Fin n)) :
    host583Epsilon g * host583D π (host583Pullback g s) =
      host583D (host583Row g π) s := by
  classical
  have hp :
      (∏ i : Fin n, (if (i, (host583Row g π).val i) ∈ s then -1 else 1 : ℚ)) =
      ∏ i : Fin n, (if (i, π.val i) ∈ host583Pullback g s then -1 else 1 : ℚ) := by
    calc
      (∏ i : Fin n, (if (i, (host583Row g π).val i) ∈ s then -1 else 1 : ℚ)) =
          ∏ i : Fin n, (if (g.val.1 i, (host583Row g π).val (g.val.1 i)) ∈ s
            then -1 else 1 : ℚ) :=
        (Equiv.prod_comp g.val.1
          (fun i : Fin n => (if (i, (host583Row g π).val i) ∈ s then -1 else 1 : ℚ))).symm
      _ = ∏ i : Fin n, (if (i, π.val i) ∈ host583Pullback g s then -1 else 1 : ℚ) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [host583Row, host583Pullback, Equiv.Perm.mul_apply]
  unfold host583D
  rw [hp]
  change (host583Sign g.val.2 * host583Sign g.val.1) *
      (host583Sign π.val * _) =
    host583Sign (g.val.2 * π.val * g.val.1⁻¹) * _
  rw [host583Sign_mul, host583Sign_mul, host583Sign_inv]
  ring

-- Specialize signed averaging to the exact finite host.
theorem host_averaging (n : ℕ) (H : Finset (Fin n × Fin n)) :
    let T := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, (i, π i) ∈ H)
    ∀ (best : Finset (Fin n × Fin n)),
      T.Nonempty →
      (∀ π ∈ T, ∀ τ ∈ T, ∃ r c : Equiv.Perm (Fin n),
        (∀ i j, (r i, c j) ∈ H ↔ (i, j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)) →
      (∑ π : {π : Equiv.Perm (Fin n) // π ∈ T},
        ((Equiv.Perm.sign π.val : ℤ) : ℚ) *
          ∏ i : Fin n, (if (i, π.val i) ∈ best then -1 else 1 : ℚ)) ≠ 0 →
      ∃ a : Finset (Fin n × Fin n) → ℚ,
        (∀ π : {π : Equiv.Perm (Fin n) // π ∈ T},
          ∑ s : Finset (Fin n × Fin n), a s *
            (((Equiv.Perm.sign π.val : ℤ) : ℚ) *
              ∏ i : Fin n, (if (i, π.val i) ∈ s then -1 else 1 : ℚ)) = 1) ∧
        (∑ s : Finset (Fin n × Fin n), |a s|) ≤
          (T.card : ℚ) /
            |∑ π : {π : Equiv.Perm (Fin n) // π ∈ T},
              ((Equiv.Perm.sign π.val : ℤ) : ℚ) *
                ∏ i : Fin n, (if (i, π.val i) ∈ best then -1 else 1 : ℚ)| := by
  classical
  dsimp only
  intro best hT htrans hδ
  letI : Nonempty (host583R H) := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  letI : MulAction (host583Group H) (host583R H) :=
    MulAction.compHom (host583R H) (host583RowHom H)
  have ht : ∀ π τ : host583R H, ∃ g : host583Group H, g • π = τ := by
    intro π τ
    exact host583_transitive htrans π τ
  have hd : (∑ π : host583R H, host583D π best) ≠ 0 := hδ
  have hh := symmetry_signedColumn_averaging
    (G := host583Group H) (R := host583R H)
    (D := fun π s => host583D π s) best
    (fun g => host583Pullback g best) host583Epsilon ht
    host583_epsilon_abs (fun g π => host583_transport g π best) hd
  have hcard : Fintype.card (host583R H) = (host583T H).card := Fintype.card_coe _
  rw [hcard] at hh
  convert hh using 1 <;> congr 10

open scoped BigOperators

section MatchingDictionary

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The exact finite matching set from the posted statement. -/
def matchingPerms (H : Finset (I × I)) : Finset (Equiv.Perm I) :=
  Finset.univ.filter (fun π => ∀ i, (i,π i) ∈ H)

abbrev matchingRows (H : Finset (I × I)) := ↥(matchingPerms H)

theorem matching_supported (H : Finset (I × I)) (π : matchingRows H) :
    ∀ i, (i,π.val i) ∈ H :=
  (Finset.mem_filter.mp π.property).2

abbrev matchingMatrix (H : Finset (I × I)) (w : I × I → ℚ) : Matrix I I ℚ :=
  fun i j => if (i,j) ∈ H then w (i,j) else 0

def matchingMaskSign (s : Finset (I × I)) (e : I × I) : ℚ :=
  if e ∈ s then -1 else 1

def matchingD (H : Finset (I × I)) (π : matchingRows H)
    (s : Finset (I × I)) : ℚ :=
  ((Equiv.Perm.sign π.val : ℤ) : ℚ) * ∏ i, matchingMaskSign s (i, π.val i)

def matchingMonomial (H : Finset (I × I)) (π : matchingRows H)
    (w : I × I → ℚ) : ℚ := ∏ i, w (i, π.val i)

def matchingDet (H : Finset (I × I)) (s : Finset (I × I))
    (w : I × I → ℚ) : ℚ :=
  Matrix.det (fun i j => if (i,j) ∈ s then -(matchingMatrix H w i j)
    else matchingMatrix H w i j)

private theorem matching_sum_restrict {A : Type} [Fintype A] [DecidableEq A]
    (p : A → Prop) [DecidablePred p] (f : A → ℚ)
    (hz : ∀ a, ¬ p a → f a = 0) :
    (∑ a, f a) = ∑ a : {a // p a}, f a.val := by
  calc
    (∑ a, f a) = ∑ a ∈ Finset.univ.filter p, f a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      exact hz a (by simpa using hn)
    _ = ∑ a : {a // p a}, f a.val := by
      rw [Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun a => by simp)]

private theorem matching_det_apply_row (M : Matrix I I ℚ) :
    M.det = ∑ π : Equiv.Perm I, ((Equiv.Perm.sign π : ℤ) : ℚ) * ∏ i, M i (π i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private theorem matching_permanent_apply_row (M : Matrix I I ℚ) :
    M.permanent = ∑ π : Equiv.Perm I, ∏ i, M i (π i) := by
  rw [← Matrix.permanent_transpose M, Matrix.permanent]
  rfl

theorem matching_det_expansion (H : Finset (I × I))
    (s : Finset (I × I)) (w : I × I → ℚ) :
    matchingDet H s w = ∑ π : matchingRows H, matchingD H π s * matchingMonomial H π w := by
  classical
  refine (matching_det_apply_row (fun i j =>
    if (i,j) ∈ s then -(matchingMatrix H w i j)
    else matchingMatrix H w i j : Matrix I I ℚ)).trans ?_
  rw [matching_sum_restrict (fun π : Equiv.Perm I => π ∈ matchingPerms H)]
  · apply Finset.sum_congr (by ext π; simp)
    intro π hπ
    unfold matchingD matchingMonomial
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [matchingMatrix, matching_supported H π i, ↓reduceIte, matchingMaskSign]
    split_ifs <;> ring
  · intro π hπ
    have hn : ¬ (∀ i, (i,π i) ∈ H) := by simpa [matchingPerms] using hπ
    push_neg at hn
    obtain ⟨i, hi⟩ := hn
    have hz : (∏ j, if (j,π j) ∈ s then -(matchingMatrix H w j (π j))
        else matchingMatrix H w j (π j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [matchingMatrix, hi]
    rw [hz, mul_zero]

theorem matching_permanent_expansion (H : Finset (I × I)) (w : I × I → ℚ) :
    (matchingMatrix H w).permanent = ∑ π : matchingRows H, matchingMonomial H π w := by
  classical
  refine (matching_permanent_apply_row (matchingMatrix H w)).trans ?_
  rw [matching_sum_restrict (fun π : Equiv.Perm I => π ∈ matchingPerms H)]
  · apply Finset.sum_congr (by ext π; simp)
    intro π hπ
    apply Finset.prod_congr rfl
    intro i hi
    exact if_pos (matching_supported H π i)
  · intro π hπ
    have hn : ¬ (∀ i, (i,π i) ∈ H) := by simpa [matchingPerms] using hπ
    push_neg at hn
    obtain ⟨i, hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

theorem matching_det_unit (H : Finset (I × I)) (s : Finset (I × I)) :
    matchingDet H s (fun _ => 1) = ∑ π : matchingRows H, matchingD H π s := by
  rw [matching_det_expansion]
  simp [matchingMonomial]

theorem matching_permanent_unit (H : Finset (I × I)) :
    (matchingMatrix H (fun _ => 1)).permanent = (Fintype.card (matchingRows H) : ℚ) := by
  rw [matching_permanent_expansion]
  simp [matchingMonomial]

theorem matching_card_original (H : Finset (I × I)) :
    Fintype.card (matchingRows H) =
      (Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ H)).card := by
  exact Fintype.card_coe (matchingPerms H)

/-- A support matrix isolates exactly one matching monomial. -/
def matchingProbe (H : Finset (I × I)) (π : matchingRows H) : I × I → ℚ :=
  fun e => if e.2 = π.val e.1 then 1 else 0

theorem matching_monomial_probe (H : Finset (I × I)) (π τ : matchingRows H) :
    matchingMonomial H τ (matchingProbe H π) = if τ = π then 1 else 0 := by
  classical
  by_cases h : τ = π
  · subst τ
    simp [matchingMonomial, matchingProbe]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, τ.val i ≠ π.val i := by
      by_contra hn
      push_neg at hn
      exact h (Subtype.ext (Equiv.ext hn))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

theorem matching_det_probe (H : Finset (I × I)) (π : matchingRows H)
    (s : Finset (I × I)) :
    matchingDet H s (matchingProbe H π) = matchingD H π s := by
  rw [matching_det_expansion]
  simp_rw [matching_monomial_probe]
  simp

theorem matching_permanent_probe (H : Finset (I × I)) (π : matchingRows H) :
    (matchingMatrix H (matchingProbe H π)).permanent = 1 := by
  rw [matching_permanent_expansion]
  simp_rw [matching_monomial_probe]
  simp

/-- The exact coefficient dictionary for arbitrary tensor powers. -/
theorem matching_recovers_iff (H : Finset (I × I)) (t : ℕ)
    (c : (Fin t → Finset (I × I)) → ℚ) :
    (∀ w : Fin t → I × I → ℚ,
      (∏ j, (matchingMatrix H (w j)).permanent) =
        ∑ z, c z * ∏ j, matchingDet H (z j) (w j)) ↔
    ∀ p : Fin t → matchingRows H,
      (∑ z, c z * ∏ j, matchingD H (p j) (z j)) = 1 := by
  classical
  constructor
  · intro h p
    have hp := h (fun j => matchingProbe H (p j))
    simp_rw [matching_permanent_probe, matching_det_probe] at hp
    simpa using hp.symm
  · intro hc w
    simp_rw [matching_permanent_expansion, matching_det_expansion]
    rw [Fintype.prod_sum]
    simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    calc
      (∏ j, matchingMonomial H (p j) (w j)) =
          (∑ z, c z * ∏ j, matchingD H (p j) (z j)) *
            ∏ j, matchingMonomial H (p j) (w j) := by rw [hc p, one_mul]
      _ = ∑ z, c z * ((∏ j, matchingD H (p j) (z j)) *
          ∏ j, matchingMonomial H (p j) (w j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        ring

private def matchingToggle {E : Type} [DecidableEq E] (e : E) (s : Finset E) : Finset E :=
  if e ∈ s then s.erase e else insert e s

private theorem matching_toggle_twice {E : Type} [DecidableEq E] (e : E) (s : Finset E) :
    matchingToggle e (matchingToggle e s) = s := by
  by_cases h : e ∈ s
  · simp [matchingToggle, h]
  · simp [matchingToggle, h]

private theorem matching_sign_toggle_same (e : I × I) (s : Finset (I × I)) :
    matchingMaskSign (matchingToggle e s) e = -matchingMaskSign s e := by
  by_cases h : e ∈ s <;> simp [matchingToggle, matchingMaskSign, h]

private theorem matching_sign_toggle_other (e f : I × I) (h : f ≠ e)
    (s : Finset (I × I)) :
    matchingMaskSign (matchingToggle e s) f = matchingMaskSign s f := by
  by_cases he : e ∈ s <;> simp [matchingToggle, matchingMaskSign, he, h, Ne.symm h]

private def matchingToggleEquiv (e : I × I) :
    Finset (I × I) ≃ Finset (I × I) where
  toFun := matchingToggle e
  invFun := matchingToggle e
  left_inv := matching_toggle_twice e
  right_inv := matching_toggle_twice e

private theorem matching_D_toggle_hit (H : Finset (I × I))
    (π : matchingRows H) (j : I) (s : Finset (I × I)) :
    matchingD H π (matchingToggle (j,π.val j) s) = -matchingD H π s := by
  classical
  unfold matchingD
  have heach (i : I) :
      matchingMaskSign (matchingToggle (j,π.val j) s) (i,π.val i) =
        (if i = j then -1 else 1) * matchingMaskSign s (i,π.val i) := by
    by_cases hi : i = j
    · subst i
      simpa using matching_sign_toggle_same (j,π.val j) s
    · rw [if_neg hi, one_mul]
      apply matching_sign_toggle_other
      intro he
      exact hi (congrArg Prod.fst he)
  simp_rw [heach]
  rw [Finset.prod_mul_distrib]
  have hf : (∏ i : I, if i = j then (-1 : ℚ) else 1) = -1 := by simp
  rw [hf]
  ring

private theorem matching_D_toggle_miss (H : Finset (I × I))
    (π : matchingRows H) (e : I × I) (he : ∀ i, (i,π.val i) ≠ e)
    (s : Finset (I × I)) :
    matchingD H π (matchingToggle e s) = matchingD H π s := by
  unfold matchingD
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact matching_sign_toggle_other e (i,π.val i) (he i) s

/-- Distinct matching rows are orthogonal under all edge masks. -/
theorem matching_rows_orthogonal (H : Finset (I × I))
    (π τ : matchingRows H) (h : π ≠ τ) :
    (∑ s : Finset (I × I), matchingD H π s * matchingD H τ s) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, π.val j ≠ τ.val j := by
    by_contra hn
    push_neg at hn
    exact h (Subtype.ext (Equiv.ext hn))
  have hmiss (i : I) : (i,τ.val i) ≠ (j,π.val j) := by
    intro he
    have hi : i = j := congrArg Prod.fst he
    subst i
    exact hj (congrArg Prod.snd he).symm
  have heq := (matchingToggleEquiv (j,π.val j)).sum_comp
    (fun s => matchingD H π s * matchingD H τ s)
  change (∑ s, matchingD H π (matchingToggle (j,π.val j) s) *
    matchingD H τ (matchingToggle (j,π.val j) s)) =
      ∑ s, matchingD H π s * matchingD H τ s at heq
  simp_rw [matching_D_toggle_hit, matching_D_toggle_miss H τ _ hmiss,
    neg_mul, Finset.sum_neg_distrib] at heq
  linarith

/-- Every matching coefficient is a rational sign. -/
theorem matching_D_sq (H : Finset (I × I)) (π : matchingRows H)
    (s : Finset (I × I)) : matchingD H π s * matchingD H π s = 1 := by
  unfold matchingD
  have hs : (((Equiv.Perm.sign π.val : ℤ) : ℚ) *
      ((Equiv.Perm.sign π.val : ℤ) : ℚ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π.val) with h | h <;> rw [h] <;> norm_num
  have hp : (∏ i, matchingMaskSign s (i,π.val i)) *
      (∏ i, matchingMaskSign s (i,π.val i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have he (i : I) : matchingMaskSign s (i,π.val i) * matchingMaskSign s (i,π.val i) = 1 := by
      unfold matchingMaskSign
      split_ifs <;> norm_num
    simp_rw [he]
    simp
  calc
    _ = ((((Equiv.Perm.sign π.val : ℤ) : ℚ) *
        ((Equiv.Perm.sign π.val : ℤ) : ℚ))) *
      ((∏ i, matchingMaskSign s (i,π.val i)) *
        (∏ i, matchingMaskSign s (i,π.val i))) := by ring
    _ = 1 := by rw [hs, hp, one_mul]

theorem matching_gram (H : Finset (I × I)) (π τ : matchingRows H) :
    (∑ s : Finset (I × I), matchingD H π s * matchingD H τ s) =
      if π = τ then (Fintype.card (Finset (I × I)) : ℚ) else 0 := by
  classical
  by_cases h : π = τ
  · subst τ
    simp [matching_D_sq]
  · rw [if_neg h]
    exact matching_rows_orthogonal H π τ h

theorem matching_feasible (H : Finset (I × I)) :
    ∃ a : Finset (I × I) → ℚ,
      ∀ π : matchingRows H, ∑ s, matchingD H π s * a s = 1 := by
  classical
  have hn : (Fintype.card (Finset (I × I)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun s => (∑ τ : matchingRows H, matchingD H τ s) /
      (Fintype.card (Finset (I × I)) : ℚ), fun π => ?_⟩
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [matching_gram]
  simp [hn]

end MatchingDictionary

set_option maxHeartbeats 1000000 in
theorem matching_host_average (n : ℕ) (H : Finset (Fin n × Fin n))
    (best : Finset (Fin n × Fin n)) :
    (matchingPerms H).Nonempty →
    (∀ π ∈ matchingPerms H, ∀ τ ∈ matchingPerms H, ∃ r c : Equiv.Perm (Fin n),
      (∀ i j, (r i,c j) ∈ H ↔ (i,j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)) →
    (∑ π : matchingRows H, matchingD H π best) ≠ 0 →
    ∃ b : Finset (Fin n × Fin n) → ℚ,
      (∀ π : matchingRows H, ∑ s, b s * matchingD H π s = 1) ∧
      (∑ s, |b s|) ≤ ((matchingPerms H).card : ℚ) /
        |∑ π : matchingRows H, matchingD H π best| := by
  have h := host_averaging n H best
  let T := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, (i, π i) ∈ H)
  have heq : matchingPerms H = T := by
    ext π
    simp [matchingPerms, T]
  dsimp only [matchingRows, matchingD, matchingMaskSign]
  rw [heq]
  convert h using 1 <;> congr! 20
  all_goals first | rfl | (apply heq_of_eq; ext π; simp) | (ext π; simp)

set_option maxHeartbeats 2000000 in
theorem main_core (n : ℕ) (H : Finset (Fin n × Fin n)) :
    ∃ (a : Finset (Fin n × Fin n) → ℚ) (best : Finset (Fin n × Fin n)),
      (∀ s, |matchingDet H s (fun _ => 1)| ≤ |matchingDet H best (fun _ => 1)|) ∧
      ((matchingPerms H).Nonempty →
        (∀ π ∈ matchingPerms H, ∀ τ ∈ matchingPerms H, ∃ r c : Equiv.Perm (Fin n),
          (∀ i j, (r i,c j) ∈ H ↔ (i,j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)) →
        (∑ s, |a s|) * |matchingDet H best (fun _ => 1)| = ((matchingPerms H).card : ℚ)) ∧
      ∀ t : ℕ,
        (∀ w : Fin t → (Fin n × Fin n) → ℚ,
          (∏ j, (matchingMatrix H (w j)).permanent) =
            ∑ z : Fin t → Finset (Fin n × Fin n),
              (∏ j, a (z j)) * ∏ j, matchingDet H (z j) (w j)) ∧
        ∀ c : (Fin t → Finset (Fin n × Fin n)) → ℚ,
          (∀ w : Fin t → (Fin n × Fin n) → ℚ,
            (∏ j, (matchingMatrix H (w j)).permanent) =
              ∑ z, c z * ∏ j, matchingDet H (z j) (w j)) →
          (∑ s, |a s|)^t ≤ ∑ z, |c z| := by
  classical
  let D := matchingD H
  obtain ⟨a₀, ha₀⟩ := matching_feasible H
  obtain ⟨a, y, ha, hy, hm⟩ := rational_l1_primal_dual D a₀ ha₀
  have ha' : ∀ r, ∑ s, a s * D r s = 1 := by
    intro r
    simpa only [mul_comm] using ha r
  obtain ⟨best, _, hbest⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Fin n × Fin n)))
    (fun s => |matchingDet H s (fun _ => 1)|)
    ⟨∅, Finset.mem_univ _⟩
  have hbestD : ∀ s, |∑ r, D r s| ≤ |∑ r, D r best| := by
    intro s
    simpa only [matching_det_unit] using hbest s (Finset.mem_univ _)
  refine ⟨a, best, ?_, ?_, ?_⟩
  · intro s
    exact hbest s (Finset.mem_univ _)
  · intro hT htrans
    have hcard : Fintype.card (matchingRows H) = (matchingPerms H).card :=
      Fintype.card_coe _
    have hnr : (0 : ℚ) < Fintype.card (matchingRows H) := by
      rw [hcard]
      exact_mod_cast Finset.card_pos.mpr hT
    have hlo := unit_mass_bound D a ha' best hbestD
    have hδ : (∑ r, D r best) ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero, mul_zero] at hlo
      exact (not_le_of_gt hnr) hlo
    obtain ⟨b, hb, hbmass⟩ := matching_host_average n H best hT htrans hδ
    have hmin : (∑ s, |a s|) ≤ ∑ s, |b s| := by
      rw [hm]
      exact dual_weak_bound D y hy b hb
    rw [← hcard] at hbmass
    have hu : (∑ s, |a s|) * |∑ r, D r best| ≤
        (Fintype.card (matchingRows H) : ℚ) :=
      (le_div_iff₀ (abs_pos.mpr hδ)).mp (hmin.trans hbmass)
    simpa only [matching_det_unit, hcard] using le_antisymm hu hlo
  · intro t
    constructor
    · apply (matching_recovers_iff H t _).mpr
      exact tensor_recovery D a ha' t
    · intro c hc
      have hc' := (matching_recovers_iff H t c).mp hc
      rw [hm]
      exact tensor_dual_bound D y hy t c hc'

end PEqualNP.Outside.L_pcx_583

open PEqualNP.Outside.L_pcx_583 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_pcx_583 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
  let I := Fin n
  let E := I × I
  let masks := Finset E
  let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => if (i,j) ∈ H then w (i,j) else 0
  let det := fun (s : masks) (w : E → ℚ) =>
    Matrix.det (fun i j => if (i,j) ∈ s then -(mat w i j) else mat w i j : Matrix I I ℚ)
  let T := Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ H)
  let recovers := fun (t : ℕ) (a : (Fin t → masks) → ℚ) =>
    ∀ w : Fin t → E → ℚ, (∏ j, (mat (w j)).permanent) =
      ∑ z : Fin t → masks, a z * ∏ j, det (z j) (w j)
  let transitive := ∀ π ∈ T, ∀ τ ∈ T, ∃ r c : Equiv.Perm I,
    (∀ i j, (r i,c j) ∈ H ↔ (i,j) ∈ H) ∧ ∀ i, c (π i) = τ (r i)
  ∃ (a : masks → ℚ) (best : masks),
    let mass := ∑ s, |a s|
    (∀ s, |det s (fun _ => 1)| ≤ |det best (fun _ => 1)|) ∧
    (T.Nonempty → transitive → mass * |det best (fun _ => 1)| = (T.card : ℚ)) ∧
    ∀ t : ℕ,
      recovers t (fun z => ∏ j, a (z j)) ∧
      ∀ c : (Fin t → masks) → ℚ, recovers t c → mass^t ≤ ∑ z, |c z| := by
  intro n H
  dsimp only
  have decEqFin : (fun i j : Fin n => Classical.propDecidable (i = j)) =
      instDecidableEqFin n := Subsingleton.elim _ _
  rw [decEqFin]
  have h := main_core n H
  dsimp only [matchingPerms, matchingMatrix, matchingDet] at h
  convert h using 1 <;> congr! 30
  all_goals first
    | apply congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M.det)
    | apply congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M.permanent)
  all_goals
    unfold Matrix
    funext i j
    try unfold matchingMatrix
    split_ifs <;> rfl
