import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26095


theorem la (T W : Finset ℕ) (Φ : (W → ℚ) →ₗ[ℚ] (T → ℚ)) (h : T.card ≤ W.card) :
    (∃ y : W → ℚ, y ≠ 0 ∧ Φ y = 0) ∨ Function.Surjective Φ := by
  by_cases hi : Function.Injective Φ
  · right
    have h1 := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega)).1 hi
  · left
    rw [injective_iff_map_eq_zero] at hi
    simp only [not_forall] at hi
    obtain ⟨a, h1, h2⟩ := hi
    exact ⟨a, h2, h1⟩

theorem la2 (T W : Finset ℕ) (Φ : (W → ℚ) →ₗ[ℚ] (T → ℚ)) (h : T.card < W.card) :
    ∃ y : W → ℚ, y ≠ 0 ∧ Φ y = 0 := by
  by_contra hc
  have hi : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha; by_contra h'; exact hc ⟨a, h', ha⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega

theorem clear (U : Finset ℕ) (y : ℕ → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ v ∈ U, ∃ z : ℤ, (z : ℚ) = D * y v := by
  refine ⟨∏ v ∈ U, (y v).den, Finset.prod_pos (fun v _ => (y v).den_pos), fun v hv => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v => (y v).den) hv
  refine ⟨(y v).num * k, ?_⟩
  rw [hk]; push_cast
  rw [← Rat.mul_den_eq_num]; ring

def len (Cl : List (List ℕ)) (c : ℕ) : ℕ := (Cl.getD c []).length
def lit (Cl : List (List ℕ)) (c p : ℕ) : ℕ := (Cl.getD c []).getD p 0
def val (Cl : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) : Bool :=
  A (lit Cl c p / 2) != (lit Cl c p % 2 == 1)
def nae (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ ∃ q : ℕ, q < len Cl c ∧ val Cl A c p ≠ val Cl A c q
def vars (Cl : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range (len Cl c)).image (fun p => lit Cl c p / 2))
def sg (Cl : List (List ℕ)) (c p : ℕ) : ℚ := if lit Cl c p % 2 = 0 then 1 else -1
def rowQ (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℚ) (c : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (len Cl c), (w c p : ℚ) * sg Cl c p * y (lit Cl c p / 2)
def rowZ (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (len Cl c),
    w c p * (if lit Cl c p % 2 = 0 then (1 : ℤ) else -1) * y (lit Cl c p / 2)

theorem rowZ_cast (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (c : ℕ) :
    ((rowZ Cl w y c : ℤ) : ℚ) = rowQ Cl w (fun v => (y v : ℚ)) c := by
  unfold rowZ rowQ sg; push_cast; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp

theorem rowQ_add (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y z : ℕ → ℚ) (c : ℕ) :
    rowQ Cl w (y + z) c = rowQ Cl w y c + rowQ Cl w z c := by
  unfold rowQ; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
  simp only [Pi.add_apply]; ring

theorem rowQ_smul (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (a : ℚ) (y : ℕ → ℚ) (c : ℕ) :
    rowQ Cl w (fun v => a * y v) c = a * rowQ Cl w y c := by
  unfold rowQ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

theorem rowQ_congr (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y z : ℕ → ℚ) (c : ℕ)
    (h : ∀ p < len Cl c, y (lit Cl c p / 2) = z (lit Cl c p / 2)) :
    rowQ Cl w y c = rowQ Cl w z c := by
  unfold rowQ; apply Finset.sum_congr rfl; intro p hp; rw [h p (Finset.mem_range.1 hp)]

theorem rowQ_zero (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℚ) (c : ℕ)
    (h : ∀ p < len Cl c, y (lit Cl c p / 2) = 0) : rowQ Cl w y c = 0 := by
  unfold rowQ; apply Finset.sum_eq_zero; intro p hp; rw [h p (Finset.mem_range.1 hp)]; ring

theorem mem_vars (Cl : List (List ℕ)) (S : Finset ℕ) (v : ℕ) :
    v ∈ vars Cl S ↔ ∃ c ∈ S, ∃ p < len Cl c, lit Cl c p / 2 = v := by
  unfold vars; simp [Finset.mem_biUnion, Finset.mem_image]

theorem nae_congr (Cl : List (List ℕ)) (A B : ℕ → Bool) (c : ℕ)
    (h : ∀ p < len Cl c, A (lit Cl c p / 2) = B (lit Cl c p / 2)) (hA : nae Cl A c) :
    nae Cl B c := by
  obtain ⟨p, hp, q, hq, hne⟩ := hA
  refine ⟨p, hp, q, hq, ?_⟩
  unfold val at *; rw [← h p hp, ← h q hq]; exact hne

theorem val_pos (Cl : List (List ℕ)) (A' : ℕ → Bool) (Y : ℕ → ℚ) (c p : ℕ)
    (h : 0 < sg Cl c p * Y (lit Cl c p / 2)) :
    val Cl (fun v => if Y v = 0 then A' v else decide (0 < Y v)) c p = true := by
  unfold val sg at *
  split_ifs at h with h2
  · have hY : 0 < Y (lit Cl c p / 2) := by linarith
    simp [hY.ne', hY, h2]
  · have hY : Y (lit Cl c p / 2) < 0 := by linarith
    have h3 : lit Cl c p % 2 = 1 := by omega
    simp [hY.ne, not_lt.2 hY.le, h3]

theorem val_neg (Cl : List (List ℕ)) (A' : ℕ → Bool) (Y : ℕ → ℚ) (c p : ℕ)
    (h : sg Cl c p * Y (lit Cl c p / 2) < 0) :
    val Cl (fun v => if Y v = 0 then A' v else decide (0 < Y v)) c p = false := by
  unfold val sg at *
  split_ifs at h with h2
  · have hY : Y (lit Cl c p / 2) < 0 := by linarith
    simp [hY.ne, not_lt.2 hY.le, h2]
  · have hY : 0 < Y (lit Cl c p / 2) := by linarith
    have h3 : lit Cl c p % 2 = 1 := by omega
    simp [hY.ne', hY, h3]

theorem aut (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (c : ℕ) (Y : ℕ → ℚ) (A' : ℕ → Bool)
    (hw : ∀ p < len Cl c, 0 < w c p) (hr : rowQ Cl w Y c = 0)
    (hp : ∃ p < len Cl c, Y (lit Cl c p / 2) ≠ 0) :
    nae Cl (fun v => if Y v = 0 then A' v else decide (0 < Y v)) c := by
  have hs : ∀ p, sg Cl c p ≠ 0 := by intro p; unfold sg; split_ifs <;> norm_num
  have hsum : ∑ p ∈ Finset.range (len Cl c), (w c p : ℚ) * (sg Cl c p * Y (lit Cl c p / 2)) = 0 := by
    rw [← hr]; unfold rowQ; apply Finset.sum_congr rfl; intro p _; ring
  obtain ⟨p0, hp0, hY0⟩ := hp
  have hnz : (w c p0 : ℚ) * (sg Cl c p0 * Y (lit Cl c p0 / 2)) ≠ 0 := by
    have : (0 : ℚ) < w c p0 := by exact_mod_cast hw p0 hp0
    exact mul_ne_zero this.ne' (mul_ne_zero (hs p0) hY0)
  have hpos : ∃ p < len Cl c, 0 < sg Cl c p * Y (lit Cl c p / 2) := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun p hp => by
      have : (0 : ℚ) < w c p := by exact_mod_cast hw p (Finset.mem_range.1 hp)
      exact mul_nonpos_of_nonneg_of_nonpos this.le (hcon p (Finset.mem_range.1 hp)))).1 hsum
    exact hnz (this p0 (Finset.mem_range.2 hp0))
  have hneg : ∃ p < len Cl c, sg Cl c p * Y (lit Cl c p / 2) < 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun p hp => by
      have : (0 : ℚ) < w c p := by exact_mod_cast hw p (Finset.mem_range.1 hp)
      exact mul_nonneg this.le (hcon p (Finset.mem_range.1 hp)))).1 hsum
    exact hnz (this p0 (Finset.mem_range.2 hp0))
  obtain ⟨p, hp, h1⟩ := hpos
  obtain ⟨q, hq, h2⟩ := hneg
  refine ⟨p, hp, q, hq, ?_⟩
  rw [val_pos Cl A' Y c p h1, val_neg Cl A' Y c q h2]; decide

def Y0 (A : ℕ → Bool) : ℕ → ℚ := fun v => if A v then 1 else -1

def wf (Cl : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) : ℤ :=
  if val Cl A c p = true then
    (((Finset.range (len Cl c)).filter (fun q => val Cl A c q = false)).card : ℤ)
  else (((Finset.range (len Cl c)).filter (fun q => val Cl A c q = true)).card : ℤ)

theorem sgY (Cl : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) :
    sg Cl c p * Y0 A (lit Cl c p / 2) = if val Cl A c p = true then 1 else -1 := by
  unfold sg Y0 val
  rcases Nat.mod_two_eq_zero_or_one (lit Cl c p) with h | h <;>
    cases hA : A (lit Cl c p / 2) <;> simp [h]

theorem wf_pos (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) (h : nae Cl A c) (p : ℕ)
    (_hp : p < len Cl c) : 0 < wf Cl A c p := by
  obtain ⟨p1, hp1, q1, hq1, hne⟩ := h
  have hT : ∃ r < len Cl c, val Cl A c r = true ∧ ∃ r' < len Cl c, val Cl A c r' = false := by
    cases h1 : val Cl A c p1 <;> cases h2 : val Cl A c q1 <;> rw [h1, h2] at hne <;>
      first | exact absurd rfl hne | exact ⟨q1, hq1, h2, p1, hp1, h1⟩ | exact ⟨p1, hp1, h1, q1, hq1, h2⟩
  obtain ⟨r, hr, hrv, r', hr', hr'v⟩ := hT
  unfold wf
  split_ifs
  · exact_mod_cast Finset.card_pos.2 ⟨r', Finset.mem_filter.2 ⟨Finset.mem_range.2 hr', hr'v⟩⟩
  · exact_mod_cast Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hrv⟩⟩

theorem fact1 (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ → ℤ)
    (hw : ∀ p < len Cl c, w c p = wf Cl A c p) : rowQ Cl w (Y0 A) c = 0 := by
  unfold rowQ
  have : ∀ p ∈ Finset.range (len Cl c), (w c p : ℚ) * sg Cl c p * Y0 A (lit Cl c p / 2) =
      if val Cl A c p = true then
        (((Finset.range (len Cl c)).filter (fun q => val Cl A c q = false)).card : ℚ)
      else -(((Finset.range (len Cl c)).filter (fun q => val Cl A c q = true)).card : ℚ) := by
    intro p hp
    rw [mul_assoc, sgY, hw p (Finset.mem_range.1 hp)]
    unfold wf; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true]
  ring

def ext (W : Finset ℕ) (y : W → ℚ) (v : ℕ) : ℚ := if h : v ∈ W then y ⟨v, h⟩ else 0

def Phi (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (T W : Finset ℕ) : (W → ℚ) →ₗ[ℚ] (T → ℚ) where
  toFun y := fun c => rowQ Cl w (ext W y) c.1
  map_add' y z := by
    funext c
    have : ext W (y + z) = ext W y + ext W z := by
      funext v; simp only [ext, Pi.add_apply]; split_ifs <;> simp
    simp only [Pi.add_apply]; rw [this, rowQ_add]
  map_smul' a y := by
    funext c
    have : ext W (a • y) = fun v => a * ext W y v := by
      funext v; unfold ext; split_ifs <;> simp
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [this, rowQ_smul]

theorem ext_ne (W : Finset ℕ) (y : W → ℚ) (h : y ≠ 0) : ∃ v ∈ W, ext W y v ≠ 0 := by
  obtain ⟨⟨v, hv⟩, hne⟩ := Function.ne_iff.1 h
  exact ⟨v, hv, by simp only [ext, hv]; exact hne⟩

theorem ext_out (W : Finset ℕ) (y : W → ℚ) (v : ℕ) (h : v ∉ W) : ext W y v = 0 := by
  simp only [ext, h]; rfl

theorem notB (Cl : List (List ℕ)) (n : ℕ) (w : ℕ → ℕ → ℤ)
    (hw : ∀ c, c < Cl.length → ∀ p, p < len Cl c → 0 < w c p) (Y : ℕ → ℚ)
    (hr : ∀ c, c < Cl.length → rowQ Cl w Y c = 0) (v0 : ℕ) (hv0 : v0 < n) (hY : Y v0 ≠ 0) :
    ¬ (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c, c < Cl.length → ∀ p, p < len Cl c → 0 < w c p) →
      (∀ c, c < Cl.length → rowZ Cl w y c = 0) → ∀ v, v < n → y v = 0) := by
  intro hB
  classical
  set U := Finset.range n ∪ vars Cl (Finset.range Cl.length) with hU
  obtain ⟨D, hD, hz⟩ := clear U Y
  have hex : ∀ v, ∃ z : ℤ, v ∈ U → (z : ℚ) = D * Y v := fun v => by
    by_cases h : v ∈ U
    · obtain ⟨z, hz⟩ := hz v h; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz' using hex
  let yi : ℕ → ℤ := fun v => if v ∈ U then z v else 0
  have hcast : ∀ v ∈ U, ((yi v : ℤ) : ℚ) = D * Y v := by
    intro v hv; simp only [yi, hv]; exact hz' v hv
  have h0 := hB w yi hw (fun c hc => by
    have h1 := rowZ_cast Cl w yi c
    rw [rowQ_congr Cl w _ (fun v => (D : ℚ) * Y v) c ?_, rowQ_smul, hr c hc, mul_zero] at h1
    · exact_mod_cast h1
    · intro p hp; apply hcast; apply Finset.mem_union_right; rw [mem_vars]
      exact ⟨c, Finset.mem_range.2 hc, p, hp, rfl⟩) v0 hv0
  have h2 := hcast v0 (Finset.mem_union_left _ (Finset.mem_range.2 hv0))
  rw [h0] at h2; push_cast at h2
  have hD' : (D : ℚ) ≠ 0 := by positivity
  rcases mul_eq_zero.1 h2.symm with h | h
  · exact hD' h
  · exact hY h

theorem seymour (Cl : List (List ℕ)) (S : Finset ℕ) (hun : ¬ ∃ A, ∀ c ∈ S, nae Cl A c)
    (hmin : ∀ S' ⊂ S, ∃ A, ∀ c ∈ S', nae Cl A c) : (vars Cl S).card ≤ S.card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy0, hy⟩ := la2 S (vars Cl S) (Phi Cl (fun _ _ => 1) S (vars Cl S)) hlt
  set Y := ext (vars Cl S) y with hYdef
  have hrow : ∀ c ∈ S, rowQ Cl (fun _ _ => 1) Y c = 0 := fun c hc => congrFun hy ⟨c, hc⟩
  obtain ⟨v0, hv0, hY0⟩ := ext_ne _ y hy0
  obtain ⟨c1, hc1, p1, hp1, hv1⟩ := (mem_vars Cl S v0).1 hv0
  have hss : S.filter (fun c => ∀ p < len Cl c, Y (lit Cl c p / 2) = 0) ⊂ S :=
    Finset.filter_ssubset.2 ⟨c1, hc1, fun h => hY0 (hv1 ▸ h p1 hp1)⟩
  obtain ⟨A', hA'⟩ := hmin _ hss
  apply hun
  refine ⟨fun v => if Y v = 0 then A' v else decide (0 < Y v), fun c hc => ?_⟩
  by_cases h : ∀ p < len Cl c, Y (lit Cl c p / 2) = 0
  · exact nae_congr Cl A' _ c (fun p hp => by simp [h p hp]) (hA' c (Finset.mem_filter.2 ⟨hc, h⟩))
  · simp only [not_forall] at h
    obtain ⟨p, hp, hne⟩ := h
    exact aut Cl _ c Y A' (fun p _ => by norm_num) (hrow c hc) ⟨p, hp, hne⟩

theorem main (Cl : List (List ℕ)) (n : ℕ)
    (hcov : ∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < len Cl c ∧ lit Cl c p / 2 = v)
    (hnm : n = Cl.length) (hn : 0 < n) :
    (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → nae Cl A c) ∧
      (∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cl.length → d ≠ c → nae Cl A d)) ↔
     ((∀ S : Finset ℕ, S ⊆ Finset.range Cl.length → S.Nonempty → S ≠ Finset.range Cl.length →
        S.card < (vars Cl S).card) ∧
      (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c < Cl.length → ∀ p : ℕ, p < len Cl c → 0 < w c p) →
        (∀ c : ℕ, c < Cl.length → rowZ Cl w y c = 0) → ∀ v : ℕ, v < n → y v = 0))) := by
  classical
  constructor
  · rintro ⟨hun, hmin⟩
    have hB : ∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ c : ℕ, c < Cl.length → ∀ p : ℕ, p < len Cl c → 0 < w c p) →
        (∀ c : ℕ, c < Cl.length → rowZ Cl w y c = 0) → ∀ v : ℕ, v < n → y v = 0 := by
      intro w y hw hrow v hv
      by_contra hyv
      obtain ⟨c0, hc0, p0, hp0, hv0⟩ := hcov v hv
      obtain ⟨A', hA'⟩ := hmin c0 hc0
      apply hun
      refine ⟨fun v => if (y v : ℚ) = 0 then A' v else decide (0 < (y v : ℚ)), fun d hd => ?_⟩
      have hr : rowQ Cl w (fun v => (y v : ℚ)) d = 0 := by
        rw [← rowZ_cast]; exact_mod_cast hrow d hd
      by_cases h : ∀ p < len Cl d, (y (lit Cl d p / 2) : ℚ) = 0
      · have hdc : d ≠ c0 := by
          rintro rfl; apply hyv; have := h p0 hp0; rw [hv0] at this; exact_mod_cast this
        exact nae_congr Cl A' _ d (fun p hp => by simp [h p hp]) (hA' d hd hdc)
      · simp only [not_forall] at h
        obtain ⟨p, hp, hne⟩ := h
        exact aut Cl w d (fun v => (y v : ℚ)) A' (fun p hp => hw d hd p hp) hr ⟨p, hp, hne⟩
    have hVc := seymour Cl (Finset.range Cl.length)
      (by rintro ⟨A, hA⟩; exact hun ⟨A, fun c hc => hA c (Finset.mem_range.2 hc)⟩) (by
        intro S' hS'
        obtain ⟨c0, hc0, hc0'⟩ := Finset.exists_of_ssubset hS'
        obtain ⟨A', hA'⟩ := hmin c0 (Finset.mem_range.1 hc0)
        exact ⟨A', fun c hc => hA' c (Finset.mem_range.1 (hS'.subset hc))
          (by rintro rfl; exact hc0' hc)⟩)
    have hsub : Finset.range n ⊆ vars Cl (Finset.range Cl.length) := by
      intro v hv
      obtain ⟨c, hc, p, hp, h⟩ := hcov v (Finset.mem_range.1 hv)
      rw [mem_vars]; exact ⟨c, Finset.mem_range.2 hc, p, hp, h⟩
    have hV : vars Cl (Finset.range Cl.length) = Finset.range n :=
      (Finset.eq_of_subset_of_card_le hsub (by simp only [Finset.card_range] at hVc ⊢; omega)).symm
    refine ⟨?_, hB⟩
    intro S hS hne hSne
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨c0, hc0, hc0S⟩ : ∃ c0 ∈ Finset.range Cl.length, c0 ∉ S := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hSne (Finset.Subset.antisymm hS h)
    obtain ⟨A', hA'⟩ := hmin c0 (Finset.mem_range.1 hc0)
    have hAS : ∀ c ∈ S, nae Cl A' c := fun c hc =>
      hA' c (Finset.mem_range.1 (hS hc)) (by rintro rfl; exact hc0S hc)
    have hVS : vars Cl S ⊆ Finset.range n := by
      intro v hv; rw [← hV, mem_vars]
      obtain ⟨c, hc, p, hp, h⟩ := (mem_vars Cl S v).1 hv
      exact ⟨c, hS hc, p, hp, h⟩
    have hTW : (Finset.range Cl.length \ S).card ≤ (Finset.range n \ vars Cl S).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hS
      have h2 := Finset.card_sdiff_add_card_eq_card hVS
      simp only [Finset.card_range] at h1 h2
      omega
    let wS : ℕ → ℕ → ℤ := fun c p => if c ∈ S then wf Cl A' c p else 1
    have hwS : ∀ c, c < Cl.length → ∀ p, p < len Cl c → 0 < wS c p := by
      intro c _ p hp; simp only [wS]; split_ifs with h
      · exact wf_pos Cl A' c (hAS c h) p hp
      · norm_num
    let YV : ℕ → ℚ := fun v => if v ∈ vars Cl S then Y0 A' v else 0
    have hSrowV : ∀ c ∈ S, rowQ Cl wS YV c = 0 := by
      intro c hc
      rw [rowQ_congr Cl wS YV (Y0 A') c (fun p hp => by
        simp only [YV, (mem_vars Cl S _).2 ⟨c, hc, p, hp, rfl⟩]; rfl)]
      exact fact1 Cl A' c wS (fun p _ => by simp [wS, hc])
    have hSext : ∀ (y : ↥(Finset.range n \ vars Cl S) → ℚ), ∀ c ∈ S,
        rowQ Cl wS (ext (Finset.range n \ vars Cl S) y) c = 0 := by
      intro y c hc; apply rowQ_zero; intro p hp; apply ext_out; intro hm
      exact (Finset.mem_sdiff.1 hm).2 ((mem_vars Cl S _).2 ⟨c, hc, p, hp, rfl⟩)
    rcases la _ _ (Phi Cl wS (Finset.range Cl.length \ S) (Finset.range n \ vars Cl S)) hTW with
      ⟨y, hy0, hy⟩ | hsurj
    · obtain ⟨v0, hv0, hY0⟩ := ext_ne _ y hy0
      apply notB Cl n wS hwS (ext _ y) ?_ v0
        (Finset.mem_range.1 (Finset.mem_sdiff.1 hv0).1) hY0 hB
      intro c hc
      by_cases hcS : c ∈ S
      · exact hSext y c hcS
      · exact congrFun hy ⟨c, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hc, hcS⟩⟩
    · obtain ⟨y, hy⟩ := hsurj (fun c => - rowQ Cl wS YV c.1)
      obtain ⟨c1, hc1⟩ := hne
      obtain ⟨p, hp, q, hq, _⟩ := hAS c1 hc1
      have hv0 : lit Cl c1 p / 2 ∈ vars Cl S := (mem_vars Cl S _).2 ⟨c1, hc1, p, hp, rfl⟩
      apply notB Cl n wS hwS (YV + ext _ y) ?_ (lit Cl c1 p / 2)
        (Finset.mem_range.1 (hVS hv0)) ?_ hB
      · intro c hc; rw [rowQ_add]
        by_cases hcS : c ∈ S
        · rw [hSrowV c hcS, hSext y c hcS, add_zero]
        · have := congrFun hy ⟨c, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hc, hcS⟩⟩
          change rowQ Cl wS (ext _ y) c = - rowQ Cl wS YV c at this
          rw [this]; ring
      · have hout : ext (Finset.range n \ vars Cl S) y (lit Cl c1 p / 2) = 0 :=
          ext_out _ y _ (fun hm => (Finset.mem_sdiff.1 hm).2 hv0)
        simp only [Pi.add_apply, YV, hout, add_zero]
        simp only [hv0]; unfold Y0; split_ifs <;> norm_num
  · rintro ⟨ha, hB⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA⟩
      exact notB Cl n (wf Cl A) (fun c hc p hp => wf_pos Cl A c (hA c hc) p hp) (Y0 A)
        (fun c _ => fact1 Cl A c (wf Cl A) (fun _ _ => rfl)) 0 hn
        (by unfold Y0; split_ifs <;> norm_num) hB
    · intro c0 hc0
      by_contra hno
      have hPF : (Finset.range Cl.length).erase c0 ∈
          ((Finset.range Cl.length).erase c0).powerset.filter
            (fun S => ¬ ∃ A, ∀ c ∈ S, nae Cl A c) :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, fun ⟨A, hA⟩ => hno ⟨A, fun d hd hdc =>
          hA d (Finset.mem_erase.2 ⟨hdc, Finset.mem_range.2 hd⟩)⟩⟩
      obtain ⟨S, hSF, hSmin⟩ := Finset.exists_min_image _ Finset.card ⟨_, hPF⟩
      obtain ⟨hSP, hSun⟩ := Finset.mem_filter.1 hSF
      rw [Finset.mem_powerset] at hSP
      have hle := seymour Cl S hSun (by
        intro S' hS'
        by_contra h
        have h1 := hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS'.subset.trans hSP), h⟩)
        have h2 := Finset.card_lt_card hS'
        omega)
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        exact hSun ⟨fun _ => true, by simp⟩
      have := ha S (hSP.trans (Finset.erase_subset _ _)) hSne (by
        intro h
        have hc : c0 ∈ S := h ▸ Finset.mem_range.2 hc0
        exact (Finset.mem_erase.1 (hSP hc)).1 rfl)
      omega

end PEqualNP.Outside.L_lib_26095

theorem PEqualNP.Outside.L_lib_26095 : (∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let row : (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun w y c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  n = m →
  0 < n →
  (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)) ↔
   ((∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S ≠ Finset.range m → S.card < (vars S).card) ∧
    (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
       (∀ c : ℕ, c < m → row w y c = 0) → ∀ v : ℕ, v < n → y v = 0)))) := by
  intro Cl n m len lit nae vars row
  exact PEqualNP.Outside.L_lib_26095.main Cl n
