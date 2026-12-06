import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_717

open Polynomial

def bitsEq (K : ℕ) : Fin (2 ^ K) ≃ (Fin K → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

def enc (K n : ℕ) : Fin K → Bool := if h : n < 2 ^ K then bitsEq K ⟨n, h⟩ else fun _ => false

def dec (K : ℕ) (f : Fin K → Bool) : ℕ := ((bitsEq K).symm f).val

theorem dec_enc {K n : ℕ} (h : n < 2 ^ K) : dec K (enc K n) = n := by
  simp [dec, enc, h]

theorem enc_inj {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (h : enc K a = enc K b) : a = b := by
  rw [← dec_enc ha, ← dec_enc hb, h]

section proto

variable {X Y : Type} (K L : ℕ) (sA : Y → ℕ) (hB : X → ℕ → ℕ) (oC : Y → ℕ → ℕ → ℕ × ℕ)

def proto (x : X) (y : Y) (t : Fin (K + K + L + L)) : Bool :=
  if h0 : t.val < K then enc K (sA y) ⟨t.val, h0⟩
  else if h1 : t.val < K + K then enc K (hB x (sA y)) ⟨t.val - K, by omega⟩
  else if h2 : t.val < K + K + L then enc L (oC y (sA y) (hB x (sA y))).1 ⟨t.val - (K + K), by omega⟩
  else enc L (oC y (sA y) (hB x (sA y))).2 ⟨t.val - (K + K + L), by omega⟩

def outp (w : Fin (K + K + L + L) → Bool) : ℕ × ℕ :=
  (dec L (fun j => w ⟨K + K + j.val, by omega⟩), dec L (fun j => w ⟨K + K + L + j.val, by omega⟩))

variable {K L sA hB oC}

theorem sA_eq (hs : ∀ y, sA y < 2 ^ K) {x x' : X} {y y' : Y}
    (h : ∀ u : Fin (K + K + L + L), u.val < K → proto K L sA hB oC x y u = proto K L sA hB oC x' y' u) :
    sA y = sA y' := by
  apply enc_inj (hs y) (hs y')
  funext j
  have := h ⟨j.val, by omega⟩ j.isLt
  simpa [proto, j.isLt] using this

theorem hB_eq (hs : ∀ y, sA y < 2 ^ K) (hv : ∀ x s, hB x s < 2 ^ K) {x x' : X} {y y' : Y}
    (h : ∀ u : Fin (K + K + L + L), u.val < K + K → proto K L sA hB oC x y u = proto K L sA hB oC x' y' u) :
    sA y = sA y' ∧ hB x (sA y) = hB x' (sA y') := by
  have h1 : sA y = sA y' := sA_eq hs (fun u hu => h u (by omega))
  refine ⟨h1, ?_⟩
  apply enc_inj (hv _ _) (hv _ _)
  funext j
  have := h ⟨K + j.val, by omega⟩ (by simp)
  have e1 : ¬ (K + j.val < K) := by omega
  have e2 : K + j.val < K + K := by omega
  simp only [proto, e1, e2, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel_left] at this
  simpa using this

theorem proto_ok (hs : ∀ y, sA y < 2 ^ K) (hv : ∀ x s, hB x s < 2 ^ K) :
    ∀ t : Fin (K + K + L + L), ∀ w : Fin (K + K + L + L) → Bool,
      (∀ (x : X) (y y' : Y), (∀ u < t, proto K L sA hB oC x y u = w u) → (∀ u < t, proto K L sA hB oC x y' u = w u) →
        proto K L sA hB oC x y t = proto K L sA hB oC x y' t) ∨
      (∀ (x x' : X) y, (∀ u < t, proto K L sA hB oC x y u = w u) → (∀ u < t, proto K L sA hB oC x' y u = w u) →
        proto K L sA hB oC x y t = proto K L sA hB oC x' y t) := by
  intro t w
  by_cases h0 : t.val < K
  · right
    intro x x' y _ _
    simp [proto, h0]
  by_cases h1 : t.val < K + K
  · left
    intro x y y' hy hy'
    have hs' : sA y = sA y' := sA_eq hs (fun u hu => by
      rw [hy u (Fin.lt_def.2 (by omega)), hy' u (Fin.lt_def.2 (by omega))])
    simp [proto, h0, h1, hs']
  · right
    intro x x' y hx hx'
    have hh := hB_eq (x := x) (x' := x') (y := y) (y' := y) hs hv (fun u hu => by
      rw [hx u (Fin.lt_def.2 (by omega)), hx' u (Fin.lt_def.2 (by omega))])
    simp [proto, h0, h1, hh.2]

theorem outp_proto (hs : ∀ y, sA y < 2 ^ K) (hv : ∀ x s, hB x s < 2 ^ K)
    (ho : ∀ y s v, (oC y s v).1 < 2 ^ L ∧ (oC y s v).2 < 2 ^ L) (x : X) (y : Y) :
    outp K L (proto K L sA hB oC x y) = oC y (sA y) (hB x (sA y)) := by
  have a1 : (fun j : Fin L => proto K L sA hB oC x y ⟨K + K + j.val, by omega⟩) =
      enc L (oC y (sA y) (hB x (sA y))).1 := by
    funext j
    have e1 : ¬ (K + K + j.val < K) := by omega
    have e2 : ¬ (K + K + j.val < K + K) := by omega
    have e3 : K + K + j.val < K + K + L := by omega
    simp only [proto, e1, e2, e3, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel_left]
  have a2 : (fun j : Fin L => proto K L sA hB oC x y ⟨K + K + L + j.val, by omega⟩) =
      enc L (oC y (sA y) (hB x (sA y))).2 := by
    funext j
    have e1 : ¬ (K + K + L + j.val < K) := by omega
    have e2 : ¬ (K + K + L + j.val < K + K) := by omega
    have e3 : ¬ (K + K + L + j.val < K + K + L) := by omega
    simp only [proto, e1, e2, e3, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]
  simp only [outp, a1, a2, dec_enc (ho _ _ _).1, dec_enc (ho _ _ _).2]

end proto

section hash

variable {m p : ℕ}

def code (m : ℕ) (e : Fin m × Fin m) : ℕ := (finProdFinEquiv e : Fin (m * m)).val

theorem code_inj (m : ℕ) : Function.Injective (code m) :=
  Fin.val_injective.comp finProdFinEquiv.injective

theorem code_lt (e : Fin m × Fin m) : code m e < m * m := (finProdFinEquiv e : Fin (m * m)).isLt

def hash (s : ZMod p) (G : Finset (Fin m × Fin m)) : ZMod p := ∑ e ∈ G, s ^ code m e

noncomputable def poly (p : ℕ) (G : Finset (Fin m × Fin m)) : (ZMod p)[X] := ∑ e ∈ G, X ^ code m e

theorem poly_eval (s : ZMod p) (G : Finset (Fin m × Fin m)) : (poly p G).eval s = hash s G := by
  simp [poly, hash, eval_finsetSum]

theorem poly_coeff (G : Finset (Fin m × Fin m)) (e : Fin m × Fin m) :
    (poly p G).coeff (code m e) = if e ∈ G then 1 else 0 := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_X_pow, (code_inj m).eq_iff]
  rw [Finset.sum_ite_eq]

theorem poly_deg (G : Finset (Fin m × Fin m)) : (poly p G).natDegree ≤ m * m :=
  natDegree_sum_le_of_forall_le _ _ (fun e _ => (natDegree_X_pow_le _).trans (code_lt e).le)

theorem poly_ne [Fact p.Prime] {G G' : Finset (Fin m × Fin m)} (h : G ≠ G') : poly p G - poly p G' ≠ 0 := by
  intro h0
  apply h
  ext e
  have := congrArg (fun P => P.coeff (code m e)) h0
  simp only [coeff_sub, poly_coeff, coeff_zero] at this
  by_cases h1 : e ∈ G <;> by_cases h2 : e ∈ G' <;> simp_all

theorem good [hp : Fact p.Prime] (V : Finset (Finset (Fin m × Fin m))) (hV : V.card ≤ m * m)
    (hpm : m * m * m * m * m * m < p) :
    ∃ s : ZMod p, ∀ G ∈ V, ∀ G' ∈ V, hash s G = hash s G' → G = G' := by
  classical
  let Bad : Finset (ZMod p) := (V ×ˢ V).biUnion
    (fun pr => if pr.1 = pr.2 then ∅ else (poly p pr.1 - poly p pr.2).roots.toFinset)
  have hcard : Bad.card < p := by
    have h1 : Bad.card ≤ ∑ pr ∈ V ×ˢ V,
        (if pr.1 = pr.2 then (∅ : Finset (ZMod p)) else (poly p pr.1 - poly p pr.2).roots.toFinset).card :=
      Finset.card_biUnion_le
    have h2 : ∀ pr ∈ V ×ˢ V,
        (if pr.1 = pr.2 then (∅ : Finset (ZMod p)) else (poly p pr.1 - poly p pr.2).roots.toFinset).card ≤ m * m := by
      intro pr _
      split_ifs
      · simp
      · calc _ ≤ (poly p pr.1 - poly p pr.2).roots.card := Multiset.toFinset_card_le _
          _ ≤ (poly p pr.1 - poly p pr.2).natDegree := card_roots' _
          _ ≤ max (poly p pr.1).natDegree (poly p pr.2).natDegree := natDegree_sub_le _ _
          _ ≤ m * m := max_le (poly_deg _) (poly_deg _)
    have h3 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [Finset.card_product, smul_eq_mul] at h3
    have h4 : V.card * V.card * (m * m) ≤ m * m * (m * m) * (m * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul hV hV) le_rfl
    calc Bad.card ≤ _ := h1.trans h3
      _ ≤ _ := h4
      _ = m * m * m * m * m * m := by ring
      _ < p := hpm
  obtain ⟨s, hs⟩ : ∃ s : ZMod p, s ∉ Bad := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : (Finset.univ : Finset (ZMod p)) ⊆ Bad := fun s _ => hcon s
    have := Finset.card_le_card this
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨s, fun G hG G' hG' hh => ?_⟩
  by_contra hne
  apply hs
  simp only [Bad, Finset.mem_biUnion, Finset.mem_product]
  refine ⟨(G, G'), ⟨hG, hG'⟩, ?_⟩
  simp only [hne, if_false, Multiset.mem_toFinset]
  rw [mem_roots (poly_ne hne), IsRoot, eval_sub, poly_eval, poly_eval, hh, sub_self]

end hash

def forced {m : ℕ} (z : Finset (Fin m × Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun e => ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ z) → σ e.1 = e.2)

theorem main : ∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → 1 ≤ g →
    ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin m × Fin m),
      d ≤ C * Nat.clog 2 m ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m), x.card = l → y.card = l + g →
        (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
        ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
        x \ y = {i} →
        (∀ e : Fin m × Fin m, (∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) → σ e.1 = e.2) →
          ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ insert i y) → σ e.1 = e.2) →
        o (τ x y) = i := by
  classical
  refine ⟨16, fun m l g hm _ => ?_⟩
  set L := Nat.clog 2 m with hLdef
  have hL : m ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) m
  have hL1 : 0 < L := Nat.clog_pos (by norm_num) (by omega)
  set K := 6 * L + 1 with hKdef
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (6 * L)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hpK : p ≤ 2 ^ K := by rw [hKdef, pow_succ]; omega
  have hm6 : m * m * m * m * m * m < p := by
    have : m * m * m * m * m * m ≤ 2 ^ (6 * L) := by
      calc m * m * m * m * m * m = m ^ 6 := by ring
        _ ≤ (2 ^ L) ^ 6 := Nat.pow_le_pow_left hL 6
        _ = 2 ^ (6 * L) := by rw [← pow_mul, mul_comm]
    omega

  let V : Finset (Fin m × Fin m) → Finset (Finset (Fin m × Fin m)) :=
    fun y => Finset.univ.image (fun e => forced (insert e y))
  have hV : ∀ y, (V y).card ≤ m * m := fun y =>
    Finset.card_image_le.trans (by simp)
  choose S hS using fun y => good (p := p) (V y) (hV y) hm6
  have hOut : ∀ (y : Finset (Fin m × Fin m)) (s v : ZMod p), ∃ e : Fin m × Fin m,
      (∃ e', e' ∉ y ∧ hash s (forced (insert e' y)) = v) → e ∉ y ∧ hash s (forced (insert e y)) = v := by
    intro y s v
    by_cases h : ∃ e', e' ∉ y ∧ hash s (forced (insert e' y)) = v
    · obtain ⟨e', he'⟩ := h
      exact ⟨e', fun _ => he'⟩
    · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun h' => absurd h' h⟩
  choose Out hOutS using hOut
  let sA : Finset (Fin m × Fin m) → ℕ := fun y => (S y).val
  let hB : Finset (Fin m × Fin m) → ℕ → ℕ := fun x s => (hash (s : ZMod p) (forced x)).val
  let oC : Finset (Fin m × Fin m) → ℕ → ℕ → ℕ × ℕ :=
    fun y s v => ((Out y (s : ZMod p) (v : ZMod p)).1.val, (Out y (s : ZMod p) (v : ZMod p)).2.val)
  have hs : ∀ y, sA y < 2 ^ K := fun y => lt_of_lt_of_le (ZMod.val_lt _) hpK
  have hv : ∀ x s, hB x s < 2 ^ K := fun x s => lt_of_lt_of_le (ZMod.val_lt _) hpK
  have ho : ∀ y s v, (oC y s v).1 < 2 ^ L ∧ (oC y s v).2 < 2 ^ L := fun y s v =>
    ⟨lt_of_lt_of_le (Out y _ _).1.isLt hL, lt_of_lt_of_le (Out y _ _).2.isLt hL⟩
  refine ⟨K + K + L + L, proto K L sA hB oC,
    fun w => (⟨(outp K L w).1 % m, Nat.mod_lt _ (by omega)⟩, ⟨(outp K L w).2 % m, Nat.mod_lt _ (by omega)⟩),
    by omega, proto_ok hs hv, ?_⟩
  intro x y i _ _ hx hy hxy hf
  beta_reduce
  rw [outp_proto hs hv ho]

  set e := Out y (S y) (hash (S y) (forced x)) with he_def
  have hsub : x ⊆ insert i y := by
    intro q hq
    by_cases hqy : q ∈ y
    · exact Finset.mem_insert_of_mem hqy
    · have : q ∈ x \ y := Finset.mem_sdiff.2 ⟨hq, hqy⟩
      rw [hxy, Finset.mem_singleton] at this
      rw [this]; exact Finset.mem_insert_self _ _
  have hFx : forced x = forced (insert i y) := by
    ext q
    simp only [forced, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact hf q
    · intro h σ hσ
      exact h σ (fun k => hsub (hσ k))
  have hiy : i ∉ y := by
    have : i ∈ x \ y := by rw [hxy]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.1 this).2
  have hSS : (((S y).val : ℕ) : ZMod p) = S y := ZMod.natCast_zmod_val _
  have hHH : (((hash (S y) (forced x)).val : ℕ) : ZMod p) = hash (S y) (forced x) := ZMod.natCast_zmod_val _
  have hspec := hOutS y (S y) (hash (S y) (forced x)) ⟨i, hiy, by rw [hFx]⟩
  rw [← he_def] at hspec
  obtain ⟨hey, heh⟩ := hspec
  have hFe : forced (insert e y) = forced x := by
    rw [hFx]
    refine hS y _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
    rw [heh, hFx]
  have he_in : e ∈ forced (insert e y) := by
    simp only [forced, Finset.mem_filter, Finset.mem_univ, true_and]
    intro σ hσ
    by_contra hne
    apply hy
    refine ⟨σ, fun k => ?_⟩
    rcases Finset.mem_insert.1 (hσ k) with h | h
    · exfalso; apply hne
      have h1 : k = e.1 := congrArg Prod.fst h
      have h2 : σ k = e.2 := congrArg Prod.snd h
      rw [← h1, h2]
    · exact h
  rw [hFe] at he_in
  obtain ⟨σ0, hσ0⟩ := hx
  have hex : e ∈ x := by
    simp only [forced, Finset.mem_filter, Finset.mem_univ, true_and] at he_in
    have := hσ0 e.1
    rw [he_in σ0 hσ0] at this
    exact this
  have : e ∈ x \ y := Finset.mem_sdiff.2 ⟨hex, hey⟩
  rw [hxy, Finset.mem_singleton] at this
  have hfin : Out y (((S y).val : ℕ) : ZMod p) (((hash (((S y).val : ℕ) : ZMod p) (forced x)).val : ℕ) : ZMod p) = i := by
    rw [hSS, hHH, ← he_def, this]
  simp only [oC, sA, hB, hfin, Nat.mod_eq_of_lt (Fin.isLt _)]

end PEqualNP.Outside.L_clb_717

theorem PEqualNP.Outside.L_clb_717 : (
  ∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → 1 ≤ g →
    ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin m × Fin m),
      d ≤ C * Nat.clog 2 m ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m), x.card = l → y.card = l + g →
        (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
        ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
        x \ y = {i} →
        (∀ e : Fin m × Fin m, (∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) → σ e.1 = e.2) →
          ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ insert i y) → σ e.1 = e.2) →
        o (τ x y) = i
  ) := by
  exact PEqualNP.Outside.L_clb_717.main
