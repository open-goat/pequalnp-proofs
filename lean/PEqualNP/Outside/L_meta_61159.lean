import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61159

open Classical

lemma modEq_sum {α : Type*} {p : ℕ} {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD p]) : ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma modEq_prod {α : Type*} {p : ℕ} {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD p]) : ∏ x ∈ s, f x ≡ ∏ x ∈ s, g x [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma choose_prime_pow_modEq_zero {p k j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjk : j < p ^ k) :
    Nat.choose (p ^ k) j % p = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hlt1 : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self k)
  have hlt2 : j < p ^ (k + 1) := lt_trans hjk hlt1
  have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) hlt1 hlt2
  have hex : ∃ i < k, 0 < j / p ^ i % p := by
    by_contra hall
    push_neg at hall
    have hdiv : ∀ d ≤ k, p ^ d ∣ j := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        obtain ⟨q, hq⟩ := ih (by omega)
        have hrem : j / p ^ d % p = 0 := Nat.eq_zero_of_le_zero (hall d (by omega))
        have hqeq : j / p ^ d = q := by
          rw [hq, Nat.mul_div_cancel_left _ (pow_pos hp.pos d)]
        rw [hqeq] at hrem
        obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hrem
        refine ⟨r, ?_⟩
        rw [hq, hr, pow_succ]; ring
    have hdvd := hdiv k le_rfl
    have hle := Nat.le_of_dvd hj0 hdvd
    omega
  rcases hex with ⟨i, hik, hpos⟩
  have hzero : ∏ r ∈ Finset.range (k + 1), Nat.choose (p ^ k / p ^ r % p) (j / p ^ r % p) = 0 := by
    refine Finset.prod_eq_zero (i := i) (Finset.mem_range.mpr (by omega)) ?_
    have hdiv_pk : p ^ k / p ^ i % p = 0 := by
      have hpow : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hik)]
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
      have h1 : 1 ≤ k - i := by omega
      have hpow2 : p ^ (k - i) = p * p ^ (k - i - 1) := by
        conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow2, Nat.mul_mod_right]
    rw [hdiv_pk, show j / p ^ i % p = (j / p ^ i % p - 1) + 1 by omega, Nat.choose_zero_succ]
  rw [Nat.ModEq] at hluc
  rw [hluc, hzero, Nat.zero_mod]

lemma choose_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) (M k c : ℕ) :
    Nat.choose (M + p ^ k) c ≡
      Nat.choose M c + (if p ^ k ≤ c then Nat.choose M (c - p ^ k) else 0) [MOD p] := by
  rw [add_comm M (p ^ k), Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose (p ^ k) a * Nat.choose M b)]
  have hsum : ∑ j ∈ Finset.range (c + 1), Nat.choose (p ^ k) j * Nat.choose M (c - j) ≡
      ∑ j ∈ Finset.range (c + 1),
        if j = 0 then Nat.choose M c
        else if j = p ^ k then Nat.choose M (c - p ^ k)
        else 0 [MOD p] := by
    refine modEq_sum fun j _ => ?_
    by_cases h0 : j = 0
    · subst h0; simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, if_pos rfl]; rfl
    · by_cases hpk : j = p ^ k
      · subst hpk; rw [if_neg h0, if_pos rfl, Nat.choose_self, one_mul]
      · rw [if_neg h0, if_neg hpk]
        by_cases hlt : j < p ^ k
        · have hcz := choose_prime_pow_modEq_zero hp (by omega) hlt
          rw [Nat.ModEq, Nat.mul_mod, hcz, zero_mul, Nat.zero_mod]
        · have hgt : p ^ k < j := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
  refine hsum.trans ?_
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have heval : ∑ j ∈ Finset.range (c + 1),
      (if j = 0 then Nat.choose M c else if j = p ^ k then Nat.choose M (c - p ^ k) else 0) =
      Nat.choose M c + (if p ^ k ≤ c then Nat.choose M (c - p ^ k) else 0) := by
    have hrest : ∑ j ∈ (Finset.range (c + 1)).erase 0,
        (if j = p ^ k then Nat.choose M (c - p ^ k) else 0) =
        if p ^ k ≤ c then Nat.choose M (c - p ^ k) else 0 := by
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_erase, Finset.mem_range, ne_eq]
      by_cases hle : p ^ k ≤ c
      · rw [if_pos ⟨by omega, by omega⟩, if_pos hle]
      · rw [if_neg (by omega), if_neg hle]
    have hsplit : ∑ j ∈ Finset.range (c + 1),
        (if j = 0 then Nat.choose M c else if j = p ^ k then Nat.choose M (c - p ^ k) else 0) =
        Nat.choose M c + ∑ j ∈ (Finset.range (c + 1)).erase 0,
          (if j = 0 then Nat.choose M c else if j = p ^ k then Nat.choose M (c - p ^ k) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ c))]
      simp
    rw [hsplit]
    congr 1
    rw [← hrest]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [if_neg hj0]
  rw [heval]

lemma subset_sum_count_modEq {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (k : α → ℕ) (S : Finset α) (c : ℕ) :
    (S.powerset.filter (fun z => ∑ i ∈ z, p ^ (k i) = c)).card ≡
      Nat.choose (∑ i ∈ S, p ^ (k i)) c [MOD p] := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_empty]
    cases c with
    | zero => simp [Finset.filter_singleton]; rfl
    | succ c => simp [Finset.filter_singleton, Nat.choose_zero_succ]; rfl
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, add_comm]
    let A := S.powerset.filter (fun z => ∑ i ∈ z, p ^ (k i) = c)
    let B := (S.powerset.filter (fun z => p ^ (k a) + ∑ i ∈ z, p ^ (k i) = c)).image (insert a)
    have hunion : (insert a S).powerset.filter (fun z => ∑ i ∈ z, p ^ (k i) = c) = A ∪ B := by
      ext z
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hz, hsum⟩
        by_cases haz : a ∈ z
        · right
          refine ⟨z.erase a, ⟨?_, ?_⟩, Finset.insert_erase haz⟩
          · intro x hx
            have h1 := hz (Finset.mem_of_mem_erase hx)
            rw [Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hx)
          · rw [← Finset.add_sum_erase _ _ haz] at hsum; exact hsum
        · left
          refine ⟨?_, hsum⟩
          intro x hx
          have h1 := hz hx
          rw [Finset.mem_insert] at h1
          exact h1.resolve_left (fun h => haz (h ▸ hx))
      · rintro (⟨hz, hsum⟩ | ⟨z', ⟨hz', hsum⟩, rfl⟩)
        · exact ⟨Finset.Subset.trans hz (Finset.subset_insert a S), hsum⟩
        · have haz' : a ∉ z' := fun h => ha (hz' h)
          exact ⟨Finset.insert_subset_insert a hz', by rw [Finset.sum_insert haz']; exact hsum⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hA hB
      simp only [A, Finset.mem_filter, Finset.mem_powerset] at hA
      simp only [B, Finset.mem_image] at hB
      rcases hB with ⟨z', _, rfl⟩
      exact ha (hA.1 (Finset.mem_insert_self a z'))
    have hBcard : B.card = (S.powerset.filter (fun z => p ^ (k a) + ∑ i ∈ z, p ^ (k i) = c)).card := by
      refine Finset.card_image_of_injOn fun z1 hz1 z2 hz2 heq => ?_
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hz1 hz2
      have h1 : a ∉ z1 := fun h => ha (hz1.1 h)
      have h2 : a ∉ z2 := fun h => ha (hz2.1 h)
      have := congrArg (fun s => s.erase a) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    rw [hunion, Finset.card_union_of_disjoint hdisj, hBcard]
    have hBmod : (S.powerset.filter (fun z => p ^ (k a) + ∑ i ∈ z, p ^ (k i) = c)).card ≡
        if p ^ (k a) ≤ c then Nat.choose (∑ i ∈ S, p ^ (k i)) (c - p ^ (k a)) else 0 [MOD p] := by
      by_cases hle : p ^ (k a) ≤ c
      · rw [if_pos hle]
        have hfeq : S.powerset.filter (fun z => p ^ (k a) + ∑ i ∈ z, p ^ (k i) = c) =
            S.powerset.filter (fun z => ∑ i ∈ z, p ^ (k i) = c - p ^ (k a)) := by
          ext z; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hfeq]
        exact ih (c - p ^ (k a))
      · rw [if_neg hle]
        have hemp : S.powerset.filter (fun z => p ^ (k a) + ∑ i ∈ z, p ^ (k i) = c) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _; omega
        rw [hemp, Finset.card_empty]
    exact (Nat.ModEq.add (ih c) hBmod).trans (choose_add_prime_pow_modEq hp _ _ _).symm

lemma choose_prime_pow_eq_digit {p n j : ℕ} (hp : p.Prime) :
    Nat.choose n (p ^ j) ≡ n / p ^ j % p [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨a, ha1, ha2⟩ : ∃ a, n < p ^ a ∧ p ^ j < p ^ a := by
    refine ⟨max (n + 1) (j + 1), ?_, ?_⟩
    · calc n < n + 1 := Nat.lt_succ_self n
        _ ≤ max (n + 1) (j + 1) := le_max_left _ _
        _ < p ^ (max (n + 1) (j + 1)) := Nat.lt_pow_self hp1
    · exact Nat.pow_lt_pow_right hp1 (by omega)
  have hja : j < a := by
    by_contra h
    have : p ^ a ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) ha1 ha2
  have hprod : ∏ i ∈ Finset.range a, Nat.choose (n / p ^ i % p) (p ^ j / p ^ i % p) = n / p ^ j % p := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hja)]
    have hdiag : Nat.choose (n / p ^ j % p) (p ^ j / p ^ j % p) = n / p ^ j % p := by
      rw [Nat.div_self (pow_pos hp.pos j), Nat.mod_eq_of_lt hp1, Nat.choose_one_right]
    have hrest : ∏ i ∈ (Finset.range a).erase j, Nat.choose (n / p ^ i % p) (p ^ j / p ^ i % p) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hzero : p ^ j / p ^ i % p = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : p ^ j = p ^ i * p ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          rw [hpow, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
          have hpow2 : p ^ (j - i) = p * p ^ (j - i - 1) := by
            conv_lhs => rw [show j - i = (j - i - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow2, Nat.mul_mod_right]
        · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp1 hgt), Nat.zero_mod]
      rw [hzero, Nat.choose_zero_right]
    rw [hdiag, hrest, mul_one]
  rwa [hprod] at hluc

lemma eq_of_digits_eq {p n m : ℕ} (hp : 1 < p) (h : ∀ j : ℕ, n / p ^ j % p = m / p ^ j % p) :
    n = m := by
  have hmod : ∀ d : ℕ, n % p ^ d = m % p ^ d := by
    intro d
    induction d with
    | zero => simp [Nat.mod_one]
    | succ d ih =>
      have hdivmod : ∀ x : ℕ, x % p ^ (d + 1) = x % p ^ d + p ^ d * (x / p ^ d % p) := by
        intro x
        have hpos : 0 < p ^ d := pow_pos (by omega) d
        have h1 := Nat.div_add_mod x (p ^ d)
        have h2 := Nat.div_add_mod (x / p ^ d) p
        have hlt : x % p ^ d + p ^ d * (x / p ^ d % p) < p ^ (d + 1) := by
          have ha : x % p ^ d < p ^ d := Nat.mod_lt x hpos
          have hb : x / p ^ d % p + 1 ≤ p := Nat.mod_lt _ (by omega)
          calc x % p ^ d + p ^ d * (x / p ^ d % p)
              < p ^ d + p ^ d * (x / p ^ d % p) := by omega
            _ = p ^ d * (x / p ^ d % p + 1) := by rw [mul_add, mul_one, add_comm]
            _ ≤ p ^ d * p := Nat.mul_le_mul_left _ hb
            _ = p ^ (d + 1) := (pow_succ p d).symm
        have heq : x = p ^ (d + 1) * (x / p ^ d / p) + (x % p ^ d + p ^ d * (x / p ^ d % p)) := by
          rw [pow_succ]
          calc x = p ^ d * (x / p ^ d) + x % p ^ d := h1.symm
            _ = p ^ d * (p * (x / p ^ d / p) + x / p ^ d % p) + x % p ^ d := by rw [h2]
            _ = p ^ d * p * (x / p ^ d / p) + (x % p ^ d + p ^ d * (x / p ^ d % p)) := by
              rw [mul_add, mul_assoc]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdivmod n, hdivmod m, ih, h d]
  have hd := hmod (max n m + 1)
  have h1 : n < p ^ (max n m + 1) := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp)
  have h2 : m < p ^ (max n m + 1) := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp)
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hd

lemma choose_modEq_of_digits_eq {p n1 n2 c : ℕ} (hp : p.Prime)
    (h : ∀ j : ℕ, 0 < c / p ^ j % p → n1 / p ^ j % p = n2 / p ^ j % p) :
    Nat.choose n1 c ≡ Nat.choose n2 c [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  let a := max (max n1 n2) c + 1
  have ha1 : n1 < p ^ a := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp1)
  have ha2 : n2 < p ^ a := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp1)
  have hac : c < p ^ a := lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp1)
  have h1 := Choose.choose_modEq_prod_range_choose_nat (p := p) ha1 hac
  have h2 := Choose.choose_modEq_prod_range_choose_nat (p := p) ha2 hac
  have heq : ∏ i ∈ Finset.range a, Nat.choose (n1 / p ^ i % p) (c / p ^ i % p) =
      ∏ i ∈ Finset.range a, Nat.choose (n2 / p ^ i % p) (c / p ^ i % p) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hci : c / p ^ i % p = 0
    · rw [hci, Nat.choose_zero_right, Nat.choose_zero_right]
    · rw [h i (by omega)]
  exact h1.trans (heq ▸ h2.symm)

lemma main_proof (p h t m r : ℕ) (hp : p.Prime)
    (u : Fin t → Fin h → ℕ) (a : Fin m → Fin t) (k : Fin m → ℕ)
    (v : Fin r → Fin h → ℕ) (b : Fin h → ℕ)
    (hu_inj : Function.Injective u) (hu_ndvd : ∀ s, ∃ j, ¬ p ∣ u s j)
    (hreach : ∀ (s : Fin t) (j : ℕ),
      p ^ j ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => a i = s), p ^ (k i) →
      ∃ y : Finset (Fin r), ∀ l, p ^ j * u s l + ∑ i ∈ y, v i l = b l) :
    let X := Finset (Fin m)
    let Y := Finset (Fin r)
    let total := fun (x : X) (s : Fin t) => ∑ i ∈ x.filter (fun i => a i = s), p ^ (k i)
    let right := fun (y : Y) (j : Fin h) => ∑ i ∈ y, v i j
    let hit := fun (x : X) (y : Y) => ∀ j, (∑ i ∈ x, p ^ (k i) * u (a i) j) + right y j = b j
    let count := fun (x : X) (y : Y) => (((x.powerset ×ˢ y.powerset).filter (fun z => hit z.1 z.2)).card % p)
    let states := ∏ s : Fin t, (((Finset.univ : X).powerset).image (fun x => total x s)).card
    (∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x') ∧
    (∀ d : ℕ, (∃ enc : X → Fin d, ∃ dec : Fin d → Y → ℕ,
      ∀ x y, dec (enc x) y = count x y) ↔ states ≤ d) := by
  intro X Y total right hit count states
  have hsum_decomp : ∀ (x : X) (l : Fin h),
      ∑ i ∈ x, p ^ (k i) * u (a i) l = ∑ s : Fin t, total x s * u s l := by
    intro x l
    have hpart : ∑ i ∈ x, p ^ (k i) * u (a i) l =
        ∑ s : Fin t, ∑ i ∈ x.filter (fun i => a i = s), p ^ (k i) * u (a i) l := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]

  have hfiber_count : ∀ (x : X) (c : Fin t → ℕ),
      (x.powerset.filter (fun z => total z = c)).card ≡
        ∏ s : Fin t, Nat.choose (total x s) (c s) [MOD p] := by
    intro x c
    let piece : Fin t → Finset (Finset (Fin m)) := fun s =>
      (x.filter (fun i => a i = s)).powerset.filter (fun z => ∑ i ∈ z, p ^ (k i) = c s)
    let join : (∀ _ : Fin t, Finset (Fin m)) → Finset (Fin m) := fun f =>
      Finset.univ.biUnion f
    have hbij : (x.powerset.filter (fun z => total z = c)).card =
        (Fintype.piFinset piece).card := by
      symm
      refine Finset.card_bij (fun f _ => join f) ?_ ?_ ?_
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        simp only [Finset.mem_filter]
        constructor
        · rw [Finset.mem_powerset]
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨s, _, his⟩
          have h1 := (Finset.mem_filter.mp (hf s)).1
          exact (Finset.mem_filter.mp (Finset.mem_powerset.mp h1 his)).1
        · funext s
          have hfilt : (join f).filter (fun i => a i = s) = f s := by
            ext i
            simp only [join, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨s', his'⟩, has⟩
              have h1 := (Finset.mem_filter.mp (hf s')).1
              have has' := (Finset.mem_filter.mp (Finset.mem_powerset.mp h1 his')).2
              have hs : s' = s := has'.symm.trans has
              subst hs
              exact his'
            · intro his
              have h1 := (Finset.mem_filter.mp (hf s)).1
              exact ⟨⟨s, his⟩, (Finset.mem_filter.mp (Finset.mem_powerset.mp h1 his)).2⟩
          dsimp only [total]
          rw [hfilt]
          exact (Finset.mem_filter.mp (hf s)).2
      · intro f1 hf1 f2 hf2 heq
        rw [Fintype.mem_piFinset] at hf1 hf2
        funext s
        have h1 : (join f1).filter (fun i => a i = s) = f1 s := by
          ext i
          simp only [join, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨s', his'⟩, has⟩
            have h' := (Finset.mem_filter.mp (hf1 s')).1
            have has' := (Finset.mem_filter.mp (Finset.mem_powerset.mp h' his')).2
            have hs : s' = s := has'.symm.trans has; subst hs; exact his'
          · intro his
            have h' := (Finset.mem_filter.mp (hf1 s)).1
            exact ⟨⟨s, his⟩, (Finset.mem_filter.mp (Finset.mem_powerset.mp h' his)).2⟩
        have h2 : (join f2).filter (fun i => a i = s) = f2 s := by
          ext i
          simp only [join, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨s', his'⟩, has⟩
            have h' := (Finset.mem_filter.mp (hf2 s')).1
            have has' := (Finset.mem_filter.mp (Finset.mem_powerset.mp h' his')).2
            have hs : s' = s := has'.symm.trans has; subst hs; exact his'
          · intro his
            have h' := (Finset.mem_filter.mp (hf2 s)).1
            exact ⟨⟨s, his⟩, (Finset.mem_filter.mp (Finset.mem_powerset.mp h' his)).2⟩
        rw [← h1, ← h2, heq]
      · intro z hz
        simp only [Finset.mem_filter] at hz
        refine ⟨fun s => z.filter (fun i => a i = s), ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro s
          simp only [piece, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hz.1 (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩, ?_⟩
          exact congrFun hz.2 s
        · ext i
          simp only [join, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨a i, hi, rfl⟩⟩
    rw [hbij, Fintype.card_piFinset]
    refine modEq_prod fun s _ => ?_
    exact subset_sum_count_modEq hp k (x.filter (fun i => a i = s)) (c s)

  let exactHit : X → Y → ℕ := fun x y => (x.powerset.filter (fun z => hit z y)).card
  let Cset : Finset (Fin t → ℕ) := (Finset.univ : Finset X).image total
  have hexact_sum : ∀ (x : X) (y : Y),
      exactHit x y ≡
        ∑ c ∈ Cset.filter (fun c => ∀ l, (∑ s : Fin t, c s * u s l) + right y l = b l),
          ∏ s : Fin t, Nat.choose (total x s) (c s) [MOD p] := by
    intro x y
    have hsplit : exactHit x y =
        ∑ c ∈ Cset.filter (fun c => ∀ l, (∑ s : Fin t, c s * u s l) + right y l = b l),
          (x.powerset.filter (fun z => total z = c)).card := by
      dsimp only [exactHit]
      rw [Finset.card_eq_sum_ones]
      rw [← Finset.sum_fiberwise_of_maps_to (g := total)
        (t := Cset.filter (fun c => ∀ l, (∑ s : Fin t, c s * u s l) + right y l = b l))]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hz, _⟩, htc⟩; exact ⟨hz, htc⟩
        · rintro ⟨hz, htc⟩
          refine ⟨⟨hz, ?_⟩, htc⟩
          intro l
          rw [hsum_decomp z l, htc]
          exact (Finset.mem_filter.mp hc).2 l
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, ?_⟩
        intro l
        rw [← hsum_decomp z l]
        exact hz.2 l
    rw [hsplit]
    exact modEq_sum fun c _ => hfiber_count x c

  have hcount_sum : ∀ (x : X) (y : Y),
      ((x.powerset ×ˢ y.powerset).filter (fun z => hit z.1 z.2)).card =
        ∑ y' ∈ y.powerset, exactHit x y' := by
    intro x y
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := y.powerset)]
    · refine Finset.sum_congr rfl fun y' hy' => ?_
      dsimp only [exactHit]
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_product] at hz ⊢
        rcases hz with ⟨⟨⟨hz1, _⟩, hhit⟩, rfl⟩
        exact ⟨hz1, hhit⟩
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_filter] at hz1 hz2
        exact Prod.ext heq (hz1.2.trans hz2.2.symm)
      · intro z1 hz1
        simp only [Finset.mem_filter] at hz1
        exact ⟨(z1, y'), by simp [hz1.1, hy', hz1.2], rfl⟩
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2

  have hpart1 : ∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x' := by
    intro x x'
    constructor
    · intro hcnt
      have hexact_eq : ∀ y : Y, exactHit x y ≡ exactHit x' y [MOD p] := by
        intro y
        induction hcard : y.card using Nat.strong_induction_on generalizing y with
        | ind n ih =>
          have h1 : ∑ y' ∈ y.powerset, exactHit x y' ≡ ∑ y' ∈ y.powerset, exactHit x' y' [MOD p] := by
            rw [← hcount_sum x y, ← hcount_sum x' y]
            exact hcnt y
          rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self y)] at h1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self y)] at h1
          have hrest : ∑ y' ∈ y.powerset.erase y, exactHit x y' ≡
              ∑ y' ∈ y.powerset.erase y, exactHit x' y' [MOD p] := by
            refine modEq_sum fun y' hy' => ?_
            have hne := (Finset.mem_erase.mp hy').1
            have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hy').2
            have hlt : y'.card < n := by
              rw [← hcard]
              exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            exact ih y'.card hlt y' rfl
          exact Nat.ModEq.add_right_cancel hrest h1

      let wt : Fin t → ℕ := fun s => ∑ l : Fin h, u s l
      have hwt_pos : ∀ s : Fin t, 0 < wt s := by
        intro s
        rcases hu_ndvd s with ⟨l, hl⟩
        have hul : 0 < u s l := Nat.pos_of_ne_zero (fun h0 => hl (h0 ▸ dvd_zero p))
        calc 0 < u s l := hul
          _ ≤ ∑ l' : Fin h, u s l' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hdigits : ∀ (N : ℕ) (s : Fin t) (j : ℕ), p ^ j * wt s = N →
          total x s / p ^ j % p = total x' s / p ^ j % p := by
        intro N
        induction N using Nat.strong_induction_on with
        | ind N ih =>
          intro s j hN
          by_cases hsmall : total x s < p ^ j ∧ total x' s < p ^ j
          · rw [Nat.div_eq_of_lt hsmall.1, Nat.div_eq_of_lt hsmall.2]
          · have hle_univ : p ^ j ≤ total Finset.univ s := by
              have hle1 : total x s ≤ total Finset.univ s :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
              have hle2 : total x' s ≤ total Finset.univ s :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
              omega
            obtain ⟨y, hy⟩ := hreach s j hle_univ
            have heq_mod := (hexact_sum x y).symm.trans ((hexact_eq y).trans (hexact_sum x' y))
            let S_y := Cset.filter (fun c => ∀ l, (∑ s' : Fin t, c s' * u s' l) + right y l = b l)
            let c0 : Fin t → ℕ := fun s' => if s' = s then p ^ j else 0
            have hc0_eq : ∀ c ∈ S_y, c ≠ c0 →
                ∏ s' : Fin t, Nat.choose (total x s') (c s') ≡
                ∏ s' : Fin t, Nat.choose (total x' s') (c s') [MOD p] := by
              intro c hc hne
              refine modEq_prod fun s' _ => ?_
              refine choose_modEq_of_digits_eq hp fun j' hj' => ?_
              have hsum_l : ∀ l : Fin h, ∑ s'' : Fin t, c s'' * u s'' l = p ^ j * u s l := by
                intro l
                have h1 := (Finset.mem_filter.mp hc).2 l
                have h2 := hy l
                dsimp only [right] at h1
                omega
              have hwt_sum : ∑ s'' : Fin t, c s'' * wt s'' = p ^ j * wt s := by
                calc ∑ s'' : Fin t, c s'' * wt s''
                    = ∑ s'' : Fin t, ∑ l : Fin h, c s'' * u s'' l := by
                      refine Finset.sum_congr rfl fun s'' _ => Finset.mul_sum _ _ _
                  _ = ∑ l : Fin h, ∑ s'' : Fin t, c s'' * u s'' l := Finset.sum_comm
                  _ = ∑ l : Fin h, p ^ j * u s l := Finset.sum_congr rfl fun l _ => hsum_l l
                  _ = p ^ j * wt s := (Finset.mul_sum _ _ _).symm
              have hle_cs' : p ^ j' ≤ c s' := by
                by_contra hlt
                rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod] at hj'
                omega
              have hle_term : p ^ j' * wt s' ≤ p ^ j * wt s := by
                calc p ^ j' * wt s' ≤ c s' * wt s' := Nat.mul_le_mul_right _ hle_cs'
                  _ ≤ ∑ s'' : Fin t, c s'' * wt s'' :=
                      Finset.single_le_sum (f := fun s'' => c s'' * wt s'') (fun _ _ => Nat.zero_le _) (Finset.mem_univ s')
                  _ = p ^ j * wt s := hwt_sum
              have hlt_term : p ^ j' * wt s' < p ^ j * wt s := by
                refine lt_of_le_of_ne hle_term fun heq_wt => ?_
                have hcs'_eq : c s' * wt s' = p ^ j * wt s := by
                  have h1 : c s' * wt s' ≤ ∑ s'' : Fin t, c s'' * wt s'' :=
                    Finset.single_le_sum (f := fun s'' => c s'' * wt s'') (fun _ _ => Nat.zero_le _) (Finset.mem_univ s')
                  have h2 : p ^ j' * wt s' ≤ c s' * wt s' := Nat.mul_le_mul_right _ hle_cs'
                  omega
                have hcs'_val : c s' = p ^ j' := by
                  have := hwt_pos s'
                  nlinarith
                have hothers : ∀ s'' : Fin t, s'' ≠ s' → c s'' = 0 := by
                  intro s'' hs''
                  have hsum_erase : c s' * wt s' + ∑ s''' ∈ Finset.univ.erase s', c s''' * wt s''' = p ^ j * wt s := by
                    rw [Finset.add_sum_erase Finset.univ (fun s''' => c s''' * wt s''') (Finset.mem_univ s')]; exact hwt_sum
                  have h0 : ∑ s''' ∈ Finset.univ.erase s', c s''' * wt s''' = 0 := by omega
                  have hterm0 := Finset.sum_eq_zero_iff.mp h0 s'' (Finset.mem_erase.mpr ⟨hs'', Finset.mem_univ _⟩)
                  have := hwt_pos s''
                  nlinarith
                have hu_eq : ∀ l : Fin h, p ^ j' * u s' l = p ^ j * u s l := by
                  intro l
                  have hl := hsum_l l
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')] at hl
                  have hrest0 : ∑ s'' ∈ Finset.univ.erase s', c s'' * u s'' l = 0 :=
                    Finset.sum_eq_zero fun s'' hs'' => by rw [hothers s'' (Finset.mem_erase.mp hs'').1, zero_mul]
                  rw [hrest0, add_zero, hcs'_val] at hl
                  exact hl
                have hjeq : j' = j := by
                  by_contra hjne
                  rcases lt_or_gt_of_ne hjne with hlt | hgt
                  · rcases hu_ndvd s' with ⟨l, hl⟩
                    have h1 := hu_eq l
                    have hpow : p ^ j = p ^ j' * p ^ (j - j') := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
                    rw [hpow, mul_assoc] at h1
                    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j') h1
                    have hdvd : p ∣ u s' l := by
                      have hpow2 : p ^ (j - j') = p * p ^ (j - j' - 1) := by
                        conv_lhs => rw [show j - j' = (j - j' - 1) + 1 by omega, pow_succ, mul_comm]
                      rw [h2, hpow2, mul_assoc]; exact dvd_mul_right _ _
                    exact hl hdvd
                  · rcases hu_ndvd s with ⟨l, hl⟩
                    have h1 := (hu_eq l).symm
                    have hpow : p ^ j' = p ^ j * p ^ (j' - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
                    rw [hpow, mul_assoc] at h1
                    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) h1
                    have hdvd : p ∣ u s l := by
                      have hpow2 : p ^ (j' - j) = p * p ^ (j' - j - 1) := by
                        conv_lhs => rw [show j' - j = (j' - j - 1) + 1 by omega, pow_succ, mul_comm]
                      rw [h2, hpow2, mul_assoc]; exact dvd_mul_right _ _
                    exact hl hdvd
                subst hjeq
                have hus : u s' = u s := by
                  funext l
                  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j') (hu_eq l)
                have hss : s' = s := hu_inj hus
                apply hne
                funext s''
                dsimp only [c0]
                by_cases h1 : s'' = s
                · subst h1; rw [if_pos rfl, ← hss, hcs'_val]
                · rw [if_neg h1]; exact hothers s'' (hss ▸ h1)
              exact ih (p ^ j' * wt s') (hN ▸ hlt_term) s' j' rfl

            have hc0_term : ∀ z : X, ∏ s' : Fin t, Nat.choose (total z s') (c0 s') =
                Nat.choose (total z s) (p ^ j) := by
              intro z
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
              have h1 : c0 s = p ^ j := if_pos rfl
              have hrest : ∏ s' ∈ Finset.univ.erase s, Nat.choose (total z s') (c0 s') = 1 :=
                Finset.prod_eq_one fun s' hs' => by
                  dsimp only [c0]; rw [if_neg (Finset.mem_erase.mp hs').1, Nat.choose_zero_right]
              rw [h1, hrest, mul_one]

            by_cases hc0_mem : c0 ∈ S_y
            · rw [← Finset.add_sum_erase _ _ hc0_mem] at heq_mod
              rw [← Finset.add_sum_erase _ _ hc0_mem] at heq_mod
              have hrest : ∑ c ∈ S_y.erase c0, ∏ s' : Fin t, Nat.choose (total x s') (c s') ≡
                  ∑ c ∈ S_y.erase c0, ∏ s' : Fin t, Nat.choose (total x' s') (c s') [MOD p] :=
                modEq_sum fun c hc => hc0_eq c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
              have hchoose_eq := Nat.ModEq.add_right_cancel hrest heq_mod
              rw [hc0_term x, hc0_term x'] at hchoose_eq
              have hd1 := (choose_prime_pow_eq_digit (n := total x s) (j := j) hp).symm
              have hd2 := choose_prime_pow_eq_digit (n := total x' s) (j := j) hp
              have hmod_eq := hd1.trans (hchoose_eq.trans hd2)
              rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos),
                Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)] at hmod_eq
              exact hmod_eq
            ·
              have hc0_notC : c0 ∉ Cset := by
                intro hc0C
                apply hc0_mem
                refine Finset.mem_filter.mpr ⟨hc0C, fun l => ?_⟩
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
                have hrest0 : ∑ s' ∈ Finset.univ.erase s, c0 s' * u s' l = 0 :=
                  Finset.sum_eq_zero fun s' hs' => by dsimp only [c0]; rw [if_neg (Finset.mem_erase.mp hs').1, zero_mul]
                rw [hrest0, add_zero]
                dsimp only [c0]; rw [if_pos rfl]; exact hy l
              have hzero_for : ∀ z : X, total z s / p ^ j % p = 0 := by
                intro z
                have hemp : z.powerset.filter (fun w => total w = c0) = ∅ := by
                  ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro _ htw; exact hc0_notC (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, htw⟩)
                have hf := hfiber_count z c0
                rw [hemp, Finset.card_empty, hc0_term z] at hf
                have hd := hf.trans (choose_prime_pow_eq_digit (n := total z s) (j := j) hp)
                rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)] at hd
                exact hd.symm
              rw [hzero_for x, hzero_for x']
      funext s
      exact eq_of_digits_eq hp.one_lt fun j => hdigits (p ^ j * wt s) s j rfl
    · intro htot y
      dsimp only [count]
      have hsum_eq : ∑ y' ∈ y.powerset, exactHit x y' ≡ ∑ y' ∈ y.powerset, exactHit x' y' [MOD p] := by
        refine modEq_sum fun y' _ => ?_
        exact (hexact_sum x y').trans (by rw [htot]; exact (hexact_sum x' y').symm)
      rw [hcount_sum x y, hcount_sum x' y]
      exact hsum_eq

  have hstates_eq : states = Cset.card := by
    let proj : Fin t → Finset ℕ := fun s => ((Finset.univ : X).powerset).image (fun x => total x s)
    have hCset_eq : Cset = Fintype.piFinset proj := by
      ext c
      simp only [Cset, proj, Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨x, rfl⟩ s
        exact ⟨x, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩
      · intro hc
        choose f hf using hc
        refine ⟨Finset.univ.biUnion (fun s => (f s).filter (fun i => a i = s)), ?_⟩
        funext s
        have hfilt : (Finset.univ.biUnion (fun s' => (f s').filter (fun i => a i = s'))).filter (fun i => a i = s) =
            (f s).filter (fun i => a i = s) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨s', hi, has'⟩, has⟩
            have hs : s' = s := has'.symm.trans has; subst hs; exact ⟨hi, has⟩
          · rintro ⟨hi, has⟩
            exact ⟨⟨s, hi, has⟩, has⟩
        dsimp only [total]
        rw [hfilt]
        exact (hf s).2
    rw [hCset_eq, Fintype.card_piFinset]
  refine ⟨hpart1, fun d => ?_⟩
  constructor
  · rintro ⟨enc, dec, hdec⟩
    rw [hstates_eq]
    have hcard_le : Cset.card ≤ (Finset.univ.image enc).card := by
      have hex : ∀ c ∈ Cset, ∃ x : X, total x = c := fun c hc =>
        let ⟨x, _, hx⟩ := Finset.mem_image.mp hc; ⟨x, hx⟩
      let pick : (Fin t → ℕ) → Fin d := fun c => if h : c ∈ Cset then enc (hex c h).choose else enc ∅
      have hsub : Cset.image pick ⊆ Finset.univ.image enc := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
        dsimp only [pick]; rw [dif_pos hc]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hinj : Set.InjOn pick (Cset : Finset (Fin t → ℕ)) := by
        intro c1 hc1 c2 hc2 heq
        rw [Finset.mem_coe] at hc1 hc2
        dsimp only [pick] at heq
        rw [dif_pos hc1, dif_pos hc2] at heq
        have hcnt : ∀ y : Y, count (hex c1 hc1).choose y = count (hex c2 hc2).choose y := by
          intro y; rw [← hdec, ← hdec, heq]
        have htot := (hpart1 _ _).mp hcnt
        rw [(hex c1 hc1).choose_spec, (hex c2 hc2).choose_spec] at htot
        exact htot
      calc Cset.card = (Cset.image pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.image enc).card := Finset.card_le_card hsub
    calc Cset.card ≤ (Finset.univ.image enc).card := hcard_le
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Fintype.card_fin d
  · intro hle
    rw [hstates_eq] at hle
    let e := Cset.equivFin
    let enc : X → Fin d := fun x =>
      Fin.castLE hle (e ⟨total x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    let dec : Fin d → Y → ℕ := fun q y =>
      if h : ∃ x : X, enc x = q then count h.choose y else 0
    refine ⟨enc, dec, fun x y => ?_⟩
    dsimp only [dec]
    have hex : ∃ x' : X, enc x' = enc x := ⟨x, rfl⟩
    rw [dif_pos hex]
    have henc_eq := hex.choose_spec
    have hval := Fin.castLE_injective hle henc_eq
    have htot : total hex.choose = total x := congrArg Subtype.val (e.injective hval)
    exact (hpart1 _ _).mpr htot y

lemma filter_dec_eq {α : Type*} (s : Finset α) (P : α → Prop) (d1 d2 : DecidablePred P) :
    @Finset.filter α P d1 s = @Finset.filter α P d2 s := by
  ext x; simp only [Finset.mem_filter]

lemma image_dec_eq {α β : Type*} (s : Finset α) (f : α → β) (d1 d2 : DecidableEq β) :
    @Finset.image α β d1 f s = @Finset.image α β d2 f s := by
  ext y; simp only [Finset.mem_image]

end PEqualNP.Outside.L_meta_61159

theorem PEqualNP.Outside.L_meta_61159 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p h t m r : Nat), p.Prime →
  ∀ (u : Fin t → Fin h → Nat) (a : Fin m → Fin t) (k : Fin m → Nat)
    (v : Fin r → Fin h → Nat) (b : Fin h → Nat),
  Function.Injective u → (∀ s, ∃ j, ¬p ∣ u s j) →
  let X := Finset (Fin m)
  let Y := Finset (Fin r)
  let total := fun (x : X) (s : Fin t) => ∑ i ∈ x.filter (fun i => a i = s), p^(k i)
  let right := fun (y : Y) (j : Fin h) => ∑ i ∈ y, v i j
  let hit := fun (x : X) (y : Y) => ∀ j,
    (∑ i ∈ x, p^(k i) * u (a i) j) + right y j = b j
  let count := fun (x : X) (y : Y) => (((x.powerset ×ˢ y.powerset).filter
    (fun z => hit z.1 z.2)).card % p)
  let states := ∏ s : Fin t, (((Finset.univ : X).powerset).image (fun x => total x s)).card
  (∀ (s : Fin t) (j : Nat), p^j ≤ total Finset.univ s →
    ∃ y : Y, ∀ l, p^j * u s l + right y l = b l) →
  (∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x') ∧
  (∀ d : Nat, (∃ enc : X → Fin d, ∃ dec : Fin d → Y → Nat,
    ∀ x y, dec (enc x) y = count x y) ↔ states ≤ d)) := by
  intro p h t m r hp u a k v b hu_inj hu_ndvd X Y total right hit count states hreach
  have hmain := PEqualNP.Outside.L_meta_61159.main_proof p h t m r hp u a k v b hu_inj hu_ndvd
  dsimp only [X, Y, total, right, hit, count, states] at hreach ⊢
  dsimp only at hmain
  have hreach' : ∀ (s : Fin t) (j : ℕ),
      p ^ j ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => a i = s), p ^ (k i) →
      ∃ y : Finset (Fin r), ∀ l, p ^ j * u s l + ∑ i ∈ y, v i l = b l := by
    intro s j hle
    refine hreach s j ?_
    convert hle using 2
    exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _
  have hres := hmain hreach'
  refine ⟨fun x x' => ?_, fun d => ?_⟩
  · convert hres.1 x x' using 2
    · exact iff_of_eq (by
        congr 1
        · congr 2; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _
        · congr 2; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _)
    · funext s; congr 1; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _
    · funext s; congr 1; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _
  · convert hres.2 d using 2
    · funext enc; congr 1; funext dec
      exact propext (forall_congr' fun x => forall_congr' fun y => iff_of_eq (by
        congr 3; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _))
    · refine Finset.prod_congr rfl fun s _ => ?_
      congr 1
      rw [PEqualNP.Outside.L_meta_61159.image_dec_eq _ _ _ (inferInstance : DecidableEq ℕ)]
      refine Finset.image_congr fun x _ => ?_
      congr 1; exact PEqualNP.Outside.L_meta_61159.filter_dec_eq _ _ _ _
