import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_899_aux

theorem lowQ {n p : ℕ} (deg : Fin n → ℕ) (hp : p ≤ n) :
    ∃ Q : Finset (Fin n), Q.card = p ∧
      (∑ q ∈ Q, deg q) * n ≤ p * ∑ x, deg x := by
  have hne : (Finset.powersetCard p (Finset.univ : Finset (Fin n))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hp)
  obtain ⟨Q, hQ, hmin⟩ := Finset.exists_min_image _ (fun Q => ∑ q ∈ Q, deg q) hne
  rw [Finset.mem_powersetCard] at hQ
  refine ⟨Q, hQ.2, ?_⟩
  have swap : ∀ q ∈ Q, ∀ x ∈ Qᶜ, deg q ≤ deg x := by
    intro q hq x hx
    rw [Finset.mem_compl] at hx
    have hx' : x ∉ Q.erase q := fun h => hx (Finset.mem_of_mem_erase h)
    have hc : (insert x (Q.erase q)).card = p := by
      rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hq, hQ.2]
      have : 0 < Q.card := Finset.card_pos.mpr ⟨q, hq⟩
      omega
    have := hmin (insert x (Q.erase q))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
    rw [Finset.sum_insert hx', ← Finset.add_sum_erase Q deg hq] at this
    omega
  have key : ∑ q ∈ Q, ∑ x ∈ Qᶜ, deg q ≤ ∑ q ∈ Q, ∑ x ∈ Qᶜ, deg x :=
    Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun x hx => swap q hq x hx
  simp only [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_compl, hQ.2, Fintype.card_fin, ← Finset.mul_sum] at key
  have htot := Finset.sum_add_sum_compl Q deg
  rw [← htot]
  obtain ⟨c, rfl⟩ : ∃ c, n = p + c := ⟨n - p, by omega⟩
  have : p + c - p = c := by omega
  rw [this] at key
  nlinarith [key]

theorem L1 (n p y w B : ℕ) (Z : Fin B → Finset (Fin n)) (hy : 1 ≤ y) (hp1 : 1 ≤ p)
    (hZ : ∀ j : Fin B, (Z j).card ≤ y + w)
    (hQ : ∀ Q : Finset (Fin n), Q.card = p →
      4 * (Finset.univ.filter (fun j : Fin B => Disjoint (Z j) Q)).card < B) :
    3 * n < 4 * p * (y + w) := by
  by_cases hp : p ≤ n
  swap
  · nlinarith
  let deg : Fin n → ℕ := fun x => (Finset.univ.filter (fun j : Fin B => x ∈ Z j)).card
  obtain ⟨Q, hc, hs⟩ := lowQ deg hp
  have h4 := hQ Q hc
  have hnd : (Finset.univ.filter (fun j : Fin B => ¬ Disjoint (Z j) Q)).card ≤ ∑ q ∈ Q, deg q := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hj
    obtain ⟨a, ha, haQ⟩ := hj
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, haQ, ha⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin B))) (fun j => Disjoint (Z j) Q)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hT : ∑ x, deg x = ∑ j, (Z j).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext; simp
  have hT2 : ∑ j, (Z j).card ≤ B * (y + w) := by
    calc ∑ j, (Z j).card ≤ ∑ _j : Fin B, (y + w) := Finset.sum_le_sum fun j _ => hZ j
      _ = B * (y + w) := by simp
  have hB : 0 < B := by omega
  have h3 : 3 * B < 4 * ∑ q ∈ Q, deg q := by omega
  have : 3 * B * n < 4 * p * (y + w) * B := by
    have e1 : 3 * B * n ≤ 4 * (∑ q ∈ Q, deg q) * n := by
      exact Nat.mul_le_mul_right n h3.le
    have e2 : 4 * (∑ q ∈ Q, deg q) * n ≤ 4 * p * (y + w) * B := by
      rw [hT] at hs; nlinarith
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    · have : 3 * B * n < 4 * (∑ q ∈ Q, deg q) * n := Nat.mul_lt_mul_of_pos_right h3 h0
      omega
  nlinarith

theorem L2 (n r y A G : ℕ) (Y : Fin A → Finset (Fin n)) (hA : 0 < A)
    (hY : ∀ i : Fin A, y ≤ (Y i).card)
    (hE : ∀ E : Finset (Fin n), E.card = r + 1 →
      G * (Finset.univ.filter (fun i : Fin A => E ⊆ Y i)).card ≤ A) :
    G * (y - r) ^ (r + 1) ≤ n ^ (r + 1) := by
  set k := r + 1
  have hcount : ∑ E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun i : Fin A => E ⊆ Y i)).card = ∑ i, ((Y i).card.choose k) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1
    ext E; simp [Finset.mem_powersetCard]; tauto
  have hup : G * ∑ E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun i : Fin A => E ⊆ Y i)).card ≤ n.choose k * A := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), A :=
          Finset.sum_le_sum fun E hE' => hE E (Finset.mem_powersetCard.mp hE').2
      _ = n.choose k * A := by simp
  have hlow : A * y.choose k ≤ ∑ i, ((Y i).card.choose k) := by
    calc A * y.choose k = ∑ _i : Fin A, y.choose k := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.choose_le_choose k (hY i)
  rw [hcount] at hup
  have hc : G * y.choose k ≤ n.choose k := by
    have : G * y.choose k * A ≤ n.choose k * A := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hA
  have hd : G * y.descFactorial k ≤ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc G * (k.factorial * y.choose k) = k.factorial * (G * y.choose k) := by ring
      _ ≤ k.factorial * n.choose k := Nat.mul_le_mul_left _ hc
  have h1 : (y - r) ^ k ≤ y.descFactorial k := by
    have := Nat.pow_sub_le_descFactorial y k
    have e : y + 1 - k = y - r := by omega
    rwa [e] at this
  calc G * (y - r) ^ k ≤ G * y.descFactorial k := Nat.mul_le_mul_left _ h1
    _ ≤ n.descFactorial k := hd
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

end PEqualNP.Outside.L_clb_899_aux

open PEqualNP.Outside.L_clb_899_aux in
theorem PEqualNP.Outside.L_clb_899 : (
  ∀ (n r p y w A B G : ℕ) (Y : Fin A → Finset (Fin n)) (Z : Fin B → Finset (Fin n)),
    2 ≤ p → 0 < A → r + 1 ≤ y →
    (∀ i : Fin A, y ≤ (Y i).card) →
    (∀ j : Fin B, (Z j).card ≤ y + w) →
    (∀ E : Finset (Fin n), E.card = r + 1 →
      G * (Finset.univ.filter (fun i : Fin A => E ⊆ Y i)).card ≤ A) →
    (∀ Q : Finset (Fin n), Q.card = p →
      4 * (Finset.univ.filter (fun j : Fin B => Disjoint (Z j) Q)).card < B) →
    G * 3 ^ (r + 1) < (4 * p * (r + 1 + w)) ^ (r + 1)
  ) := by
  intro n r p y w A B G Y Z hp hA hry hY hZ hE hQ
  have l1 := L1 n p y w B Z (by omega) (by omega) hZ hQ
  have l2 := L2 n r y A G Y hA hY hE
  set d := y - r with hd
  have hd1 : 1 ≤ d := by omega
  have l3 : y + w ≤ d * (r + 1 + w) := by
    have : y = d + r := by omega
    rw [this]; nlinarith
  have l4 : 3 * n < 4 * p * (r + 1 + w) * d := by
    calc 3 * n < 4 * p * (y + w) := l1
      _ ≤ 4 * p * (d * (r + 1 + w)) := Nat.mul_le_mul_left _ l3
      _ = 4 * p * (r + 1 + w) * d := by ring
  have l5 : (3 * n) ^ (r + 1) < (4 * p * (r + 1 + w) * d) ^ (r + 1) :=
    Nat.pow_lt_pow_left l4 (by omega)
  have hdpos : 0 < d ^ (r + 1) := by positivity
  have : G * 3 ^ (r + 1) * d ^ (r + 1) < (4 * p * (r + 1 + w)) ^ (r + 1) * d ^ (r + 1) := by
    calc G * 3 ^ (r + 1) * d ^ (r + 1) = 3 ^ (r + 1) * (G * d ^ (r + 1)) := by ring
      _ ≤ 3 ^ (r + 1) * n ^ (r + 1) := Nat.mul_le_mul_left _ l2
      _ = (3 * n) ^ (r + 1) := by rw [mul_pow]
      _ < (4 * p * (r + 1 + w) * d) ^ (r + 1) := l5
      _ = (4 * p * (r + 1 + w)) ^ (r + 1) * d ^ (r + 1) := by rw [mul_pow]
  exact Nat.lt_of_mul_lt_mul_right this
