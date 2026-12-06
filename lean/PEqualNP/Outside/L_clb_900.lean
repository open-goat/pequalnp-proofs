import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_900

open Finset

theorem colour_count (n m : ℕ) (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (univ.filter (fun f : Fin n → Fin m => f a = f c ∧ f b ≠ f a)).card
      = m * (m - 1) * m ^ (n - 3) := by
  classical
  have hset : univ.filter (fun f : Fin n → Fin m => f a = f c ∧ f b ≠ f a)
      = (univ : Finset (Fin m)).offDiag.biUnion (fun p => Fintype.piFinset
          (fun i => if i = a ∨ i = c then ({p.1} : Finset (Fin m))
            else if i = b then ({p.2} : Finset (Fin m)) else univ)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hfc, hfb⟩
      refine ⟨(f a, f b), fun h => hfb h.symm, fun i => ?_⟩
      by_cases h1 : i = a ∨ i = c
      · rw [if_pos h1]; rcases h1 with rfl | rfl
        · simp
        · simp [hfc]
      · rw [if_neg h1]
        by_cases h2 : i = b
        · rw [if_pos h2]; subst h2; simp
        · rw [if_neg h2]; exact mem_univ _
    · rintro ⟨p, hp, hf⟩
      have ha := hf a; have hb := hf b; have hc := hf c
      rw [if_pos (Or.inl rfl)] at ha
      rw [if_pos (Or.inr rfl)] at hc
      rw [if_neg (by rintro (h | h) <;> [exact hab h.symm; exact hbc h]), if_pos rfl] at hb
      simp only [mem_singleton] at ha hb hc
      exact ⟨ha.trans hc.symm, by rw [ha, hb]; exact fun h => hp h.symm⟩
  rw [hset, card_biUnion]
  · have hpiece : ∀ p : Fin m × Fin m, (Fintype.piFinset
          (fun i => if i = a ∨ i = c then ({p.1} : Finset (Fin m))
            else if i = b then ({p.2} : Finset (Fin m)) else univ)).card = m ^ (n - 3) := by
      intro p
      rw [Fintype.card_piFinset]
      have hterm : ∀ i : Fin n, ((if i = a ∨ i = c then ({p.1} : Finset (Fin m))
            else if i = b then ({p.2} : Finset (Fin m)) else univ)).card
            = if i = a ∨ i = c ∨ i = b then 1 else m := by
        intro i
        by_cases h1 : i = a ∨ i = c
        · rw [if_pos h1, if_pos (by tauto)]; simp
        · rw [if_neg h1]
          by_cases h2 : i = b
          · rw [if_pos h2, if_pos (by tauto)]; simp
          · rw [if_neg h2, if_neg (by tauto)]; simp
      rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_ite, prod_const_one, one_mul,
        prod_const]
      congr 1
      have hthree : (univ.filter (fun i : Fin n => i = a ∨ i = c ∨ i = b)) = {a, c, b} := by
        ext i; simp
      have hcard3 : ({a, c, b} : Finset (Fin n)).card = 3 :=
        card_eq_three.mpr ⟨a, c, b, hac, hab, fun h => hbc h.symm, rfl⟩
      rw [filter_not, card_sdiff, inter_univ, hthree, hcard3, card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun p _ => hpiece p), sum_const, smul_eq_mul, offDiag_card,
      card_univ, Fintype.card_fin]
    rw [Nat.mul_sub_one]
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfp hfq
    rw [Fintype.mem_piFinset] at hfp hfq
    have hpa := hfp a; have hqa := hfq a; have hpb := hfp b; have hqb := hfq b
    rw [if_pos (Or.inl rfl)] at hpa hqa
    have hnb : ¬ (b = a ∨ b = c) := by rintro (h | h) <;> [exact hab h.symm; exact hbc h]
    rw [if_neg hnb, if_pos rfl] at hpb hqb
    simp only [mem_singleton] at hpa hqa hpb hqb
    exact hpq (Prod.ext (hpa.symm.trans hqa) (hpb.symm.trans hqb))

theorem set_count (n k : ℕ) (a c : Fin n) (hac : a ≠ c) (hk : 2 ≤ k) :
    (univ.filter (fun S : Finset (Fin n) => S.card = k ∧ ¬ (a ∈ S ∧ c ∈ S))).card
      = n.choose k - (n - 2).choose (k - 2) := by
  classical
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter (fun S : Finset (Fin n) => S.card = k)) (fun S => a ∈ S ∧ c ∈ S)
  have hall : (univ.filter (fun S : Finset (Fin n) => S.card = k)).card = n.choose k := by
    rw [← Finset.powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
  have hboth : ((univ.filter (fun S : Finset (Fin n) => S.card = k)).filter
      (fun S => a ∈ S ∧ c ∈ S)).card = (n - 2).choose (k - 2) := by
    have hrest : (((univ : Finset (Fin n)).erase a).erase c).card = n - 2 := by
      rw [card_erase_of_mem (by simp [Ne.symm hac]), card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]; omega
    rw [← hrest, ← card_powersetCard]
    refine card_bij' (fun S _ => (S.erase a).erase c) (fun T _ => insert a (insert c T)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      simp only [mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, mem_univ _⟩
      · rw [card_erase_of_mem (by simp [Ne.symm hac, hS.2.2]), card_erase_of_mem hS.2.1, hS.1]; omega
    · intro T hT
      simp only [mem_powersetCard] at hT
      have hcT : c ∉ T := fun h => by simpa using hT.1 h
      have haT : a ∉ T := fun h => by simpa using hT.1 h
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [card_insert_of_notMem (by simp [hac, haT]), card_insert_of_notMem hcT, hT.2]; omega
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      rw [insert_erase (by simp [Ne.symm hac, hS.2.2]), insert_erase hS.2.1]
    · intro T hT
      simp only [mem_powersetCard] at hT
      have hcT : c ∉ T := fun h => by simpa using hT.1 h
      have haT : a ∉ T := fun h => by simpa using hT.1 h
      rw [erase_insert (by simp [hac, haT]), erase_insert hcT]
  rw [filter_filter] at hboth hsplit
  rw [filter_filter] at hsplit
  have hle := (n - 2).choose (k - 2)
  omega

end PEqualNP.Outside.L_clb_900

theorem PEqualNP.Outside.L_clb_900 : (∀ (n k : ℕ) (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
  (Finset.univ.filter (fun t : Finset (Fin n) × (Fin n → Fin (k - 1)) =>
      t.1.card = k ∧
      ((a ∈ t.1 ∧ b ∈ t.1) ∨ t.2 a ≠ t.2 b) ∧
      ((b ∈ t.1 ∧ c ∈ t.1) ∨ t.2 b ≠ t.2 c) ∧
      ¬ ((a ∈ t.1 ∧ c ∈ t.1) ∨ t.2 a ≠ t.2 c))).card
    = (n.choose k - (n - 2).choose (k - 2)) * ((k - 1) * (k - 2) * (k - 1) ^ (n - 3))) := by
  intro n k a b c hab hbc hac
  have hlogic : ∀ t : Finset (Fin n) × (Fin n → Fin (k - 1)),
      (t.1.card = k ∧
      ((a ∈ t.1 ∧ b ∈ t.1) ∨ t.2 a ≠ t.2 b) ∧
      ((b ∈ t.1 ∧ c ∈ t.1) ∨ t.2 b ≠ t.2 c) ∧
      ¬ ((a ∈ t.1 ∧ c ∈ t.1) ∨ t.2 a ≠ t.2 c)) ↔
      ((t.1.card = k ∧ ¬ (a ∈ t.1 ∧ c ∈ t.1)) ∧ (t.2 a = t.2 c ∧ t.2 b ≠ t.2 a)) := by
    intro t
    constructor
    · rintro ⟨hk, h1, h2, h3⟩
      simp only [not_or, not_and, not_not] at h3
      refine ⟨⟨hk, fun h => h3.1 h.1 h.2⟩, h3.2, fun hba => ?_⟩
      rcases h1 with ⟨ha, hb⟩ | h1
      · rcases h2 with ⟨-, hc⟩ | h2
        · exact h3.1 ha hc
        · exact h2 (hba.trans h3.2)
      · exact h1 hba.symm
    · rintro ⟨⟨hk, hS⟩, hfc, hfb⟩
      refine ⟨hk, Or.inr (fun h => hfb h.symm), Or.inr (fun h => hfb (h.trans hfc.symm)), ?_⟩
      rintro (h | h)
      · exact hS h
      · exact h hfc
  by_cases hk : k ≤ 2
  · have hzero : (k - 1) * (k - 2) = 0 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · rw [show k - 1 = 0 by omega]; simp
      · rw [show k - 2 = 0 by omega]; simp
    rw [hzero, zero_mul, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    rw [hlogic] at ht
    exact ht.2.2 (Fin.ext (by have := (t.2 b).isLt; have := (t.2 a).isLt; omega))
  · have hfilter : Finset.univ.filter (fun t : Finset (Fin n) × (Fin n → Fin (k - 1)) =>
        t.1.card = k ∧
        ((a ∈ t.1 ∧ b ∈ t.1) ∨ t.2 a ≠ t.2 b) ∧
        ((b ∈ t.1 ∧ c ∈ t.1) ∨ t.2 b ≠ t.2 c) ∧
        ¬ ((a ∈ t.1 ∧ c ∈ t.1) ∨ t.2 a ≠ t.2 c))
        = (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ ¬ (a ∈ S ∧ c ∈ S))) ×ˢ
          (Finset.univ.filter (fun f : Fin n → Fin (k - 1) => f a = f c ∧ f b ≠ f a)) := by
      ext t
      rw [Finset.mem_filter, hlogic, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    rw [hfilter, Finset.card_product, PEqualNP.Outside.L_clb_900.set_count n k a c hac (by omega),
      PEqualNP.Outside.L_clb_900.colour_count n (k - 1) a b c hab hbc hac, show k - 1 - 1 = k - 2 by omega]
