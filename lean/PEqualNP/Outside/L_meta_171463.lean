import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_171463

private lemma sunflower_uniform {α : Type*} [DecidableEq α] (p : ℕ) (hp : 2 ≤ p) :
    ∀ (l : ℕ) (F : Finset (Finset α)),
      (∀ S ∈ F, S.card = l) →
      l.factorial * (p - 1) ^ l < F.card →
      ∃ G ⊆ F, G.card = p ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  intro l
  induction l with
  | zero =>
      intro F hcard hF
      have hsub : F ⊆ {∅} := by
        intro S hS; exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hcard S hS))
      have hle : F.card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp at hF; omega
  | succ l ih =>
      intro F hcard hF
      let Disj := F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
      have hDisj_ne : Disj.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
      rcases Finset.exists_max_image Disj Finset.card hDisj_ne with ⟨D, hD_mem, hD_max⟩
      rcases Finset.mem_filter.mp hD_mem with ⟨hD_sub, hD_disj⟩
      rw [Finset.mem_powerset] at hD_sub
      by_cases hDp : p ≤ D.card
      · rcases Finset.exists_subset_card_eq hDp with ⟨G, hGD, hGcard⟩
        refine ⟨G, hGD.trans hD_sub, hGcard, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hD_disj A (hGD hA) B (hGD hB) hne)
      · let U := D.biUnion id
        have hU_card : U.card ≤ (p - 1) * (l + 1) := by
          calc U.card ≤ ∑ S ∈ D, S.card := Finset.card_biUnion_le
            _ = ∑ _S ∈ D, (l + 1) := Finset.sum_congr rfl (fun S hS => hcard S (hD_sub hS))
            _ = D.card * (l + 1) := by simp
            _ ≤ (p - 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
        have hhit : ∀ S ∈ F, ∃ x ∈ U, x ∈ S := by
          intro S hS
          by_contra hno
          have hdisj_S : ∀ A ∈ D, Disjoint S A := by
            intro A hA
            rw [Finset.disjoint_left]
            intro x hxS hxA
            exact hno ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hxS⟩
          have hS_not_D : S ∉ D := by
            intro hSD
            have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard S hS]; omega)
            rcases hne with ⟨x, hx⟩
            exact hno ⟨x, Finset.mem_biUnion.mpr ⟨S, hSD, hx⟩, hx⟩
          have hins : insert S D ∈ Disj := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hS hD_sub), ?_⟩
            intro A hA B hB hne
            rcases Finset.mem_insert.mp hA with rfl | hAD <;>
              rcases Finset.mem_insert.mp hB with rfl | hBD
            · exact absurd rfl hne
            · exact hdisj_S B hBD
            · exact (hdisj_S A hAD).symm
            · exact hD_disj A hAD B hBD hne
          have hle := hD_max (insert S D) hins
          rw [Finset.card_insert_of_notMem hS_not_D] at hle; omega
        have hsum_ge : F.card ≤ ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card := by
          calc F.card = (U.biUnion (fun x => F.filter (fun S => x ∈ S))).card := by
                congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun hS => let ⟨x, hxU, hxS⟩ := hhit S hS; ⟨x, hxU, hS, hxS⟩,
                  fun ⟨_, _, hS, _⟩ => hS⟩
            _ ≤ ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card := Finset.card_biUnion_le
        have hex_x : ∃ x ∈ U, l.factorial * (p - 1) ^ l < (F.filter (fun S => x ∈ S)).card := by
          by_contra hall
          have hle_all : ∀ x ∈ U, (F.filter (fun S => x ∈ S)).card ≤ l.factorial * (p - 1) ^ l := by
            intro x hx; by_contra hgt; exact hall ⟨x, hx, by omega⟩
          have hle_sum : ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card ≤
              U.card * (l.factorial * (p - 1) ^ l) :=
            (Finset.sum_le_sum hle_all).trans (by simp)
          have hprod : U.card * (l.factorial * (p - 1) ^ l) ≤ (l + 1).factorial * (p - 1) ^ (l + 1) := by
            calc U.card * (l.factorial * (p - 1) ^ l)
                ≤ (p - 1) * (l + 1) * (l.factorial * (p - 1) ^ l) :=
                  Nat.mul_le_mul_right _ hU_card
              _ = ((l + 1) * l.factorial) * ((p - 1) ^ l * (p - 1)) := by ring
              _ = (l + 1).factorial * (p - 1) ^ (l + 1) := by
                  rw [Nat.factorial_succ, pow_succ]
          omega
        rcases hex_x with ⟨x, _, hx_card⟩
        let Fx := F.filter (fun S => x ∈ S)
        let F' := Fx.image (fun S => S.erase x)
        have hinj : Set.InjOn (fun S : Finset α => S.erase x) (Fx : Set _) := by
          intro A hA B hB heq
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
          dsimp only at heq
          rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, heq]
        have hF'_card : l.factorial * (p - 1) ^ l < F'.card := by
          rw [Finset.card_image_of_injOn hinj]; exact hx_card
        have hF'_unif : ∀ S' ∈ F', S'.card = l := by
          intro S' hS'
          rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.mp hS with ⟨hSF, hxS⟩
          rw [Finset.card_erase_of_mem hxS, hcard S hSF]; omega
        rcases ih F' hF'_unif hF'_card with ⟨G', hG'sub, hG'card, K', hK'⟩
        let G := G'.image (insert x)
        have hx_not_G' : ∀ A ∈ G', x ∉ A := by
          intro A hA
          rcases Finset.mem_image.mp (hG'sub hA) with ⟨S, _, rfl⟩
          exact Finset.notMem_erase x S
        have hinj2 : Set.InjOn (insert x) (G' : Set (Finset α)) := by
          intro A hA B hB heq
          have h1 := congrArg (fun s => s.erase x) heq
          simpa [Finset.erase_insert (hx_not_G' A hA), Finset.erase_insert (hx_not_G' B hB)] using h1
        refine ⟨G, ?_, ?_, insert x K', ?_⟩
        · intro S hS
          rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
          rcases Finset.mem_image.mp (hG'sub hA) with ⟨S0, hS0, rfl⟩
          rcases Finset.mem_filter.mp hS0 with ⟨hS0F, hxS0⟩
          rwa [Finset.insert_erase hxS0]
        · rw [Finset.card_image_of_injOn hinj2, hG'card]
        · intro A hA B hB hne
          rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          have hne' : A' ≠ B' := fun h => hne (by rw [h])
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          have hmem : z ∈ A' ∩ B' ↔ z ∈ K' := by rw [hK' A' hA' B' hB' hne']
          simp only [Finset.mem_inter] at hmem
          tauto

private lemma sunflower_le {α : Type*} [DecidableEq α] (p l : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hle : ∀ S ∈ F, S.card ≤ l)
    (hcard : l.factorial * (p - 1) ^ l < F.card) :
    ∃ G ⊆ F, G.card = p ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  let pad : Finset α → Finset (α ⊕ (Finset α × Fin l)) := fun S =>
    S.image Sum.inl ∪ (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).image
      (fun j => Sum.inr (S, j))
  have hpad_inj : Function.Injective pad := by
    intro A B heq
    ext x
    have hx := Finset.ext_iff.mp heq (Sum.inl x)
    simp only [pad, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
      or_false, Sum.inl.injEq, exists_eq_right] at hx
    exact hx
  have hpad_card : ∀ S ∈ F, (pad S).card = l := by
    intro S hS
    have hdisj : Disjoint (S.image Sum.inl)
        ((Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).image (fun j => Sum.inr (S, j))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    have hflt : (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).card = l - S.card := by
      have hbij : (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).card =
          (Finset.range (l - S.card)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          have hklt : k < l - S.card := Finset.mem_range.mp hk
          exact ⟨⟨k, by have := hle S hS; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hflt]; have := hle S hS; omega
  let Fpad := F.image pad
  have hFpad_card : l.factorial * (p - 1) ^ l < Fpad.card := by
    rw [Finset.card_image_of_injective _ hpad_inj]; exact hcard
  have hFpad_unif : ∀ T ∈ Fpad, T.card = l := by
    intro T hT; rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩; exact hpad_card S hS
  rcases sunflower_uniform p hp l Fpad hFpad_unif hFpad_card with ⟨Gpad, hGpad_sub, hGpad_card, Kpad, hKpad⟩
  let G := F.filter (fun S => pad S ∈ Gpad)
  have hG_img : G.image pad = Gpad := by
    ext T; simp only [G, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, ⟨_, hSG⟩, rfl⟩; exact hSG
    · intro hT
      rcases Finset.mem_image.mp (hGpad_sub hT) with ⟨S, hSF, rfl⟩
      exact ⟨S, ⟨hSF, hT⟩, rfl⟩
  have hG_card : G.card = p := by
    rw [← Finset.card_image_of_injective G hpad_inj, hG_img, hGpad_card]

  let K : Finset α := Kpad.biUnion (fun z => match z with | Sum.inl x => {x} | Sum.inr _ => ∅)
  refine ⟨G, Finset.filter_subset _ _, hG_card, K, ?_⟩
  intro A hA B hB hne
  have hAB : pad A ∩ pad B = Kpad := hKpad (pad A) (Finset.mem_filter.mp hA).2
    (pad B) (Finset.mem_filter.mp hB).2 (fun h => hne (hpad_inj h))
  ext x
  simp only [Finset.mem_inter, K, Finset.mem_biUnion]
  constructor
  · rintro ⟨hxA, hxB⟩
    have hmem : Sum.inl x ∈ pad A ∩ pad B := Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA),
       Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxB)⟩
    rw [hAB] at hmem
    exact ⟨Sum.inl x, hmem, Finset.mem_singleton_self x⟩
  · rintro ⟨z, hzK, hxz⟩
    cases z with
    | inr y => simp at hxz
    | inl y =>
        simp only [Finset.mem_singleton] at hxz; subst hxz
        rw [← hAB] at hzK
        rcases Finset.mem_inter.mp hzK with ⟨hzA, hzB⟩
        simp only [pad, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
          or_false, Sum.inl.injEq, exists_eq_right] at hzA hzB
        exact ⟨hzA, hzB⟩

private lemma card_cliques_containing {q k : ℕ} (S : Finset (Fin q)) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card =
      if S.card ≤ k then (q - S.card).choose (k - S.card) else 0 := by
  by_cases hle : S.card ≤ k
  · rw [if_pos hle]
    let comp := (Finset.univ : Finset (Fin q)) \ S
    have hcomp_card : comp.card = q - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hbij : ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card =
        (comp.powersetCard (k - S.card)).card := by
      refine Finset.card_bij (fun K _ => K \ S) ?_ ?_ ?_
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKp, hSK⟩
        have hKc : K.card = k := (Finset.mem_powersetCard.mp hKp).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ K) le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hSK, hKc]
      · intro K1 hK1 K2 hK2 heq
        have h1 : S ⊆ K1 := (Finset.mem_filter.mp hK1).2
        have h2 : S ⊆ K2 := (Finset.mem_filter.mp hK2).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTcomp, hTcard⟩
        have hdisj : Disjoint T S := Finset.disjoint_of_subset_left hTcomp Finset.sdiff_disjoint
        refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    rw [hbij, Finset.card_powersetCard, hcomp_card]
  · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro K hK hSK
    have hKc : K.card = k := (Finset.mem_powersetCard.mp hK).2
    have := Finset.card_le_card hSK; omega

private lemma choose_sub_antitone {q k s1 s2 : ℕ} (hkq : k ≤ q) (hs1 : s1 ≤ s2) (hs2 : s2 ≤ k) :
    (q - s2).choose (k - s2) ≤ (q - s1).choose (k - s1) := by
  have hstep : ∀ s : ℕ, s + 1 ≤ k → (q - (s + 1)).choose (k - (s + 1)) ≤ (q - s).choose (k - s) := by
    intro s hs
    have hqeq : q - s = (q - (s + 1)) + 1 := by omega
    have hkeq : k - s = (k - (s + 1)) + 1 := by omega
    rw [hqeq, hkeq, Nat.choose_succ_succ]
    omega
  induction s2 with
  | zero =>
      have : s1 = 0 := by omega
      subst this; exact le_rfl
  | succ s2 ih =>
      by_cases h : s1 = s2 + 1
      · subst h; exact le_rfl
      · exact (hstep s2 hs2).trans (ih (by omega) (by omega))

private lemma card_cliques_containing_le {q k l : ℕ} (hkq : k ≤ q) (hlk : l + 1 ≤ k)
    (S : Finset (Fin q)) (hS : l + 1 ≤ S.card) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card ≤
      (q - (l + 1)).choose (k - (l + 1)) := by
  rw [card_cliques_containing]
  split_ifs with hSk
  · exact choose_sub_antitone hkq hS hSk
  · exact Nat.zero_le _

private def isProper {q m : ℕ} (c : Fin q → Fin m) (S : Finset (Fin q)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u ≠ c v

private instance {q m : ℕ} (c : Fin q → Fin m) (S : Finset (Fin q)) :
    Decidable (isProper c S) := by
  unfold isProper; infer_instance

private lemma card_bad_petal {q m : ℕ} (hm : 1 ≤ m) (K P : Finset (Fin q)) (hdisj : Disjoint K P)
    (cOut : Fin q → Fin m) (hK : isProper cOut K) :
    ((Finset.univ.filter (fun cP : {x : Fin q // x ∈ P} → Fin m =>
        ¬ isProper (fun x => if h : x ∈ P then cP ⟨x, h⟩ else cOut x) (K ∪ P))).card) * m ≤
      (K ∪ P).card.choose 2 * m ^ P.card := by
  classical
  let extC : ({x : Fin q // x ∈ P} → Fin m) → Fin q → Fin m :=
    fun cP x => if h : x ∈ P then cP ⟨x, h⟩ else cOut x
  let Pairs := (K ∪ P).powersetCard 2
  let badFor : Finset (Fin q) → Finset ({x : Fin q // x ∈ P} → Fin m) := fun e =>
    Finset.univ.filter (fun cP => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ extC cP u = extC cP v)
  have hsub : Finset.univ.filter (fun cP => ¬ isProper (extC cP) (K ∪ P)) ⊆
      Pairs.biUnion badFor := by
    intro cP hcP
    have hnot : ¬ isProper (extC cP) (K ∪ P) := (Finset.mem_filter.mp hcP).2
    unfold isProper at hnot
    push_neg at hnot
    rcases hnot with ⟨u, hu, v, hv, huv, heq⟩
    refine Finset.mem_biUnion.mpr ⟨{u, v}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simp, v, by simp, huv, heq⟩
  have hpair_bound : ∀ e ∈ Pairs, (badFor e).card * m ≤ m ^ P.card := by
    intro e he
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2 with ⟨u, v, huv, rfl⟩
    have he_sub : ({u, v} : Finset (Fin q)) ⊆ K ∪ P := (Finset.mem_powersetCard.mp he).1
    have hu_mem : u ∈ K ∪ P := he_sub (by simp)
    have hv_mem : v ∈ K ∪ P := he_sub (by simp)
    by_cases hP_hit : u ∈ P ∨ v ∈ P
    ·
      have hex : ∃ w1 w2 : Fin q, ({w1, w2} : Finset (Fin q)) = {u, v} ∧ w1 ∈ P ∧ w1 ≠ w2 := by
        rcases hP_hit with huP | hvP
        · exact ⟨u, v, rfl, huP, huv⟩
        · exact ⟨v, u, Finset.pair_comm v u, hvP, huv.symm⟩
      rcases hex with ⟨w1, w2, hpair_eq, hw1P, hwne⟩

      let w1sub : {x : Fin q // x ∈ P} := ⟨w1, hw1P⟩
      let rest := (Finset.univ : Finset {x : Fin q // x ∈ P}).erase w1sub
      let proj : ({x : Fin q // x ∈ P} → Fin m) → ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) :=
        fun cP z => cP z.val
      have hinj : Set.InjOn proj (badFor {u, v} : Set _) := by
        intro c1 hc1 c2 hc2 hproj
        have heq1 : extC c1 w1 = extC c1 w2 := by
          rcases (Finset.mem_filter.mp hc1).2 with ⟨a, ha, b, hb, hab, heqab⟩
          rw [← hpair_eq] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact heqab
          · exact heqab.symm
          · exact absurd rfl hab
        have heq2 : extC c2 w1 = extC c2 w2 := by
          rcases (Finset.mem_filter.mp hc2).2 with ⟨a, ha, b, hb, hab, heqab⟩
          rw [← hpair_eq] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact heqab
          · exact heqab.symm
          · exact absurd rfl hab
        funext z
        by_cases hz : z = w1sub
        · subst hz
          have h1 : c1 w1sub = extC c1 w2 := by simpa [extC, hw1P] using heq1
          have h2 : c2 w1sub = extC c2 w2 := by simpa [extC, hw1P] using heq2
          rw [h1, h2]
          by_cases hw2P : w2 ∈ P
          · have hw2_rest : (⟨w2, hw2P⟩ : {x : Fin q // x ∈ P}) ∈ rest :=
              Finset.mem_erase.mpr ⟨fun h => hwne (congrArg Subtype.val h).symm, Finset.mem_univ _⟩
            have hp := congrFun hproj ⟨⟨w2, hw2P⟩, hw2_rest⟩
            simpa [extC, hw2P, proj] using hp
          · simp [extC, hw2P]
        · have hz_rest : z ∈ rest := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
          exact congrFun hproj ⟨z, hz_rest⟩
      have hcard_le : (badFor {u, v}).card ≤ Fintype.card ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by simp)
      have hrest_card : rest.card + 1 = P.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨w1, hw1P⟩
        omega
      calc (badFor {u, v}).card * m
          ≤ Fintype.card ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) * m :=
            Nat.mul_le_mul_right m hcard_le
        _ = m ^ rest.card * m := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        _ = m ^ (rest.card + 1) := by rw [pow_succ]
        _ = m ^ P.card := by rw [hrest_card]
    ·
      push_neg at hP_hit
      have huK : u ∈ K := by rcases Finset.mem_union.mp hu_mem with h | h; exact h; exact absurd h hP_hit.1
      have hvK : v ∈ K := by rcases Finset.mem_union.mp hv_mem with h | h; exact h; exact absurd h hP_hit.2
      have hemp : badFor {u, v} = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro cP _ hbad
        rcases hbad with ⟨a, ha, b, hb, hab, heqab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · simp only [extC, dif_neg hP_hit.1, dif_neg hP_hit.2] at heqab
          exact hK a huK b hvK hab heqab
        · simp only [extC, dif_neg hP_hit.1, dif_neg hP_hit.2] at heqab
          exact hK a hvK b huK hab heqab
        · exact hab rfl
      rw [hemp]; simp
  calc (Finset.univ.filter (fun cP => ¬ isProper (extC cP) (K ∪ P))).card * m
      ≤ (Pairs.biUnion badFor).card * m := Nat.mul_le_mul_right m (Finset.card_le_card hsub)
    _ ≤ (∑ e ∈ Pairs, (badFor e).card) * m := Nat.mul_le_mul_right m Finset.card_biUnion_le
    _ = ∑ e ∈ Pairs, (badFor e).card * m := Finset.sum_mul _ _ _
    _ ≤ ∑ _e ∈ Pairs, m ^ P.card := Finset.sum_le_sum hpair_bound
    _ = Pairs.card * m ^ P.card := by simp
    _ = (K ∪ P).card.choose 2 * m ^ P.card := by rw [Finset.card_powersetCard]

private lemma card_sunflower_bad {q m l p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (G : Finset (Finset (Fin q))) (hGcard : G.card = p) (hle : ∀ S ∈ G, S.card ≤ l)
    (K : Finset (Fin q)) (hcore : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    (Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)).card * m ^ p ≤
      (l.choose 2) ^ p * m ^ q := by
  classical
  haveI : NeZero m := ⟨by omega⟩

  have hK_sub : ∀ S ∈ G, K ⊆ S := by
    intro S hS
    have hne : (G.erase S).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS, hGcard]; omega)
    rcases hne with ⟨S', hS'⟩
    rcases Finset.mem_erase.mp hS' with ⟨hne', hS'G⟩
    rw [← hcore S hS S' hS'G hne'.symm]
    exact Finset.inter_subset_left

  let pet : Finset (Fin q) → Finset (Fin q) := fun S => S \ K
  have hpet_disj : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (pet A) (pet B) := by
    intro A hA B hB hne
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_sdiff.mp hxA with ⟨h1, hnotK⟩
    rcases Finset.mem_sdiff.mp hxB with ⟨h2, _⟩
    have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hcore A hA B hB hne] at this
    exact hnotK this
  let U : Finset (Fin q) := G.biUnion pet
  let Out : Finset (Fin q) := Finset.univ \ U
  have hK_sub_Out : K ⊆ Out := by
    intro x hxK
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨S, _, hxS⟩
    exact (Finset.mem_sdiff.mp hxS).2 hxK

  let decomp : (Fin q → Fin m) →
      ({x : Fin q // x ∈ Out} → Fin m) × (∀ S : {S // S ∈ G}, {x : Fin q // x ∈ pet S.val} → Fin m) :=
    fun c => (fun x => c x.val, fun S x => c x.val)
  have hdecomp_inj : Function.Injective decomp := by
    intro c1 c2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext x
    by_cases hx : x ∈ U
    · rcases Finset.mem_biUnion.mp hx with ⟨S, hSG, hxS⟩
      have hS := congrFun h2 ⟨S, hSG⟩
      exact congrFun hS ⟨x, hxS⟩
    · have hxO : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact congrFun h1 ⟨x, hxO⟩
  let Bad := Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)
  let extOut : ({x : Fin q // x ∈ Out} → Fin m) → Fin q → Fin m :=
    fun cO x => if h : x ∈ Out then cO ⟨x, h⟩ else 0
  let GoodOut := Finset.univ.filter (fun cO : {x : Fin q // x ∈ Out} → Fin m => isProper (extOut cO) K)
  let BadPet : ({x : Fin q // x ∈ Out} → Fin m) → (S : {S // S ∈ G}) →
      Finset ({x : Fin q // x ∈ pet S.val} → Fin m) := fun cO S =>
    Finset.univ.filter (fun cP =>
      ¬ isProper (fun x => if h : x ∈ pet S.val then cP ⟨x, h⟩ else extOut cO x) (K ∪ pet S.val))
  have hsub_sigma : Bad.image decomp ⊆
      GoodOut.biUnion (fun cO =>
        (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image (fun f => (cO, f))) := by
    intro pr hpr
    rcases Finset.mem_image.mp hpr with ⟨c, hcB, rfl⟩
    rcases (Finset.mem_filter.mp hcB).2 with ⟨hcK, hcS⟩
    refine Finset.mem_biUnion.mpr ⟨(decomp c).1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u hu v hv huv
      simp only [extOut, dif_pos (hK_sub_Out hu), dif_pos (hK_sub_Out hv), decomp]
      exact hcK u hu v hv huv
    · refine Finset.mem_image.mpr ⟨(decomp c).2, Fintype.mem_piFinset.mpr ?_, rfl⟩
      intro S
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hKU : K ∪ pet S.val = S.val := Finset.union_sdiff_of_subset (hK_sub S.val S.property)
      rw [hKU]
      intro hprop
      apply hcS S.val S.property
      intro u hu v hv huv
      have hagree : ∀ z ∈ S.val, (if h : z ∈ pet S.val then c z else extOut (decomp c).1 z) = c z := by
        intro z hz
        by_cases hzP : z ∈ pet S.val
        · simp [hzP]
        · have hzK : z ∈ K := by
            by_contra hnotK; exact hzP (Finset.mem_sdiff.mpr ⟨hz, hnotK⟩)
          simp [hzP, extOut, dif_pos (hK_sub_Out hzK), decomp]
      have hne := hprop u hu v hv huv
      simpa [decomp, hagree u hu, hagree v hv] using hne
  have hU_card : U.card = ∑ S ∈ G, (pet S).card :=
    Finset.card_biUnion (fun A hA B hB hne => hpet_disj A hA B hB hne)
  have hOut_U : Out.card + U.card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; omega
  have hfiber : ∀ cO ∈ GoodOut,
      (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card * m ^ p ≤
        (l.choose 2) ^ p * m ^ U.card := by
    intro cO hcO
    have hK_cO : isProper (extOut cO) K := (Finset.mem_filter.mp hcO).2
    rw [Fintype.card_piFinset]
    have h1 : ∀ S : {S // S ∈ G}, (BadPet cO S).card * m ≤ l.choose 2 * m ^ (pet S.val).card := by
      intro S
      have hbd := card_bad_petal hm K (pet S.val) Finset.sdiff_disjoint.symm (extOut cO) hK_cO
      have hcard_le : (K ∪ pet S.val).card ≤ l := by
        rw [Finset.union_sdiff_of_subset (hK_sub S.val S.property)]
        exact hle S.val S.property
      exact hbd.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hcard_le))
    have hcard_sub : Fintype.card {S // S ∈ G} = p := by rw [Fintype.card_coe, hGcard]
    calc (∏ S : {S // S ∈ G}, (BadPet cO S).card) * m ^ p
        = (∏ S : {S // S ∈ G}, (BadPet cO S).card) * (∏ _S : {S // S ∈ G}, m) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_sub]
      _ = ∏ S : {S // S ∈ G}, ((BadPet cO S).card * m) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ S : {S // S ∈ G}, (l.choose 2 * m ^ (pet S.val).card) :=
            Finset.prod_le_prod' (fun S _ => h1 S)
      _ = (∏ _S : {S // S ∈ G}, l.choose 2) * (∏ S : {S // S ∈ G}, m ^ (pet S.val).card) :=
            Finset.prod_mul_distrib
      _ = (l.choose 2) ^ p * m ^ (∑ S : {S // S ∈ G}, (pet S.val).card) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_sub, Finset.prod_pow_eq_pow_sum]
      _ = (l.choose 2) ^ p * m ^ U.card := by
            rw [hU_card, Finset.sum_coe_sort G (fun S => (pet S).card)]
  have hGoodOut_le : GoodOut.card ≤ m ^ Out.card := by
    calc GoodOut.card ≤ Fintype.card ({x : Fin q // x ∈ Out} → Fin m) := Finset.card_le_univ _
      _ = m ^ Out.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc Bad.card * m ^ p
      = (Bad.image decomp).card * m ^ p := by rw [Finset.card_image_of_injective _ hdecomp_inj]
    _ ≤ (GoodOut.biUnion (fun cO =>
          (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image (fun f => (cO, f)))).card * m ^ p :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub_sigma)
    _ ≤ (∑ cO ∈ GoodOut, ((Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image
          (fun f => (cO, f))).card) * m ^ p := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ (∑ cO ∈ GoodOut, (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card) * m ^ p :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    _ = ∑ cO ∈ GoodOut, (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card * m ^ p :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _cO ∈ GoodOut, ((l.choose 2) ^ p * m ^ U.card) := Finset.sum_le_sum hfiber
    _ = GoodOut.card * ((l.choose 2) ^ p * m ^ U.card) := by simp
    _ ≤ m ^ Out.card * ((l.choose 2) ^ p * m ^ U.card) := Nat.mul_le_mul_right _ hGoodOut_le
    _ = (l.choose 2) ^ p * (m ^ Out.card * m ^ U.card) := by ring
    _ = (l.choose 2) ^ p * m ^ q := by rw [← pow_add, hOut_U]

private lemma card_proper_single {q m l : ℕ} (hm : 1 ≤ m) (S : Finset (Fin q)) (hS : S.card ≤ l) :
    m ^ (q + 1) ≤ (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card * m +
      l.choose 2 * m ^ q := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hcompl : (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card +
      (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card = m ^ q := by
    have hdisj : Disjoint (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S))
        (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : Finset.univ.filter (fun c : Fin q → Fin m => isProper c S) ∪
        Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S) = Finset.univ := by
      ext c; by_cases h : isProper c S <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hbad : (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m ≤
      l.choose 2 * m ^ q := by
    have h1 := card_bad_petal hm (∅ : Finset (Fin q)) S (Finset.disjoint_empty_left S) (fun _ => 0) (by simp [isProper])
    simp only [Finset.empty_union] at h1

    let Out := (Finset.univ : Finset (Fin q)) \ S
    let dec : (Fin q → Fin m) → ({x : Fin q // x ∈ Out} → Fin m) × ({x : Fin q // x ∈ S} → Fin m) :=
      fun c => (fun x => c x.val, fun x => c x.val)
    have hdec_inj : Function.Injective dec := by
      intro c1 c2 heq
      funext x
      by_cases hx : x ∈ S
      · exact congrFun (congrArg Prod.snd heq) ⟨x, hx⟩
      · exact congrFun (congrArg Prod.fst heq) ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let BadS := Finset.univ.filter (fun cS : {x : Fin q // x ∈ S} → Fin m =>
      ¬ isProper (fun x => if h : x ∈ S then cS ⟨x, h⟩ else (0 : Fin m)) S)
    have hsub : (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).image dec ⊆
        Finset.univ ×ˢ BadS := by
      intro pr hpr
      rcases Finset.mem_image.mp hpr with ⟨c, hc, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hprop
      apply (Finset.mem_filter.mp hc).2
      intro u hu v hv huv
      simpa [dec, hu, hv] using hprop u hu v hv huv
    have hOut_S : Out.card + S.card = q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
    calc (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m
        = ((Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).image dec).card * m := by
            rw [Finset.card_image_of_injective _ hdec_inj]
      _ ≤ (Finset.univ ×ˢ BadS).card * m := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = m ^ Out.card * (BadS.card * m) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe]; ring
      _ ≤ m ^ Out.card * (S.card.choose 2 * m ^ S.card) := Nat.mul_le_mul_left _ h1
      _ = S.card.choose 2 * (m ^ Out.card * m ^ S.card) := by ring
      _ = S.card.choose 2 * m ^ q := by rw [← pow_add, hOut_S]
      _ ≤ l.choose 2 * m ^ q := Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hS)
  have hmul : (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card * m +
      (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m = m ^ (q + 1) := by
    rw [← Nat.add_mul, hcompl, pow_succ]
  omega

private def evalClique {q : ℕ} (F : Finset (Finset (Fin q))) (K : Finset (Fin q)) : Bool :=
  decide (∃ S ∈ F, S ⊆ K)

private def evalCol {q m : ℕ} (F : Finset (Finset (Fin q))) (c : Fin q → Fin m) : Bool :=
  decide (∃ S ∈ F, isProper c S)

private lemma exists_pluck {q m l p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin q))) (hle : ∀ S ∈ F, S.card ≤ l) :
    ∃ (F' : Finset (Finset (Fin q))) (bad : Finset (Fin q → Fin m)),
      F'.card ≤ l.factorial * (p - 1) ^ l ∧
      (∀ S ∈ F', S.card ≤ l) ∧
      (∀ K : Finset (Fin q), evalClique F K = true → evalClique F' K = true) ∧
      (∀ c : Fin q → Fin m, evalCol F' c = true → evalCol F c = false → c ∈ bad) ∧
      bad.card * m ^ p ≤ F.card * (l.choose 2) ^ p * m ^ q := by
  classical
  set M := l.factorial * (p - 1) ^ l
  suffices h : ∀ (n : ℕ) (F : Finset (Finset (Fin q))), F.card ≤ n → (∀ S ∈ F, S.card ≤ l) →
      ∃ (F' : Finset (Finset (Fin q))) (bad : Finset (Fin q → Fin m)),
        F'.card ≤ M ∧ (∀ S ∈ F', S.card ≤ l) ∧
        (∀ K, evalClique F K = true → evalClique F' K = true) ∧
        (∀ c, evalCol F' c = true → evalCol F c = false → c ∈ bad) ∧
        bad.card * m ^ p ≤ F.card * (l.choose 2) ^ p * m ^ q from
    h F.card F le_rfl hle
  intro n
  induction n with
  | zero =>
      intro F hF _
      have hemp : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp
      refine ⟨∅, ∅, Nat.zero_le _, by simp, fun _ h => h, fun _ h1 h2 => by simp_all, by simp⟩
  | succ n ih =>
      intro F hFn hFle
      by_cases hFM : F.card ≤ M
      · refine ⟨F, ∅, hFM, hFle, fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2), by simp⟩
      · rcases sunflower_le p l hp F hFle (by omega) with ⟨G, hGF, hGcard, K, hKcore⟩
        let F1 := insert K (F \ G)
        have hF1_card : F1.card + 1 ≤ F.card := by
          have hsub_card : (F \ G).card = F.card - G.card := Finset.card_sdiff_of_subset hGF
          have hle1 : F1.card ≤ (F \ G).card + 1 := Finset.card_insert_le _ _
          have hG_le_F : G.card ≤ F.card := Finset.card_le_card hGF
          omega
        have hK_le : K.card ≤ l := by
          have hne : G.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨S1, hS1⟩
          have hne2 : (G.erase S1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS1, hGcard]; omega)
          rcases hne2 with ⟨S2, hS2⟩
          rcases Finset.mem_erase.mp hS2 with ⟨h12, hS2G⟩
          have hsub : K ⊆ S1 := by rw [← hKcore S1 hS1 S2 hS2G h12.symm]; exact Finset.inter_subset_left
          exact (Finset.card_le_card hsub).trans (hFle S1 (hGF hS1))
        have hF1_le : ∀ S ∈ F1, S.card ≤ l := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hS'
          · exact hK_le
          · exact hFle S (Finset.mem_sdiff.mp hS').1
        rcases ih F1 (by omega) hF1_le with ⟨F', bad1, hF'M, hF'le, hcl1, hcol1, hbad1⟩
        let bad0 := Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)
        refine ⟨F', bad1 ∪ bad0, hF'M, hF'le, ?_, ?_, ?_⟩
        · intro Cl hCl
          apply hcl1 Cl
          simp only [evalClique, decide_eq_true_eq] at hCl ⊢
          rcases hCl with ⟨S, hSF, hSCl⟩
          by_cases hSG : S ∈ G
          · refine ⟨K, Finset.mem_insert_self _ _, ?_⟩
            have hne2 : (G.erase S).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hSG, hGcard]; omega)
            rcases hne2 with ⟨S2, hS2⟩
            rcases Finset.mem_erase.mp hS2 with ⟨h12, hS2G⟩
            have hKS : K ⊆ S := by rw [← hKcore S hSG S2 hS2G h12.symm]; exact Finset.inter_subset_left
            exact hKS.trans hSCl
          · exact ⟨S, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hSF, hSG⟩), hSCl⟩
        · intro c h1 h2
          by_cases hF1c : evalCol F1 c = true
          · apply Finset.mem_union_right
            simp only [evalCol, decide_eq_true_eq] at hF1c
            simp only [evalCol, decide_eq_false_iff_not, not_exists] at h2
            rcases hF1c with ⟨S, hSF1, hpropS⟩
            rcases Finset.mem_insert.mp hSF1 with rfl | hSdiff
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpropS, fun S' hS' => fun hpS' => h2 S' ⟨hGF hS', hpS'⟩⟩
            · exact absurd ⟨(Finset.mem_sdiff.mp hSdiff).1, hpropS⟩ (h2 S)
          · apply Finset.mem_union_left
            exact hcol1 c h1 (by cases h : evalCol F1 c; rfl; exact absurd h hF1c)
        · have hbad0 := card_sunflower_bad hm hp G hGcard (fun S hS => hFle S (hGF hS)) K hKcore
          calc (bad1 ∪ bad0).card * m ^ p
              ≤ (bad1.card + bad0.card) * m ^ p := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = bad1.card * m ^ p + bad0.card * m ^ p := Nat.add_mul _ _ _
            _ ≤ F1.card * (l.choose 2) ^ p * m ^ q + (l.choose 2) ^ p * m ^ q := Nat.add_le_add hbad1 hbad0
            _ = (F1.card + 1) * (l.choose 2) ^ p * m ^ q := by ring
            _ ≤ F.card * (l.choose 2) ^ p * m ^ q :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF1_card)

private lemma foldl_wires_append (gs : List Gate) (w : List Bool) (g : Gate) :
    (gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w =
    let w' := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
    w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)] := by
  simp [List.foldl_append]

private lemma foldl_wires_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega


theorem genericFloor {q k l p m numEdges : ℕ} (hl : 2 ≤ l) (hl_lt : l < k) (hq : k ≤ q)
    (hm : 1 ≤ m) (hp : 2 ≤ p) (C : Circuit) (hM : Monotone2 C)
    (clInput : Finset (Fin q) → Fin numEdges → Bool)
    (coInput : (Fin q → Fin m) → Fin numEdges → Bool)
    (initApprox : List (Finset (Finset (Fin q)))) (hinit_len : initApprox.length = numEdges)
    (hinit_size : ∀ F ∈ initApprox, F.card ≤ l.factorial * (p-1)^l ∧ ∀ S ∈ F, S.card ≤ l)
    (hinit_cl : ∀ (K : Finset (Fin q)) (w : ℕ), (List.ofFn (clInput K)).getD w false = true →
      evalClique (initApprox.getD w ∅) K = true)
    (hinit_col : ∀ (c : Fin q → Fin m) (w : ℕ), evalCol (initApprox.getD w ∅) c = true →
      (List.ofFn (coInput c)).getD w false = true)
    (hC_clique : ∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))), C.eval (List.ofFn (clInput K)) = true)
    (hsmall : C.size * (l.factorial * (p-1)^l)^2 * (q-(l+1)).choose (k-(l+1)) < q.choose k) :
    ∃ b : ℕ, b * m^p ≤ C.size * (l.factorial * (p-1)^l)^2 * (l.choose 2)^p * m^q ∧
      m^(q+1) ≤ (((Finset.univ : Finset (Fin q → Fin m)).filter
        (fun c => C.eval (List.ofFn (coInput c)) = true)).card + b) * m + l.choose 2 * m^q := by
  classical
  set M := l.factorial * (p-1)^l
  have hM_ge2 : 2 ≤ M := by
    have hfac : 2 ≤ l.factorial := by
      have : Nat.factorial 2 ≤ l.factorial := Nat.factorial_le hl
      simpa using this
    have hpow : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hfac hpow)
  have h2M_le_M2 : 2 * M ≤ M ^ 2 := by nlinarith
  have hfold : ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (approx : List (Finset (Finset (Fin q))))
        (badCl : Finset (Finset (Fin q)))
        (badCo : Finset (Fin q → Fin m)),
        approx.length = numEdges + gs.length ∧
        (∀ F ∈ approx, F.card ≤ M ∧ ∀ S ∈ F, S.card ≤ l) ∧
        badCl.card ≤ gs.length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) ∧
        badCo.card * m ^ p ≤ gs.length * M ^ 2 * (l.choose 2) ^ p * m ^ q ∧
        (∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))), K ∉ badCl → ∀ w : ℕ,
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
            (List.ofFn (clInput K))).getD w false = true →
          evalClique (approx.getD w ∅) K = true) ∧
        (∀ c : Fin q → Fin m, c ∉ badCo → ∀ w : ℕ,
          evalCol (approx.getD w ∅) c = true →
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
            (List.ofFn (coInput c))).getD w false = true) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨initApprox, ∅, ∅, by simp [hinit_len], hinit_size, by simp, by simp,
          fun K _ _ w hw => hinit_cl K w hw, fun c _ w hw => hinit_col c w hw⟩
    | append_singleton gs g ih =>
        intro hgsM
        have hprevM : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
          fun g' hg' => hgsM g' (List.mem_append_left _ hg')
        have hgM := hgsM g (List.mem_append_right _ (List.mem_singleton_self _))
        rcases ih hprevM with ⟨approx, badCl, badCo, hlen, hsize, hbdCl, hbdCo, hinvCl, hinvCo⟩
        have hgetD_size : ∀ w : ℕ, (approx.getD w ∅).card ≤ M ∧ ∀ S ∈ approx.getD w ∅, S.card ≤ l := by
          intro w
          by_cases hw : w < approx.length
          · rw [List.getD_eq_getElem _ _ hw]; exact hsize _ (List.getElem_mem hw)
          · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, by simp⟩

        have hstep : ∃ (Fnew : Finset (Finset (Fin q)))
            (stepCl : Finset (Finset (Fin q))) (stepCo : Finset (Fin q → Fin m)),
            Fnew.card ≤ M ∧ (∀ S ∈ Fnew, S.card ≤ l) ∧
            stepCl.card ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) ∧
            stepCo.card * m ^ p ≤ M ^ 2 * (l.choose 2) ^ p * m ^ q ∧
            (∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))), K ∉ badCl → K ∉ stepCl →
              g.op.eval (g.inputs.map (fun i =>
                (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
                  (List.ofFn (clInput K))).getD i false)) = true →
              evalClique Fnew K = true) ∧
            (∀ c : Fin q → Fin m, c ∉ badCo → c ∉ stepCo →
              evalCol Fnew c = true →
              g.op.eval (g.inputs.map (fun i =>
                (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
                  (List.ofFn (coInput c))).getD i false)) = true) := by
          have hop := hgM.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          have hglen := hgM.2
          match hinp : g.inputs with
          | [] =>
              rcases hop with hop_and | hop_or
              · refine ⟨{∅}, ∅, ∅, by simp; omega, by simp, Nat.zero_le _, by simp, ?_, ?_⟩
                · intro K _ _ _ _; simp [evalClique]
                · intro c _ _ _; simp [hinp, hop_and, GateOp.eval]
              · refine ⟨∅, ∅, ∅, Nat.zero_le _, by simp, Nat.zero_le _, by simp, ?_, ?_⟩
                · intro K _ _ _ hv; simp [hinp, hop_or, GateOp.eval] at hv
                · intro c _ _ hv; simp [evalCol] at hv
          | [a] =>
              refine ⟨approx.getD a ∅, ∅, ∅, (hgetD_size a).1, (hgetD_size a).2, Nat.zero_le _, by simp, ?_, ?_⟩
              · intro K hK hnot _ hv
                rcases hop with hop_and | hop_or
                · simp only [hop_and, GateOp.eval, List.map_cons, List.map_nil,
                    List.all_cons, List.all_nil, id_eq, Bool.and_true] at hv
                  exact hinvCl K hK hnot a hv
                · simp only [hop_or, GateOp.eval, List.map_cons, List.map_nil,
                    List.any_cons, List.any_nil, id_eq, Bool.or_false] at hv
                  exact hinvCl K hK hnot a hv
              · intro c hnot _ hv
                rcases hop with hop_and | hop_or
                · rw [hop_and, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                  exact hinvCo c hnot a hv
                · rw [hop_or, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                  exact hinvCo c hnot a hv
          | [a, b] =>
              let Fa := approx.getD a ∅
              let Fb := approx.getD b ∅
              have hFa := hgetD_size a
              have hFb := hgetD_size b
              rcases hop with hop_and | hop_or
              ·
                let Fraw := (Fa ×ˢ Fb).image (fun pr => pr.1 ∪ pr.2)
                let Fkeep := Fraw.filter (fun S => S.card ≤ l)
                let Fdrop := Fraw.filter (fun S => l < S.card)
                have hFraw_card : Fraw.card ≤ M ^ 2 := by
                  calc Fraw.card ≤ (Fa ×ˢ Fb).card := Finset.card_image_le
                    _ = Fa.card * Fb.card := Finset.card_product _ _
                    _ ≤ M * M := Nat.mul_le_mul hFa.1 hFb.1
                    _ = M ^ 2 := by ring
                have hFkeep_card : Fkeep.card ≤ M ^ 2 :=
                  (Finset.card_filter_le _ _).trans hFraw_card
                have hFdrop_card : Fdrop.card ≤ M ^ 2 :=
                  (Finset.card_filter_le _ _).trans hFraw_card
                rcases exists_pluck (m := m) (by omega) hp Fkeep
                    (fun S hS => (Finset.mem_filter.mp hS).2) with
                  ⟨Fnew, stepCo, hFnewM, hFnewLe, hplCl, hplCo, hbdStepCo⟩
                let stepCl := Fdrop.biUnion (fun S =>
                  (Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K))
                have hbdStepCl : stepCl.card ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := by
                  calc stepCl.card
                      ≤ ∑ S ∈ Fdrop, ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card :=
                        Finset.card_biUnion_le
                    _ ≤ ∑ _S ∈ Fdrop, (q - (l + 1)).choose (k - (l + 1)) :=
                        Finset.sum_le_sum (fun S hS =>
                          card_cliques_containing_le hq (by omega) S
                            (by have := (Finset.mem_filter.mp hS).2; omega))
                    _ = Fdrop.card * (q - (l + 1)).choose (k - (l + 1)) := by simp
                    _ ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := Nat.mul_le_mul_right _ hFdrop_card
                refine ⟨Fnew, stepCl, stepCo, hFnewM, hFnewLe, hbdStepCl,
                  hbdStepCo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFkeep_card)), ?_, ?_⟩
                · intro K hK hnotB hnotS hv
                  simp only [hinp, hop_and, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
                    List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hv
                  have h1 := hinvCl K hK hnotB a hv.1
                  have h2 := hinvCl K hK hnotB b hv.2
                  simp only [evalClique, decide_eq_true_eq] at h1 h2
                  rcases h1 with ⟨Sa, hSa, hSaK⟩
                  rcases h2 with ⟨Sb, hSb, hSbK⟩
                  have hmemRaw : Sa ∪ Sb ∈ Fraw :=
                    Finset.mem_image.mpr ⟨(Sa, Sb), Finset.mem_product.mpr ⟨hSa, hSb⟩, rfl⟩
                  have hsubK : Sa ∪ Sb ⊆ K := Finset.union_subset hSaK hSbK
                  have hle_l : (Sa ∪ Sb).card ≤ l := by
                    by_contra hgt
                    apply hnotS
                    exact Finset.mem_biUnion.mpr ⟨Sa ∪ Sb, Finset.mem_filter.mpr ⟨hmemRaw, by omega⟩,
                      Finset.mem_filter.mpr ⟨hK, hsubK⟩⟩
                  apply hplCl K
                  simp only [evalClique, decide_eq_true_eq]
                  exact ⟨Sa ∪ Sb, Finset.mem_filter.mpr ⟨hmemRaw, hle_l⟩, hsubK⟩
                · intro c hnotB hnotS hv
                  have hkeep : evalCol Fkeep c = true := by
                    cases h : evalCol Fkeep c
                    · exact absurd (hplCo c hv h) hnotS
                    · rfl
                  simp only [evalCol, decide_eq_true_eq] at hkeep
                  rcases hkeep with ⟨S, hSFkeep, hpropS⟩
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hSFkeep).1 with ⟨⟨Sa, Sb⟩, hprod, rfl⟩
                  rcases Finset.mem_product.mp hprod with ⟨hSa, hSb⟩
                  have hpropA : isProper c Sa :=
                    fun u hu v hv' hne => hpropS u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv') hne
                  have hpropB : isProper c Sb :=
                    fun u hu v hv' hne => hpropS u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv') hne
                  have ha := hinvCo c hnotB a (by simp only [evalCol, decide_eq_true_eq]; exact ⟨Sa, hSa, hpropA⟩)
                  have hb := hinvCo c hnotB b (by simp only [evalCol, decide_eq_true_eq]; exact ⟨Sb, hSb, hpropB⟩)
                  rw [hop_and, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                  rw [ha, hb]; rfl
              ·
                let Funion := Fa ∪ Fb
                have hFun_card : Funion.card ≤ M ^ 2 := by
                  calc Funion.card ≤ Fa.card + Fb.card := Finset.card_union_le _ _
                    _ ≤ M + M := Nat.add_le_add hFa.1 hFb.1
                    _ = 2 * M := by ring
                    _ ≤ M ^ 2 := h2M_le_M2
                have hFun_le : ∀ S ∈ Funion, S.card ≤ l := by
                  intro S hS
                  rcases Finset.mem_union.mp hS with h | h
                  · exact hFa.2 S h
                  · exact hFb.2 S h
                rcases exists_pluck (m := m) (by omega) hp Funion hFun_le with
                  ⟨Fnew, stepCo, hFnewM, hFnewLe, hplCl, hplCo, hbdStepCo⟩
                refine ⟨Fnew, ∅, stepCo, hFnewM, hFnewLe, Nat.zero_le _,
                  hbdStepCo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFun_card)), ?_, ?_⟩
                · intro K hK hnotB _ hv
                  simp only [hinp, hop_or, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                    List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hv
                  apply hplCl K
                  simp only [evalClique, decide_eq_true_eq]
                  rcases hv with hva | hvb
                  · have h1 := hinvCl K hK hnotB a hva
                    simp only [evalClique, decide_eq_true_eq] at h1
                    rcases h1 with ⟨S, hS, hSK⟩; exact ⟨S, Finset.mem_union_left _ hS, hSK⟩
                  · have h2 := hinvCl K hK hnotB b hvb
                    simp only [evalClique, decide_eq_true_eq] at h2
                    rcases h2 with ⟨S, hS, hSK⟩; exact ⟨S, Finset.mem_union_right _ hS, hSK⟩
                · intro c hnotB hnotS hv
                  have hun : evalCol Funion c = true := by
                    cases h : evalCol Funion c
                    · exact absurd (hplCo c hv h) hnotS
                    · rfl
                  simp only [evalCol, decide_eq_true_eq] at hun
                  rcases hun with ⟨S, hSun, hpropS⟩
                  simp only [hinp, hop_or, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                    List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
                  rcases Finset.mem_union.mp hSun with hSa | hSb
                  · left; exact hinvCo c hnotB a (by simp only [evalCol, decide_eq_true_eq]; exact ⟨S, hSa, hpropS⟩)
                  · right; exact hinvCo c hnotB b (by simp only [evalCol, decide_eq_true_eq]; exact ⟨S, hSb, hpropS⟩)
          | _ :: _ :: _ :: _ => simp [hinp] at hglen
        rcases hstep with ⟨Fnew, stepCl, stepCo, hFnewM, hFnewLe, hbdStepCl, hbdStepCo, hstCl, hstCo⟩
        refine ⟨approx ++ [Fnew], badCl ∪ stepCl, badCo ∪ stepCo, by simp [hlen]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro F hF
          rcases List.mem_append.mp hF with h | h
          · exact hsize F h
          · rw [List.mem_singleton.mp h]; exact ⟨hFnewM, hFnewLe⟩
        · calc (badCl ∪ stepCl).card ≤ badCl.card + stepCl.card := Finset.card_union_le _ _
            _ ≤ gs.length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) +
                M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := Nat.add_le_add hbdCl hbdStepCl
            _ = (gs ++ [g]).length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := by simp; ring
        · calc (badCo ∪ stepCo).card * m ^ p
              ≤ (badCo.card + stepCo.card) * m ^ p := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = badCo.card * m ^ p + stepCo.card * m ^ p := Nat.add_mul _ _ _
            _ ≤ gs.length * M ^ 2 * (l.choose 2) ^ p * m ^ q + M ^ 2 * (l.choose 2) ^ p * m ^ q :=
                Nat.add_le_add hbdCo hbdStepCo
            _ = (gs ++ [g]).length * M ^ 2 * (l.choose 2) ^ p * m ^ q := by simp; ring
        · intro K hK hnot w hw
          have hnotB : K ∉ badCl := fun h => hnot (Finset.mem_union_left _ h)
          have hnotS : K ∉ stepCl := fun h => hnot (Finset.mem_union_right _ h)
          rw [foldl_wires_append] at hw
          dsimp only at hw
          set wlist := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (List.ofFn (clInput K))
          have hlen_w : wlist.length = numEdges + gs.length := by
            rw [foldl_wires_len, List.length_ofFn]
          by_cases hlt : w < numEdges + gs.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen_w]; exact hlt)] at hw
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen]; exact hlt)]
            have hres := hinvCl K hK hnotB w (by rwa [List.getD_eq_getElem _ _ (by rw [hlen_w]; exact hlt)])
            rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)] at hres
          · by_cases heq : w = numEdges + gs.length
            · subst heq
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen_w])] at hw
              simp only [hlen_w, Nat.sub_self, List.getElem_singleton] at hw
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen])]
              simp only [hlen, Nat.sub_self, List.getElem_singleton]
              exact hstCl K hK hnotB hnotS hw
            · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega)] at hw
              cases hw
        · intro c hnot w hw
          have hnotB : c ∉ badCo := fun h => hnot (Finset.mem_union_left _ h)
          have hnotS : c ∉ stepCo := fun h => hnot (Finset.mem_union_right _ h)
          rw [foldl_wires_append]
          dsimp only
          set wlist := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (List.ofFn (coInput c))
          have hlen_w : wlist.length = numEdges + gs.length := by
            rw [foldl_wires_len, List.length_ofFn]
          by_cases hlt : w < numEdges + gs.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen]; exact hlt)] at hw
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen_w]; exact hlt)]
            have hres := hinvCo c hnotB w (by rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)])
            rwa [List.getD_eq_getElem _ _ (by rw [hlen_w]; exact hlt)] at hres
          · by_cases heq : w = numEdges + gs.length
            · subst heq
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen])] at hw
              simp only [hlen, Nat.sub_self, List.getElem_singleton] at hw
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen_w])]
              simp only [hlen_w, Nat.sub_self, List.getElem_singleton]
              exact hstCo c hnotB hnotS hw
            · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega)] at hw
              simp [evalCol] at hw
  rcases hfold C.gates hM with ⟨approx, badCl, badCo, hlen, hsize, hbdCl, hbdCo, hinvCl, hinvCo⟩
  let Fout := approx.getD C.output ∅
  have hFout_le : ∀ S ∈ Fout, S.card ≤ l := by
    by_cases hw : C.output < approx.length
    · rw [show Fout = approx[C.output] from List.getD_eq_getElem _ _ hw]
      exact (hsize _ (List.getElem_mem hw)).2
    · rw [show Fout = ∅ from List.getD_eq_default _ _ (by omega)]; simp

  have hFout_emp : Fout ≠ ∅ := by
    intro he
    have hsub : (Finset.univ.powersetCard k : Finset (Finset (Fin q))) ⊆ badCl := by
      intro K hK
      by_contra hnot
      have h1 := hC_clique K hK
      have h2 := hinvCl K hK hnot C.output h1
      rw [show approx.getD C.output ∅ = ∅ from he] at h2
      simp [evalClique] at h2
    have hc : q.choose k ≤ badCl.card := by
      simpa [Finset.card_powersetCard, Finset.card_univ] using Finset.card_le_card hsub
    exact (Nat.not_lt_of_ge (hc.trans hbdCl)) hsmall
  obtain ⟨S,hSF⟩ := Finset.nonempty_iff_ne_empty.mpr hFout_emp
  let U := (Finset.univ : Finset (Fin q → Fin m)).filter (fun c => C.eval (List.ofFn (coInput c)) = true)
  have hsub : Finset.univ.filter (fun c : Fin q → Fin m => isProper c S) ⊆ U ∪ badCo := by
    intro c hc
    by_cases hb : c ∈ badCo
    · exact Finset.mem_union_right _ hb
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hinvCo c hb C.output ?_⟩
      exact decide_eq_true (show ∃ s ∈ Fout, isProper c s from ⟨S,hSF,(Finset.mem_filter.mp hc).2⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact ⟨badCo.card, hbdCo, (card_proper_single hm S (hFout_le S hSF)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right m hh) _)⟩

def readGate (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

def notGate (g : Gate) : Bool := !(g.op.eval [true])

def trace : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, x =>
    let b := readGate g x
    let t := trace gs (x ++ [b])
    if notGate g then b :: t else t

def score : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 0 else 2 ^ t.length) + score t

theorem score_lt (t : List Bool) : score t < 2 ^ t.length := by
  induction t with
  | nil => decide
  | cons b t ih => cases b <;> simp [score, pow_succ] <;> omega

theorem trace_length (gs : List Gate) (x : List Bool) :
    (trace gs x).length = (gs.filter notGate).length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => cases he : notGate g <;> simp [trace, he, ih]

def below (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

theorem below_append (x y : List Bool) (a b : Bool) (h : below x y)
    (hab : a = true → b = true) : below (x ++ [a]) (y ++ [b]) := by
  rcases h with ⟨hlen, h⟩
  refine ⟨by simp [hlen], ?_⟩
  intro i
  by_cases hi : i < x.length
  · have hi' : i < y.length := hlen ▸ hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hi, hi'] using h i
  · have hi' : ¬ i < y.length := hlen ▸ hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hi, hi', if_false, hlen]
    cases i - y.length <;> simp_all

theorem map_input_mono (op : GateOp) (inputs : List ℕ) (x y : List Bool) (h : below x y)
    (hop : op = .and ∨ op = .or) :
    op.eval (inputs.map fun i => x.getD i false) = true →
      op.eval (inputs.map fun i => y.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval]
    exact fun hx i hi => h.2 i (hx i hi)
  · simp [GateOp.eval]
    exact fun i hi hx => ⟨i,hi,h.2 i hx⟩

theorem first_flip (gs : List Gate) (x y : List Bool) (h : below x y)
    (hop : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    trace gs x = trace gs y ∨ score (trace gs x) < score (trace gs y) := by
  induction gs generalizing x y with
  | nil => exact Or.inl rfl
  | cons g gs ih =>
    have rest := fun a ha => hop a (List.mem_cons_of_mem g ha)
    have hh := hop g List.mem_cons_self
    by_cases hg : g.op = .not
    · have hn : notGate g = true := by simp [notGate, hg, GateOp.eval]
      have ha : (readGate g y = true → readGate g x = true) := by
        cases he : g.inputs with
        | nil => simp [readGate, hg, he, GateOp.eval]
        | cons j js =>
          simp [readGate, hg, he, GateOp.eval]
          have hj := h.2 j
          intro hy
          cases hx : x[j]?.getD false
          · rfl
          · exact (Bool.noConfusion ((hj hx).symm.trans hy))
      by_cases he : readGate g x = readGate g y
      · rcases ih _ _ (below_append x y (readGate g x) (readGate g y) h (he ▸ id)) rest with ht | hs
        · exact Or.inl (by simpa [trace, hn, he] using congrArg (List.cons (readGate g y)) ht)
        · exact Or.inr (by simpa [trace, hn, score, he, trace_length] using hs)
      · have hx : readGate g x = true := by cases h1 : readGate g x <;> cases h2 : readGate g y <;> simp_all
        have hy : readGate g y = false := by cases h2 : readGate g y <;> simp_all
        have hsmall := score_lt (trace gs (x ++ [true]))
        simp only [trace_length] at hsmall
        right
        simp [trace, hn, hx, hy, score, trace_length]
        omega
    · have hn : notGate g = false := by
        rcases hh with hh | hh | hh <;> simp_all [notGate, GateOp.eval]
      have hm := map_input_mono g.op g.inputs x y h (by tauto)
      simpa only [trace,hn, Bool.false_eq_true, ite_false] using ih _ _ (below_append x y (readGate g x) (readGate g y) h hm) rest


def positions (gs : List Gate) : List ℕ := (List.range gs.length).filter
  (fun j => !((gs.map (fun g => g.op.eval [true])).getD j true))

theorem positions_cons (g : Gate) (gs : List Gate) :
    positions (g :: gs) = if notGate g then 0 :: (positions gs).map Nat.succ
      else (positions gs).map Nat.succ := by
  simp only [positions, List.length_cons, List.range_succ_eq_map,
    List.map_cons, List.filter_cons, List.filter_map, Function.comp_def]
  simp [notGate, List.getD_cons_succ]

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [readGate g w]) x

theorem run_prefix (gs : List Gate) (x : List Bool) :
    ∃ t, run gs x = x ++ t := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (x ++ [readGate g x])
    exact ⟨readGate g x :: t, by simpa [run, List.append_assoc] using ht⟩

theorem trace_eq_positions (gs : List Gate) (x : List Bool) :
    trace gs x = (positions gs).map (fun j => (run gs x).getD (x.length + j) false) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    let b := readGate g x
    change trace (g :: gs) x = (positions (g :: gs)).map (fun j => (run gs (x ++ [b])).getD (x.length + j) false)
    have hhead : (run gs (x ++ [b])).getD x.length false = b := by
      obtain ⟨t, ht⟩ := run_prefix gs (x ++ [b])
      simp [ht, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append]
    have tail := ih (x ++ [b])
    simp only [List.length_append, List.length_singleton] at tail
    cases hn : notGate g <;>
      simp [trace, positions_cons, hn, List.map_map, Function.comp_def, Nat.add_right_comm, b] at *
    all_goals first | exact tail | exact ⟨hhead.symm, by simpa only [Nat.add_assoc, Nat.add_comm 1] using tail⟩ | simpa only [Nat.add_assoc, Nat.add_comm 1] using tail

theorem score_sum (bs : List Bool) :
    score bs = ∑ i ∈ Finset.range bs.length,
      if bs.getD i false = false then 2^(bs.length-1-i) else 0 := by
  induction bs with
  | nil => simp [score]
  | cons b bs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases b <;> simp [score, ih, List.getD_cons_succ, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]



def originalGate (b : Bool) : Gate := ⟨if b then .and else .or, []⟩

def freezeGate (g : Gate) (x : List Bool) : Gate :=
  if notGate g then originalGate (readGate g x) else g

def frozen : List Gate → List Bool → List Gate
  | [], _ => []
  | g :: gs, x => freezeGate g x :: frozen gs (x ++ [readGate g x])

def watchOne (g : Gate) (x : List Bool) : List ℕ :=
  if notGate g && readGate g x then
    match g.inputs with
    | [] => []
    | i :: _ => if i < x.length then [i] else []
  else []

def watched : List Gate → List Bool → List ℕ
  | [], _ => []
  | g :: gs, x => watchOne g x ++ watched gs (x ++ [readGate g x])

theorem run_len (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (x ++ [readGate g x])).length = _
    simp [ih]; omega

theorem frozen_len (gs : List Gate) (x : List Bool) : (frozen gs x).length = gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [frozen, ih]

theorem watched_len (gs : List Gate) (x : List Bool) : (watched gs x).length ≤ (gs.filter notGate).length := by
  induction gs generalizing x with
  | nil => simp [watched]
  | cons g gs ih =>
    have ht := ih (x ++ [readGate g x])
    cases h : notGate g
    · simpa [watched,watchOne,h] using ht
    · have hl : (watchOne g x).length ≤ 1 := by
        unfold watchOne
        split
        · split
          · decide
          · split <;> simp
        · decide
      simp [watched,h]
      omega

theorem watched_valid (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i ∈ watched gs x) :
    i < x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [watched] at hi
  | cons g gs ih =>
    simp only [watched,List.mem_append] at hi
    rcases hi with ho | ht
    · unfold watchOne at ho
      split at ho
      · split at ho
        · simp at ho
        · split at ho <;> simp_all
          omega
      · simp at ho
    · have h := ih _ ht
      simp only [List.length_append, List.length_singleton] at h
      simp only [List.length_cons]
      omega

theorem watchOne_valid {g : Gate} {x : List Bool} {i : ℕ} (h : i ∈ watchOne g x) : i < x.length := by
  unfold watchOne at h
  split at h
  · split at h
    · simp at h
    · split at h <;> simp_all
  · simp at h

theorem read_frozen (g : Gate) (x y : List Bool) :
    readGate (freezeGate g x) y = if notGate g then readGate g x else readGate g y := by
  cases h : notGate g
  · simp [freezeGate,h]
  · simp only [freezeGate,h,ite_true,eq_self]
    cases he : readGate g x <;> rfl

theorem frozen_mono (gs : List Gate) (x : List Bool)
    (h : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ frozen gs x, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing x with
  | nil => simp [frozen]
  | cons a gs ih =>
    intro g hg
    rcases List.mem_cons.mp hg with e | mem
    · subst g
      obtain ⟨hop,hlen⟩ := h a List.mem_cons_self
      rcases hop with ho | ho | ho <;> simp [freezeGate,notGate,ho,GateOp.eval,originalGate,hlen]
    · exact ih _ (fun g hg => h g (List.mem_cons_of_mem a hg)) g mem

theorem watchOne_iff (g : Gate) (x y : List Bool) (h : below x y) (hg : g.op = .not) :
    (∀ i ∈ watchOne g x, y.getD i false = false) ↔ readGate g x = readGate g y := by
  have hn : notGate g = true := by simp [notGate, hg, GateOp.eval]
  cases he : g.inputs with
  | nil => simp [watchOne, readGate, he, hg, hn, GateOp.eval]
  | cons i is =>
    by_cases hi : i < x.length
    · have hh := h.2 i
      cases hx : x[i]?.getD false <;> cases hy : y[i]?.getD false <;>
        simp_all [watchOne, readGate, he, hg, GateOp.eval, hn]
    · have hi' : y.length ≤ i := by have := h.1; omega
      have hx := List.getD_eq_default x false (Nat.le_of_not_lt hi)
      have hy := List.getD_eq_default y false hi'
      simp_all [watchOne, readGate, he, hg, GateOp.eval, hn]

theorem frozen_spec (gs : List Gate) (x y : List Bool) (h : below x y)
    (hop : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    ((∀ i ∈ watched gs x, (run (frozen gs x) y).getD i false = false) ↔ trace gs x = trace gs y) ∧
    (trace gs x = trace gs y → run (frozen gs x) y = run gs y) := by
  induction gs generalizing x y with
  | nil => simp [watched,trace,frozen]
  | cons g gs ih =>
    let a := readGate g x
    let b := readGate g y
    let d := readGate (freezeGate g x) y
    let xs := x ++ [a]
    let ys := y ++ [d]
    have rest := fun u hu => hop u (List.mem_cons_of_mem g hu)
    have hwatch : (∀ i ∈ watched (g::gs) x, (run (frozen (g::gs) x) y).getD i false = false) ↔
        (∀ i ∈ watchOne g x, y.getD i false = false) ∧
        (∀ i ∈ watched gs xs, (run (frozen gs xs) ys).getD i false = false) := by
      simp only [watched, List.mem_append, or_imp, forall_and]
      constructor
      · rintro ⟨hl,hr⟩
        refine ⟨?_,hr⟩
        intro i hi
        have earlier : i < y.length := h.1 ▸ watchOne_valid hi
        have eqn := hl i hi
        change (run (frozen gs xs) ys).getD i false = false at eqn
        obtain ⟨t,ht⟩ := run_prefix (frozen gs xs) ys
        simpa [ht,ys,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append,earlier] using eqn
      · rintro ⟨hl,hr⟩
        refine ⟨?_,hr⟩
        intro i hi
        have earlier : i < y.length := h.1 ▸ watchOne_valid hi
        change (run (frozen gs xs) ys).getD i false = false
        obtain ⟨t,ht⟩ := run_prefix (frozen gs xs) ys
        simpa [ht,ys,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append,earlier] using hl i hi
    by_cases hn : g.op = .not
    · have hn' : notGate g = true := by simp [notGate,hn,GateOp.eval]
      have hd : d = a := by simp [d, a, read_frozen, hn']
      have ww := watchOne_iff g x y h hn
      have hyp : below xs ys := below_append x y a d h (hd ▸ id)
      obtain ⟨we,ve⟩ := ih xs ys hyp rest
      rw [hwatch,ww]
      by_cases he : a = b
      · have hys : ys = y ++ [b] := by simp only [ys,hd,he]
        simp only [trace,hn',ite_true,eq_self,List.cons.injEq]
        change ((a = b ∧ _) ↔ a = b ∧ trace gs xs = trace gs (y ++ [b])) ∧
          ((a = b ∧ trace gs xs = trace gs (y ++ [b])) → run (frozen gs xs) ys = run gs (y ++ [b]))
        rw [← hys]
        simpa only [he, true_and, eq_self] using And.intro we ve
      · simp only [trace,hn',ite_true,eq_self,List.cons.injEq]
        change ((a = b ∧ _) ↔ a = b ∧ _) ∧ ((a = b ∧ _) → _)
        simp [he]
    · have hh : g.op = .and ∨ g.op = .or := by have := hop g List.mem_cons_self; tauto
      have hn' : notGate g = false := by rcases hh with e | e <;> simp [notGate,e,GateOp.eval]
      have hd : d = b := by simp [d,b,read_frozen,hn']
      have hyp : below xs ys := below_append _ _ _ _ h (by rw [hd]; exact map_input_mono g.op g.inputs x y h hh)
      have tail := ih xs ys hyp rest
      rw [hwatch]
      have hys : ys = y ++ [b] := by simp only [ys,hd]
      simp only [trace,hn',Bool.false_eq_true,ite_false,watchOne,Bool.false_and,List.not_mem_nil,
        IsEmpty.forall_iff, implies_true,true_and]
      change ((_ ↔ trace gs xs = trace gs (y ++ [b])) ∧
        (trace gs xs = trace gs (y ++ [b]) → run (frozen gs xs) ys = run gs (y ++ [b])))
      rwa [← hys]

def collector (n o : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([],o)
  | i :: is =>
    let t := collector (n + 1) n is
    (⟨.or,[o,i]⟩ :: t.1,t.2)

theorem collector_size (n o : ℕ) (ws : List ℕ) : (collector n o ws).1.length = ws.length := by
  induction ws generalizing n o with
  | nil => rfl
  | cons i is ih => simp [collector,ih]

theorem collector_type (n o : ℕ) (ws : List ℕ) :
    ∀ g ∈ (collector n o ws).1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing n o with
  | nil => simp [collector]
  | cons i is ih =>
    intro g hg
    rcases List.mem_cons.mp hg with he | ht
    · subst g; exact ⟨Or.inr rfl, Nat.le_refl 2⟩
    · exact ih _ _ g ht

theorem collector_eval (v : List Bool) (o : ℕ) (ws : List ℕ) (hv : ∀ i ∈ ws, i < v.length) :
    (run (collector v.length o ws).1 v).getD (collector v.length o ws).2 false = true ↔
    v.getD o false = true ∨ ∃ i ∈ ws, v.getD i false = true := by
  induction ws generalizing v o with
  | nil => simp [collector,run]
  | cons i is ih =>
    let b := v.getD o false || v.getD i false
    let v' := v ++ [b]
    have hlen : v'.length = v.length + 1 := by simp [v']
    have hr (j : ℕ) (hj : j ∈ is) : j < v.length := hv j (List.mem_cons_of_mem i hj)
    have keep (j : ℕ) (hj : j ∈ is) : v'.getD j false = v.getD j false := by
      simp [v',List.getD_eq_getElem?_getD,List.getElem?_append,hr j hj]
    have hx : v'.getD v.length false = b := by simp [v',List.getD_eq_getElem?_getD]
    have hg : readGate (⟨.or,[o,i]⟩ : Gate) v = b := by simp [readGate, GateOp.eval,b]
    simp only [collector]
    change (run (collector (v.length+1) v.length is).1 (v ++ [readGate ⟨.or,[o,i]⟩ v])).getD _ false = true ↔ _
    rw [hg, ← hlen]
    rw [ih v' v.length (fun j hj => by rw [hlen]; exact Nat.lt_succ_of_lt (hr j hj))]
    rw [hx]
    simp only [b, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]
    grind

def separator (n : ℕ) (C : Circuit) (x : List Bool) : Circuit :=
  let t := collector (n + C.gates.length) C.output (watched C.gates x)
  ⟨frozen C.gates x ++ t.1, t.2⟩

theorem sep_mono (n : ℕ) (C : Circuit) (x : List Bool) (hop : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.Monotone2 (separator n C x) := by
  intro g hg
  change g ∈ _ ++ _ at hg
  simp only [List.mem_append] at hg
  have hw : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    simpa [PEqualNP.MetaComplexity.FanInTwo] using hop
  rcases hg with h | h
  · simpa using frozen_mono C.gates x hw g h
  · simpa using collector_type _ _ _ g h

theorem sep_size (n : ℕ) (C : Circuit) (x : List Bool) :
    (separator n C x).size ≤ C.size + (C.gates.filter notGate).length := by
  simpa [separator, Circuit.size, frozen_len, collector_size] using watched_len C.gates x

theorem sep_iff (C : Circuit) (x y : List Bool) (h : below x y) (hop : PEqualNP.MetaComplexity.FanInTwo C) :
    (separator x.length C x).eval y = true ↔ score (trace C.gates x) < score (trace C.gates y) ∨ C.eval y = true := by
  have hw : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    intro g hg; simpa using (hop g hg).1
  obtain ⟨he,hv⟩ := frozen_spec C.gates x y h hw
  have hx := first_flip C.gates x y h hw
  let w := run (frozen C.gates x) y
  let is := watched C.gates x
  have wl : w.length = x.length + C.gates.length := by simp [w,run_len, frozen_len,h.1]
  have keep : ∀ i ∈ is, i < w.length := by intro i hi; rw [wl]; exact watched_valid _ _ _ hi
  have run_app (gs hs : List Gate) (v : List Bool) : run (gs ++ hs) v = run hs (run gs v) := by simp [run]
  change (run ((frozen C.gates x) ++ (collector _ C.output is).1) y).getD (collector _ C.output is).2 false = true ↔ _
  rw [run_app]
  change (run (collector (x.length+C.gates.length) C.output is).1 w).getD (collector _ C.output is).2 false = true ↔ _
  rw [← wl,collector_eval _ _ _ keep]
  by_cases eqt : trace C.gates x = trace C.gates y
  · have hNone := he.mpr eqt
    have hneg : ¬ ∃ i ∈ is, w.getD i false = true := by
      rintro ⟨i,hi,hy⟩
      exact Bool.noConfusion ((hNone i hi).symm.trans hy)
    have hev : w = run C.gates y := hv eqt
    constructor
    · intro hh
      have v := hh.resolve_right hneg
      exact Or.inr (by rwa [hev] at v)
    · intro hh
      apply Or.inl
      rw [hev]
      exact hh.resolve_left (by rw [eqt]; exact lt_irrefl _)
  · have hSome : ∃ i ∈ is, w.getD i false = true := by
      by_contra hn
      apply eqt
      apply he.mp
      intro i hi
      cases e : w.getD i false
      · rfl
      · exact False.elim (hn ⟨i,hi,e⟩)
    exact iff_of_true (Or.inr hSome) (Or.inl (hx.resolve_left eqt))


theorem score_exact (C : Circuit) (xs : List Bool) :
    score (trace C.gates xs) = ∑ i ∈ Finset.range (positions C.gates).length,
      if (C.wires xs).getD (xs.length + (positions C.gates).getD i 0) false = false
      then 2^((positions C.gates).length-1-i) else 0 := by
  rw [score_sum,trace_eq_positions,List.length_map]
  apply Finset.sum_congr rfl
  intro i hi
  have hj := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem (positions C.gates) _ hj]
  rfl

theorem count_positions (gs : List Gate) : (gs.filter notGate).length = (positions gs).length := by
  have ht := trace_length gs []
  rw [trace_eq_positions,List.length_map] at ht
  exact ht.symm

private def pIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma pIdx_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    pIdx i j < m * (m - 1) / 2 := by
  unfold pIdx
  have h1 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    have h2 : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    omega
  have h2 : (j + 1) * j / 2 ≤ m * (m - 1) / 2 := by
    apply Nat.div_le_div_right
    have hm1 : j ≤ m - 1 := by omega
    have hm2 : j + 1 ≤ m := by omega
    exact Nat.mul_le_mul hm2 hm1
  omega

private lemma pIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : pIdx i1 j1 = pIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hlt : ∀ a b c d : ℕ, a < b → b < d → pIdx a b < pIdx c d := by
    intro a b c d hab hbd
    have h := pIdx_lt hab hbd
    unfold pIdx at *
    omega
  by_cases hj : j1 = j2
  · subst hj; unfold pIdx at heq; exact ⟨by omega, rfl⟩
  · rcases lt_or_gt_of_ne hj with hlt12 | hgt12
    · exact absurd heq (ne_of_lt (hlt i1 j1 i2 j2 h1 hlt12))
    · exact absurd heq.symm (ne_of_lt (hlt i2 j2 i1 j1 h2 hgt12))

private lemma pIdx_surj {m e : ℕ} (he : e < m * (m - 1) / 2) :
    ∃ u v : Fin m, u.val < v.val ∧ pIdx u.val v.val = e := by
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val < p.2.val)
  have hsub : S.image (fun p => pIdx p.1.val p.2.val) ⊆ Finset.range (m * (m - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (pIdx_lt hlt p.2.isLt)
  have hinj : Set.InjOn (fun p : Fin m × Fin m => pIdx p.1.val p.2.val) (S : Set _) := by
    intro p1 hp1 p2 hp2 heq
    have h1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hp1).2
    have h2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hp2).2
    rcases pIdx_inj h1 h2 heq with ⟨ha, hb⟩
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hcardS : S.card = m * (m - 1) / 2 := by
    have hbij : S.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hp2).2
        have h1a : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
        have h1b : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b
        rcases h1a with ha | ha <;> rcases h1b with hb | hb
        · rw [ha, hb] at h1; omega
        · exact Prod.ext ha hb
        · rw [ha, hb] at h1; omega
        · rw [ha, hb] at h1; omega
      · intro s hs
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have heq_img : S.image (fun p => pIdx p.1.val p.2.val) = Finset.range (m * (m - 1) / 2) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcardS]
  have hmem : e ∈ S.image (fun p => pIdx p.1.val p.2.val) := by
    rw [heq_img]; exact Finset.mem_range.mpr he
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, hp, hpe⟩
  exact ⟨u, v, (Finset.mem_filter.mp hp).2, hpe⟩

private noncomputable def pIdxDecode {m e : ℕ} (he : e < m * (m - 1) / 2) : Fin m × Fin m :=
  (Classical.choose (pIdx_surj he), Classical.choose (Classical.choose_spec (pIdx_surj he)))

private lemma pIdxDecode_spec {m e : ℕ} (he : e < m * (m - 1) / 2) :
    (pIdxDecode he).1.val < (pIdxDecode he).2.val ∧
    pIdx (pIdxDecode he).1.val (pIdxDecode he).2.val = e :=
  Classical.choose_spec (Classical.choose_spec (pIdx_surj he))

private lemma pIdxDecode_eq {m : ℕ} {u v : Fin m} (huv : u.val < v.val)
    (he : pIdx u.val v.val < m * (m - 1) / 2) :
    pIdxDecode he = (u, v) := by
  have hspec := pIdxDecode_spec he
  rcases pIdx_inj hspec.1 huv hspec.2 with ⟨h1, h2⟩
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)


abbrev Rel (N : ℕ) := Fin N → Fin N → Prop
abbrev ECount (N : ℕ) := N * (N - 1) / 2

noncomputable def edgeVec {N : ℕ} (E : Rel N) (r : Fin (ECount N)) : Bool :=
  @decide (∃ i j : Fin N, i.val < j.val ∧ pIdx i.val j.val = r.val ∧ E i j) (Classical.propDecidable _)

theorem edge_at {N : ℕ} (E : Rel N) (i j : Fin N) (hij : i.val < j.val) :
    (List.ofFn (edgeVec E)).getD (pIdx i.val j.val) false = true ↔ E i j := by
  classical
  have h := pIdx_lt hij j.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h, Option.getD_some,
    edgeVec, decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,hu,he,hE⟩
    obtain ⟨e,f⟩ := pIdx_inj hu hij he
    simpa [Fin.ext e,Fin.ext f] using hE
  · exact fun hE => ⟨i,j,hij,rfl,hE⟩

theorem vec_mono {N : ℕ} (Q E : Rel N) (hh : ∀ i j, Q i j → E i j) :
    below (List.ofFn (edgeVec Q)) (List.ofFn (edgeVec E)) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases hi : i < ECount N
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi, Option.getD_some,edgeVec,decide_eq_true_eq]
    rintro ⟨u,v,hu,he,hQ⟩
    exact ⟨u,v,hu,he,hh _ _ hQ⟩
  · simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi]

def padded {N q : ℕ} (emb : Fin q → Fin N) (Q : Rel N) (A : Rel q) : Rel N :=
  fun i j => Q i j ∨ ∃ a b, emb a = i ∧ emb b = j ∧ A a b

def planted {q : ℕ} (K : Finset (Fin q)) : Rel q := fun a b => a ∈ K ∧ b ∈ K

def colored {q c : ℕ} (χ : Fin q → Fin c) : Rel q := fun a b => χ a ≠ χ b

def blockClique {N : ℕ} (k : ℕ) (E : Rel N) : Prop := ∃ K : Finset (Fin N),
  K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val → E i j

theorem hasPlanted {N q : ℕ} (emb : Fin q → Fin N) (inj : Function.Injective emb)
    (Q : Rel N) (K : Finset (Fin q)) : blockClique K.card (padded emb Q (planted K)) := by
  classical
  refine ⟨K.map ⟨emb,inj⟩, Finset.card_map _, ?_⟩
  intro i hi j hj _
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
  exact Or.inr ⟨a,b,rfl,rfl,ha,hb⟩

theorem clq_bits {N k : ℕ} (E : Rel N) :
    (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
      (List.ofFn (edgeVec E)).getD (pIdx i.val j.val) false = true) ↔ blockClique k E := by
  constructor <;> rintro ⟨K,hK,hh⟩ <;> refine ⟨K,hK,?_⟩ <;> intro i hi j hj h
  · exact (edge_at E i j h).mp (hh i hi j hj h)
  · exact (edge_at E i j h).mpr (hh i hi j hj h)

noncomputable def family {N q : ℕ} (emb : Fin q → Fin N) (Q : Rel N) (i j : Fin N) :
    Finset (Finset (Fin q)) := by
  classical
  exact if Q i j then {∅} else if h : ∃ ab : Fin q × Fin q, emb ab.1 = i ∧ emb ab.2 = j then
    {{h.choose.1,h.choose.2}} else ∅

theorem family_size {N q : ℕ} (emb : Fin q → Fin N) (Q : Rel N) (i j : Fin N) (l M : ℕ)
    (hl : 2 ≤ l) (hM : 1 ≤ M) :
    (family emb Q i j).card ≤ M ∧ ∀ S ∈ family emb Q i j, S.card ≤ l := by
  classical
  unfold family
  split
  · simpa
  · split
    · simp only [Finset.card_singleton,Finset.mem_singleton,forall_eq]
      exact ⟨hM,Finset.card_le_two.trans hl⟩
    · simp

theorem family_cl {N q : ℕ} (emb : Fin q → Fin N) (inj : Function.Injective emb)
    (Q : Rel N) (i j : Fin N) (K : Finset (Fin q)) (h : padded emb Q (planted K) i j) :
    evalClique (family emb Q i j) K = true := by
  classical
  by_cases hQ : Q i j
  · simp [family,hQ,evalClique]
  · obtain ⟨a,b,ha,hb,haK,hbK⟩ := h.resolve_left hQ
    have hp : ∃ ab : Fin q × Fin q, emb ab.1 = i ∧ emb ab.2 = j := ⟨⟨a,b⟩,ha,hb⟩
    have e := inj (hp.choose_spec.1.trans ha.symm)
    have f := inj (hp.choose_spec.2.trans hb.symm)
    simp [family,hQ,hp,evalClique,e,f,Finset.insert_subset_iff,haK,hbK]

theorem family_col {N q c : ℕ} (emb : Fin q → Fin N) (Q : Rel N) (i j : Fin N)
    (hne : i ≠ j) (χ : Fin q → Fin c) (hh : evalCol (family emb Q i j) χ = true) :
    padded emb Q (colored χ) i j := by
  classical
  by_cases hQ : Q i j
  · exact Or.inl hQ
  · by_cases hp : ∃ ab : Fin q × Fin q, emb ab.1 = i ∧ emb ab.2 = j
    · obtain ⟨e,f⟩ := hp.choose_spec
      have hne' : hp.choose.1 ≠ hp.choose.2 := fun h => hne (e.symm.trans ((congrArg emb h).trans f))
      have hh' : isProper χ {hp.choose.1, hp.choose.2} := by simpa [evalCol,family,hQ,hp] using hh
      exact Or.inr ⟨_,_,e,f,hh' _ (by simp) _ (by simp) hne'⟩
    · simp [family,hQ,hp,evalCol] at hh

noncomputable def initList {N q : ℕ} (emb : Fin q → Fin N) (Q : Rel N) :=
  List.ofFn (fun r : Fin (ECount N) => let ab := pIdxDecode r.isLt
    family emb Q ab.1 ab.2)

theorem init_cl {N q : ℕ} (emb : Fin q → Fin N) (inj : Function.Injective emb) (Q : Rel N)
    (K : Finset (Fin q)) (w : ℕ) :
    (List.ofFn (edgeVec (padded emb Q (planted K)))).getD w false = true →
      evalClique ((initList emb Q).getD w ∅) K = true := by
  by_cases hw : w < ECount N
  · let ab := pIdxDecode hw
    have hs := pIdxDecode_spec hw
    have hg := edge_at (padded emb Q (planted K)) ab.1 ab.2 hs.1
    rw [show pIdx ab.1.val ab.2.val = w from hs.2] at hg
    simp only [initList,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hw,Option.getD_some]
    intro h
    apply family_cl emb inj
    exact hg.mp (by simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hw] using h)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hw]

theorem init_col {N q c : ℕ} (emb : Fin q → Fin N) (Q : Rel N)
    (χ : Fin q → Fin c) (w : ℕ) :
    evalCol ((initList emb Q).getD w ∅) χ = true →
      (List.ofFn (edgeVec (padded emb Q (colored χ)))).getD w false = true := by
  by_cases hw : w < ECount N
  · let ab := pIdxDecode hw
    have hs := pIdxDecode_spec hw
    have hg := edge_at (padded emb Q (colored χ)) ab.1 ab.2 hs.1
    rw [show pIdx ab.1.val ab.2.val = w from hs.2] at hg
    intro hh
    apply hg.mpr
    apply family_col emb Q _ _ (fun e => (Fin.ne_of_lt hs.1) e)
    simpa [initList,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hw,ab] using hh
  · simp [initList,evalCol,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hw]


theorem small_count {q k h M S : ℕ} (hhk : h ≤ k) (hkq : k ≤ q) (hm : 0 < M)
    (hs : (S : ℝ) < (q.descFactorial h : ℝ) / ((k.descFactorial h : ℝ) * (M:ℝ)^2)) :
    S * M^2 * (q-h).choose (k-h) < q.choose k := by
  have hd : 0 < k.descFactorial h := Nat.descFactorial_pos.mpr hhk
  have hd' : (0:ℝ) < (k.descFactorial h : ℝ) := by exact_mod_cast hd
  have hm' : (0:ℝ) < (M:ℝ) := by exact_mod_cast hm
  have hreal := (lt_div_iff₀ (mul_pos hd' (pow_pos hm' 2))).mp hs
  have hn : S * (k.descFactorial h * M^2) < q.descFactorial h := by exact_mod_cast hreal
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at hn
  have hn' : (S * M^2 * k.choose h) * h.factorial < (q.choose h) * h.factorial := by
    simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hn
  have h' := Nat.lt_of_mul_lt_mul_right hn'
  have hr : 0 < (q-h).choose (k-h) := Nat.choose_pos (by omega)
  have hh := Nat.mul_lt_mul_of_pos_right h' hr
  rw [← Nat.choose_mul hhk] at hh
  have hout : (S * M^2 * (q-h).choose (k-h)) * k.choose h < q.choose k * k.choose h := by
    simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hh
  exact Nat.lt_of_mul_lt_mul_right hout

theorem color_count {m q p bad good e size M : ℕ} (hm : 0 < m)
    (hbad : bad * m^p ≤ size * M^2 * e^p * m^q)
    (hgood : m^(q+1) ≤ (good + bad) * m + e * m^q) :
    (1 - (e:ℝ)/m - (size:ℝ)*M^2*((e:ℝ)/m)^p) * (m:ℝ)^q ≤ (good:ℝ) := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hb : (bad:ℝ) * (m:ℝ)^p ≤ (size:ℝ) * (M:ℝ)^2 * (e:ℝ)^p * (m:ℝ)^q := by exact_mod_cast hbad
  have hg : (m:ℝ)^(q+1) ≤ ((good:ℝ)+(bad:ℝ)) * m + (e:ℝ) * (m:ℝ)^q := by exact_mod_cast hgood
  have hbad' : (bad:ℝ) ≤ (size:ℝ) * (M:ℝ)^2 * ((e:ℝ)/m)^p * (m:ℝ)^q := by
    rw [div_pow]
    field_simp [ne_of_gt hm']
    nlinarith only [hb]
  have hg' : (1 - (e:ℝ)/m) * (m:ℝ)^q ≤ (good:ℝ) + (bad:ℝ) := by
    rw [pow_succ] at hg
    field_simp [ne_of_gt hm']
    nlinarith only [hg]
  linarith only [hbad', hg']

theorem eps_eq (l c : ℕ) (hl : 2 ≤ l) (hc : 1 ≤ c) :
    ((l*(l-1):ℕ):ℝ)/((2*c:ℕ):ℝ) = (l.choose 2:ℝ)/(c:ℝ) := by
  rw [Nat.cast_choose_two]
  push_cast [Nat.cast_sub (by omega : 1 ≤ l)]
  ring

end PEqualNP.Outside.L_meta_171463

open PEqualNP.Outside.L_meta_171463 in
theorem PEqualNP.Outside.L_meta_171463 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (N q k l p c : ℕ) (emb : Fin q → Fin N) (C : PEqualNP.CircuitLowerBounds.Circuit) (Q : Fin N → Fin N → Prop),
    let n := N * (N - 1) / 2
    let bits : (Fin N → Fin N → Prop) → List Bool := fun E =>
      List.ofFn (fun r : Fin n => decide (∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = (r : ℕ) ∧ E i j))
    let clq : (Fin N → Fin N → Prop) → Prop := fun E =>
      ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → E i j
    let pos : List ℕ := (List.range C.gates.length).filter
      (fun j => !((C.gates.map (fun g => g.op.eval [true])).getD j true))
    let T := pos.length
    let rank : List Bool → ℕ := fun xs => ∑ i ∈ Finset.range T,
      if (C.wires xs).getD (n + pos.getD i 0) false = false then 2 ^ (T - 1 - i) else 0
    let G : (Fin q → Fin c) → Fin N → Fin N → Prop := fun χ i j =>
      Q i j ∨ ∃ a b : Fin q, emb a = i ∧ emb b = j ∧ χ a ≠ χ b
    let ε : ℝ := ((l * (l - 1) : ℕ) : ℝ) / ((2 * c : ℕ) : ℝ)
    let m : ℝ := ((l.factorial * (p - 1) ^ l : ℕ) : ℝ)
    let A1 : ℝ := ((q.descFactorial (l + 1) : ℕ) : ℝ) / (((k.descFactorial (l + 1) : ℕ) : ℝ) * m ^ 2)
    let S : ℝ := ((C.size + 2 * T + 3 : ℕ) : ℝ)
    2 ≤ l → l < k → k ≤ q → 2 ≤ p → 1 ≤ c → Function.Injective emb →
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin n → Bool, (C.eval (List.ofFn x) = true) ↔
      (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (∀ a b : Fin q, ¬ Q (emb a) (emb b)) →
    S < A1 →
    (1 - ε - S * m ^ 2 * ε ^ p) * (c : ℝ) ^ q ≤
      (((Finset.univ : Finset (Fin q → Fin c)).filter
        (fun χ => rank (bits Q) < rank (bits (G χ)) ∨ clq (G χ))).card : ℝ)
  ) := by
  classical
  intro N q k l p c emb C Q n bits clq pos T rank G ε m A1 S hl hlk hkq hp hc hinj hop hClique _ hsmall
  let X := List.ofFn (edgeVec Q)
  let D := separator n C X
  let M := l.factorial * (p-1)^l
  let cap := C.size + 2*T + 3
  have hM : 0 < M := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega : 0 < p-1) l)
  have hD := sep_mono n C X hop
  have hsize : D.size ≤ cap := by
    have hz := sep_size n C X
    rw [count_positions] at hz
    change D.size ≤ C.size + (positions C.gates).length at hz
    change D.size ≤ C.size + 2*(positions C.gates).length + 3
    omega
  have hsmallN := small_count (h := l+1) (M := M) (S := cap) hlk hkq hM hsmall
  have hsmallD : D.size * M^2 * (q-(l+1)).choose (k-(l+1)) < q.choose k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)) hsmallN
  have rscore (E : Rel N) : score (trace C.gates (List.ofFn (edgeVec E))) = rank (bits E) := by
    have hb : bits E = List.ofFn (edgeVec E) := by
      apply congrArg List.ofFn
      funext v
      apply Bool.eq_iff_iff.mpr
      simp [bits,edgeVec,pIdx]
    rw [hb, score_exact]
    simp only [List.length_ofFn]
    dsimp only [rank,T,pos,n,positions,ECount]
    congr 1
    funext i
    have eqif (P : Prop) (d e : Decidable P) (u v : ℕ) :
        @ite ℕ P d u v = @ite ℕ P e u v := by rw [Subsingleton.elim d e]
    exact eqif _ _ _ _ _
  have hacc (A : Rel q) : D.eval (List.ofFn (edgeVec (padded emb Q A))) = true ↔
      rank (bits Q) < rank (bits (padded emb Q A)) ∨ clq (padded emb Q A) := by
    have hxy := vec_mono Q (padded emb Q A) (fun _ _ h => Or.inl h)
    have hs := sep_iff C _ _ hxy hop
    rw [List.length_ofFn, rscore Q, rscore (padded emb Q A), hClique] at hs
    exact hs.trans (or_congr_right (clq_bits (k := k) (padded emb Q A)))
  have hPos (K : Finset (Fin q)) (hk : K ∈ Finset.univ.powersetCard k) :
      D.eval (List.ofFn (edgeVec (padded emb Q (planted K)))) = true := by
    apply (hacc _).mpr
    right
    have h := hasPlanted emb hinj Q K
    rwa [(Finset.mem_powersetCard.mp hk).2] at h
  have hInit : ∀ F ∈ initList emb Q, F.card ≤ M ∧ ∀ V ∈ F, V.card ≤ l := by
    intro F hf
    obtain ⟨idx,rfl⟩ := List.mem_ofFn.mp hf
    exact family_size _ _ _ _ l M hl hM
  obtain ⟨bad,hbad,hgood⟩ := genericFloor hl hlk hkq hc hp D hD
    (fun K => edgeVec (padded emb Q (planted K))) (fun χ : Fin q → Fin c => edgeVec (padded emb Q (colored χ)))
    (initList emb Q) List.length_ofFn hInit (init_cl emb hinj Q) (init_col emb Q) hPos hsmallD
  have hbad' : bad * c^p ≤ cap * M^2 * (l.choose 2)^p * c^q :=
    hbad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)))
  have ans := color_count (show 0 < c from hc) hbad' hgood
  have heps : ε = (l.choose 2 : ℝ) / c := eps_eq l c hl hc
  rw [heps]
  have hsets : ((Finset.univ : Finset (Fin q → Fin c)).filter
    (fun χ => D.eval (List.ofFn (edgeVec (padded emb Q (colored χ)))) = true)) =
    Finset.univ.filter (fun χ => rank (bits Q) < rank (bits (G χ)) ∨ clq (G χ)) := by
    ext χ
    have he : padded emb Q (colored χ) = G χ := rfl
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    exact (hacc (colored χ)).trans (by rw [he])
  rw [hsets] at ans
  convert ans using 2
  congr 1
  ext χ
  simp
