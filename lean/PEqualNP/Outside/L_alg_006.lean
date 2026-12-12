import PEqualNP.Defs.SearchQSyn
import PEqualNP.Search.Helpers.BW.Restricted

namespace PEqualNP.Outside.L_alg_006

open PEqualNP.Search PEqualNP.ProofComplexity

lemma lit_holds {V : Type} [Fintype V] [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) :
    QEq.Holds a (litQEq (v, b)) ↔ a v = b := by
  unfold QEq.Holds litQEq
  rw [Finset.sum_eq_single v]
  · cases hb : b <;> cases ha : a v <;> simp_all
  · intro u _ huv
    simp [huv]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

lemma boolLine_holds {V : Type} [Fintype V] [DecidableEq V] (a : V → Bool) (v : V) :
    QLine.Holds a [litQEq (v, false), litQEq (v, true)] := by
  cases h : a v with
  | false => exact ⟨litQEq (v, false), by simp, (lit_holds a v false).2 h⟩
  | true => exact ⟨litQEq (v, true), by simp, (lit_holds a v true).2 h⟩

lemma clauseLine_mem {V : Type} [DecidableEq V] (C : Finset (V × Bool)) (e : QEq V) :
    e ∈ C.toList.map litQEq ↔ ∃ l ∈ C, e = litQEq l := by
  simp only [List.mem_map, Finset.mem_toList]
  exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩⟩

lemma lift_cons {V : Type} [Fintype V] [DecidableEq V]
    {F : Set (Clause V)} {L : QLine V} {π ρ : List (QLine V)}
    (hsub : ∀ M ∈ π, M ∈ ρ) (hlen : ρ.length ≤ π.length + 1)
    (hextra : ∀ M ∈ ρ, M ∈ π ∨ ∃ C ∈ F, M = C.toList.map litQEq)
    (h : IsResLinQDerivation F (L :: ρ)) :
    ∃ ρ' : List (QLine V), IsResLinQDerivation F ρ' ∧
      (∀ M ∈ L :: π, M ∈ ρ') ∧ ρ'.length ≤ (L :: π).length + 1 ∧
      ∀ M ∈ ρ', M ∈ L :: π ∨ ∃ C ∈ F, M = C.toList.map litQEq := by
  refine ⟨L :: ρ, h, ?_, ?_, ?_⟩
  · intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub M hM)
  · simp only [List.length_cons]
    omega
  · intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact Or.inl (List.mem_cons_self)
    · rcases hextra M hM with hh | hh
      · exact Or.inl (List.mem_cons_of_mem _ hh)
      · exact Or.inr hh

lemma syn_to_sem {V : Type} [Fintype V] [DecidableEq V]
    {F : Set (Clause V)} (hF : ∃ C, C ∈ F)
    {π : List (QLine V)} (hπ : IsResLinQSynDerivation F π) :
    ∃ ρ : List (QLine V), IsResLinQDerivation F ρ ∧
      (∀ L ∈ π, L ∈ ρ) ∧ ρ.length ≤ π.length + 1 ∧
      ∀ L ∈ ρ, L ∈ π ∨ ∃ C ∈ F, L = C.toList.map litQEq := by
  induction hπ with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | ax C _ hCF hC ih =>
      obtain ⟨ρ, hρ, hsub, hlen, hextra⟩ := ih
      exact lift_cons hsub hlen hextra (.ax C hρ hCF hC)
  | bool v _ ih =>
      obtain ⟨ρ, hρ, hsub, hlen, hextra⟩ := ih
      by_cases hρ0 : ρ = []
      · subst hρ0
        obtain ⟨C0, hC0⟩ := hF
        refine ⟨[litQEq (v, false), litQEq (v, true)] :: C0.toList.map litQEq :: [],
          .weaken (C := C0.toList.map litQEq) (.ax C0 .nil hC0 (clauseLine_mem C0)) (by simp)
            (fun a _ => boolLine_holds a v), ?_, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.1 hM with rfl | hM
          · exact List.mem_cons_self
          · have := hsub M hM
            simp at this
        · simp only [List.length_cons, List.length_nil]
          omega
        · intro M hM
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl (List.mem_cons_self)
          · rcases List.mem_cons.1 hM with rfl | hM
            · exact Or.inr ⟨C0, hC0, rfl⟩
            · simp at hM
      · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hρ0
        refine ⟨[litQEq (v, false), litQEq (v, true)] :: x :: xs,
          .weaken (C := x) hρ List.mem_cons_self (fun a _ => boolLine_holds a v), ?_, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.1 hM with rfl | hM
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hM)
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro M hM
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl (List.mem_cons_self)
          · rcases hextra M hM with hh | hh
            · exact Or.inl (List.mem_cons_of_mem _ hh)
            · exact Or.inr hh
  | res α β _ h1 h2 ih =>
      obtain ⟨ρ, hρ, hsub, hlen, hextra⟩ := ih
      exact lift_cons hsub hlen hextra (.res α β hρ (hsub _ h1) (hsub _ h2))
  | weaken _ hC hCD ih =>
      obtain ⟨ρ, hρ, hsub, hlen, hextra⟩ := ih
      refine lift_cons hsub hlen hextra (.weaken hρ (hsub _ hC) ?_)
      intro a ha
      obtain ⟨e, heC, heh⟩ := ha
      exact ⟨e, hCD e heC, heh⟩
  | simp _ hC ih =>
      obtain ⟨ρ, hρ, hsub, hlen, hextra⟩ := ih
      refine lift_cons hsub hlen hextra (.weaken hρ (hsub _ hC) ?_)
      intro a ha
      obtain ⟨e, heC, heh⟩ := ha
      refine ⟨e, ?_, heh⟩
      rw [List.mem_filter]
      refine ⟨heC, ?_⟩
      rw [decide_eq_true_eq]
      rintro ⟨h1, h2⟩
      have hsum : (∑ u, e.1 u * (if a u then (1 : ℤ) else 0)) = 0 := by
        rw [h1]
        simp
      unfold QEq.Holds at heh
      rw [hsum] at heh
      exact h2 heh.symm

end PEqualNP.Outside.L_alg_006

theorem PEqualNP.Outside.L_alg_006 : ∀ p : Polynomial ℕ, ∃ l : ℕ,
    ∀ π : List (PEqualNP.Search.QLine (Fin (2 ^ l + 1) × Fin l)),
      PEqualNP.Search.IsResLinQSynRefutation (PEqualNP.ProofComplexity.BPHP (2 ^ l + 1) l) π →
      (∀ L ∈ π, L.length ≤ 4 * l ∧ ∀ e ∈ L, ∀ v, (e.1 v).natAbs ≤ 2 ^ l) →
      p.eval (2 ^ l) < π.length := by
  intro p
  obtain ⟨l, hl⟩ := PEqualNP.Search.Helpers.BW.restricted_superpoly (p + 1)
  refine ⟨l, fun π hπ hb => ?_⟩
  obtain ⟨hderiv, hempty⟩ := hπ
  have hF : ∃ C, C ∈ PEqualNP.ProofComplexity.BPHP (2 ^ l + 1) l := by
    have hpos : 0 < 2 ^ l + 1 := Nat.succ_pos _
    have hpos1 : 1 < 2 ^ l + 1 := Nat.lt_succ_of_le (Nat.one_le_two_pow)
    refine ⟨Finset.univ.image (fun b : Fin l => ((⟨0, hpos⟩, b), !(fun _ => false) b)) ∪
      Finset.univ.image (fun b : Fin l => ((⟨1, hpos1⟩, b), !(fun _ => false) b)),
      ⟨⟨0, hpos⟩, ⟨1, hpos1⟩, fun _ => false, ?_, rfl⟩⟩
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  obtain ⟨ρ, hρderiv, hsub, hlenρ, hextra⟩ :=
    PEqualNP.Outside.L_alg_006.syn_to_sem hF hderiv
  have hρbounds : ∀ L ∈ ρ, L.length ≤ 4 * l ∧
      ∀ e ∈ L, ∀ v, (e.1 v).natAbs ≤ 2 ^ l := by
    intro L hL
    rcases hextra L hL with hLπ | ⟨C, hC, rfl⟩
    · exact hb L hLπ
    · obtain ⟨i, i', α, _, hCeq⟩ := hC
      constructor
      · rw [List.length_map, Finset.length_toList, hCeq]
        calc (Finset.univ.image (fun b : Fin l => ((i, b), !α b)) ∪
              Finset.univ.image (fun b : Fin l => ((i', b), !α b))).card
            ≤ (Finset.univ.image (fun b : Fin l => ((i, b), !α b))).card +
              (Finset.univ.image (fun b : Fin l => ((i', b), !α b))).card :=
            Finset.card_union_le _ _
          _ ≤ l + l := by
            apply Nat.add_le_add
            · calc (Finset.univ.image (fun b : Fin l => ((i, b), !α b))).card
                  ≤ Finset.univ.card := Finset.card_image_le
                _ = l := by simp
            · calc (Finset.univ.image (fun b : Fin l => ((i', b), !α b))).card
                  ≤ Finset.univ.card := Finset.card_image_le
                _ = l := by simp
          _ ≤ 4 * l := by omega
      · intro e he v
        obtain ⟨lk, _, hlk⟩ := List.mem_map.1 he
        rw [← hlk]
        show (((PEqualNP.Search.litQEq lk).1 v).natAbs ≤ 2 ^ l)
        show ((if v = lk.1 then (1 : ℤ) else 0).natAbs ≤ 2 ^ l)
        split_ifs with hv
        · rw [Int.natAbs_one]
          exact Nat.one_le_two_pow
        · simp
  have hlt := hl ρ ⟨hρderiv, hsub [] hempty⟩ hρbounds
  have heval : (p + 1).eval (2 ^ l) = p.eval (2 ^ l) + 1 := by
    simp [Polynomial.eval_add]
  rw [heval] at hlt
  omega
