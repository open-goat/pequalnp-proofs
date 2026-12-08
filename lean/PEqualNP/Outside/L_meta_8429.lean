import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8429_aux

private def diffCol {n : ℕ} (f : Fin n → Bool) : Sym2 (Fin n) → Bool :=
  Sym2.lift ⟨fun u v => decide (f u ≠ f v), fun u v => by simp [ne_comm]⟩

@[simp]
private lemma diffCol_mk {n : ℕ} (f : Fin n → Bool) (u v : Fin n) :
    diffCol f s(u, v) = decide (f u ≠ f v) := rfl

private def cutEdges {n : ℕ} (G : Finset (Sym2 (Fin n))) (f : Fin n → Bool) :
    Finset (Sym2 (Fin n)) :=
  G.filter (fun e => diffCol f e = true)

private lemma card_filter_split {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬ p x)).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hx : p x <;> simp [hx]
  · exact Finset.disjoint_filter.2 fun _ _ hp hnp => hnp hp

private lemma filter_not_mem_flip {n : ℕ} (G : Finset (Sym2 (Fin n))) (f : Fin n → Bool)
    (v : Fin n) :
    (cutEdges G (Function.update f v (!(f v)))).filter (fun e => v ∉ e) =
      (cutEdges G f).filter (fun e => v ∉ e) := by
  ext e
  simp only [cutEdges, Finset.mem_filter]
  refine ⟨fun ⟨⟨he, hdiff⟩, hnv⟩ => ⟨⟨he, ?_⟩, hnv⟩,
          fun ⟨⟨he, hdiff⟩, hnv⟩ => ⟨⟨he, ?_⟩, hnv⟩⟩
  · induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff, not_or] at hnv
      simp only [diffCol_mk, decide_eq_true_eq, Function.update_of_ne (Ne.symm hnv.1),
        Function.update_of_ne (Ne.symm hnv.2)] at hdiff ⊢
      exact hdiff
  · induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff, not_or] at hnv
      simp only [diffCol_mk, decide_eq_true_eq, Function.update_of_ne (Ne.symm hnv.1),
        Function.update_of_ne (Ne.symm hnv.2)] at hdiff ⊢
      exact hdiff

private lemma filter_mem_flip {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (hloop : ∀ u : Fin n, s(u, u) ∉ G) (f : Fin n → Bool) (v : Fin n) :
    (cutEdges G (Function.update f v (!(f v)))).filter (fun e => v ∈ e) =
      (G.filter (fun e => v ∈ e)).filter (fun e => diffCol f e = false) := by
  ext e
  simp only [cutEdges, Finset.mem_filter]
  refine ⟨fun ⟨⟨he, hdiff⟩, hv⟩ => ⟨⟨he, hv⟩, ?_⟩,
          fun ⟨⟨he, hv⟩, hdiff⟩ => ⟨⟨he, ?_⟩, hv⟩⟩
  · induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · have hbv : b ≠ v := by rintro rfl; exact hloop b he
        simp only [diffCol_mk, decide_eq_true_eq, Function.update_self,
          Function.update_of_ne hbv, decide_eq_false_iff_not] at hdiff ⊢
        cases hfv : f v <;> cases hfb : f b <;> simp_all
      · have hav : a ≠ v := by rintro rfl; exact hloop a he
        simp only [diffCol_mk, decide_eq_true_eq, Function.update_self,
          Function.update_of_ne hav, decide_eq_false_iff_not] at hdiff ⊢
        cases hfa : f a <;> cases hfv : f v <;> simp_all
  · induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · have hbv : b ≠ v := by rintro rfl; exact hloop b he
        simp only [diffCol_mk, decide_eq_true_eq, Function.update_self,
          Function.update_of_ne hbv, decide_eq_false_iff_not] at hdiff ⊢
        cases hfv : f v <;> cases hfb : f b <;> simp_all
      · have hav : a ≠ v := by rintro rfl; exact hloop a he
        simp only [diffCol_mk, decide_eq_true_eq, Function.update_self,
          Function.update_of_ne hav, decide_eq_false_iff_not] at hdiff ⊢
        cases hfa : f a <;> cases hfv : f v <;> simp_all

private lemma local_deg {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (hloop : ∀ u : Fin n, s(u, u) ∉ G) (f : Fin n → Bool)
    (hfmax : ∀ g ∈ (Finset.univ : Finset (Fin n → Bool)),
      (cutEdges G g).card ≤ (cutEdges G f).card)
    (v : Fin n) :
    (G.filter (fun e => v ∈ e)).card ≤ 2 * ((cutEdges G f).filter (fun e => v ∈ e)).card := by
  let f' := Function.update f v (!(f v))
  have hle : (cutEdges G f').card ≤ (cutEdges G f).card := hfmax f' (Finset.mem_univ _)
  have hsplit1 := (card_filter_split (cutEdges G f') (fun e => v ∈ e)).symm
  have hsplit2 := (card_filter_split (cutEdges G f) (fun e => v ∈ e)).symm
  rw [hsplit1, hsplit2, filter_not_mem_flip, filter_mem_flip G hloop f v] at hle
  have hneg : ((G.filter (fun e => v ∈ e)).filter (fun e => diffCol f e = false)).card ≤
      ((cutEdges G f).filter (fun e => v ∈ e)).card := by
    omega
  have hsplit3 := card_filter_split (G.filter (fun e => v ∈ e)) (fun e => diffCol f e = true)
  have hnot_true :
      (G.filter (fun e => v ∈ e)).filter (fun e => ¬ (diffCol f e = true)) =
        (G.filter (fun e => v ∈ e)).filter (fun e => diffCol f e = false) := by
    ext e; simp [Bool.not_eq_true]
  have hcut_eq :
      (G.filter (fun e => v ∈ e)).filter (fun e => diffCol f e = true) =
        (cutEdges G f).filter (fun e => v ∈ e) := by
    ext e
    simp only [cutEdges, Finset.mem_filter]
    tauto
  rw [hnot_true, hcut_eq] at hsplit3
  omega

private lemma two_mul_card_eq_sum_deg {n : ℕ} (S : Finset (Sym2 (Fin n)))
    (hloop : ∀ u : Fin n, s(u, u) ∉ S) :
    2 * S.card = ∑ v : Fin n, (S.filter (fun e => v ∈ e)).card := by
  have h1 : ∀ e ∈ S, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card = 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by rintro rfl; exact hloop a he
      have hset : Finset.univ.filter (fun v : Fin n => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hab]
  calc
    2 * S.card = ∑ _e ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ S, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card :=
        Finset.sum_congr rfl fun e he => (h1 e he).symm
    _ = ∑ e ∈ S, ∑ v : Fin n, (if v ∈ e then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
    _ = ∑ v : Fin n, ∑ e ∈ S, (if v ∈ e then 1 else 0) := Finset.sum_comm
    _ = ∑ v : Fin n, (S.filter (fun e => v ∈ e)).card :=
        Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]

end PEqualNP.Outside.L_meta_8429_aux

theorem PEqualNP.Outside.L_meta_8429 : (∀ (x1 : ℕ) (x2 : Finset (Sym2 (Fin x1))), (∀ (x3 : Fin x1), s(x3, x3) ∉ x2) → ∃ (x4 : Finset (Sym2 (Fin x1))) (x5 : Fin x1 → Bool), x4 ⊆ x2 ∧ (∀ (x6 x7 : Fin x1), s(x6, x7) ∈ x4 → x5 x6 ≠ x5 x7) ∧ x2.card ≤ (2 : ℕ) * x4.card ∧ ∀ (x6 : Fin x1), {x7 ∈ x2 | x6 ∈ x7}.card ≤ (2 : ℕ) * {x7 ∈ x4 | x6 ∈ x7}.card) := by
  intro x1 x2 hloop
  obtain ⟨x5, _, hx5max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin x1 → Bool))
    (fun f => (PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 f).card)
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5, x5,
    Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [PEqualNP.Outside.L_meta_8429_aux.cutEdges, Finset.mem_filter,
      PEqualNP.Outside.L_meta_8429_aux.diffCol_mk, decide_eq_true_eq] at hab
    exact hab.2
  · have hdeg := PEqualNP.Outside.L_meta_8429_aux.local_deg x2 hloop x5 hx5max
    have hloop4 : ∀ u : Fin x1, s(u, u) ∉ PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5 :=
      fun u hu => hloop u (Finset.filter_subset _ _ hu)
    have hsum : 2 * x2.card ≤
        2 * (2 * (PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5).card) := by
      calc
        2 * x2.card = ∑ v : Fin x1, (x2.filter (fun e => v ∈ e)).card :=
          PEqualNP.Outside.L_meta_8429_aux.two_mul_card_eq_sum_deg x2 hloop
        _ ≤ ∑ v : Fin x1,
            2 * ((PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5).filter (fun e => v ∈ e)).card :=
          Finset.sum_le_sum fun v _ => hdeg v
        _ = 2 * ∑ v : Fin x1,
            ((PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5).filter (fun e => v ∈ e)).card :=
          (Finset.mul_sum _ _ _).symm
        _ = 2 * (2 * (PEqualNP.Outside.L_meta_8429_aux.cutEdges x2 x5).card) := by
          rw [← PEqualNP.Outside.L_meta_8429_aux.two_mul_card_eq_sum_deg _ hloop4]
    omega
  · intro v
    exact PEqualNP.Outside.L_meta_8429_aux.local_deg x2 hloop x5 hx5max v
