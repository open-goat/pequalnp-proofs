import Mathlib

namespace PEqualNP.Outside.L_pcx_585

open Finset

/-! Lattice of selected covers -/

section Lattice

variable {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
  (p : Option (Fin n × Fin n) → Fin N) (D I O : Finset (Fin N))

def cov (C : Finset (Fin N)) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def sel (C : Finset (Fin N)) : Prop :=
  cov G C ∧ (∀ B, cov G B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C

def rd (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)

def meet (S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun v => if v ∈ S then v ∈ C1 ∧ v ∈ C2 else v ∈ C1 ∨ v ∈ C2)

def join (S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun v => if v ∈ S then v ∈ C1 ∨ v ∈ C2 else v ∈ C1 ∧ v ∈ C2)

variable (S : Finset (Fin N))

lemma mem_meet (C1 C2 : Finset (Fin N)) (v : Fin N) :
    v ∈ meet S C1 C2 ↔ if v ∈ S then v ∈ C1 ∧ v ∈ C2 else v ∈ C1 ∨ v ∈ C2 := by
  simp [meet]

lemma mem_join (C1 C2 : Finset (Fin N)) (v : Fin N) :
    v ∈ join S C1 C2 ↔ if v ∈ S then v ∈ C1 ∨ v ∈ C2 else v ∈ C1 ∧ v ∈ C2 := by
  simp [join]

lemma lattice_closed
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (C1 C2 : Finset (Fin N)) (h1 : sel G w I O C1) (h2 : sel G w I O C2)
    (hD : ∀ v ∈ D, v ∈ C1 ↔ v ∈ C2) :
    (sel G w I O (meet S C1 C2) ∧ ∀ v ∈ D, v ∈ meet S C1 C2 ↔ v ∈ C1) ∧
    (sel G w I O (join S C1 C2) ∧ ∀ v ∈ D, v ∈ join S C1 C2 ↔ v ∈ C1) := by
  have mD : ∀ v ∈ D, v ∈ meet S C1 C2 ↔ v ∈ C1 := by
    intro v hv
    rw [mem_meet, ← hD v hv]
    simp
  have jD : ∀ v ∈ D, v ∈ join S C1 C2 ↔ v ∈ C1 := by
    intro v hv
    rw [mem_join, ← hD v hv]
    simp
  have key : ∀ X : Finset (Fin N), (X = meet S C1 C2 ∨ X = join S C1 C2) → cov G X := by
    intro X hX e he
    have a := h1.1 e he
    have b := h2.1 e he
    have XD : ∀ v ∈ D, v ∈ X ↔ v ∈ C1 := by
      rcases hX with rfl | rfl
      · exact mD
      · exact jD
    have both : ∀ v, v ∈ C1 → v ∈ C2 → v ∈ X := by
      intro v x y
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
    by_cases d1 : e.1 ∈ D
    · by_cases m : e.1 ∈ C1
      · exact Or.inl ((XD _ d1).2 m)
      · have m2 : e.1 ∉ C2 := fun h => m ((hD _ d1).2 h)
        exact Or.inr (both _ (a.resolve_left m) (b.resolve_left m2))
    by_cases d2 : e.2 ∈ D
    · by_cases m : e.2 ∈ C1
      · exact Or.inr ((XD _ d2).2 m)
      · have m2 : e.2 ∉ C2 := fun h => m ((hD _ d2).2 h)
        exact Or.inl (both _ (a.resolve_right m) (b.resolve_right m2))
    have hb := hbip e he d1 d2
    by_cases s1 : e.1 ∈ S
    · have s2 : e.2 ∉ S := hb.1 s1
      rcases hX with rfl | rfl
      · simp only [mem_meet, if_pos s1, if_neg s2]; tauto
      · simp only [mem_join, if_pos s1, if_neg s2]; tauto
    · have s2 : e.2 ∈ S := by
        by_contra h; exact s1 (hb.2 h)
      rcases hX with rfl | rfl
      · simp only [mem_meet, if_neg s1, if_pos s2]; tauto
      · simp only [mem_join, if_neg s1, if_pos s2]; tauto
  have cm := key _ (Or.inl rfl)
  have cj := key _ (Or.inr rfl)
  have hsum : (meet S C1 C2).sum w + (join S C1 C2).sum w = C1.sum w + C2.sum w := by
    have hrew : ∀ X : Finset (Fin N), X.sum w = ∑ v : Fin N, if v ∈ X then w v else 0 := by
      intro X; rw [sum_ite_mem, univ_inter]
    rw [hrew (meet S C1 C2), hrew (join S C1 C2), hrew C1, hrew C2, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [mem_meet, mem_join]
    by_cases s : v ∈ S <;> by_cases x : v ∈ C1 <;> by_cases y : v ∈ C2 <;> simp [s, x, y]
  have e12 : C1.sum w = C2.sum w := le_antisymm (h1.2.1 C2 h2.1) (h2.2.1 C1 h1.1)
  have l1 := h1.2.1 _ cm
  have l2 := h1.2.1 _ cj
  have lm : (meet S C1 C2).sum w ≤ C1.sum w := by omega
  have lj : (join S C1 C2).sum w ≤ C1.sum w := by omega
  have io : ∀ X : Finset (Fin N), (X = meet S C1 C2 ∨ X = join S C1 C2) →
      I ⊆ X ∧ Disjoint O X := by
    intro X hX
    constructor
    · intro v hv
      have x := h1.2.2.1 hv
      have y := h2.2.2.1 hv
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
    · rw [disjoint_left]
      intro v hv
      have x := disjoint_left.1 h1.2.2.2 hv
      have y := disjoint_left.1 h2.2.2.2 hv
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
  exact ⟨⟨⟨cm, fun B hB => lm.trans (h1.2.1 B hB), io _ (Or.inl rfl)⟩, mD⟩,
    ⟨⟨cj, fun B hB => lj.trans (h1.2.1 B hB), io _ (Or.inr rfl)⟩, jD⟩⟩

lemma same_D {C1 C2 Z : Finset (Fin N)} (h1 : C1 ∩ D = Z) (h2 : C2 ∩ D = Z) :
    ∀ v ∈ D, v ∈ C1 ↔ v ∈ C2 := by
  intro v hv
  have a : v ∈ C1 ∩ D ↔ v ∈ C2 ∩ D := by rw [h1, h2]
  simpa [hv] using a

lemma trace_eq {C1 X Z : Finset (Fin N)} (h1 : C1 ∩ D = Z) (h : ∀ v ∈ D, v ∈ X ↔ v ∈ C1) :
    X ∩ D = Z := by
  rw [← h1]
  ext v
  simp only [mem_inter]
  exact and_congr_left (h v)

lemma exists_bottom
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (Z : Finset (Fin N)) (F : Finset (Finset (Fin N))) (hne : F.Nonempty)
    (hF : ∀ C ∈ F, sel G w I O C ∧ C ∩ D = Z) :
    ∃ B, sel G w I O B ∧ B ∩ D = Z ∧ ∀ C ∈ F, ∀ v,
      (v ∈ S → v ∈ B → v ∈ C) ∧ (v ∉ S → v ∈ C → v ∈ B) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton C =>
    obtain ⟨a, b⟩ := hF C (mem_singleton_self _)
    refine ⟨C, a, b, fun C' hC' v => ?_⟩
    rw [mem_singleton.1 hC']
    exact ⟨fun _ h => h, fun _ h => h⟩
  | cons C F' hC hne ih =>
    obtain ⟨B, hB, hBD, hdom⟩ := ih (fun X hX => hF X (mem_cons_of_mem hX))
    obtain ⟨a, b⟩ := hF C (mem_cons_self _ _)
    have L := (lattice_closed G w D I O S hbip C B a hB (same_D D b hBD)).1
    refine ⟨meet S C B, L.1, trace_eq D b L.2, fun X hX v => ?_⟩
    rcases mem_cons.1 hX with rfl | hX
    · constructor
      · intro s h
        rw [mem_meet, if_pos s] at h
        exact h.1
      · intro s h
        rw [mem_meet, if_neg s]
        exact Or.inl h
    · constructor
      · intro s h
        rw [mem_meet, if_pos s] at h
        exact (hdom X hX v).1 s h.2
      · intro s h
        rw [mem_meet, if_neg s]
        exact Or.inr ((hdom X hX v).2 s h)

end Lattice

lemma chain_bound {α : Type*} [DecidableEq α] (Y : Finset (Finset α))
    (hcl : ∀ a ∈ Y, ∀ b ∈ Y, a ∩ b ∈ Y ∧ a ∪ b ∈ Y) (h0 : ∅ ∈ Y)
    (s : Finset α → Prop)
    (hmono : (∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → s a → s b) ∨ (∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → s b → s a))
    (hstep : ∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → a ≠ b → 1 ≤ (b \ a).card ∧
      ((s a ↔ s b) → 2 ≤ (b \ a).card)) :
    ∀ U ∈ Y, ∃ m : ℕ, (Y.filter (fun a => a ⊆ U)).card ≤ 2^m ∧
      2*m ≤ U.card + 1 ∧ ((s ∅ ↔ s U) → 2*m ≤ U.card) := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro hU
    by_cases hUe : U = ∅
    · subst hUe
      refine ⟨0, ?_, by omega, fun _ => by omega⟩
      have : Y.filter (fun a => a ⊆ ∅) ⊆ {∅} := by
        intro a ha
        rw [mem_filter, subset_empty] at ha
        rw [mem_singleton]
        exact ha.2
      simpa using card_le_card this
    set P := Y.filter (fun a => a ⊆ U ∧ a ≠ U) with hP
    have hPne : P.Nonempty := ⟨∅, by
      rw [hP, mem_filter]; exact ⟨h0, empty_subset _, Ne.symm hUe⟩⟩
    obtain ⟨V, hV, hmax⟩ := exists_max_image P card hPne
    rw [hP, mem_filter] at hV
    obtain ⟨hVY, hVU, hVne⟩ := hV
    have hVs : V ⊂ U := lt_of_le_of_ne hVU hVne
    obtain ⟨m, hm1, hm2, hm3⟩ := ih V hVs hVY
    have hsub : Y.filter (fun a => a ⊆ U) ⊆
        Y.filter (fun a => a ⊆ V) ∪ (Y.filter (fun a => a ⊆ V)).image (fun a => a ∪ (U \ V)) := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨haY, haU⟩ := ha
      rw [mem_union]
      by_cases hc : V ∪ a = U
      · right
        rw [mem_image]
        refine ⟨a ∩ V, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨(hcl a haY V hVY).1, inter_subset_right⟩
        · ext x
          have h1 : x ∈ V ∨ x ∈ a ↔ x ∈ U := by rw [← mem_union, hc]
          have h2 : x ∈ V → x ∈ U := fun h => hVU h
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
      · left
        rw [mem_filter]
        refine ⟨haY, ?_⟩
        have hin : V ∪ a ∈ P := by
          rw [hP, mem_filter]
          exact ⟨(hcl V hVY a haY).2, union_subset hVU haU, hc⟩
        have heq : V = V ∪ a := eq_of_subset_of_card_le subset_union_left (hmax _ hin)
        rw [heq]
        exact subset_union_right
    have hcount : (Y.filter (fun a => a ⊆ U)).card ≤ 2^(m+1) := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have := card_image_le (s := Y.filter (fun a => a ⊆ V)) (f := fun a => a ∪ (U \ V))
      rw [pow_succ]
      omega
    have hcard : (U \ V).card + V.card = U.card := card_sdiff_add_card_eq_card hVU
    obtain ⟨hd2, hd3⟩ := hstep V hVY U hU hVU hVne
    refine ⟨m+1, hcount, ?_⟩
    by_cases hs : (s V ↔ s U)
    · have := hd3 hs
      refine ⟨by omega, fun h => ?_⟩
      have := hm3 (h.trans hs.symm)
      omega
    · have h0V : (s ∅ ↔ s V) := by
        rcases hmono with h | h
        · have a := h ∅ h0 V hVY (empty_subset _)
          have b := h V hVY U hU hVU
          by_cases x : s V
          · exact absurd ⟨fun _ => b x, fun _ => x⟩ hs
          · exact ⟨fun y => a y, fun y => absurd y x⟩
        · have a := h ∅ h0 V hVY (empty_subset _)
          have b := h V hVY U hU hVU
          by_cases x : s V
          · exact ⟨fun _ => x, fun _ => a x⟩
          · exact absurd ⟨fun y => absurd y x, fun y => b y⟩ hs
      have := hm3 h0V
      refine ⟨by omega, fun h => ?_⟩
      exact absurd (h0V.symm.trans h) hs

/-! Row pairs -/

section Rows

variable {n : ℕ}

def r0 (j : Fin (n/2)) : Fin n := ⟨2 * j.val, by have := j.isLt; omega⟩

def r1 (j : Fin (n/2)) : Fin n := ⟨2 * j.val + 1, by have := j.isLt; omega⟩

lemma r0_half (j : Fin (n/2)) : (r0 j).val / 2 = j.val := by
  simp [r0]

lemma r1_half (j : Fin (n/2)) : (r1 j).val / 2 = j.val := by
  simp [r1]; omega

lemma r0_ne_r1 (j : Fin (n/2)) : r0 j ≠ r1 j := by
  simp [r0, r1, Fin.ext_iff]

def partner (i : Fin n) : Fin n :=
  if h : i.val / 2 < n/2 then ⟨2 * (i.val/2) + (1 - i.val % 2), by omega⟩ else i

lemma partner_half (i : Fin n) : (partner i).val / 2 = i.val / 2 := by
  unfold partner
  split
  · simp only []; omega
  · rfl

lemma partner_partner (i : Fin n) : partner (partner i) = i := by
  by_cases h : i.val / 2 < n/2
  · have h' : (partner i).val / 2 < n/2 := by rw [partner_half]; exact h
    have e : (partner i).val = 2 * (i.val/2) + (1 - i.val % 2) := by
      unfold partner; rw [dif_pos h]
    have e2 : (partner (partner i)).val
        = 2 * ((partner i).val/2) + (1 - (partner i).val % 2) := by
      generalize partner i = z at h' ⊢
      unfold partner; rw [dif_pos h']
    apply Fin.ext
    rw [e2, e]; omega
  · have e : partner i = i := by unfold partner; rw [dif_neg h]
    rw [e, e]

lemma partner_ne (i : Fin n) (h : i.val / 2 < n/2) : partner i ≠ i := by
  intro e
  have := congrArg Fin.val e
  unfold partner at this
  rw [dif_pos h] at this
  simp only [] at this
  omega

lemma partner_r0 (j : Fin (n/2)) : partner (r0 j) = r1 j := by
  have h : (r0 j).val / 2 < n/2 := by rw [r0_half]; exact j.isLt
  apply Fin.ext
  unfold partner
  rw [dif_pos h]
  change 2 * ((r0 j).val/2) + (1 - (r0 j).val % 2) = 2 * j.val + 1
  simp [r0]

lemma partner_r1 (j : Fin (n/2)) : partner (r1 j) = r0 j := by
  rw [← partner_r0, partner_partner]

lemma row_cases (i : Fin n) (j : Fin (n/2)) (h : i.val / 2 = j.val) : i = r0 j ∨ i = r1 j := by
  simp only [r0, r1, Fin.ext_iff]; omega

def swf (P : Fin (n/2) → Bool) (i : Fin n) : Fin n :=
  if h : i.val / 2 < n/2 then (if P ⟨i.val/2, h⟩ then partner i else i) else i

lemma swf_in (P : Fin (n/2) → Bool) (i : Fin n) (j : Fin (n/2)) (h : i.val / 2 = j.val) :
    swf P i = if P j then partner i else i := by
  have h' : i.val / 2 < n/2 := by rw [h]; exact j.isLt
  unfold swf
  rw [dif_pos h']
  have : (⟨i.val/2, h'⟩ : Fin (n/2)) = j := Fin.ext h
  rw [this]

lemma swf_out (P : Fin (n/2) → Bool) (i : Fin n) (h : ¬ i.val / 2 < n/2) : swf P i = i := by
  unfold swf; rw [dif_neg h]

lemma swf_swf (P R : Fin (n/2) → Bool) (i : Fin n) :
    swf P (swf R i) = swf (fun j => xor (P j) (R j)) i := by
  by_cases h : i.val / 2 < n/2
  · set j : Fin (n/2) := ⟨i.val/2, h⟩ with hj
    have e : i.val / 2 = j.val := rfl
    have e' : (partner i).val / 2 = j.val := by rw [partner_half]
    rw [swf_in R i j e, swf_in (fun j => xor (P j) (R j)) i j e]
    cases hR : R j
    · rw [if_neg (by decide), swf_in P i j e]
      simp
    · rw [if_pos rfl, swf_in P _ j e', partner_partner]
      cases P j <;> simp
  · rw [swf_out _ i h, swf_out _ i h, swf_out _ i h]

lemma swf_false (i : Fin n) : swf (fun _ => false) i = i := by
  unfold swf; split <;> simp

def sw (P : Fin (n/2) → Bool) : Equiv.Perm (Fin n) where
  toFun := swf P
  invFun := swf P
  left_inv i := by
    rw [swf_swf]
    have : (fun j => xor (P j) (P j)) = (fun _ => false) := by funext j; simp
    rw [this, swf_false]
  right_inv i := by
    rw [swf_swf]
    have : (fun j => xor (P j) (P j)) = (fun _ => false) := by funext j; simp
    rw [this, swf_false]

lemma sw_apply (P : Fin (n/2) → Bool) (i : Fin n) : sw P i = swf P i := rfl

lemma sw_mul (P R : Fin (n/2) → Bool) : sw P * sw R = sw (fun j => xor (P j) (R j)) := by
  apply Equiv.ext
  intro i
  exact swf_swf P R i

lemma sw_false : sw (n := n) (fun _ => false) = 1 := by
  apply Equiv.ext
  intro i
  exact swf_false i

lemma sw_sw (P : Fin (n/2) → Bool) : sw P * sw P = 1 := by
  rw [sw_mul]
  have : (fun j => xor (P j) (P j)) = (fun _ => false) := by funext j; simp
  rw [this, sw_false]

lemma sw_r0 (P : Fin (n/2) → Bool) (j : Fin (n/2)) :
    sw P (r0 j) = if P j then r1 j else r0 j := by
  rw [sw_apply, swf_in P _ j (r0_half j), partner_r0]

lemma sw_r1 (P : Fin (n/2) → Bool) (j : Fin (n/2)) :
    sw P (r1 j) = if P j then r0 j else r1 j := by
  rw [sw_apply, swf_in P _ j (r1_half j), partner_r1]

lemma sign_sw_finset (J : Finset (Fin (n/2))) :
    Equiv.Perm.sign (sw (n := n) (fun j => decide (j ∈ J))) = (-1)^J.card := by
  induction J using Finset.induction with
  | empty =>
    have : (fun j : Fin (n/2) => decide (j ∈ (∅ : Finset (Fin (n/2))))) = fun _ => false := by
      funext j; simp
    rw [this, sw_false]
    simp
  | insert a J ha ih =>
    have : sw (n := n) (fun j => decide (j ∈ insert a J))
        = Equiv.swap (r0 a) (r1 a) * sw (fun j => decide (j ∈ J)) := by
      apply Equiv.ext
      intro i
      rw [Equiv.Perm.mul_apply, sw_apply, sw_apply]
      by_cases h : i.val / 2 < n/2
      · set j : Fin (n/2) := ⟨i.val/2, h⟩ with hj
        have e : i.val / 2 = j.val := rfl
        rw [swf_in _ i j e, swf_in _ i j e]
        by_cases hja : j = a
        · have hn : decide (j ∈ J) = false := by rw [hja]; simp [ha]
          have hy : decide (j ∈ insert a J) = true := by rw [hja]; simp
          rw [hn, hy, if_pos rfl, if_neg (by decide)]
          rcases row_cases i j e with r | r
          · rw [r, hja, partner_r0, Equiv.swap_apply_left]
          · rw [r, hja, partner_r1, Equiv.swap_apply_right]
        · have hd : decide (j ∈ insert a J) = decide (j ∈ J) := by simp [hja]
          rw [hd]
          set z := (if decide (j ∈ J) then partner i else i) with hz
          have zh : z.val / 2 = j.val := by
            rw [hz]; split
            · rw [partner_half]
            · rfl
          have za : z.val / 2 ≠ a.val := by
            rw [zh]; exact fun h => hja (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne]
          · intro h; apply za; rw [h, r0_half]
          · intro h; apply za; rw [h, r1_half]
      · rw [swf_out _ i h, swf_out _ i h, Equiv.swap_apply_of_ne_of_ne]
        · intro e; apply h; rw [e, r0_half]; exact a.isLt
        · intro e; apply h; rw [e, r1_half]; exact a.isLt
    rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (r0_ne_r1 a), ih,
      card_insert_of_notMem ha, pow_succ']

lemma sign_sw (P : Fin (n/2) → Bool) :
    Equiv.Perm.sign (sw (n := n) P) = (-1)^(univ.filter (fun j => P j = true)).card := by
  rw [← sign_sw_finset]
  congr 2
  funext j
  simp

end Rows

/-! The host graph -/

section Host

variable {d n t : ℕ}

abbrev Var (d n t : ℕ) := Fin d ⊕ (Fin n × Fin n) ⊕ Unit ⊕ Fin t ⊕ (Finset (Fin d) × Bool)
  ⊕ (Finset (Fin d) × Fin t × Bool)

abbrev Vt (d n t : ℕ) := (Var d n t × Bool) ⊕ Fin d

abbrev vA (k : Fin d) : Var d n t := Sum.inl k
abbrev vP (c : Fin n × Fin n) : Var d n t := Sum.inr (Sum.inl c)
abbrev vS : Var d n t := Sum.inr (Sum.inr (Sum.inl ()))
abbrev vX (h : Fin t) : Var d n t := Sum.inr (Sum.inr (Sum.inr (Sum.inl h)))
abbrev vG (A : Finset (Fin d)) (k : Bool) : Var d n t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, k)))))
abbrev vR (A : Finset (Fin d)) (h : Fin t) (v : Bool) : Var d n t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A, h, v)))))

def phi : Vt d n t → Var d n t × Bool
  | Sum.inl p => p
  | Sum.inr k => (vA k, false)

def colr (Q : Fin n × Fin n → Bool) : Vt d n t → Bool
  | Sum.inl (Sum.inl _, b) => b
  | Sum.inl (Sum.inr (Sum.inl c), b) => xor (Q c) b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl _)), b) => b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), b) => b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k))))), b) => xor k b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, v))))), b) => xor (!v) b
  | Sum.inr _ => true

def copy (k : Fin d) (c : Bool) : Vt d n t := if c then Sum.inr k else Sum.inl (vA k, false)

def addr (A : Finset (Fin d)) (k : Fin d) (c : Bool) : Vt d n t :=
  if k ∈ A then Sum.inl (vA k, true) else copy k c

def isD : Vt d n t → Bool
  | Sum.inl (Sum.inl _, b) => b
  | _ => false

variable (Q : Fin n × Fin n → Bool) (σ : Finset (Fin d) → Equiv.Perm (Fin n))
  (blk : Finset (Fin d) → Fin (n/2) → Option (Fin t))

def busy (A : Finset (Fin d)) (c : Fin n × Fin n) : Prop :=
  ∃ (j : Fin (n/2)) (h : Fin t), c.1.val / 2 = j.val ∧ blk A j = some h ∧
    (c.2 = σ A c.1 ∨ c.2 = σ A (partner c.1))

def act (A : Finset (Fin d)) (h : Fin t) : Prop := ∃ j, blk A j = some h

def Valid (A : Finset (Fin d)) (x : Fin t → Bool) : Prop := ∀ h, x h = true → act blk A h

def Rel (x y : Vt d n t) : Prop :=
  (∃ u, phi x = (u, true) ∧ phi y = (u, false)) ∨
  (∃ A k k', x = Sum.inl (vG A k, false) ∧ y = addr A k' (!k)) ∨
  (∃ A h v k', x = Sum.inl (vR A h v, false) ∧ y = addr A k' v) ∨
  (∃ A h v, x = Sum.inl (vR A h v, false) ∧ y = Sum.inl (vX h, v)) ∨
  (∃ A h v, ∃ (i : Fin n) (j : Fin (n/2)), i.val / 2 = j.val ∧ blk A j = some h ∧
    x = Sum.inl (vR A h v, false) ∧ y = Sum.inl (vP (i, σ A i), !v)) ∨
  (∃ A h v, ∃ (i : Fin n) (j : Fin (n/2)), i.val / 2 = j.val ∧ blk A j = some h ∧
    x = Sum.inl (vR A h v, false) ∧ y = Sum.inl (vP (i, σ A (partner i)), v)) ∨
  (∃ A c, ¬ busy σ blk A c ∧ x = Sum.inl (vG A (!(xor (Q c) (decide (σ A c.1 = c.2)))), false) ∧
    y = Sum.inl (vP c, decide (σ A c.1 = c.2))) ∨
  (∃ A, x = Sum.inl (vG A (!(decide (Equiv.Perm.sign (σ A) = -1))), false) ∧
    y = Sum.inl (vS, decide (Equiv.Perm.sign (σ A) = -1)))

def rho (A : Finset (Fin d)) (x : Fin t → Bool) : Equiv.Perm (Fin n) :=
  sw (fun j => (blk A j).elim false x)

def piA (A : Finset (Fin d)) (x : Fin t → Bool) : Equiv.Perm (Fin n) :=
  σ A * rho blk A x

noncomputable def val (A : Finset (Fin d)) (x : Fin t → Bool) : Var d n t → Bool
  | Sum.inl k => decide (k ∈ A)
  | Sum.inr (Sum.inl c) => decide (piA σ blk A x c.1 = c.2)
  | Sum.inr (Sum.inr (Sum.inl _)) => decide (Equiv.Perm.sign (σ A) = -1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl h))) => x h
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A', _))))) => decide (A' = A)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A', h, v))))) => decide (A' = A ∧ x h = v)

def Cm (f : Var d n t → Bool) : Finset (Vt d n t) :=
  univ.filter (fun z => f (phi z).1 = (phi z).2)

open Classical in
noncomputable def isRw : Var d n t → Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A, h, v))))) => decide (v = false ∨ act blk A h)
  | _ => false

def Wb (d n t : ℕ) : ℕ := Fintype.card (Var d n t) + 1

noncomputable def wt (z : Vt d n t) : ℕ :=
  (if isD z then 2 * Wb d n t else Wb d n t) +
    (if isRw blk (phi z).1 = true ∧ (phi z).2 = false then 1 else 0)

noncomputable def Rc : ℕ := (univ.filter (fun u : Var d n t => isRw blk u = true)).card

noncomputable def count (f : Var d n t → Bool) : ℕ :=
  (univ.filter (fun u : Var d n t => isRw blk u = true ∧ f u = true)).card

def Mb (d n t : ℕ) : ℕ := (Fintype.card (Var d n t) + d) * Wb d n t

def CovR (C : Finset (Vt d n t)) : Prop := ∀ x y, Rel Q σ blk x y → x ∈ C ∨ y ∈ C

lemma mem_Cm (f : Var d n t → Bool) (z : Vt d n t) : z ∈ Cm f ↔ f (phi z).1 = (phi z).2 := by
  simp [Cm]

lemma sum_Cm (f : Var d n t → Bool) :
    (Cm f).sum (wt blk) + count blk f = Mb d n t + Rc blk := by
  set W := Wb d n t with hW
  have e1 : (Cm f).sum (wt blk) = (∑ z ∈ Cm f, (if isD z then 2 * W else W))
      + ∑ z ∈ Cm f, (if isRw blk (phi z).1 = true ∧ (phi z).2 = false then 1 else 0) := by
    rw [← sum_add_distrib]
    rfl
  have e2 : (∑ z ∈ Cm f, (if isD z then 2 * W else W)) = Mb d n t := by
    have h : (∑ z ∈ Cm f, (if isD z then 2 * W else W))
        = ∑ z : Vt d n t, (if f (phi z).1 = (phi z).2 then (if isD z then 2 * W else W) else 0) := by
      unfold Cm
      rw [sum_filter]
    rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∀ u : Var d n t, (∑ b : Bool, (if f (phi (Sum.inl (u, b) : Vt d n t)).1
          = (phi (Sum.inl (u, b) : Vt d n t)).2 then
          (if isD (Sum.inl (u, b) : Vt d n t) then 2 * W else W) else 0))
        = W + (if f u = true ∧ isD (Sum.inl (u, true) : Vt d n t) = true then W else 0) := by
      intro u
      have hf : isD (Sum.inl (u, false) : Vt d n t) = false := by
        rcases u with k | u <;> rfl
      rw [Fintype.sum_bool]
      simp only [phi, hf, Bool.false_eq_true, if_false]
      rcases Bool.eq_false_or_eq_true (f u) with hfu | hfu
      · simp only [hfu, if_true, true_and, Bool.true_eq_false, if_false, add_zero]
        split <;> omega
      · simp [hfu]
    rw [sum_congr rfl (fun u _ => h1 u), sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    have h2 : (∑ u : Var d n t, (if f u = true ∧ isD (Sum.inl (u, true) : Vt d n t) = true
          then W else 0)) = ∑ k : Fin d, (if f (vA k) = true then W else 0) := by
      rw [Fintype.sum_sum_type]
      have z : (∑ u : (Fin n × Fin n) ⊕ Unit ⊕ Fin t ⊕ (Finset (Fin d) × Bool)
            ⊕ (Finset (Fin d) × Fin t × Bool),
          (if f (Sum.inr u) = true ∧ isD (Sum.inl ((Sum.inr u : Var d n t), true)) = true
            then W else 0)) = 0 := by
        apply sum_eq_zero
        intro u _
        rw [if_neg]
        rintro ⟨_, h⟩
        simp [isD] at h
      rw [z, add_zero]
      apply sum_congr rfl
      intro k _
      simp [isD]
    have h3 : (∑ k : Fin d, (if f (phi (Sum.inr k : Vt d n t)).1 = (phi (Sum.inr k : Vt d n t)).2
          then (if isD (Sum.inr k : Vt d n t) then 2 * W else W) else 0))
        = ∑ k : Fin d, (if f (vA k) = false then W else 0) := rfl
    rw [h2, h3, add_assoc, ← sum_add_distrib]
    have h4 : ∀ k : Fin d, (if f (vA k) = true then W else 0) + (if f (vA k) = false then W else 0)
        = W := by
      intro k
      cases f (vA k) <;> simp
    rw [sum_congr rfl (fun k _ => h4 k), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    unfold Mb
    rw [← hW]
    ring
  have e3 : (∑ z ∈ Cm f, (if isRw blk (phi z).1 = true ∧ (phi z).2 = false then 1 else 0))
      = (univ.filter (fun u : Var d n t => isRw blk u = true ∧ f u = false)).card := by
    rw [← card_filter]
    symm
    refine card_bij (fun u _ => (Sum.inl (u, false) : Vt d n t)) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_filter, mem_Cm]
      exact ⟨hu.2.2, hu.2.1, rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj (Sum.inl.inj h)).1
    · intro z hz
      rw [mem_filter, mem_Cm] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      rcases z with ⟨u, b⟩ | k
      · simp only [phi] at h1 h2 h3
        subst h3
        exact ⟨u, mem_filter.2 ⟨mem_univ _, h2, h1⟩, rfl⟩
      · simp [phi, isRw] at h2
  have e4 : (univ.filter (fun u : Var d n t => isRw blk u = true ∧ f u = false)).card
        + count blk f = Rc blk := by
    unfold count Rc
    have h := card_filter_add_card_filter_not
      (s := univ.filter (fun u : Var d n t => isRw blk u = true)) (fun u => f u = false)
    rw [filter_filter, filter_filter] at h
    simp only [Bool.not_eq_false] at h
    exact h
  rw [e1, e2, e3, add_assoc, e4]

lemma addr_phi (A : Finset (Fin d)) (k : Fin d) (c : Bool) :
    phi (addr (n := n) (t := t) A k c) = (vA k, decide (k ∈ A)) := by
  unfold addr copy
  by_cases h : k ∈ A
  · simp [h, phi]
  · cases c <;> simp [h, phi]

lemma sat_of_cov (f : Var d n t → Bool) (h : CovR Q σ blk (Cm f)) (x y : Vt d n t)
    (hxy : Rel Q σ blk x y) (hx : f (phi x).1 ≠ (phi x).2) : f (phi y).1 = (phi y).2 := by
  rcases h x y hxy with h | h
  · exact absurd ((mem_Cm _ _).1 h) hx
  · exact (mem_Cm _ _).1 h

lemma rho_on (A : Finset (Fin d)) (x : Fin t → Bool) (i : Fin n) (j : Fin (n/2)) (h : Fin t)
    (e : i.val / 2 = j.val) (hb : blk A j = some h) :
    rho blk A x i = if x h then partner i else i := by
  unfold rho
  rw [sw_apply, swf_in _ i j e, hb]
  rfl

lemma rho_off (A : Finset (Fin d)) (x : Fin t → Bool) (i : Fin n)
    (hn : ∀ (j : Fin (n/2)) (h : Fin t), i.val / 2 = j.val → blk A j ≠ some h) :
    rho blk A x i = i := by
  unfold rho
  rw [sw_apply]
  by_cases hi : i.val / 2 < n/2
  · set j : Fin (n/2) := ⟨i.val/2, hi⟩ with hj
    have e : i.val / 2 = j.val := rfl
    rw [swf_in _ i j e]
    cases hb : blk A j with
    | none => simp
    | some h => exact absurd hb (hn j h e)
  · exact swf_out _ i hi

variable (hQ : ∀ A (j : Fin (n/2)) (h : Fin t) (i : Fin n), i.val / 2 = j.val →
  blk A j = some h → Q (i, σ A i) = true ∧ Q (i, σ A (partner i)) = false)

include hQ in
lemma hne_of (A : Finset (Fin d)) (j : Fin (n/2)) (h : Fin t) (i : Fin n)
    (e : i.val / 2 = j.val) (hb : blk A j = some h) : σ A i ≠ σ A (partner i) := by
  intro he
  have h5 := hQ A j h i e hb
  rw [← he] at h5
  rw [h5.1] at h5
  exact Bool.noConfusion h5.2

include hQ in
lemma count_analysis (f : Var d n t → Bool) (hf : CovR Q σ blk (Cm f)) :
    count blk f ≤ t + 2 ∧
      (count blk f = t + 2 → ∃ A x, Valid blk A x ∧ f = val σ blk A x) := by
  classical
  set As : Finset (Fin d) := univ.filter (fun k => f (vA k) = true) with hAs
  set xs : Fin t → Bool := fun h => f (vX h) with hxs
  have addrA : ∀ (A : Finset (Fin d)), (∀ k, f (vA k) = decide (k ∈ A)) → A = As := by
    intro A h
    ext k
    rw [hAs, mem_filter, h k]
    simp
  have gA : ∀ A k, f (vG A k) = true → A = As := by
    intro A k h
    apply addrA
    intro k'
    have r : Rel Q σ blk (Sum.inl (vG A k, false)) (addr A k' (!k)) :=
      Or.inr (Or.inl ⟨A, k, k', rfl, rfl⟩)
    have := sat_of_cov Q σ blk f hf _ _ r (by simp [phi, h])
    rwa [addr_phi] at this
  have rA : ∀ A h v, f (vR A h v) = true → A = As ∧ xs h = v := by
    intro A h v hr
    constructor
    · apply addrA
      intro k'
      have r : Rel Q σ blk (Sum.inl (vR A h v, false)) (addr A k' v) :=
        Or.inr (Or.inr (Or.inl ⟨A, h, v, k', rfl, rfl⟩))
      have := sat_of_cov Q σ blk f hf _ _ r (by simp [phi, hr])
      rwa [addr_phi] at this
    · have r : Rel Q σ blk (Sum.inl (vR A h v, false)) (Sum.inl (vX h, v)) :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨A, h, v, rfl, rfl⟩)))
      exact sat_of_cov Q σ blk f hf _ _ r (by simp [phi, hr])
  set T : Finset (Var d n t) := (univ : Finset Bool).image (fun k => vG As k)
    ∪ (univ : Finset (Fin t)).image (fun h => vR As h (xs h)) with hT
  have sub : univ.filter (fun u : Var d n t => isRw blk u = true ∧ f u = true) ⊆ T := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨_, h1, h2⟩ := hu
    rw [hT, mem_union, mem_image, mem_image]
    rcases u with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
    · simp [isRw] at h1
    · simp [isRw] at h1
    · simp [isRw] at h1
    · simp [isRw] at h1
    · left
      have := gA A k h2
      exact ⟨k, mem_univ _, by rw [this]⟩
    · right
      obtain ⟨e1, e2⟩ := rA A h v h2
      exact ⟨h, mem_univ _, by rw [e1, e2]⟩
  have Tc : T.card ≤ t + 2 := by
    refine (card_union_le _ _).trans ?_
    have a1 := card_image_le (s := (univ : Finset Bool)) (f := fun k => (vG As k : Var d n t))
    have a2 := card_image_le (s := (univ : Finset (Fin t)))
      (f := fun h => (vR As h (xs h) : Var d n t))
    rw [card_univ, Fintype.card_bool] at a1
    rw [card_univ, Fintype.card_fin] at a2
    omega
  refine ⟨(card_le_card sub).trans Tc, fun hc => ?_⟩
  have eqT : univ.filter (fun u : Var d n t => isRw blk u = true ∧ f u = true) = T := by
    apply eq_of_subset_of_card_le sub
    unfold count at hc
    omega
  have inT : ∀ u ∈ T, isRw blk u = true ∧ f u = true := by
    intro u hu
    rw [← eqT, mem_filter] at hu
    exact hu.2
  have gT : ∀ k, f (vG As k) = true := fun k =>
    (inT _ (mem_union_left _ (mem_image_of_mem (fun k => (vG As k : Var d n t)) (mem_univ k)))).2
  have rT' : ∀ h, isRw blk (vR (n := n) As h (xs h)) = true ∧ f (vR As h (xs h)) = true := fun h =>
    inT _ (mem_union_right _ (mem_image_of_mem (fun h => (vR As h (xs h) : Var d n t))
      (mem_univ h)))
  have rT : ∀ h, f (vR As h (xs h)) = true := fun h => (rT' h).2
  have valid : Valid blk As xs := by
    intro h hx
    have h1 := (rT' h).1
    simp only [isRw, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · rw [hx] at h1; exact Bool.noConfusion h1
    · exact h1
  refine ⟨As, xs, valid, ?_⟩
  funext u
  rcases u with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
  · change f (vA k) = decide (k ∈ As)
    rw [hAs]
    simp
  · change f (vP c) = decide (piA σ blk As xs c.1 = c.2)
    by_cases hb : busy σ blk As c
    · obtain ⟨j, h, h0, h1, h2⟩ := hb
      have hpi : piA σ blk As xs c.1 = σ As (if xs h then partner c.1 else c.1) := by
        unfold piA
        rw [Equiv.Perm.mul_apply, rho_on blk As xs c.1 j h h0 h1]
      have hne := hne_of Q σ blk hQ As j h c.1 h0 h1
      rcases h2 with h2 | h2
      · have ec : c = (c.1, σ As c.1) := Prod.ext rfl h2
        have r : Rel Q σ blk (Sum.inl (vR As h (xs h), false)) (Sum.inl (vP c, !(xs h))) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨As, h, xs h, c.1, j, h0, h1, rfl, by rw [← ec]⟩))))
        have v := sat_of_cov Q σ blk f hf _ _ r (by simp [phi, rT h])
        change f (vP c) = !(xs h) at v
        rw [v, hpi, h2]
        cases xs h
        · simp
        · simp [hne.symm]
      · have ec : c = (c.1, σ As (partner c.1)) := Prod.ext rfl h2
        have r : Rel Q σ blk (Sum.inl (vR As h (xs h), false)) (Sum.inl (vP c, xs h)) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨As, h, xs h, c.1, j, h0, h1, rfl, by rw [← ec]⟩)))))
        have v := sat_of_cov Q σ blk f hf _ _ r (by simp [phi, rT h])
        change f (vP c) = xs h at v
        rw [v, hpi, h2]
        cases xs h
        · simp [hne]
        · simp
    · have r : Rel Q σ blk (Sum.inl (vG As (!(xor (Q c) (decide (σ As c.1 = c.2)))), false))
          (Sum.inl (vP c, decide (σ As c.1 = c.2))) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨As, c, hb, rfl, rfl⟩))))))
      have v := sat_of_cov Q σ blk f hf _ _ r (by simp [phi, gT])
      change f (vP c) = decide (σ As c.1 = c.2) at v
      rw [v]
      apply decide_eq_decide.2
      unfold piA
      rw [Equiv.Perm.mul_apply]
      by_cases hi : ∃ (j : Fin (n/2)) (h : Fin t), c.1.val / 2 = j.val ∧ blk As j = some h
      · obtain ⟨j, h, h0, h1⟩ := hi
        have n1 : σ As c.1 ≠ c.2 := fun e => hb ⟨j, h, h0, h1, Or.inl e.symm⟩
        have n2 : σ As (partner c.1) ≠ c.2 := fun e => hb ⟨j, h, h0, h1, Or.inr e.symm⟩
        rw [rho_on blk As xs c.1 j h h0 h1]
        apply iff_of_false n1
        cases xs h
        · simpa using n1
        · simpa using n2
      · rw [rho_off blk As xs c.1 (fun j h e hb' => hi ⟨j, h, e, hb'⟩)]
  · change f vS = decide (Equiv.Perm.sign (σ As) = -1)
    have r : Rel Q σ blk (Sum.inl (vG As (!(decide (Equiv.Perm.sign (σ As) = -1))), false))
        (Sum.inl (vS, decide (Equiv.Perm.sign (σ As) = -1))) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨As, rfl, rfl⟩))))))
    exact sat_of_cov Q σ blk f hf _ _ r (by simp [phi, gT])
  · rfl
  · change f (vG A k) = decide (A = As)
    by_cases h : A = As
    · rw [h, gT]
      simp
    · rw [decide_eq_false h]
      exact Bool.eq_false_iff.2 (fun x => h (gA A k x))
  · change f (vR A h v) = decide (A = As ∧ xs h = v)
    by_cases hh : A = As ∧ xs h = v
    · rw [decide_eq_true hh, hh.1, ← hh.2]
      exact rT h
    · rw [decide_eq_false hh]
      exact Bool.eq_false_iff.2 (fun x => hh (rA A h v x))

include hQ in
lemma model (A : Finset (Fin d)) (x : Fin t → Bool) (hx : Valid blk A x) :
    CovR Q σ blk (Cm (val σ blk A x)) ∧ count blk (val σ blk A x) = t + 2 := by
  classical
  have hpi : ∀ (i : Fin n) (j : Fin (n/2)) (h : Fin t), i.val / 2 = j.val → blk A j = some h →
      piA σ blk A x i = σ A (if x h then partner i else i) := by
    intro i j h e hb
    unfold piA
    rw [Equiv.Perm.mul_apply, rho_on blk A x i j h e hb]
  have addr_sat : ∀ (k : Fin d) (c : Bool),
      val σ blk A x (phi (addr A k c : Vt d n t)).1 = (phi (addr A k c : Vt d n t)).2 := by
    intro k c
    rw [addr_phi]
    rfl
  constructor
  · intro y z r
    rw [mem_Cm, mem_Cm]
    rcases r with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, rfl⟩ | ⟨A', h, v, k', rfl, rfl⟩ |
      ⟨A', h, v, rfl, rfl⟩ | ⟨A', h, v, i, j, e0, e1, rfl, rfl⟩ |
      ⟨A', h, v, i, j, e0, e1, rfl, rfl⟩ | ⟨A', c, hb, rfl, rfl⟩ | ⟨A', rfl, rfl⟩
    · rw [h1, h2]
      cases h : val σ blk A x u
      · exact Or.inr rfl
      · exact Or.inl rfl
    · by_cases e : A' = A
      · subst e
        exact Or.inr (addr_sat _ _)
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · rw [e.1]
        exact Or.inr (addr_sat _ _)
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · exact Or.inr e.2
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · right
        obtain ⟨rfl, rfl⟩ := e
        change decide (piA σ blk A' x i = σ A' i) = !(x h)
        rw [hpi i j h e0 e1]
        have hne := hne_of Q σ blk hQ A' j h i e0 e1
        cases x h
        · simp
        · simp [hne.symm]
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · right
        obtain ⟨rfl, rfl⟩ := e
        change decide (piA σ blk A' x i = σ A' (partner i)) = x h
        rw [hpi i j h e0 e1]
        have hne := hne_of Q σ blk hQ A' j h i e0 e1
        cases x h
        · simp [hne]
        · simp
      · left
        exact decide_eq_false e
    · by_cases e : A' = A
      · subst e
        right
        change decide (piA σ blk A' x c.1 = c.2) = decide (σ A' c.1 = c.2)
        apply decide_eq_decide.2
        unfold piA
        rw [Equiv.Perm.mul_apply]
        by_cases hi : ∃ (j : Fin (n/2)) (h : Fin t), c.1.val / 2 = j.val ∧ blk A' j = some h
        · obtain ⟨j, h, h0, h1⟩ := hi
          have n1 : σ A' c.1 ≠ c.2 := fun e => hb ⟨j, h, h0, h1, Or.inl e.symm⟩
          have n2 : σ A' (partner c.1) ≠ c.2 := fun e => hb ⟨j, h, h0, h1, Or.inr e.symm⟩
          rw [rho_on blk A' x c.1 j h h0 h1]
          apply iff_of_false _ n1
          cases x h
          · simpa using n1
          · simpa using n2
        · rw [rho_off blk A' x c.1 (fun j h e hb' => hi ⟨j, h, e, hb'⟩)]
      · left
        exact decide_eq_false e
    · by_cases e : A' = A
      · subst e
        exact Or.inr rfl
      · left
        exact decide_eq_false e
  · have : univ.filter (fun u : Var d n t => isRw blk u = true ∧ val σ blk A x u = true)
        = (univ : Finset Bool).image (fun k => (vG A k : Var d n t))
          ∪ (univ : Finset (Fin t)).image (fun h => (vR A h (x h) : Var d n t)) := by
      ext u
      rw [mem_filter, mem_union, mem_image, mem_image]
      constructor
      · rintro ⟨_, h1, h2⟩
        rcases u with k | c | s | h | ⟨A', k⟩ | ⟨A', h, v⟩
        · simp [isRw] at h1
        · simp [isRw] at h1
        · simp [isRw] at h1
        · simp [isRw] at h1
        · left
          have : A' = A := of_decide_eq_true h2
          exact ⟨k, mem_univ _, by rw [this]⟩
        · right
          have : A' = A ∧ x h = v := of_decide_eq_true h2
          exact ⟨h, mem_univ _, by rw [this.1, this.2]⟩
      · rintro (⟨k, _, rfl⟩ | ⟨h, _, rfl⟩)
        · exact ⟨mem_univ _, rfl, decide_eq_true rfl⟩
        · refine ⟨mem_univ _, ?_, decide_eq_true ⟨rfl, rfl⟩⟩
          simp only [isRw, decide_eq_true_eq]
          cases hxh : x h
          · exact Or.inl rfl
          · exact Or.inr (hx h hxh)
    unfold count
    rw [this, card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
      card_univ, card_univ, Fintype.card_bool, Fintype.card_fin, add_comm]
    · intro h h' e
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      exact e.1
    · intro k k' e
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at e
      exact e
    · rw [disjoint_left]
      intro u h1 h2
      obtain ⟨k, _, rfl⟩ := mem_image.1 h1
      obtain ⟨h, _, e⟩ := mem_image.1 h2
      simp at e

include hQ in
lemma min_cover (C : Finset (Vt d n t)) :
    (CovR Q σ blk C ∧ ∀ B, CovR Q σ blk B → C.sum (wt blk) ≤ B.sum (wt blk)) ↔
      ∃ A x, Valid blk A x ∧ C = Cm (val σ blk A x) := by
  classical
  have lower : ∀ B : Finset (Vt d n t), CovR Q σ blk B →
      Mb d n t + Rc blk ≤ B.sum (wt blk) + (t+2) ∧
      (B.sum (wt blk) + (t+2) = Mb d n t + Rc blk →
        ∃ A x, Valid blk A x ∧ B = Cm (val σ blk A x)) := by
    intro B hB
    set f : Var d n t → Bool := fun u => decide (∀ z : Vt d n t, phi z = (u, true) → z ∈ B) with hf
    have sub : Cm f ⊆ B := by
      intro z hz
      rw [mem_Cm] at hz
      cases hb : (phi z).2
      · rw [hb] at hz
        have : ¬ ∀ y : Vt d n t, phi y = ((phi z).1, true) → y ∈ B := of_decide_eq_false hz
        rw [not_forall] at this
        obtain ⟨y, hy⟩ := this
        rw [Classical.not_imp] at hy
        have r : Rel Q σ blk y z :=
          Or.inl ⟨(phi z).1, hy.1, Prod.ext rfl hb⟩
        exact (hB y z r).resolve_left hy.2
      · rw [hb] at hz
        have : ∀ y : Vt d n t, phi y = ((phi z).1, true) → y ∈ B := of_decide_eq_true hz
        exact this z (Prod.ext rfl hb)
    have hs := sum_Cm blk f
    have hRc : Rc blk < Wb d n t := by
      unfold Rc Wb
      have := card_le_univ (univ.filter (fun u : Var d n t => isRw blk u = true))
      omega
    have hcR : count blk f ≤ Rc blk := by
      unfold count Rc
      apply card_le_card
      intro u hu
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    by_cases heq : B = Cm f
    · have hcov : CovR Q σ blk (Cm f) := heq ▸ hB
      have ca := count_analysis Q σ blk hQ f hcov
      rw [← heq] at hs
      refine ⟨by have := ca.1; omega, fun h => ?_⟩
      obtain ⟨A, x, v, e⟩ := ca.2 (by omega)
      exact ⟨A, x, v, by rw [← e]; exact heq⟩
    · have : ¬ B ⊆ Cm f := fun h => heq (Subset.antisymm h sub)
      obtain ⟨z, hzB, hz⟩ := not_subset.1 this
      have hz1 : Wb d n t ≤ wt blk z := by
        unfold wt
        split <;> omega
      have hz2 : wt blk z + (Cm f).sum (wt blk) ≤ B.sum (wt blk) := by
        rw [← sum_insert hz]
        exact sum_le_sum_of_subset (insert_subset hzB sub)
      constructor
      · omega
      · intro h
        omega
  have attain : ∀ A x, Valid blk A x → CovR Q σ blk (Cm (val σ blk A x)) ∧
      (Cm (val σ blk A x)).sum (wt blk) + (t+2) = Mb d n t + Rc blk := by
    intro A x v
    have m := model Q σ blk hQ A x v
    refine ⟨m.1, ?_⟩
    rw [← m.2]
    exact sum_Cm _ _
  constructor
  · rintro ⟨hC, hmin⟩
    have a1 := attain ∅ (fun _ => false) (fun h e => Bool.noConfusion e)
    have l := lower C hC
    have := hmin _ a1.1
    exact l.2 (by have := l.1; have := a1.2; omega)
  · rintro ⟨A, x, v, rfl⟩
    have a1 := attain A x v
    refine ⟨a1.1, fun B hB => ?_⟩
    have := (lower B hB).1
    have := a1.2
    omega

lemma Rel_ne (x y : Vt d n t) (h : Rel Q σ blk x y) : x ≠ y := by
  have key : (phi x).1 = (phi y).1 → (phi x).2 = (phi y).2 → (∀ u, phi x = (u, true) →
      phi y = (u, false) → False) := by
    intro _ h2 u hx hy
    rw [hx, hy] at h2
    exact Bool.noConfusion h2
  intro e
  subst e
  rcases h with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, e⟩ | ⟨A', h, v, k', rfl, e⟩ |
    ⟨A', h, v, rfl, e⟩ | ⟨A', h, v, i, j, _, _, rfl, e⟩ | ⟨A', h, v, i, j, _, _, rfl, e⟩ |
    ⟨A', c, hb, rfl, e⟩ | ⟨A', rfl, e⟩
  · exact key rfl rfl u h1 h2
  · have := congrArg (fun z => (phi z).1) e
    simp only [addr_phi] at this
    simp [phi] at this
  · have := congrArg (fun z => (phi z).1) e
    simp only [addr_phi] at this
    simp [phi] at this
  · simp at e
  · simp at e
  · simp at e
  · simp at e
  · simp at e

include hQ in
lemma Rel_bip (x y : Vt d n t) (h : Rel Q σ blk x y) (hx : isD x = false) (hy : isD y = false) :
    colr Q x ≠ colr Q y := by
  have addr_col : ∀ (A : Finset (Fin d)) (k : Fin d) (c : Bool),
      isD (addr A k c : Vt d n t) = false → colr Q (addr A k c : Vt d n t) = c := by
    intro A k c h
    unfold addr copy at h ⊢
    by_cases hk : k ∈ A
    · simp [hk, isD] at h
    · cases c <;> simp [hk, colr]
  rcases h with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, rfl⟩ | ⟨A', h, v, k', rfl, rfl⟩ |
    ⟨A', h, v, rfl, rfl⟩ | ⟨A', h, v, i, j, e0, e1, rfl, rfl⟩ |
    ⟨A', h, v, i, j, e0, e1, rfl, rfl⟩ | ⟨A', c, hb, rfl, rfl⟩ | ⟨A', rfl, rfl⟩
  · rcases x with ⟨u1, b1⟩ | k1
    swap
    · simp [phi] at h1
    simp only [phi, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases y with ⟨u2, b2⟩ | k2
    · simp only [phi, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases u2 with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
      · simp [isD] at hx
      · simp [colr]
      · simp [colr]
      · simp [colr]
      · simp [colr]
      · simp [colr]
    · simp only [phi, Prod.mk.injEq] at h2
      rw [← h2.1] at hx
      simp [isD] at hx
  · rw [addr_col _ _ _ hy]
    simp [colr]
  · rw [addr_col _ _ _ hy]
    simp [colr]
  · simp [colr]
  · simp [colr, (hQ A' j h i e0 e1).1]
  · simp [colr, (hQ A' j h i e0 e1).2]
  · simp only [colr]
    cases Q c <;> cases decide (σ A' c.1 = c.2) <;> decide
  · simp only [colr]
    cases decide (Equiv.Perm.sign (σ A') = -1) <;> decide

include hQ in
lemma piA_inj (A : Finset (Fin d)) (x y : Fin t → Bool) (hx : Valid blk A x)
    (hy : Valid blk A y) (e : piA σ blk A x = piA σ blk A y) : x = y := by
  have e' : rho blk A x = rho blk A y := mul_left_cancel e
  have key : ∀ h, act blk A h → x h = y h := by
    intro h ⟨j, hj⟩
    have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π (r0 j)) e'
    rw [rho_on blk A x (r0 j) j h (r0_half j) hj,
      rho_on blk A y (r0 j) j h (r0_half j) hj, partner_r0] at h1
    revert h1
    cases x h <;> cases y h <;> simp [r0_ne_r1, (r0_ne_r1 j).symm]
  funext h
  cases hxh : x h
  · cases hyh : y h
    · rfl
    · have := key h (hy h hyh)
      rw [hxh, hyh] at this
      exact this
  · have := key h (hx h hxh)
    rw [← this, hxh]

end Host

open Classical in
lemma host (d n t : ℕ) (Q : Fin n × Fin n → Bool) (σ : Finset (Fin d) → Equiv.Perm (Fin n))
    (blk : Finset (Fin d) → Fin (n/2) → Option (Fin t))
    (hQ : ∀ A (j : Fin (n/2)) (h : Fin t) (i : Fin n), i.val / 2 = j.val →
      blk A j = some h → Q (i, σ A i) = true ∧ Q (i, σ A (partner i)) = false)
    (hsign : ∀ A x, Equiv.Perm.sign (rho blk A x) = 1) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Option (Fin n × Fin n) → Fin N) (D S : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, sel G w ∅ ∅ C → ∃ π, rd p C π) ∧
      Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ π C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → rd p C π → rd p B π → C ∩ D = B ∩ D → C = B) ∧
      (∀ C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → C ∩ D = B ∩ D →
        ∃ A x y, (∀ π, rd p C π → π = piA σ blk A x) ∧ (∀ π, rd p B π → π = piA σ blk A y)) ∧
      ∀ (π : Equiv.Perm (Fin n)),
        (D.powerset.filter (fun Z => ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)).card
          = (univ.filter (fun A : Finset (Fin d) =>
              ∃ x, Valid blk A x ∧ piA σ blk A x = π)).card := by
  set N := Fintype.card (Vt d n t) with hN
  set e : Vt d n t ≃ Fin N := Fintype.equivFin (Vt d n t) with he
  set G : Finset (Fin N × Fin N) := univ.filter (fun xy => xy.1 < xy.2 ∧
    (Rel Q σ blk (e.symm xy.1) (e.symm xy.2) ∨ Rel Q σ blk (e.symm xy.2) (e.symm xy.1))) with hG
  set w : Fin N → ℕ := fun v => wt blk (e.symm v) with hw
  set p : Option (Fin n × Fin n) → Fin N := fun z =>
    z.elim (e (Sum.inl (vS, true))) (fun c => e (Sum.inl (vP c, true))) with hp
  set D : Finset (Fin N) := univ.image (fun k : Fin d => e (Sum.inl (vA k, true))) with hD
  set S : Finset (Fin N) := univ.filter (fun v => colr Q (e.symm v) = true) with hS
  have memD : ∀ v, v ∈ D ↔ isD (e.symm v) = true := by
    intro v
    rw [hD, mem_image]
    constructor
    · rintro ⟨k, _, rfl⟩
      simp [isD]
    · intro h
      have : ∃ k : Fin d, e.symm v = Sum.inl (vA k, true) := by
        generalize e.symm v = z at h ⊢
        rcases z with ⟨u, b⟩ | k
        · rcases u with k | u
          · simp only [isD] at h
            exact ⟨k, by rw [h]⟩
          · simp [isD] at h
        · simp [isD] at h
      obtain ⟨k, hk⟩ := this
      exact ⟨k, mem_univ _, by rw [← hk, e.apply_symm_apply]⟩
  set up : Finset (Vt d n t) → Finset (Fin N) := fun C => C.map e.toEmbedding with hup
  have mem_up : ∀ C v, v ∈ up C ↔ e.symm v ∈ C := by
    intro C v
    rw [hup]
    exact mem_map_equiv
  have mem_up' : ∀ C z, e z ∈ up C ↔ z ∈ C := by
    intro C z
    rw [mem_up, e.symm_apply_apply]
  have up_down : ∀ C : Finset (Fin N), up (C.map e.symm.toEmbedding) = C := by
    intro C
    ext v
    rw [mem_up, mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
  have sum_up : ∀ C, (up C).sum w = C.sum (wt blk) := by
    intro C
    rw [hup]
    simp only [sum_map, Equiv.toEmbedding_apply, hw, e.symm_apply_apply]
  have cov_up : ∀ C, cov G (up C) ↔ CovR Q σ blk C := by
    intro C
    constructor
    · intro h x y r
      have hne : e x ≠ e y := fun h' => Rel_ne Q σ blk x y r (e.injective h')
      rcases lt_or_gt_of_ne hne with lt | gt
      · have : (e x, e y) ∈ G := by
          rw [hG, mem_filter]
          exact ⟨mem_univ _, lt, Or.inl (by simpa using r)⟩
        have := h _ this
        simpa only [mem_up'] using this
      · have : (e y, e x) ∈ G := by
          rw [hG, mem_filter]
          exact ⟨mem_univ _, gt, Or.inr (by simpa using r)⟩
        have := h _ this
        simp only [mem_up'] at this
        exact this.symm
    · intro h ed hed
      rw [hG, mem_filter] at hed
      rw [mem_up, mem_up]
      rcases hed.2.2 with r | r
      · exact h _ _ r
      · exact (h _ _ r).symm
  have sel_iff : ∀ C : Finset (Fin N), sel G w ∅ ∅ C ↔
      ∃ A x, Valid blk A x ∧ C = up (Cm (val σ blk A x)) := by
    intro C
    have key : sel G w ∅ ∅ C ↔ (CovR Q σ blk (C.map e.symm.toEmbedding) ∧
        ∀ B, CovR Q σ blk B → (C.map e.symm.toEmbedding).sum (wt blk) ≤ B.sum (wt blk)) := by
      have h1 : C.sum w = (C.map e.symm.toEmbedding).sum (wt blk) := by
        rw [← sum_up, up_down]
      have h2 : cov G C ↔ CovR Q σ blk (C.map e.symm.toEmbedding) := by
        rw [← cov_up, up_down]
      unfold sel
      constructor
      · rintro ⟨c, m, _, _⟩
        refine ⟨h2.1 c, fun B hB => ?_⟩
        rw [← h1, ← sum_up B]
        exact m _ ((cov_up B).2 hB)
      · rintro ⟨c, m⟩
        refine ⟨h2.2 c, fun B hB => ?_, empty_subset _, disjoint_empty_left _⟩
        have hB' : cov G (up (B.map e.symm.toEmbedding)) := by rwa [up_down]
        have := m _ ((cov_up _).1 hB')
        rw [← h1, ← sum_up (B.map e.symm.toEmbedding), up_down] at this
        exact this
    rw [key, min_cover Q σ blk hQ]
    constructor
    · rintro ⟨A, x, v, h⟩
      exact ⟨A, x, v, by rw [← h, up_down]⟩
    · rintro ⟨A, x, v, h⟩
      refine ⟨A, x, v, ?_⟩
      ext z
      rw [mem_map_equiv, Equiv.symm_symm, h, mem_up']
  have port : ∀ A x c, p (some c) ∈ up (Cm (val σ blk A x)) ↔ piA σ blk A x c.1 = c.2 := by
    intro A x c
    change e (Sum.inl (vP c, true)) ∈ up _ ↔ _
    rw [mem_up', mem_Cm]
    change decide (piA σ blk A x c.1 = c.2) = true ↔ _
    exact decide_eq_true_iff
  have sgn : ∀ A x, Equiv.Perm.sign (piA σ blk A x) = Equiv.Perm.sign (σ A) := by
    intro A x
    unfold piA
    rw [Equiv.Perm.sign_mul, hsign, mul_one]
  have sport : ∀ A x, p none ∈ up (Cm (val σ blk A x)) ↔
      Equiv.Perm.sign (piA σ blk A x) = -1 := by
    intro A x
    change e (Sum.inl (vS, true)) ∈ up _ ↔ _
    rw [mem_up', mem_Cm, sgn]
    change decide (Equiv.Perm.sign (σ A) = -1) = true ↔ _
    exact decide_eq_true_iff
  have reads : ∀ A x π, rd p (up (Cm (val σ blk A x))) π ↔ piA σ blk A x = π := by
    intro A x π
    constructor
    · intro h
      apply Equiv.ext
      intro i
      exact (port A x (i, π i)).1 ((h.1 i (π i)).2 rfl)
    · rintro rfl
      exact ⟨fun i j => port A x (i, j), sport A x⟩
  set tr : Finset (Fin d) → Finset (Fin N) :=
    fun A => A.image (fun k => e (Sum.inl (vA k, true))) with htr
  have trace : ∀ A x, up (Cm (val σ blk A x)) ∩ D = tr A := by
    intro A x
    have m : ∀ k, e (Sum.inl (vA k, true)) ∈ up (Cm (val σ blk A x)) ↔ k ∈ A := by
      intro k
      rw [mem_up', mem_Cm]
      change decide (k ∈ A) = true ↔ _
      exact decide_eq_true_iff
    ext v
    simp only [mem_inter, htr, hD, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, (m k).1 h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(m k).2 hk, k, rfl⟩
  have vinj : Function.Injective (fun k : Fin d => e (Sum.inl (vA k, true))) := by
    intro k k' h
    have := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at this
    exact this
  have trinj : Function.Injective tr := image_injective vinj
  refine ⟨N, G, w, p, D, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact card_image_le.trans (by simp)
  · intro ed hed h1 h2
    rw [memD, Bool.not_eq_true] at h1 h2
    rw [hG, mem_filter] at hed
    have : colr Q (e.symm ed.1) ≠ colr Q (e.symm ed.2) := by
      rcases hed.2.2 with r | r
      · exact Rel_bip Q σ blk hQ _ _ r h1 h2
      · exact (Rel_bip Q σ blk hQ _ _ r h2 h1).symm
    simp only [hS, mem_filter, mem_univ, true_and]
    revert this
    cases colr Q (e.symm ed.1) <;> cases colr Q (e.symm ed.2) <;> simp
  · intro C hC
    obtain ⟨A, x, _, rfl⟩ := (sel_iff C).1 hC
    exact ⟨_, (reads A x _).2 rfl⟩
  · intro y z h
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some c =>
        have := e.injective h
        simp at this
    | some c =>
      cases z with
      | none =>
        have := e.injective h
        simp at this
      | some c' =>
        have := e.injective h
        simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, and_true] at this
        rw [this]
  · intro z
    rw [memD]
    cases z with
    | none =>
      change ¬ isD (e.symm (e (Sum.inl (vS, true)))) = true
      simp [isD]
    | some c =>
      change ¬ isD (e.symm (e (Sum.inl (vP c, true)))) = true
      simp [isD]
  · intro v
    have : 0 < Wb d n t := by unfold Wb; omega
    simp only [hw, wt]
    split <;> omega
  · intro ed hed
    rw [hG, mem_filter] at hed
    exact hed.2.1
  · intro π C B hC hB rC rB htrace
    obtain ⟨A, x, vx, rfl⟩ := (sel_iff C).1 hC
    obtain ⟨A', x', vx', rfl⟩ := (sel_iff B).1 hB
    rw [trace, trace] at htrace
    have hA := trinj htrace
    subst hA
    rw [reads] at rC rB
    have h := rC.trans rB.symm
    rw [piA_inj Q σ blk hQ A x x' vx vx' h]
  · intro C B hC hB htrace
    obtain ⟨A, x, vx, rfl⟩ := (sel_iff C).1 hC
    obtain ⟨A', x', vx', rfl⟩ := (sel_iff B).1 hB
    rw [trace, trace] at htrace
    have hA := trinj htrace
    subst hA
    exact ⟨A, x, x', fun π h => ((reads A x π).1 h).symm,
      fun π h => ((reads A x' π).1 h).symm⟩
  · intro π
    have : D.powerset.filter (fun Z => ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)
        = (univ.filter (fun A : Finset (Fin d) =>
            ∃ x, Valid blk A x ∧ piA σ blk A x = π)).image tr := by
      ext Z
      rw [mem_filter, mem_image, mem_powerset]
      constructor
      · rintro ⟨_, C, hC, hZ, hr⟩
        obtain ⟨A, x, vx, rfl⟩ := (sel_iff C).1 hC
        refine ⟨A, mem_filter.2 ⟨mem_univ _, x, vx, (reads A x π).1 hr⟩, ?_⟩
        rw [← hZ, trace]
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨_, x, vx, hx⟩ := mem_filter.1 hA
        refine ⟨?_, _, (sel_iff _).2 ⟨A, x, vx, rfl⟩, trace A x, (reads A x π).2 hx⟩
        rw [← trace A x]
        exact inter_subset_right
    rw [this, card_image_of_injective _ trinj]

/-! The permutation sum -/

noncomputable def rr : ℝ := Real.sqrt 2 / 2

lemma rr_sq : rr^2 = 1/2 := by
  unfold rr
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma rr_pos : 0 < rr := by
  unfold rr
  have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith

lemma rr_le : rr ≤ 3/4 := by
  have h := rr_sq
  nlinarith [rr_pos]

lemma rr_ge : 1/2 ≤ rr := by
  have h := rr_sq
  nlinarith [rr_pos]

lemma step_ineq (j m : ℝ) (hj : 1 ≤ j) (hm : 2*j ≤ m) :
    (1+rr)/2 * (j/(j+1)) ≤ 1 - (1-rr) * (m/(2*(m-1))) := by
  have h1 : m/(2*(m-1)) ≤ j/(2*j-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (1+rr)/2 * (j/(j+1)) ≤ 1 - (1-rr) * (j/(2*j-1)) := by
    have a : (0:ℝ) < j+1 := by linarith
    have b : (0:ℝ) < 2*j-1 := by linarith
    have e : 1 - (1-rr) * (j/(2*j-1)) = (2*j-1 - (1-rr)*j)/(2*j-1) := by
      rw [eq_div_iff b.ne', sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ b.ne']
    rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos two_pos a) b]
    have r1 := rr_ge
    have r2 := rr_le
    nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 hj),
      mul_nonneg (mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 hj)) (sub_nonneg.2 hj)]
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 - rr by linarith [rr_le])
  linarith

lemma pair_count {α : Type*} [DecidableEq α] (R : Finset α) (f : α → Bool)
    (P : α × α → Prop) [DecidablePred P] (hP : ∀ x y, P (x,y) → f x ≠ f y) :
    2 * ((R.offDiag.filter P).card : ℝ) ≤ (R.card : ℝ)^2 := by
  set A := R.filter (fun x => f x = true) with hA
  set B := R.filter (fun x => ¬ f x = true) with hB
  have hsub : R.offDiag.filter P ⊆ A ×ˢ B ∪ B ×ˢ A := by
    intro z hz
    rw [mem_filter, mem_offDiag] at hz
    obtain ⟨⟨h1, h2, _⟩, h4⟩ := hz
    have := hP z.1 z.2 h4
    rw [mem_union, mem_product, mem_product, hA, hB]
    simp only [mem_filter]
    cases hx : f z.1 <;> cases hy : f z.2
    · rw [hx, hy] at this; exact absurd rfl this
    · exact Or.inr ⟨⟨h1, by simp⟩, h2, rfl⟩
    · exact Or.inl ⟨⟨h1, rfl⟩, h2, by simp⟩
    · rw [hx, hy] at this; exact absurd rfl this
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_product] at h1
  have h2 : A.card + B.card = R.card := card_filter_add_card_filter_not _
  have h3 : ((R.offDiag.filter P).card : ℝ) ≤ (A.card:ℝ) * B.card + (B.card:ℝ) * A.card := by
    exact_mod_cast h1
  have h4 : (R.card : ℝ) = A.card + B.card := by exact_mod_cast h2.symm
  rw [h4]
  nlinarith [sq_nonneg ((A.card:ℝ) - B.card)]

lemma move_rows {n : ℕ} (a b x y : Fin n) (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ ρ : Equiv.Perm (Fin n), ρ a = x ∧ ρ b = y ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ x → i ≠ y → ρ i = i := by
  set y' := Equiv.swap a x y with hy'
  have hy'a : y' ≠ a := by
    intro h
    apply hxy
    have := congrArg (Equiv.swap a x) h
    rw [hy', Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact this.symm
  refine ⟨Equiv.swap a x * Equiv.swap b y', ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hy'a.symm, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hy', Equiv.swap_apply_self]
  · intro i ha hb hx hy
    have hiy' : i ≠ y' := by
      intro h
      have := congrArg (Equiv.swap a x) h
      rw [hy', Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne ha hx] at this
      exact hy this
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb hiy',
      Equiv.swap_apply_of_ne_of_ne ha hx]

lemma perm_sum (n : ℕ) (c : Fin (n/2) → Fin n → Fin n → Prop) [∀ j a b, Decidable (c j a b)]
    (f : Fin (n/2) → Fin n → Bool) (hc : ∀ j a b, c j a b → f j a ≠ f j b) :
    (n.factorial : ℝ) * ((1+rr)/2)^(n/2) / ((n/2 : ℕ) + 1 : ℝ) ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin (n/2), (if c j (σ (r0 j)) (σ (r1 j)) then rr else 1) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n/2 := ⟨_, rfl⟩
  rw [← show ((q:ℕ):ℝ) = ((n/2 : ℕ) : ℝ) by rw [hq]]
  rw [show ((1+rr)/2)^(n/2) = ((1+rr)/2)^q by rw [hq]]
  set F : ℕ → Equiv.Perm (Fin n) → ℝ := fun k σ =>
    ∏ j : Fin (n/2), (if j.val < k then (if c j (σ (r0 j)) (σ (r1 j)) then rr else 1) else 1) with hF
  have hr0 := rr_pos
  have hr1 := rr_le
  have Fpos : ∀ k σ, 0 ≤ F k σ := by
    intro k σ
    apply prod_nonneg
    intro j _
    split_ifs <;> linarith
  have main : ∀ k, k ≤ q →
      (n.factorial : ℝ) * ((1+rr)/2)^k * (((q - k : ℕ) : ℝ) + 1) / ((q:ℝ)+1) ≤ ∑ σ, F k σ := by
    intro k
    induction k with
    | zero =>
      intro _
      have : ∀ σ, F 0 σ = 1 := by
        intro σ
        simp [hF]
      simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_one, pow_zero, Nat.sub_zero]
      rw [mul_div_assoc, div_self (by positivity), mul_one]
    | succ k ih =>
      intro hk
      have hkq : k < n/2 := by omega
      have IH := ih (by omega)
      set J : Fin (n/2) := ⟨k, hkq⟩ with hJ
      set R : Finset (Fin n) := univ.filter (fun i => 2*k ≤ i.val) with hR
      have Rcard : R.card = n - 2*k := by
        have : R.card + (univ.filter (fun i : Fin n => ¬ 2*k ≤ i.val)).card = n := by
          rw [hR, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
        have h2 : (univ.filter (fun i : Fin n => ¬ 2*k ≤ i.val)).card = 2*k := by
          have : (univ.filter (fun i : Fin n => ¬ 2*k ≤ i.val)).map Fin.valEmbedding
              = range (2*k) := by
            ext v
            simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hv
              exact ⟨⟨v, by omega⟩, by simp only []; omega, rfl⟩
          have := congrArg card this
          rwa [card_map, card_range] at this
        omega
      set m := n - 2*k with hm
      set T := ∑ σ, F (k+1) σ with hT
      have Fsucc : ∀ σ, F (k+1) σ = F k σ * (if c J (σ (r0 J)) (σ (r1 J)) then rr else 1) := by
        intro σ
        have e : (if c J (σ (r0 J)) (σ (r1 J)) then rr else 1)
            = ∏ j : Fin (n/2), (if j = J then (if c j (σ (r0 j)) (σ (r1 j)) then rr else 1)
                else 1) := by
          rw [prod_ite_eq' univ J, if_pos (mem_univ _)]
        rw [e]
        simp only [hF]
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        by_cases h1 : j.val < k
        · have h2 : j ≠ J := by
            intro h; rw [h] at h1; exact lt_irrefl k h1
          rw [if_pos (by omega : j.val < k+1), if_pos h1, if_neg h2, mul_one]
        · by_cases h2 : j = J
          · have h3 : j.val = k := by rw [h2]
            rw [if_pos (by omega : j.val < k+1), if_neg h1, if_pos h2, one_mul]
          · have h3 : j.val ≠ k := fun h => h2 (Fin.ext h)
            rw [if_neg (by omega : ¬ j.val < k+1), if_neg h1, if_neg h2, one_mul]
      have shift : ∀ z ∈ R.offDiag,
          ∑ σ, F k σ * (if c J (σ z.1) (σ z.2) then rr else 1) = T := by
        intro z hz
        rw [mem_offDiag] at hz
        obtain ⟨h1, h2, h3⟩ := hz
        rw [hR, mem_filter] at h1 h2
        obtain ⟨ρ, ρa, ρb, ρo⟩ := move_rows (r0 J) (r1 J) z.1 z.2 (r0_ne_r1 J) h3
        have low : ∀ i : Fin n, i.val < 2*k → ρ i = i := by
          intro i hi
          have v0 : (r0 J).val = 2*k := rfl
          have v1 : (r1 J).val = 2*k+1 := rfl
          have b1 := h1.2
          have b2 := h2.2
          apply ρo
          · intro h; rw [h] at hi; omega
          · intro h; rw [h] at hi; omega
          · intro h; rw [h] at hi; omega
          · intro h; rw [h] at hi; omega
        rw [hT]
        refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ (fun σ => ?_)
        simp only [Equiv.coe_mulRight]
        have key : F k (σ * ρ) = F k σ := by
          simp only [hF]
          apply prod_congr rfl
          intro j _
          by_cases hj : j.val < k
          · have a : (r0 j).val < 2*k := by
              change 2*j.val < 2*k; omega
            have b : (r1 j).val < 2*k := by
              change 2*j.val+1 < 2*k; omega
            simp only [Equiv.Perm.mul_apply, low _ a, low _ b]
          · simp only [if_neg hj]
        rw [Fsucc, key, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ρa, ρb]
      have total : (R.offDiag.card : ℝ) * T
          = ∑ σ, F k σ * ∑ z ∈ R.offDiag, (if c J (σ z.1) (σ z.2) then rr else 1) := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl shift, sum_comm]
        simp only [mul_sum]
      have off : (R.offDiag.card : ℝ) = (m:ℝ) * ((m:ℝ)-1) := by
        have h1 : R.offDiag.card = m*m - m := by rw [offDiag_card, Rcard]
        have h2 : m ≤ m*m := Nat.le_mul_self m
        rw [h1, Nat.cast_sub h2]
        push_cast
        ring
      have inner : ∀ σ : Equiv.Perm (Fin n),
          (m:ℝ) * ((m:ℝ)-1) - (1-rr) * ((m:ℝ)^2/2)
            ≤ ∑ z ∈ R.offDiag, (if c J (σ z.1) (σ z.2) then rr else 1) := by
        intro σ
        have e : ∑ z ∈ R.offDiag, (if c J (σ z.1) (σ z.2) then rr else 1)
            = (R.offDiag.card : ℝ)
              - (1-rr) * ((R.offDiag.filter (fun z => c J (σ z.1) (σ z.2))).card : ℝ) := by
          have : ∀ z : Fin n × Fin n, (if c J (σ z.1) (σ z.2) then rr else 1)
              = 1 - (1-rr) * (if c J (σ z.1) (σ z.2) then (1:ℝ) else 0) := by
            intro z; split_ifs <;> ring
          simp only [this]
          rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
        have pc := pair_count R (fun x => f J (σ x)) (fun z => c J (σ z.1) (σ z.2))
          (fun x y h => hc J _ _ h)
        rw [Rcard] at pc
        rw [e, off]
        have := mul_le_mul_of_nonneg_left
          (show ((R.offDiag.filter (fun z => c J (σ z.1) (σ z.2))).card : ℝ) ≤ (m:ℝ)^2/2 by
            linarith) (show (0:ℝ) ≤ 1-rr by linarith)
        linarith
      have hm2 : 2 * (q-k) ≤ m := by omega
      have hj1 : 1 ≤ q - k := by omega
      have jR : (1:ℝ) ≤ ((q-k : ℕ) : ℝ) := by exact_mod_cast hj1
      have mR : 2 * ((q-k : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast hm2
      set jj : ℝ := ((q-k : ℕ) : ℝ) with hjj
      have SI := step_ineq jj m jR mR
      have m1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
      have m0 : (0:ℝ) < (m:ℝ) := by linarith
      have ge : (m:ℝ) * ((m:ℝ)-1) * (∑ σ, F k σ * (1 - (1-rr) * ((m:ℝ)/(2*((m:ℝ)-1)))))
          ≤ (m:ℝ) * ((m:ℝ)-1) * T := by
        rw [← off, total, off, mul_sum]
        apply sum_le_sum
        intro σ _
        have e : (m:ℝ) * ((m:ℝ)-1) * (F k σ * (1 - (1-rr) * ((m:ℝ)/(2*((m:ℝ)-1)))))
            = F k σ * ((m:ℝ) * ((m:ℝ)-1) - (1-rr) * ((m:ℝ)^2/2)) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (inner σ) (Fpos k σ)
      have ge2 := le_of_mul_le_mul_left ge (mul_pos m0 m1)
      rw [← sum_mul] at ge2
      have S0 : 0 ≤ ∑ σ, F k σ := sum_nonneg (fun σ _ => Fpos k σ)
      have s1 := mul_le_mul_of_nonneg_left SI S0
      have c0 : (0:ℝ) ≤ (1+rr)/2 * (jj/(jj+1)) := by
        have : (0:ℝ) ≤ jj := by linarith
        have : (0:ℝ) ≤ (1+rr)/2 := by linarith
        positivity
      have s2 := mul_le_mul_of_nonneg_right IH c0
      have jsucc : ((q - (k+1) : ℕ) : ℝ) + 1 = jj := by
        rw [hjj]
        have : q - (k+1) + 1 = q - k := by omega
        exact_mod_cast this
      rw [jsucc]
      refine le_trans (le_of_eq ?_) (s2.trans (s1.trans ge2))
      have : jj + 1 ≠ 0 := by positivity
      have : (q:ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
  have := main q le_rfl
  rw [Nat.sub_self, Nat.cast_zero, zero_add, mul_one] at this
  refine this.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro σ _
  simp only [hF]
  apply prod_congr rfl
  intro j _
  rw [if_pos (by have := j.isLt; omega : j.val < q)]

/-! The lower bound -/

def cpt {n N : ℕ} (p : Option (Fin n × Fin n) → Fin N) (S : Finset (Fin N)) (j : Fin (n/2))
    (a b : Fin n) : Prop :=
  (p (some (r0 j, a)) ∈ S ↔ p (some (r1 j, b)) ∈ S) ∧
  (p (some (r0 j, b)) ∈ S ↔ p (some (r1 j, a)) ∈ S) ∧
  ¬ (p (some (r0 j, a)) ∈ S ↔ p (some (r0 j, b)) ∈ S)

open Classical in
noncomputable def Kc {n N : ℕ} (p : Option (Fin n × Fin n) → Fin N) (S : Finset (Fin N))
    (σ : Equiv.Perm (Fin n)) : Finset (Fin (n/2)) :=
  univ.filter (fun j => cpt p S j (σ (r0 j)) (σ (r1 j)))

lemma two_perm {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (h : ∀ (j : Fin (n/2)) (col : Fin n),
      (σ (r0 j) = col ∨ σ (r1 j) = col) ↔ (τ (r0 j) = col ∨ τ (r1 j) = col)) :
    (∀ j : Fin (n/2), (σ (r0 j) = τ (r0 j) ∧ σ (r1 j) = τ (r1 j)) ∨
      (σ (r0 j) = τ (r1 j) ∧ σ (r1 j) = τ (r0 j))) ∧
    (∀ i : Fin n, ¬ i.val / 2 < n/2 → σ i = τ i) := by
  constructor
  · intro j
    have h0 := (h j (σ (r0 j))).1 (Or.inl rfl)
    have h1 := (h j (σ (r1 j))).1 (Or.inr rfl)
    have ne : σ (r0 j) ≠ σ (r1 j) := fun e => r0_ne_r1 j (σ.injective e)
    rcases h0 with a | a <;> rcases h1 with b | b
    · exact absurd (a.symm.trans b) ne
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨a.symm, b.symm⟩
    · exact absurd (a.symm.trans b) ne
  · intro i hi
    obtain ⟨k, hk⟩ := τ.surjective (σ i)
    by_cases hk2 : k.val / 2 < n/2
    · set j : Fin (n/2) := ⟨k.val/2, hk2⟩ with hj
      have hmem : τ (r0 j) = σ i ∨ τ (r1 j) = σ i := by
        rcases row_cases k j rfl with r | r
        · exact Or.inl (r ▸ hk)
        · exact Or.inr (r ▸ hk)
      rcases (h j (σ i)).2 hmem with a | a
      · have := σ.injective a
        exact absurd (by rw [← this, r0_half]; exact j.isLt) hi
      · have := σ.injective a
        exact absurd (by rw [← this, r1_half]; exact j.isLt) hi
    · have e : k = i := by
        have a := k.isLt
        have b := i.isLt
        apply Fin.ext; omega
      rw [← hk, e]

open Classical in
lemma fib_bound {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Option (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread : ∀ C, sel G w I O C → ∃ σ, rd p C σ)
    (Z : Finset (Fin N)) (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ σ, σ ∈ F ↔ ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)
    (hused : ∀ σ ∈ F, ∀ τ ∈ F, ∀ (j : Fin (n/2)) (col : Fin n),
      (σ (r0 j) = col ∨ σ (r1 j) = col) ↔ (τ (r0 j) = col ∨ τ (r1 j) = col))
    (hne : F.Nonempty) :
    ∃ g : ℕ, F.card ≤ 2^((g+1)/2) ∧ ∀ σ ∈ F, (Kc p S σ).card = g := by
  have hch : ∀ σ : F, ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ.1 := fun σ => (hF σ.1).1 σ.2
  choose C hCsel hCD hCrd using hch
  set Fam := (univ : Finset F).image C with hFam
  have hFamne : Fam.Nonempty := by
    obtain ⟨σ, hσ⟩ := hne
    exact ⟨C ⟨σ, hσ⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hFamok : ∀ X ∈ Fam, sel G w I O X ∧ X ∩ D = Z := by
    intro X hX
    obtain ⟨σ, _, rfl⟩ := mem_image.1 hX
    exact ⟨hCsel σ, hCD σ⟩
  obtain ⟨B0, hB0, hB0D, hdom0⟩ := exists_bottom G w D I O S hbip Z Fam hFamne hFamok
  have hbipc : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ Sᶜ ↔ e.2 ∉ Sᶜ) := by
    intro e he h1 h2
    have := hbip e he h1 h2
    simp only [mem_compl]
    tauto
  obtain ⟨B1, hB1, hB1D, hdom1⟩ := exists_bottom G w D I O Sᶜ hbipc Z Fam hFamne hFamok
  obtain ⟨σ0, h0⟩ := hread B0 hB0
  obtain ⟨σ1, h1⟩ := hread B1 hB1
  have m0 : σ0 ∈ F := (hF _).2 ⟨B0, hB0, hB0D, h0⟩
  have m1 : σ1 ∈ F := (hF _).2 ⟨B1, hB1, hB1D, h1⟩
  have mem_row : ∀ (X : Finset (Fin N)) (σ : Equiv.Perm (Fin n)), rd p X σ → ∀ i,
      p (some (i, σ i)) ∈ X := fun X σ h i => (h.1 i (σ i)).2 rfl
  have two : ∀ σ ∈ F, ∀ i, σ i = σ0 i ∨ σ i = σ1 i := by
    intro σ hσ i
    set s : F := ⟨σ, hσ⟩ with hs
    have hX : C s ∈ Fam := mem_image_of_mem _ (mem_univ _)
    have hm : p (some (i, σ i)) ∈ C s := mem_row _ _ (hCrd s) i
    by_cases hd : p (some (i, σ i)) ∈ D
    · left
      have : p (some (i, σ i)) ∈ B0 := (same_D D (hCD s) hB0D _ hd).1 hm
      exact ((h0.1 i (σ i)).1 this).symm
    by_cases hS : p (some (i, σ i)) ∈ S
    · right
      have : p (some (i, σ i)) ∈ B1 := (hdom1 _ hX _).2 (by simpa using hS) hm
      exact ((h1.1 i (σ i)).1 this).symm
    · left
      have : p (some (i, σ i)) ∈ B0 := (hdom0 _ hX _).2 hS hm
      exact ((h0.1 i (σ i)).1 this).symm
  have col : ∀ i, σ0 i ≠ σ1 i →
      p (some (i, σ0 i)) ∉ S ∧ p (some (i, σ1 i)) ∈ S := by
    intro i hi
    have a0 : p (some (i, σ0 i)) ∈ B0 := mem_row _ _ h0 i
    have a1 : p (some (i, σ1 i)) ∈ B1 := mem_row _ _ h1 i
    have b0 : p (some (i, σ0 i)) ∉ B1 := fun h => hi ((h1.1 _ _).1 h).symm
    have b1 : p (some (i, σ1 i)) ∉ B0 := fun h => hi ((h0.1 _ _).1 h)
    obtain ⟨X, hX⟩ := hFamne
    refine ⟨fun hS => ?_, ?_⟩
    · have x := (hdom0 X hX _).1 hS a0
      exact b0 ((hdom1 X hX _).2 (by simpa using hS) x)
    · by_contra hS
      have x := (hdom1 X hX _).1 (by simpa using hS) a1
      exact b1 ((hdom0 X hX _).2 hS x)
  have pairs : ∀ σ ∈ F, ∀ τ ∈ F, (∀ j : Fin (n/2),
      (σ (r0 j) = τ (r0 j) ∧ σ (r1 j) = τ (r1 j)) ∨
      (σ (r0 j) = τ (r1 j) ∧ σ (r1 j) = τ (r0 j))) ∧
      (∀ i : Fin n, ¬ i.val / 2 < n/2 → σ i = τ i) :=
    fun σ hσ τ hτ => two_perm σ τ (hused σ hσ τ hτ)
  set Δ : Finset (Fin (n/2)) := univ.filter (fun j => σ0 (r0 j) ≠ σ1 (r0 j)) with hΔ
  have hΔm : ∀ j, j ∈ Δ ↔ σ0 (r0 j) ≠ σ1 (r0 j) := by
    intro j; simp [hΔ]
  set Y : Equiv.Perm (Fin n) → Finset (Fin (n/2)) :=
    fun σ => univ.filter (fun j => σ (r0 j) ≠ σ0 (r0 j)) with hY
  have hYm : ∀ σ j, j ∈ Y σ ↔ σ (r0 j) ≠ σ0 (r0 j) := by
    intro σ j; simp [hY]
  have Yport : ∀ (X : Finset (Fin N)) σ, σ ∈ F → rd p X σ → ∀ j ∈ Δ,
      (j ∈ Y σ ↔ p (some (r0 j, σ1 (r0 j))) ∈ X) := by
    intro X σ hσ hX j hj
    rw [hYm, hX.1]
    rw [hΔm] at hj
    rcases two σ hσ (r0 j) with h | h
    · rw [h]
      exact ⟨fun x => absurd rfl x, fun x => absurd x hj⟩
    · rw [h]
      exact ⟨fun _ => rfl, fun _ => Ne.symm hj⟩
  have Ysub : ∀ σ ∈ F, Y σ ⊆ Δ := by
    intro σ hσ j hj
    rw [hYm] at hj
    rw [hΔm]
    intro h
    rcases two σ hσ (r0 j) with x | x
    · exact hj x
    · exact hj (x.trans h.symm)
  have swp : ∀ σ ∈ F, σ = σ0 * sw (fun j => decide (j ∈ Y σ)) := by
    intro σ hσ
    have P := pairs σ hσ σ0 m0
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.mul_apply]
    by_cases hi : i.val / 2 < n/2
    · set j : Fin (n/2) := ⟨i.val/2, hi⟩ with hj
      have ne : σ0 (r0 j) ≠ σ0 (r1 j) := fun e => r0_ne_r1 j (σ0.injective e)
      rcases row_cases i j rfl with r | r
      · rw [r, sw_r0]
        by_cases m : j ∈ Y σ
        · rw [if_pos (by simpa using m)]
          rw [hYm] at m
          rcases P.1 j with h | h
          · exact absurd h.1 m
          · exact h.1
        · rw [if_neg (by simpa using m)]
          rw [hYm] at m
          exact not_not.mp m
      · rw [r, sw_r1]
        by_cases m : j ∈ Y σ
        · rw [if_pos (by simpa using m)]
          rw [hYm] at m
          rcases P.1 j with h | h
          · exact absurd h.1 m
          · exact h.2
        · rw [if_neg (by simpa using m)]
          rw [hYm] at m
          rcases P.1 j with h | h
          · exact h.2
          · exact absurd (h.1.symm.trans (not_not.mp m)) ne.symm
    · rw [sw_apply, swf_out _ i hi]
      exact P.2 i hi
  have Yinj : Set.InjOn Y F := by
    intro a ha b hb h
    rw [swp a ha, swp b hb, h]
  have sgnY : ∀ σ ∈ F, Equiv.Perm.sign σ = Equiv.Perm.sign σ0 * (-1)^(Y σ).card := by
    intro σ hσ
    conv_lhs => rw [swp σ hσ]
    rw [Equiv.Perm.sign_mul, sign_sw_finset]
  have lat : ∀ a ∈ F, ∀ b ∈ F, ∀ Xa Xb, sel G w I O Xa → Xa ∩ D = Z → rd p Xa a →
      sel G w I O Xb → Xb ∩ D = Z → rd p Xb b →
      ∀ X, (X = meet S Xa Xb ∨ X = join S Xa Xb) →
        ∃ c ∈ F, rd p X c ∧
          Y c = (if X = meet S Xa Xb then Y a ∩ Y b else Y a ∪ Y b) := by
    intro a ha b hb Xa Xb sa da ra sb db rb X hX
    have L := lattice_closed G w D I O S hbip Xa Xb sa sb (same_D D da db)
    have hXs : sel G w I O X ∧ X ∩ D = Z := by
      rcases hX with rfl | rfl
      · exact ⟨L.1.1, trace_eq D da L.1.2⟩
      · exact ⟨L.2.1, trace_eq D da L.2.2⟩
    obtain ⟨c, hc⟩ := hread X hXs.1
    have mc : c ∈ F := (hF _).2 ⟨X, hXs.1, hXs.2, hc⟩
    refine ⟨c, mc, hc, ?_⟩
    ext j
    by_cases hj : j ∈ Δ
    · have hS := (col (r0 j) ((hΔm j).1 hj)).2
      rw [Yport X c mc hc j hj]
      split
      · rename_i h
        rw [h, mem_meet, if_pos hS, mem_inter, Yport Xa a ha ra j hj, Yport Xb b hb rb j hj]
      · rename_i h
        have h' := hX.resolve_left h
        rw [h', mem_join, if_pos hS, mem_union, Yport Xa a ha ra j hj, Yport Xb b hb rb j hj]
    · have e1 : j ∉ Y c := fun h => hj (Ysub c mc h)
      have e2 : j ∉ Y a := fun h => hj (Ysub a ha h)
      have e3 : j ∉ Y b := fun h => hj (Ysub b hb h)
      split <;> simp [e1, e2, e3]
  have same : ∀ a b : Equiv.Perm (Fin n), ∀ Xa Xb, rd p Xa a → rd p Xb b →
      join S Xa Xb = meet S Xa Xb → a = b := by
    intro a b Xa Xb ra rb h
    have hsame : Xa = Xb := by
      ext v
      have : v ∈ join S Xa Xb ↔ v ∈ meet S Xa Xb := by rw [h]
      rw [mem_join, mem_meet] at this
      split at this <;> tauto
    apply Equiv.ext
    intro i
    have : p (some (i, a i)) ∈ Xb := hsame ▸ (ra.1 i (a i)).2 rfl
    exact ((rb.1 _ _).1 this).symm
  have lat2 : ∀ a ∈ F, ∀ b ∈ F, (∃ c ∈ F, Y c = Y a ∩ Y b) ∧ (∃ c ∈ F, Y c = Y a ∪ Y b) := by
    intro a ha b hb
    obtain ⟨Xa, sa, da, ra⟩ := (hF a).1 ha
    obtain ⟨Xb, sb, db, rb⟩ := (hF b).1 hb
    constructor
    · obtain ⟨c, mc, _, e⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inl rfl)
      rw [if_pos rfl] at e
      exact ⟨c, mc, e⟩
    · obtain ⟨c, mc, _, e⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inr rfl)
      by_cases h : join S Xa Xb = meet S Xa Xb
      · have hab := same a b Xa Xb ra rb h
        exact ⟨a, ha, by rw [← hab, union_self]⟩
      · rw [if_neg h] at e
        exact ⟨c, mc, e⟩
  set Ys := F.image Y with hYs
  set s : Finset (Fin (n/2)) → Prop := fun U => ∃ σ ∈ F, Y σ = U ∧ Equiv.Perm.sign σ = -1 with hsd
  have sval : ∀ σ ∈ F, (s (Y σ) ↔ Equiv.Perm.sign σ = -1) := by
    intro σ hσ
    constructor
    · rintro ⟨σ', hσ', e, h⟩
      rwa [Yinj hσ' hσ e] at h
    · intro h
      exact ⟨σ, hσ, rfl, h⟩
  have hcl : ∀ a ∈ Ys, ∀ b ∈ Ys, a ∩ b ∈ Ys ∧ a ∪ b ∈ Ys := by
    intro a ha b hb
    obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
    obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
    obtain ⟨⟨c, mc, ec⟩, ⟨d, md, ed⟩⟩ := lat2 σa hσa σb hσb
    exact ⟨mem_image.2 ⟨c, mc, ec⟩, mem_image.2 ⟨d, md, ed⟩⟩
  have Y0 : Y σ0 = ∅ := by
    ext j; simp [hYm]
  have Y1 : Y σ1 = Δ := by
    ext j; rw [hYm, hΔm]; exact ne_comm
  have hmono : (∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → s a → s b) ∨
      (∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → s b → s a) := by
    have key : ∀ a ∈ F, ∀ b ∈ F, Y a ⊆ Y b →
        (p none ∈ S → Equiv.Perm.sign a = -1 → Equiv.Perm.sign b = -1) ∧
        (p none ∉ S → Equiv.Perm.sign b = -1 → Equiv.Perm.sign a = -1) := by
      intro a ha b hb hab
      obtain ⟨Xa, sa, da, ra⟩ := (hF a).1 ha
      obtain ⟨Xb, sb, db, rb⟩ := (hF b).1 hb
      constructor
      · intro hS h
        obtain ⟨c, mc, rc, ec⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inr rfl)
        have ecb : c = b := by
          apply Yinj mc hb
          by_cases hj : join S Xa Xb = meet S Xa Xb
          · rw [if_pos hj] at ec
            rw [ec, same a b Xa Xb ra rb hj, inter_self]
          · rw [if_neg hj] at ec
            rw [ec, union_eq_right.2 hab]
        have : p none ∈ join S Xa Xb := by
          rw [mem_join, if_pos hS]
          exact Or.inl (ra.2.2 h)
        rw [← ecb]
        exact rc.2.1 this
      · intro hS h
        obtain ⟨c, mc, rc, ec⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inl rfl)
        rw [if_pos rfl, inter_eq_left.2 hab] at ec
        have eca : c = a := Yinj mc ha ec
        have : p none ∈ meet S Xa Xb := by
          rw [mem_meet, if_neg hS]
          exact Or.inr (rb.2.2 h)
        rw [← eca]
        exact rc.2.1 this
    by_cases hS : p none ∈ S
    · left
      intro a ha b hb hab h
      obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
      obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
      rw [sval _ hσa] at h
      rw [sval _ hσb]
      exact (key σa hσa σb hσb hab).1 hS h
    · right
      intro a ha b hb hab h
      obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
      obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
      rw [sval _ hσb] at h
      rw [sval _ hσa]
      exact (key σa hσa σb hσb hab).2 hS h
  have hstep : ∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → a ≠ b → 1 ≤ (b \ a).card ∧
      ((s a ↔ s b) → 2 ≤ (b \ a).card) := by
    intro a ha b hb hab hne'
    obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
    obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
    have h1 : 1 ≤ (Y σb \ Y σa).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact fun h => hne' (Subset.antisymm hab h)
    refine ⟨h1, fun h => ?_⟩
    rw [sval _ hσa, sval _ hσb] at h
    have hs : Equiv.Perm.sign σa = Equiv.Perm.sign σb := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σa) with x | x <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σb) with y | y
      · rw [x, y]
      · rw [x, y] at h
        exact absurd (h.2 rfl) (by decide)
      · rw [x, y] at h
        exact absurd (h.1 rfl) (by decide)
      · rw [x, y]
    rw [sgnY _ hσa, sgnY _ hσb] at hs
    have hs' := mul_left_cancel hs
    have hc : (Y σb \ Y σa).card + (Y σa).card = (Y σb).card := card_sdiff_add_card_eq_card hab
    by_contra h2
    have one : (Y σb \ Y σa).card = 1 := by omega
    rw [← hc, one, pow_add, pow_one] at hs'
    have := mul_right_cancel (hs'.symm.trans (one_mul _).symm).symm
    exact absurd this (by decide)
  have h0Y : ∅ ∈ Ys := mem_image.2 ⟨σ0, m0, Y0⟩
  have h1Y : Δ ∈ Ys := mem_image.2 ⟨σ1, m1, Y1⟩
  obtain ⟨m, c1, c2, _⟩ := chain_bound Ys hcl h0Y s hmono hstep Δ h1Y
  have hall : Ys.filter (fun a => a ⊆ Δ) = Ys := by
    apply filter_true_of_mem
    intro a ha
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 ha
    exact Ysub σ hσ
  rw [hall, hYs, card_image_of_injOn Yinj] at c1
  have inv : ∀ σ ∈ F, Kc p S σ = Kc p S σ0 := by
    intro σ hσ
    ext j
    simp only [Kc, mem_filter, mem_univ, true_and]
    rcases (pairs σ hσ σ0 m0).1 j with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2]
      unfold cpt
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨b, a, fun x => c x.symm⟩
      · rintro ⟨a, b, c⟩
        exact ⟨b, a, fun x => c x.symm⟩
  have sub : Δ ⊆ Kc p S σ0 := by
    intro j hj
    have d0 : σ0 (r0 j) ≠ σ1 (r0 j) := (hΔm j).1 hj
    have sw10 : σ1 (r0 j) = σ0 (r1 j) ∧ σ1 (r1 j) = σ0 (r0 j) := by
      rcases (pairs σ1 m1 σ0 m0).1 j with h | h
      · exact absurd h.1.symm d0
      · exact h
    have d1 : σ0 (r1 j) ≠ σ1 (r1 j) := by
      rw [sw10.2]
      exact fun e => r0_ne_r1 j (σ0.injective e).symm
    have c0 := col (r0 j) d0
    have c1' := col (r1 j) d1
    rw [sw10.1] at c0
    rw [sw10.2] at c1'
    simp only [Kc, mem_filter, mem_univ, true_and]
    unfold cpt
    exact ⟨iff_of_false c0.1 c1'.1, iff_of_true c0.2 c1'.2, fun h => c0.1 (h.2 c0.2)⟩
  refine ⟨(Kc p S σ0).card, c1.trans (Nat.pow_le_pow_right (by norm_num) ?_),
    fun σ hσ => by rw [inv σ hσ]⟩
  have := card_le_card sub
  omega

lemma half_weight (g m : ℕ) (hm : m ≤ 2^((g+1)/2)) : (m:ℝ) * rr^(g+1) ≤ 1 := by
  have h1 : rr^(g+1) ≤ (1/2 : ℝ)^((g+1)/2) := by
    have e : g+1 = 2*((g+1)/2) + (g+1)%2 := by omega
    conv_lhs => rw [e]
    rw [pow_add, pow_mul, rr_sq]
    have : rr^((g+1)%2) ≤ 1 := pow_le_one₀ rr_pos.le (by linarith [rr_le])
    exact mul_le_of_le_one_right (by positivity) this
  have h2 : (m:ℝ) ≤ 2^((g+1)/2) := by exact_mod_cast hm
  refine (mul_le_mul h2 h1 (pow_nonneg rr_pos.le _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  norm_num

lemma prod_weight {n : ℕ} (K : Finset (Fin (n/2))) :
    (∏ j : Fin (n/2), (if j ∈ K then rr else 1)) = rr^K.card := by
  rw [prod_ite_mem, univ_inter, prod_const]

open Classical in
lemma lower_core {n N : ℕ} (d b : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Option (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N))
    (hD : D.card ≤ d)
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread : ∀ C, sel G w I O C → ∃ σ, rd p C σ)
    (hb : ∀ σ : Equiv.Perm (Fin n), b ≤ (D.powerset.filter (fun Z =>
      ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)).card)
    (hused : ∀ C B, sel G w I O C → sel G w I O B → C ∩ D = B ∩ D →
      ∀ σ τ, rd p C σ → rd p B τ → ∀ (j : Fin (n/2)) (col : Fin n),
        (σ (r0 j) = col ∨ σ (r1 j) = col) ↔ (τ (r0 j) = col ∨ τ (r1 j) = col)) :
    (b : ℝ) * ((n.factorial : ℝ) * ((1+rr)/2)^(n/2)) ≤ 2*((n/2+1 : ℕ) : ℝ)*(2:ℝ)^d := by
  set L : Equiv.Perm (Fin n) → Finset (Finset (Fin N)) := fun σ => D.powerset.filter (fun Z =>
    ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ) with hL
  set Fz : Finset (Fin N) → Finset (Equiv.Perm (Fin n)) := fun Z =>
    univ.filter (fun σ => ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ) with hFz
  have per : ∀ Z, ∑ σ ∈ Fz Z, rr^((Kc p S σ).card + 1) ≤ 1 := by
    intro Z
    by_cases hne : (Fz Z).Nonempty
    · have hF : ∀ σ, σ ∈ Fz Z ↔ ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ := by
        intro σ; simp [hFz]
      have hu : ∀ σ ∈ Fz Z, ∀ τ ∈ Fz Z, ∀ (j : Fin (n/2)) (col : Fin n),
          (σ (r0 j) = col ∨ σ (r1 j) = col) ↔ (τ (r0 j) = col ∨ τ (r1 j) = col) := by
        intro σ hσ τ hτ
        obtain ⟨C, sC, dC, rC⟩ := (hF σ).1 hσ
        obtain ⟨B, sB, dB, rB⟩ := (hF τ).1 hτ
        exact hused C B sC sB (dC.trans dB.symm) σ τ rC rB
      obtain ⟨g, hg, hK⟩ := fib_bound G w p D S I O hbip hread Z (Fz Z) hF hu hne
      rw [sum_congr rfl (fun σ hσ => by rw [hK σ hσ]), sum_const, nsmul_eq_mul]
      exact half_weight g _ hg
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
      exact zero_le_one
  have swap : ∑ σ : Equiv.Perm (Fin n), ∑ _Z ∈ L σ, rr^((Kc p S σ).card + 1)
      = ∑ Z ∈ D.powerset, ∑ σ ∈ Fz Z, rr^((Kc p S σ).card + 1) := by
    apply sum_comm'
    intro σ Z
    simp only [hL, hFz, mem_filter, mem_univ, true_and]
    exact and_comm
  have h1 : (b:ℝ) * (rr * ∑ σ : Equiv.Perm (Fin n), rr^(Kc p S σ).card) ≤ (2:ℝ)^d := by
    have a : (b:ℝ) * (rr * ∑ σ : Equiv.Perm (Fin n), rr^(Kc p S σ).card)
        ≤ ∑ σ : Equiv.Perm (Fin n), ∑ _Z ∈ L σ, rr^((Kc p S σ).card + 1) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro σ _
      rw [sum_const, nsmul_eq_mul, pow_succ']
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hb σ
      · exact mul_nonneg rr_pos.le (pow_nonneg rr_pos.le _)
    refine a.trans ?_
    rw [swap]
    refine (sum_le_sum (fun Z _ => per Z)).trans ?_
    rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hD
  have h2 := perm_sum n (cpt p S) (fun j a => decide (p (some (r0 j, a)) ∈ S))
    (fun j a b h => by
      intro e
      exact h.2.2 (decide_eq_decide.1 e))
  have h3 : ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin (n/2),
        (if cpt p S j (σ (r0 j)) (σ (r1 j)) then rr else 1)
      = ∑ σ : Equiv.Perm (Fin n), rr^(Kc p S σ).card := by
    apply sum_congr rfl
    intro σ _
    rw [← prod_weight]
    apply prod_congr rfl
    intro j _
    exact if_congr (by simp [Kc]) rfl rfl
  rw [h3] at h2
  set X := ∑ σ : Equiv.Perm (Fin n), rr^(Kc p S σ).card with hX
  set P := (n.factorial : ℝ) * ((1+rr)/2)^(n/2) with hP
  have X0 : 0 ≤ X := sum_nonneg (fun σ _ => pow_nonneg rr_pos.le _)
  have q0 : (0:ℝ) < ((n/2 : ℕ) : ℝ) + 1 := by positivity
  rw [div_le_iff₀ q0] at h2
  have h4 : (b:ℝ) * X ≤ 2 * (2:ℝ)^d := by
    have := mul_le_mul_of_nonneg_right rr_ge (mul_nonneg (Nat.cast_nonneg b) X0)
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) b)
  have h6 := mul_le_mul_of_nonneg_right h4 q0.le
  push_cast
  nlinarith

/-! Covering words by tied pairs -/

def oprod (k : ℕ) : ℕ := ∏ i ∈ range k, (2*i+1)

lemma oprod_succ (k : ℕ) : oprod (k+1) = oprod k * (2*k+1) := by
  simp [oprod, prod_range_succ]

lemma oprod_pos (k : ℕ) : 0 < oprod k := prod_pos (fun i _ => by omega)

lemma fact_oprod (k : ℕ) : (2*k).factorial = oprod k * (2^k * k.factorial) := by
  induction k with
  | zero => simp [oprod]
  | succ k ih =>
    have e : 2*(k+1) = (2*k+1)+1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, ih, oprod_succ, pow_succ,
      Nat.factorial_succ k]
    ring

lemma oprod_mono (a c : ℕ) :
    oprod (a+c) * a.factorial ≤ oprod a * 2^c * (a+c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← add_assoc, oprod_succ, Nat.factorial_succ (a+c), pow_succ]
    have h : 2*(a+c)+1 ≤ 2 * (a+c+1) := by omega
    calc oprod (a+c) * (2*(a+c)+1) * a.factorial
        = (oprod (a+c) * a.factorial) * (2*(a+c)+1) := by ring
      _ ≤ (oprod a * 2^c * (a+c).factorial) * (2*(a+c+1)) := Nat.mul_le_mul ih h
      _ = oprod a * (2^c * 2) * ((a+c+1) * (a+c).factorial) := by ring

lemma fact_ratio (c a : ℕ) (h : c ≤ a) :
    (a+c).factorial ≤ a.factorial * (2^a * oprod c) := by
  induction a, h using Nat.le_induction with
  | base =>
    rw [← two_mul, fact_oprod]
    apply le_of_eq; ring
  | succ a h ih =>
    have e : a+1+c = (a+c)+1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ a, pow_succ]
    have h2 : a+c+1 ≤ 2*(a+1) := by omega
    calc (a+c+1) * (a+c).factorial ≤ (2*(a+1)) * (a.factorial * (2^a * oprod c)) :=
          Nat.mul_le_mul h2 ih
      _ = (a+1) * a.factorial * (2^a * 2 * oprod c) := by ring

lemma oprod_add (a c : ℕ) : oprod (a+c) ≤ 2^(a+c) * (oprod a * oprod c) := by
  wlog h : c ≤ a generalizing a c with H
  · have := H c a (by omega)
    rw [add_comm c a, mul_comm (oprod c)] at this
    exact this
  have h1 := oprod_mono a c
  have h2 := fact_ratio c a h
  have h3 : oprod (a+c) * a.factorial ≤ (2^(a+c) * (oprod a * oprod c)) * a.factorial := by
    refine h1.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq ?_))
    rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right h3 (Nat.factorial_pos a)

lemma even_choose (m j : ℕ) : (2*m).choose (2*j) ≤ 2^m * m.choose j := by
  by_cases hj : j ≤ m
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2*j ≤ 2*(j+c) by omega)
  have e : 2*(j+c) - 2*j = 2*c := by omega
  rw [e, fact_oprod, fact_oprod, fact_oprod] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ j+c by omega)
  rw [Nat.add_sub_cancel_left] at h2
  have h3 : j.factorial * c.factorial * (j+c).choose j = (j+c).factorial := by
    rw [← h2]; ring
  have h4 := oprod_add j c
  set X := (2*(j+c)).choose (2*j) with hX
  set Y := (j+c).choose j with hY
  set W := oprod j * oprod c * (2^(j+c) * (j.factorial * c.factorial)) with hW
  have Wpos : 0 < W := by
    have := oprod_pos j
    have := oprod_pos c
    have := Nat.factorial_pos j
    have := Nat.factorial_pos c
    positivity
  have h5 : X * W = oprod (j+c) * (2^(j+c) * (j+c).factorial) := by
    rw [← h1, hW, pow_add]; ring
  have h6 : X * W ≤ (2^(j+c) * Y) * W := by
    rw [h5, ← h3]
    refine (Nat.mul_le_mul_right _ h4).trans (le_of_eq ?_)
    rw [hW]; ring
  exact Nat.le_of_mul_le_mul_right h6 Wpos

lemma odd_choose (m j : ℕ) : (2*m+1).choose (2*j) ≤ 2^(m+1) * m.choose j := by
  have h1 := Nat.choose_mul_succ_eq (2*m+1) (2*j)
  have h2 := even_choose (m+1) j
  have e : 2*(m+1) = 2*m+1+1 := by ring
  rw [e] at h2
  have h3 := Nat.choose_mul_succ_eq m j
  have e2 : 2*m+1+1-2*j = 2*(m+1-j) := by omega
  rw [e2] at h1
  have h4 : (2*m+1).choose (2*j) * (2*m+1+1) ≤ (2^(m+1) * m.choose j) * (2*m+1+1) := by
    rw [h1]
    refine (Nat.mul_le_mul_right _ h2).trans (le_of_eq ?_)
    calc 2^(m+1) * (m+1).choose j * (2*(m+1-j))
        = 2^(m+1) * 2 * ((m+1).choose j * (m+1-j)) := by ring
      _ = 2^(m+1) * 2 * (m.choose j * (m+1)) := by rw [← h3]
      _ = 2^(m+1) * m.choose j * (2*m+1+1) := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

lemma odd_choose_all (m k : ℕ) (hk : k ≤ 2*m+1) :
    (2*m+1).choose k ≤ 2^(m+1) * m.choose (k/2) := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rw [show 2*t/2 = t by omega]
    exact odd_choose m t
  · rw [show (2*t+1)/2 = t by omega]
    have ht : t ≤ m := by omega
    rw [← Nat.choose_symm hk, show 2*m+1-(2*t+1) = 2*(m-t) by omega]
    refine (odd_choose m (m-t)).trans (le_of_eq ?_)
    rw [Nat.choose_symm ht]

def Agree (g m : ℕ) (W : Finset (Fin g)) : Prop :=
  ∀ h < m, ∀ (a b : Fin g), a.val = 2*h → b.val = 2*h+1 → (a ∈ W ↔ b ∈ W)

def pset (g : ℕ) (J : Finset ℕ) (E : Finset (Fin g)) (m : ℕ) : Finset (Fin g) :=
  univ.filter (fun i => (i.val < 2*m ∧ i.val/2 ∈ J) ∨ i ∈ E)

lemma pairs_card (g m : ℕ) (hg : 2*m ≤ g) (J : Finset ℕ) (hJ : J ⊆ range m) :
    (univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ J)).card = 2 * J.card := by
  have : (univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ J)).map Fin.valEmbedding
      = (J ×ˢ range 2).image (fun z => 2*z.1 + z.2) := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_image,
      mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨i, ⟨_, h2⟩, rfl⟩
      exact ⟨i.val/2, i.val%2, ⟨h2, by omega⟩, by omega⟩
    · rintro ⟨a, e, ⟨ha, he⟩, rfl⟩
      have := mem_range.1 (hJ ha)
      refine ⟨⟨2*a+e, by omega⟩, ⟨by simp only []; omega, ?_⟩, rfl⟩
      have : (2*a+e)/2 = a := by omega
      simpa [this] using ha
  have h := congrArg card this
  rw [card_map] at h
  rw [h, card_image_of_injOn, card_product, card_range, mul_comm]
  intro x hx y hy e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy e
  apply Prod.ext <;> omega

lemma family_count (g m k : ℕ) (hg : 2*m ≤ g) (E : Finset (Fin g)) (hE : ∀ i ∈ E, 2*m ≤ i.val)
    (t : ℕ) (ht : 2*t + E.card = k) [DecidablePred (Agree g m)] :
    m.choose t ≤ ((powersetCard k univ).filter (Agree g m)).card := by
  have h : ((range m).powersetCard t).card = m.choose t := by
    rw [card_powersetCard, card_range]
  rw [← h]
  refine card_le_card_of_injOn (fun J => pset g J E m) ?_ ?_
  · intro J hJ
    rw [mem_coe, mem_powersetCard] at hJ
    rw [mem_coe, mem_filter, mem_powersetCard]
    dsimp only
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · have e : pset g J E m
          = univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ J) ∪ E := by
        ext i; simp [pset]
      rw [e, card_union_of_disjoint, pairs_card g m hg J hJ.1, hJ.2, ht]
      rw [disjoint_left]
      intro i hi hiE
      have := (mem_filter.1 hi).2.1
      have := hE i hiE
      omega
    · intro h' hh a b ha hb
      have aE : a ∉ E := fun x => by have := hE a x; omega
      have bE : b ∉ E := fun x => by have := hE b x; omega
      simp only [pset, mem_filter, mem_univ, true_and, aE, bE, or_false]
      have e1 : a.val/2 = h' := by omega
      have e2 : b.val/2 = h' := by omega
      have l1 : a.val < 2*m := by omega
      have l2 : b.val < 2*m := by omega
      rw [e1, e2]
      simp [l1, l2]
  · intro J hJ J' hJ' e
    rw [mem_coe, mem_powersetCard] at hJ hJ'
    have key : ∀ J J' : Finset ℕ, J ⊆ range m → pset g J E m = pset g J' E m → J ⊆ J' := by
      intro J J' hJ e x hx
      have hxm := mem_range.1 (hJ hx)
      set i : Fin g := ⟨2*x, by omega⟩ with hi
      have iv : i.val = 2*x := rfl
      have e1 : i.val/2 = x := by omega
      have : i ∈ pset g J E m := by
        simp only [pset, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨by omega, by rw [e1]; exact hx⟩
      rw [e] at this
      simp only [pset, mem_filter, mem_univ, true_and] at this
      rcases this with ⟨_, h⟩ | h
      · rwa [e1] at h
      · have := hE i h; omega
    exact Subset.antisymm (key J J' hJ.1 e) (key J' J hJ'.1 e.symm)

lemma agree_count (g m k : ℕ) (hg : g = 2*m+1 ∨ g = 2*m+2) (hk : k ≤ g)
    [DecidablePred (Agree g m)] :
    g.choose k ≤ 2^(m+2) * ((powersetCard k univ).filter (Agree g m)).card := by
  set A := ((powersetCard k (univ : Finset (Fin g))).filter (Agree g m)).card with hA
  have p2 : 2^(m+2) = 2 * 2^(m+1) := by ring
  have hg2 : 2*m ≤ g := by omega
  have e1 : ∀ i ∈ ({⟨2*m, by omega⟩} : Finset (Fin g)), 2*m ≤ i.val := by
    intro i hi
    rw [mem_singleton] at hi
    rw [hi]
  have e0 : ∀ i ∈ (∅ : Finset (Fin g)), 2*m ≤ i.val := by simp
  rcases hg with hg | hg
  · have h1 : m.choose (k/2) ≤ A := by
      rcases Nat.even_or_odd' k with ⟨t, h | h⟩
      · exact family_count g m k hg2 ∅ e0 _ (by simp; omega)
      · exact family_count g m k hg2 _ e1 _ (by rw [card_singleton]; omega)
    have h2 := odd_choose_all m k (by omega)
    rw [← hg] at h2
    refine h2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) h1)
  · rcases Nat.even_or_odd' k with ⟨t, h | h⟩
    swap
    · have h1 : m.choose t ≤ A := family_count g m k hg2 _ e1 t (by rw [card_singleton]; omega)
      have e : g.choose k = (2*m+1).choose (2*t) + (2*m+1).choose (2*t+1) := by
        rw [hg, h]; exact Nat.choose_succ_succ' (2*m+1) (2*t)
      have a := odd_choose_all m (2*t) (by omega)
      have b := odd_choose_all m (2*t+1) (by omega)
      rw [show 2*t/2 = t by omega] at a
      rw [show (2*t+1)/2 = t by omega] at b
      have c := Nat.mul_le_mul_left (2^(m+2)) h1
      rw [e]
      refine le_trans ?_ c
      rw [p2, mul_assoc, two_mul (2^(m+1) * m.choose t)]
      exact Nat.add_le_add a b
    · rcases Nat.eq_zero_or_pos t with ht | ht
      · have h1 : m.choose 0 ≤ A := family_count g m k hg2 ∅ e0 0 (by simp; omega)
        rw [Nat.choose_zero_right] at h1
        have : k = 0 := by omega
        rw [this, Nat.choose_zero_right]
        have : 0 < 2^(m+2) := by positivity
        exact Nat.mul_pos this h1
      · obtain ⟨s, hs⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
        set E : Finset (Fin g) := {⟨2*m, by omega⟩, ⟨2*m+1, by omega⟩} with hE
        have Ec : E.card = 2 := by
          rw [hE, card_pair]
          simp [Fin.ext_iff]
        have e2 : ∀ i ∈ E, 2*m ≤ i.val := by
          intro i hi
          rw [hE, mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp
        have both : m.choose (s+1) + m.choose s ≤ A := by
          have f0 : m.choose (s+1) ≤ (((powersetCard k univ).filter (Agree g m)).filter
              (fun W => (⟨2*m, by omega⟩ : Fin g) ∉ W)).card := by
            have h' : ((range m).powersetCard (s+1)).card = m.choose (s+1) := by
              rw [card_powersetCard, card_range]
            rw [← h']
            refine card_le_card_of_injOn (fun J => pset g J ∅ m) ?_ ?_
            · intro J hJ
              rw [mem_coe, mem_powersetCard] at hJ
              rw [mem_coe, mem_filter, mem_filter, mem_powersetCard]
              dsimp only
              have e : pset g J ∅ m
                  = univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ J) := by
                ext i; simp [pset]
              refine ⟨⟨⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
              · rw [e, pairs_card g m hg2 J hJ.1, hJ.2]; omega
              · intro h'' hh a b ha hb
                rw [e]
                simp only [mem_filter, mem_univ, true_and]
                have x1 : a.val/2 = h'' := by omega
                have x2 : b.val/2 = h'' := by omega
                have l1 : a.val < 2*m := by omega
                have l2 : b.val < 2*m := by omega
                rw [x1, x2]
                simp [l1, l2]
              · rw [e]
                simp
            · intro J hJ J' hJ' he
              rw [mem_coe, mem_powersetCard] at hJ hJ'
              have key : ∀ J J' : Finset ℕ, J ⊆ range m → pset g J ∅ m = pset g J' ∅ m →
                  J ⊆ J' := by
                intro J J' hJ e x hx
                have hxm := mem_range.1 (hJ hx)
                set i : Fin g := ⟨2*x, by omega⟩ with hi
                have iv : i.val = 2*x := rfl
                have x1 : i.val/2 = x := by omega
                have : i ∈ pset g J ∅ m := by
                  simp only [pset, mem_filter, mem_univ, true_and]
                  exact Or.inl ⟨by omega, by rw [x1]; exact hx⟩
                rw [e] at this
                simp only [pset, mem_filter, mem_univ, true_and, notMem_empty, or_false] at this
                have h := this.2
                rwa [x1] at h
              exact Subset.antisymm (key J J' hJ.1 he) (key J' J hJ'.1 he.symm)
          have f1 : m.choose s ≤ (((powersetCard k univ).filter (Agree g m)).filter
              (fun W => ¬ (⟨2*m, by omega⟩ : Fin g) ∉ W)).card := by
            have h' : ((range m).powersetCard s).card = m.choose s := by
              rw [card_powersetCard, card_range]
            rw [← h']
            refine card_le_card_of_injOn (fun J => pset g J E m) ?_ ?_
            · intro J hJ
              rw [mem_coe, mem_powersetCard] at hJ
              rw [mem_coe, mem_filter, mem_filter, mem_powersetCard]
              dsimp only
              have e : pset g J E m
                  = univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ J) ∪ E := by
                ext i; simp [pset]
              refine ⟨⟨⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
              · rw [e, card_union_of_disjoint, pairs_card g m hg2 J hJ.1, hJ.2, Ec]
                · omega
                rw [disjoint_left]
                intro i hi hiE
                have := (mem_filter.1 hi).2.1
                have := e2 i hiE
                omega
              · intro h'' hh a b ha hb
                have aE : a ∉ E := fun x => by have := e2 a x; omega
                have bE : b ∉ E := fun x => by have := e2 b x; omega
                simp only [pset, mem_filter, mem_univ, true_and, aE, bE, or_false]
                have x1 : a.val/2 = h'' := by omega
                have x2 : b.val/2 = h'' := by omega
                have l1 : a.val < 2*m := by omega
                have l2 : b.val < 2*m := by omega
                rw [x1, x2]
                simp [l1, l2]
              · rw [not_not]
                simp [pset, hE]
            · intro J hJ J' hJ' he
              rw [mem_coe, mem_powersetCard] at hJ hJ'
              have key : ∀ J J' : Finset ℕ, J ⊆ range m → pset g J E m = pset g J' E m →
                  J ⊆ J' := by
                intro J J' hJ e x hx
                have hxm := mem_range.1 (hJ hx)
                set i : Fin g := ⟨2*x, by omega⟩ with hi
                have iv : i.val = 2*x := rfl
                have x1 : i.val/2 = x := by omega
                have : i ∈ pset g J E m := by
                  simp only [pset, mem_filter, mem_univ, true_and]
                  exact Or.inl ⟨by omega, by rw [x1]; exact hx⟩
                rw [e] at this
                simp only [pset, mem_filter, mem_univ, true_and] at this
                rcases this with ⟨_, h⟩ | h
                · rwa [x1] at h
                · have := e2 i h; omega
              exact Subset.antisymm (key J J' hJ.1 he) (key J' J hJ'.1 he.symm)
          have := card_filter_add_card_filter_not
            (s := (powersetCard k (univ : Finset (Fin g))).filter (Agree g m))
            (fun W => (⟨2*m, by omega⟩ : Fin g) ∉ W)
          omega
        have a := even_choose (m+1) (s+1)
        have b : (m+1).choose (s+1) = m.choose s + m.choose (s+1) := Nat.choose_succ_succ' m s
        have eg : g.choose k = (2*(m+1)).choose (2*(s+1)) := by
          rw [hg, h, hs, show 2*(m+1) = 2*m+2 by ring]
        rw [eg]
        refine a.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ?_)
        omega

open Classical in
lemma tau_count (g m : ℕ) (hg : g = 2*m+1 ∨ g = 2*m+2) (o : Fin g → Bool) :
    g.factorial ≤ 2^(m+2) *
      (univ.filter (fun τ : Equiv.Perm (Fin g) =>
        Agree g m (univ.filter (fun i => o (τ i) = true)))).card := by
  set T : Equiv.Perm (Fin g) → Finset (Fin g) := fun τ => univ.filter (fun i => o (τ i) = true)
    with hT
  set O := univ.filter (fun i => o i = true) with hO
  set k := O.card with hk
  have kg : k ≤ g := by
    have := card_le_univ O
    rwa [Fintype.card_fin] at this
  have Tm : ∀ τ i, i ∈ T τ ↔ τ i ∈ O := by
    intro τ i; simp [hT, hO]
  have Tc : ∀ τ, T τ ∈ powersetCard k (univ : Finset (Fin g)) := by
    intro τ
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    have : (T τ).map τ.toEmbedding = O := by
      ext v
      rw [mem_map_equiv, Tm, Equiv.apply_symm_apply]
    rw [hk, ← this, card_map]
  set fib : Finset (Fin g) → Finset (Equiv.Perm (Fin g)) := fun W => univ.filter (fun τ => T τ = W)
    with hfib
  have le : ∀ W ∈ powersetCard k (univ : Finset (Fin g)),
      ∀ W' ∈ powersetCard k (univ : Finset (Fin g)), (fib W).card ≤ (fib W').card := by
    intro W hW W' hW'
    rw [mem_powersetCard] at hW hW'
    have hc : Fintype.card {x // x ∈ W'} = Fintype.card {x // x ∈ W} := by
      rw [Fintype.card_coe, Fintype.card_coe, hW.2, hW'.2]
    set e := Fintype.equivOfCardEq hc with he
    set π : Equiv.Perm (Fin g) := e.extendSubtype with hπ
    have πm : ∀ i, π i ∈ W ↔ i ∈ W' := by
      intro i
      constructor
      · intro h
        by_contra hi
        exact e.extendSubtype_not_mem i hi h
      · intro hi
        exact e.extendSubtype_mem i hi
    refine card_le_card_of_injOn (fun τ => τ * π) ?_ ?_
    · intro τ hτ
      rw [mem_coe, hfib] at hτ ⊢
      rw [mem_filter] at hτ ⊢
      refine ⟨mem_univ _, ?_⟩
      ext i
      rw [Tm, Equiv.Perm.mul_apply, ← Tm, hτ.2, πm]
    · intro a _ b _ h
      exact mul_right_cancel h
  have ne : (powersetCard k (univ : Finset (Fin g))).Nonempty := ⟨_, Tc 1⟩
  obtain ⟨W0, hW0⟩ := ne
  set F := (fib W0).card with hF
  have eqF : ∀ W ∈ powersetCard k (univ : Finset (Fin g)), (fib W).card = F := fun W hW =>
    le_antisymm (le W hW W0 hW0) (le W0 hW0 W hW)
  have total : g.factorial = g.choose k * F := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin g))))
      (t := powersetCard k univ) (f := T) (fun τ _ => Tc τ)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
    rw [h]
    change ∑ W ∈ powersetCard k univ, (fib W).card = _
    rw [sum_congr rfl eqF, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have good : (univ.filter (fun τ => Agree g m (T τ))).card
      = ((powersetCard k univ).filter (Agree g m)).card * F := by
    have h := card_eq_sum_card_fiberwise (s := univ.filter (fun τ => Agree g m (T τ)))
      (t := (powersetCard k univ).filter (Agree g m)) (f := T) (fun τ hτ => by
        rw [mem_coe, mem_filter] at hτ ⊢
        exact ⟨Tc τ, hτ.2⟩)
    rw [h, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro W hW
    rw [mem_filter] at hW
    rw [filter_filter, ← eqF W hW.1]
    congr 1
    ext τ
    simp only [mem_filter, mem_univ, true_and, hfib]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hW.2, h⟩
  change g.factorial ≤ 2^(m+2) * (univ.filter (fun τ => Agree g m (T τ))).card
  rw [good, total, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (agree_count g m k hg kg)

lemma sample {Ω W : Type*} [Fintype Ω] [Nonempty Ω] [Fintype W] (good : W → Ω → Prop)
    [∀ o, DecidablePred (good o)] (K b q L : ℕ) (hK : 0 < K)
    (hg : ∀ o, Fintype.card Ω ≤ K * (univ.filter (good o)).card)
    (hW : Fintype.card W ≤ 2^q) (hL : L = (b+q+1) * (2*K)) :
    ∃ f : Fin L → Ω, ∀ o, b ≤ (univ.filter (fun i => good o (f i))).card := by
  classical
  by_contra hcon
  rw [not_exists] at hcon
  set s : ℝ := (Fintype.card Ω : ℝ) with hs
  have s0 : 0 < s := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    rw [hs]; exact_mod_cast this
  set bad : W → Finset (Fin L → Ω) := fun o =>
    univ.filter (fun f => (univ.filter (fun i => good o (f i))).card < b) with hbad
  have cover : (univ : Finset (Fin L → Ω)) ⊆ univ.biUnion bad := by
    intro f _
    obtain ⟨o, ho⟩ := not_forall.1 (hcon f)
    rw [mem_biUnion]
    exact ⟨o, mem_univ _, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
  have one : ∀ o, ((bad o).card : ℝ) ≤ 2^b * (s^L * Real.exp (-((b+q+1 : ℕ) : ℝ))) := by
    intro o
    set G := (univ.filter (good o)).card with hG
    have mg : ∑ f : Fin L → Ω, ∏ i, (if good o (f i) then (1/2:ℝ) else 1)
        = (∑ ω : Ω, (if good o ω then (1/2:ℝ) else 1))^L := by
      rw [← Fintype.prod_sum (fun (_ : Fin L) ω => if good o ω then (1/2:ℝ) else 1),
        prod_const, card_univ, Fintype.card_fin]
    have inner : ∑ ω : Ω, (if good o ω then (1/2:ℝ) else 1) = s - (G:ℝ)/2 := by
      have : ∀ ω, (if good o ω then (1/2:ℝ) else 1)
          = 1 - (if good o ω then (1:ℝ) else 0)/2 := by
        intro ω; split_ifs <;> norm_num
      simp only [this]
      rw [sum_sub_distrib, ← sum_div, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have inner0 : 0 ≤ ∑ ω : Ω, (if good o ω then (1/2:ℝ) else 1) :=
      sum_nonneg (fun ω _ => by split_ifs <;> norm_num)
    have inner1 : ∑ ω : Ω, (if good o ω then (1/2:ℝ) else 1)
        ≤ s * Real.exp (-(1/(2*(K:ℝ)))) := by
      rw [inner]
      have h1 : s ≤ (K:ℝ) * G := by rw [hs]; exact_mod_cast hg o
      have KR : (0:ℝ) < K := by exact_mod_cast hK
      have h2 : s/(2*(K:ℝ)) ≤ (G:ℝ)/2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      have h3 := Real.add_one_le_exp (-(1/(2*(K:ℝ))))
      have h4 := mul_le_mul_of_nonneg_left h3 s0.le
      have e : s * (-(1/(2*(K:ℝ))) + 1) = s - s/(2*(K:ℝ)) := by ring
      linarith
    have total : ∑ f : Fin L → Ω, ∏ i, (if good o (f i) then (1/2:ℝ) else 1)
        ≤ s^L * Real.exp (-((b+q+1 : ℕ) : ℝ)) := by
      rw [mg]
      refine (pow_le_pow_left₀ inner0 inner1 L).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      have KR : (K:ℝ) ≠ 0 := by
        have : (0:ℝ) < K := by exact_mod_cast hK
        exact this.ne'
      rw [hL]
      push_cast
      field_simp
    have low : ∀ f ∈ bad o, (1/2:ℝ)^b ≤ ∏ i, (if good o (f i) then (1/2:ℝ) else 1) := by
      intro f hf
      have h1 := (mem_filter.1 hf).2
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h1.le
    have h5 : ((bad o).card : ℝ) * (1/2:ℝ)^b
        ≤ ∑ f : Fin L → Ω, ∏ i, (if good o (f i) then (1/2:ℝ) else 1) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum low).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun f _ _ => prod_nonneg (fun i _ => by split_ifs <;> norm_num))
    have h6 := mul_le_mul_of_nonneg_left (h5.trans total) (show (0:ℝ) ≤ 2^b by positivity)
    have e : (2:ℝ)^b * (((bad o).card : ℝ) * (1/2:ℝ)^b) = ((bad o).card : ℝ) := by
      rw [mul_comm ((bad o).card : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    rwa [e] at h6
  have h1 : s^L ≤ ∑ o : W, ((bad o).card : ℝ) := by
    have a := (card_le_card cover).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at a
    rw [hs]
    exact_mod_cast a
  have h2 : ∑ o : W, ((bad o).card : ℝ)
      ≤ (2:ℝ)^q * (2^b * (s^L * Real.exp (-((b+q+1 : ℕ) : ℝ)))) := by
    refine (sum_le_sum (fun o _ => one o)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hW
    · positivity
  have h3 : (2:ℝ)^q * 2^b < Real.exp ((b+q+1 : ℕ) : ℝ) := by
    have e : Real.exp ((b+q+1 : ℕ) : ℝ) = (Real.exp 1)^(b+q+1) := by
      rw [← Real.exp_nat_mul, mul_one]
    have two : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    rw [e, ← pow_add]
    calc (2:ℝ)^(q+b) < 2^(b+q+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ (Real.exp 1)^(b+q+1) := pow_le_pow_left₀ (by norm_num) two _
  have h4 := h1.trans h2
  have sL : 0 < s^L := pow_pos s0 _
  rw [Real.exp_neg] at h4
  have ep := Real.exp_pos ((b+q+1 : ℕ) : ℝ)
  have h5 : (2:ℝ)^q * (2^b * (s^L * (Real.exp ((b+q+1 : ℕ) : ℝ))⁻¹))
      = s^L * (((2:ℝ)^q * 2^b) / Real.exp ((b+q+1 : ℕ) : ℝ)) := by ring
  rw [h5] at h4
  have h6 : ((2:ℝ)^q * 2^b) / Real.exp ((b+q+1 : ℕ) : ℝ) < 1 := (div_lt_one ep).2 h3
  have h7 := mul_lt_mul_of_pos_left h6 sL
  rw [mul_one] at h7
  exact absurd h4 (not_le.2 h7)

def Cov {g : ℕ} (c : (Fin g → Option (Fin g)) × (Fin g → Bool)) (o : Fin g → Bool) : Prop :=
  ∃ x : Fin g → Bool, ∀ j, o j = (c.1 j).elim (c.2 j) x

def Good {g : ℕ} (c : (Fin g → Option (Fin g)) × (Fin g → Bool)) : Prop :=
  (∀ h, Even (univ.filter (fun j => c.1 j = some h)).card) ∧
  (∀ j h, c.1 j = some h → c.2 j = false)

def mk (g m : ℕ) (hm : 2*m ≤ g) (ω : Equiv.Perm (Fin g) × Bool × Bool) :
    (Fin g → Option (Fin g)) × (Fin g → Bool) :=
  (fun j => if h : (ω.1.symm j).val < 2*m then some ⟨(ω.1.symm j).val/2, by omega⟩ else none,
   fun j => if (ω.1.symm j).val < 2*m then false
     else if (ω.1.symm j).val = 2*m then ω.2.1 else ω.2.2)

lemma mk_good (g m : ℕ) (hm : 2*m ≤ g) (ω : Equiv.Perm (Fin g) × Bool × Bool) :
    Good (mk g m hm ω) := by
  constructor
  · intro h
    have e : (univ.filter (fun j => (mk g m hm ω).1 j = some h)).card
        = (univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ ({h.val} : Finset ℕ))).card := by
      have : univ.filter (fun j => (mk g m hm ω).1 j = some h)
          = (univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ ({h.val} : Finset ℕ))).map
              ω.1.toEmbedding := by
        ext j
        rw [mem_map_equiv, mem_filter, mem_filter]
        simp only [mem_univ, true_and, mem_singleton, mk]
        constructor
        · intro hj
          split at hj
          · rename_i hlt
            exact ⟨hlt, congrArg Fin.val (Option.some.inj hj)⟩
          · exact absurd hj (by simp)
        · rintro ⟨h1, h2⟩
          rw [dif_pos h1]
          exact congrArg some (Fin.ext h2)
      rw [this, card_map]
    rw [e]
    by_cases hh : h.val < m
    · rw [pairs_card g m hm {h.val} (by simpa using hh)]
      simp
    · have : univ.filter (fun i : Fin g => i.val < 2*m ∧ i.val/2 ∈ ({h.val} : Finset ℕ)) = ∅ := by
        apply filter_false_of_mem
        intro i _
        rw [mem_singleton]
        omega
      rw [this]
      simp
  · intro j h hj
    simp only [mk] at hj ⊢
    split at hj
    · rename_i hlt
      rw [if_pos hlt]
    · exact absurd hj (by simp)

lemma mk_cov (g m : ℕ) (hm : 2*m+1 ≤ g) (hm' : g ≤ 2*m+2) (τ : Equiv.Perm (Fin g))
    (o : Fin g → Bool) (v u : Bool)
    (ha : Agree g m (univ.filter (fun i => o (τ i) = true)))
    (hv : ∀ i : Fin g, i.val = 2*m → o (τ i) = v)
    (hu : ∀ i : Fin g, i.val = 2*m+1 → o (τ i) = u) :
    Cov (mk g m (by omega) (τ, v, u)) o := by
  refine ⟨fun h => if hh : 2*h.val < g then o (τ ⟨2*h.val, hh⟩) else false, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := τ.surjective j
  simp only [mk, Equiv.symm_apply_apply]
  by_cases hi : i.val < 2*m
  · rw [dif_pos hi]
    simp only [Option.elim_some]
    have hh : 2*(i.val/2) < g := by omega
    rw [dif_pos hh]
    have hb : 2*(i.val/2)+1 < g := by omega
    have key := ha (i.val/2) (by omega) ⟨2*(i.val/2), hh⟩ ⟨2*(i.val/2)+1, hb⟩ rfl rfl
    simp only [mem_filter, mem_univ, true_and] at key
    have e : o (τ ⟨2*(i.val/2), hh⟩) = o (τ ⟨2*(i.val/2)+1, hb⟩) := Bool.eq_iff_iff.2 key
    rcases Nat.mod_two_eq_zero_or_one i.val with h2 | h2
    · have : i = ⟨2*(i.val/2), hh⟩ := Fin.ext (by simp only []; omega)
      exact congrArg (fun z => o (τ z)) this
    · have : i = ⟨2*(i.val/2)+1, hb⟩ := Fin.ext (by simp only []; omega)
      rw [e]
      exact congrArg (fun z => o (τ z)) this
  · rw [dif_neg hi, if_neg hi]
    simp only [Option.elim_none]
    by_cases h2 : i.val = 2*m
    · rw [if_pos h2]; exact hv i h2
    · rw [if_neg h2]
      have := i.isLt
      exact hu i (by omega)

open Classical in
lemma cover (g b q : ℕ) (hgq : g ≤ q) :
    ∃ L : ℕ, (L:ℝ) ≤ 64 * ((b+q+1 : ℕ) : ℝ) * (Real.sqrt 2)^g ∧
      ∃ code : Fin L → (Fin g → Option (Fin g)) × (Fin g → Bool),
        (∀ i, Good (code i)) ∧ ∀ o, b ≤ (univ.filter (fun i => Cov (code i) o)).card := by
  have s1 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]; norm_num
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    refine ⟨b, ?_, fun _ => (fun j => none, fun _ => false), fun _ => ?_, fun o => ?_⟩
    · rw [pow_zero, mul_one]
      have : (b:ℝ) ≤ ((b+q+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ b+q+1)
      have : (0:ℝ) ≤ ((b+q+1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · exact ⟨fun h => h.elim0, fun j => j.elim0⟩
    · have : univ.filter (fun _ : Fin b => Cov (g := 0) (fun j => none, fun _ => false) o)
          = univ := by
        apply filter_true_of_mem
        intro _ _
        exact ⟨fun _ => false, fun j => j.elim0⟩
      rw [this, card_univ, Fintype.card_fin]
  obtain ⟨m, hm⟩ : ∃ m, g = 2*m+1 ∨ g = 2*m+2 := ⟨(g-1)/2, by omega⟩
  have hm1 : 2*m+1 ≤ g := by omega
  have hm2 : g ≤ 2*m+2 := by omega
  have hm0 : 2*m ≤ g := by omega
  set L := (b+q+1) * (2 * 2^(m+4)) with hL
  have good : ∀ o : Fin g → Bool, Fintype.card (Equiv.Perm (Fin g) × Bool × Bool)
      ≤ 2^(m+4) * (univ.filter (fun ω : Equiv.Perm (Fin g) × Bool × Bool =>
          Cov (mk g m hm0 ω) o)).card := by
    intro o
    set A := univ.filter (fun τ : Equiv.Perm (Fin g) =>
      Agree g m (univ.filter (fun i => o (τ i) = true))) with hA
    have h1 : A.card ≤ (univ.filter (fun ω : Equiv.Perm (Fin g) × Bool × Bool =>
        Cov (mk g m hm0 ω) o)).card := by
      set v : Equiv.Perm (Fin g) → Bool := fun τ => o (τ ⟨2*m, by omega⟩) with hv
      set u : Equiv.Perm (Fin g) → Bool := fun τ =>
        if h : 2*m+1 < g then o (τ ⟨2*m+1, h⟩) else false with hu
      refine card_le_card_of_injOn (fun τ => (τ, v τ, u τ)) ?_ ?_
      · intro τ hτ
        rw [mem_coe, hA, mem_filter] at hτ
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, mk_cov g m hm1 hm2 τ o _ _ hτ.2 ?_ ?_⟩
        · intro i hi
          have : i = ⟨2*m, by omega⟩ := Fin.ext hi
          rw [this]
        · intro i hi
          have h : 2*m+1 < g := by have := i.isLt; omega
          have : i = ⟨2*m+1, h⟩ := Fin.ext hi
          rw [this, hu]
          simp only [dif_pos h]
      · intro a _ b _ h
        exact (Prod.mk.inj h).1
    have h2 := tau_count g m hm o
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_bool]
    have h3 := h2.trans (Nat.mul_le_mul_left (2^(m+2)) h1)
    refine (Nat.mul_le_mul_right (2*2) h3).trans (le_of_eq ?_)
    ring
  have hW : Fintype.card (Fin g → Bool) ≤ 2^q := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) hgq
  obtain ⟨f, hf⟩ := sample (fun o ω => Cov (mk g m hm0 ω) o) (2^(m+4)) b q L (by positivity)
    good hW hL
  refine ⟨L, ?_, fun i => mk g m hm0 (f i), fun i => mk_good g m hm0 _, fun o => ?_⟩
  · have h1 : (2:ℝ)^m ≤ (Real.sqrt 2)^g := by
      have : (2:ℝ)^m = (Real.sqrt 2)^(2*m) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [this]
      exact pow_le_pow_right₀ s1 hm0
    have e : (L:ℝ) = 32 * ((b+q+1 : ℕ) : ℝ) * (2:ℝ)^m := by
      rw [hL]
      push_cast
      rw [pow_add]
      ring
    rw [e]
    have c0 : (0:ℝ) ≤ ((b+q+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) c0)
    have h3 : (0:ℝ) ≤ ((b+q+1 : ℕ) : ℝ) * (Real.sqrt 2)^g :=
      mul_nonneg c0 (pow_nonneg (Real.sqrt_nonneg _) _)
    linarith
  · refine (hf o).trans (le_of_eq ?_)
    congr 1

/-! The upper bound -/

lemma flip_count {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∑ f : Fin n → Bool, (if f a ≠ f b then rr else 1) = (2:ℝ)^n * ((1+rr)/2) := by
  set τ : (Fin n → Bool) → (Fin n → Bool) := fun f => Function.update f a (!f a) with hτ
  have inv : Function.Involutive τ := by
    intro f
    funext i
    by_cases h : i = a
    · subst h; simp [hτ]
    · simp [hτ, h]
  have h1 : ∑ f : Fin n → Bool, (if f a ≠ f b then rr else 1)
      = ∑ f : Fin n → Bool, (if f a ≠ f b then (1:ℝ) else rr) := by
    refine Fintype.sum_equiv (inv.toPerm τ) _ _ (fun f => ?_)
    have ea : τ f a = !f a := by simp [hτ]
    have eb : τ f b = f b := by simp [hτ, hab.symm]
    change _ = (if τ f a ≠ τ f b then (1:ℝ) else rr)
    rw [ea, eb]
    cases f a <;> cases f b <;> simp
  have h2 : ∑ f : Fin n → Bool, (if f a ≠ f b then rr else 1)
      + ∑ f : Fin n → Bool, (if f a ≠ f b then (1:ℝ) else rr) = (2:ℝ)^n * (1+rr) := by
    rw [← sum_add_distrib]
    have : ∀ f : Fin n → Bool, (if f a ≠ f b then rr else 1) + (if f a ≠ f b then (1:ℝ) else rr)
        = 1 + rr := by
      intro f; split_ifs <;> ring
    simp only [this]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← h1] at h2
  linarith

def Kr {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n/2)) :=
  univ.filter (fun j => R j (σ (r0 j)) ≠ R j (σ (r1 j)))

lemma exists_color (n : ℕ) : ∃ R : Fin (n/2) → Fin n → Bool,
    ∑ σ : Equiv.Perm (Fin n), rr^(Kr R σ).card ≤ (n.factorial : ℝ) * ((1+rr)/2)^(n/2) := by
  have total : ∑ R : Fin (n/2) → Fin n → Bool, ∑ σ : Equiv.Perm (Fin n), rr^(Kr R σ).card
      = ∑ _R : Fin (n/2) → Fin n → Bool, (n.factorial : ℝ) * ((1+rr)/2)^(n/2) := by
    rw [sum_comm]
    have inner : ∀ σ : Equiv.Perm (Fin n),
        ∑ R : Fin (n/2) → Fin n → Bool, rr^(Kr R σ).card = ((2:ℝ)^n * ((1+rr)/2))^(n/2) := by
      intro σ
      have e : ∀ R : Fin (n/2) → Fin n → Bool, rr^(Kr R σ).card
          = ∏ j : Fin (n/2), (if R j (σ (r0 j)) ≠ R j (σ (r1 j)) then rr else 1) := by
        intro R
        rw [← prod_weight]
        apply prod_congr rfl
        intro j _
        exact if_congr (by simp [Kr]) rfl rfl
      simp only [e]
      rw [← Fintype.prod_sum (fun (j : Fin (n/2)) (f : Fin n → Bool) =>
        if f (σ (r0 j)) ≠ f (σ (r1 j)) then rr else (1:ℝ))]
      rw [prod_congr rfl (fun j _ => flip_count (σ (r0 j)) (σ (r1 j))
        (fun h => r0_ne_r1 j (σ.injective h))), prod_const, card_univ, Fintype.card_fin]
    rw [sum_congr rfl (fun σ _ => inner σ), sum_const, sum_const, card_univ, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_pow]
    push_cast
    ring
  obtain ⟨R, _, hR⟩ := exists_le_of_sum_le univ_nonempty total.le
  exact ⟨R, hR⟩

def Qc {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (c : Fin n × Fin n) : Bool :=
  if h : c.1.val / 2 < n/2 then
    (if c.1.val % 2 = 0 then R ⟨c.1.val/2, h⟩ c.2 else !R ⟨c.1.val/2, h⟩ c.2)
  else false

lemma Qc_r0 {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (j : Fin (n/2)) (c : Fin n) :
    Qc R (r0 j, c) = R j c := by
  have h : (r0 j).val / 2 < n/2 := by rw [r0_half]; exact j.isLt
  have e : (⟨(r0 j).val/2, h⟩ : Fin (n/2)) = j := Fin.ext (r0_half j)
  have e2 : (r0 j).val % 2 = 0 := by simp [r0]
  unfold Qc
  rw [dif_pos h, if_pos e2, e]

lemma Qc_r1 {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (j : Fin (n/2)) (c : Fin n) :
    Qc R (r1 j, c) = !R j c := by
  have h : (r1 j).val / 2 < n/2 := by rw [r1_half]; exact j.isLt
  have e : (⟨(r1 j).val/2, h⟩ : Fin (n/2)) = j := Fin.ext (r1_half j)
  have e2 : ¬ (r1 j).val % 2 = 0 := by simp [r1]
  unfold Qc
  rw [dif_pos h, if_neg e2, e]

lemma Kr_sw {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (P : Fin (n/2) → Bool) : Kr R (σ * sw P) = Kr R σ := by
  ext j
  simp only [Kr, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, sw_r0, sw_r1]
  cases P j
  · simp
  · simp only [if_true]
    exact ne_comm

def flag {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (j : Fin (n/2)) :
    Bool :=
  decide (j ∈ Kr R σ) && !R j (σ (r0 j))

def canon {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  σ * sw (flag R σ)

lemma canon_good {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (j : Fin (n/2)) (hj : j ∈ Kr R σ) : R j (canon R σ (r0 j)) = true := by
  have hne : R j (σ (r0 j)) ≠ R j (σ (r1 j)) := (mem_filter.1 hj).2
  unfold canon
  rw [Equiv.Perm.mul_apply, sw_r0]
  unfold flag
  rw [decide_eq_true hj, Bool.true_and]
  cases h : R j (σ (r0 j))
  · rw [h] at hne
    simp only [Bool.not_false, if_true]
    cases h' : R j (σ (r1 j))
    · exact absurd h'.symm hne
    · rfl
  · simpa using h

lemma Kr_canon {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Kr R (canon R σ) = Kr R σ := Kr_sw R σ _

lemma canon_canon {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    canon R (canon R σ) = canon R σ := by
  have : flag R (canon R σ) = fun _ => false := by
    funext j
    unfold flag
    rw [Kr_canon]
    by_cases hj : j ∈ Kr R σ
    · rw [canon_good R σ j hj]
      simp
    · simp [hj]
  conv_lhs => unfold canon
  change canon R σ * sw (flag R (canon R σ)) = canon R σ
  rw [this, sw_false, mul_one]

lemma orbit_card {n : ℕ} (R : Fin (n/2) → Fin n → Bool) (κ : Equiv.Perm (Fin n))
    (hκ : canon R κ = κ) :
    2^(Kr R κ).card ≤ (univ.filter (fun σ => canon R σ = κ)).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun o => κ * sw (fun j => decide (j ∈ o))) ?_ ?_
  · intro o ho
    rw [mem_coe, mem_powerset] at ho
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have : flag R (κ * sw (fun j => decide (j ∈ o))) = fun j => decide (j ∈ o) := by
      funext j
      unfold flag
      rw [Kr_sw]
      by_cases hj : j ∈ Kr R κ
      · have good := canon_good R κ j hj
        rw [hκ] at good
        have hne : R j (κ (r0 j)) ≠ R j (κ (r1 j)) := (mem_filter.1 hj).2
        have h1 : R j (κ (r1 j)) = false := by
          cases h : R j (κ (r1 j))
          · rfl
          · rw [good, h] at hne; exact absurd rfl hne
        rw [decide_eq_true hj, Bool.true_and, Equiv.Perm.mul_apply, sw_r0]
        by_cases m : j ∈ o
        · simp [m, h1]
        · simp [m, good]
      · have m : j ∉ o := fun h => hj (ho h)
        simp [hj, m]
    unfold canon
    rw [this, mul_assoc, sw_sw, mul_one]
  · intro a _ b _ h
    have h' := mul_left_cancel h
    ext j
    have := congrArg (fun π : Equiv.Perm (Fin n) => π (r0 j)) h'
    simp only [sw_r0] at this
    by_cases x : j ∈ a <;> by_cases y : j ∈ b <;>
      simp [x, y, r0_ne_r1, (r0_ne_r1 j).symm] at this ⊢

lemma reps_sum {n : ℕ} (R : Fin (n/2) → Fin n → Bool) :
    ∑ κ ∈ univ.filter (fun κ => canon R κ = κ), (Real.sqrt 2)^(Kr R κ).card
      ≤ ∑ σ : Equiv.Perm (Fin n), rr^(Kr R σ).card := by
  have maps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      canon R σ ∈ univ.filter (fun κ => canon R κ = κ) := fun σ _ =>
    mem_filter.2 ⟨mem_univ _, canon_canon R σ⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro κ hκ
  have hk := (mem_filter.1 hκ).2
  have e : ∑ σ ∈ univ.filter (fun σ => canon R σ = κ), rr^(Kr R σ).card
      = ∑ _σ ∈ univ.filter (fun σ => canon R σ = κ), rr^(Kr R κ).card := by
    apply sum_congr rfl
    intro σ hσ
    rw [← (mem_filter.1 hσ).2, Kr_canon]
  rw [e, sum_const, nsmul_eq_mul]
  have h1 := orbit_card R κ hk
  have h2 : (2:ℝ)^(Kr R κ).card ≤ ((univ.filter (fun σ => canon R σ = κ)).card : ℝ) := by
    exact_mod_cast h1
  have h3 : (Real.sqrt 2)^(Kr R κ).card = 2^(Kr R κ).card * rr^(Kr R κ).card := by
    rw [← mul_pow]
    congr 1
    unfold rr; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg rr_pos.le _)

lemma block_sign {n t : ℕ} (pb : Fin (n/2) → Option (Fin t))
    (heven : ∀ h, Even (univ.filter (fun j => pb j = some h)).card) (x : Fin t → Bool) :
    Equiv.Perm.sign (sw (n := n) (fun j => (pb j).elim false x)) = 1 := by
  rw [sign_sw]
  apply Even.neg_one_pow
  have e : (univ.filter (fun j => (pb j).elim false x = true))
      = (univ.filter (fun h => x h = true)).biUnion
          (fun h => univ.filter (fun j => pb j = some h)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    cases hj : pb j with
    | none => simp
    | some h => simp
  rw [e, card_biUnion]
  · exact even_sum _ (fun h _ => heven h)
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro j h1 h2
    rw [mem_filter] at h1 h2
    exact hab (Option.some.inj (h1.2.symm.trans h2.2))

open Classical in
lemma upper_core (n d b : ℕ)
    (hd : 64 * ((b + n/2 + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) * ((1+rr)/2)^(n/2)) ≤ (2:ℝ)^d) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Option (Fin n × Fin n) → Fin N) (D S : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, sel G w ∅ ∅ C → ∃ π, rd p C π) ∧
      (∀ π : Equiv.Perm (Fin n), b ≤ (D.powerset.filter (fun Z =>
        ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)).card) ∧
      (∀ C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → C ∩ D = B ∩ D →
        ∀ σ τ, rd p C σ → rd p B τ → ∀ i : Fin n, ∃ i' : Fin n,
          i'.val/2 = i.val/2 ∧ τ i' = σ i) ∧
      Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ π C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → rd p C π → rd p B π → C ∩ D = B ∩ D → C = B) := by
  obtain ⟨R, hR⟩ := exists_color n
  set Reps := univ.filter (fun κ : Equiv.Perm (Fin n) => canon R κ = κ) with hReps
  have gle : ∀ κ : Equiv.Perm (Fin n), (Kr R κ).card ≤ n/2 := by
    intro κ
    have := card_le_univ (Kr R κ)
    rwa [Fintype.card_fin] at this
  have cv := fun κ : Reps => cover (Kr R κ.1).card b (n/2) (gle κ.1)
  choose L hL code hgood hcov using cv
  set Λ := Σ κ : Reps, Fin (L κ) with hΛ
  have card_le : Fintype.card Λ ≤ 2^d := by
    have h1 : ((Fintype.card Λ : ℕ) : ℝ) ≤ (2:ℝ)^d := by
      have ec : Fintype.card Λ = ∑ κ : Reps, L κ := by
        simp [Λ, Fintype.card_sigma]
      rw [ec, Nat.cast_sum]
      have a : ∑ κ : Reps, (L κ : ℝ)
          ≤ ∑ κ : Reps, 64 * ((b + n/2 + 1 : ℕ) : ℝ) * (Real.sqrt 2)^(Kr R κ.1).card :=
        sum_le_sum (fun κ _ => hL κ)
      have e : ∑ κ : Reps, (Real.sqrt 2)^(Kr R κ.1).card
          = ∑ κ ∈ Reps, (Real.sqrt 2)^(Kr R κ).card :=
        sum_coe_sort Reps (fun κ => (Real.sqrt 2)^(Kr R κ).card)
      rw [← mul_sum, e] at a
      refine a.trans (le_trans ?_ hd)
      apply mul_le_mul_of_nonneg_left ((reps_sum R).trans hR)
      positivity
    exact_mod_cast h1
  have emb : Nonempty (Λ ↪ Finset (Fin d)) := by
    apply Function.Embedding.nonempty_of_card_le
    rwa [Fintype.card_finset, Fintype.card_fin]
  obtain ⟨ι⟩ := emb
  set en : (κ : Reps) → Fin (Kr R κ.1).card ≃ {j // j ∈ Kr R κ.1} :=
    fun κ => (Kr R κ.1).equivFin.symm with hen
  set Uf : Λ → Fin (n/2) → Bool := fun l j =>
    decide (∃ h : j ∈ Kr R l.1.1, (code l.1 l.2).2 ((en l.1).symm ⟨j, h⟩) = true) with hUf
  set pbf : Λ → Fin (n/2) → Option (Fin (n/2)) := fun l j =>
    if h : j ∈ Kr R l.1.1 then
      ((code l.1 l.2).1 ((en l.1).symm ⟨j, h⟩)).map (Fin.castLE (gle l.1.1))
    else none with hpbf
  set σ : Finset (Fin d) → Equiv.Perm (Fin n) :=
    Function.extend ι (fun l => l.1.1 * sw (Uf l)) (fun _ => 1) with hσ
  set blk : Finset (Fin d) → Fin (n/2) → Option (Fin (n/2)) :=
    Function.extend ι pbf (fun _ _ => none) with hblk
  have σι : ∀ l, σ (ι l) = l.1.1 * sw (Uf l) := fun l => ι.injective.extend_apply _ _ l
  have blkι : ∀ l, blk (ι l) = pbf l := fun l => ι.injective.extend_apply _ _ l
  have blk_cases : ∀ A, (∃ l, ι l = A) ∨ (∀ j, blk A j = none) := by
    intro A
    by_cases h : ∃ l, ι l = A
    · exact Or.inl h
    · right
      intro j
      rw [hblk, Function.extend_apply' _ _ _ h]
  have pb_some : ∀ (l : Λ) (j : Fin (n/2)) (h : Fin (n/2)), pbf l j = some h →
      ∃ (hj : j ∈ Kr R l.1.1) (h' : Fin (Kr R l.1.1).card),
        (code l.1 l.2).1 ((en l.1).symm ⟨j, hj⟩) = some h' ∧ Fin.castLE (gle l.1.1) h' = h := by
    intro l j h e
    simp only [hpbf] at e
    split at e
    · rename_i hj
      obtain ⟨h', e1, e2⟩ := Option.map_eq_some_iff.1 e
      exact ⟨hj, h', e1, e2⟩
    · exact absurd e (by simp)
  have hQ : ∀ A (j : Fin (n/2)) (h : Fin (n/2)) (i : Fin n), i.val / 2 = j.val →
      blk A j = some h → Qc R (i, σ A i) = true ∧ Qc R (i, σ A (partner i)) = false := by
    intro A j h i e hb
    rcases blk_cases A with ⟨l, rfl⟩ | hn
    swap
    · rw [hn j] at hb; exact absurd hb (by simp)
    rw [blkι] at hb
    obtain ⟨hj, h', e1, _⟩ := pb_some l j h hb
    have hU : Uf l j = false := by
      simp only [hUf]
      apply decide_eq_false
      rintro ⟨_, x⟩
      rw [(hgood l.1 l.2).2 _ _ e1] at x
      exact Bool.noConfusion x
    have hk : canon R l.1.1 = l.1.1 := (mem_filter.1 l.1.2).2
    have good := canon_good R l.1.1 j hj
    rw [hk] at good
    have hne : R j (l.1.1 (r0 j)) ≠ R j (l.1.1 (r1 j)) := (mem_filter.1 hj).2
    have h1 : R j (l.1.1 (r1 j)) = false := by
      cases x : R j (l.1.1 (r1 j))
      · rfl
      · rw [good, x] at hne; exact absurd rfl hne
    have s0 : σ (ι l) (r0 j) = l.1.1 (r0 j) := by
      rw [σι, Equiv.Perm.mul_apply, sw_r0, hU]
      simp
    have s1 : σ (ι l) (r1 j) = l.1.1 (r1 j) := by
      rw [σι, Equiv.Perm.mul_apply, sw_r1, hU]
      simp
    rcases row_cases i j e with r | r
    · rw [r, partner_r0, s0, s1, Qc_r0, Qc_r0]
      exact ⟨good, h1⟩
    · rw [r, partner_r1, s0, s1, Qc_r1, Qc_r1, good, h1]
      exact ⟨rfl, rfl⟩
  have hsign : ∀ A x, Equiv.Perm.sign (rho blk A x) = 1 := by
    intro A x
    unfold rho
    apply block_sign
    intro h
    rcases blk_cases A with ⟨l, rfl⟩ | hn
    swap
    · have : univ.filter (fun j => blk A j = some h) = ∅ := by
        apply filter_false_of_mem
        intro j _
        rw [hn j]; simp
      rw [this]; simp
    rw [blkι]
    by_cases hh : h.val < (Kr R l.1.1).card
    · set h' : Fin (Kr R l.1.1).card := ⟨h.val, hh⟩ with hh'
      have e : univ.filter (fun j => pbf l j = some h)
          = (univ.filter (fun j' => (code l.1 l.2).1 j' = some h')).map
              ((en l.1).toEmbedding.trans (Function.Embedding.subtype _)) := by
        ext j
        rw [mem_filter, mem_map]
        simp only [mem_univ, true_and, mem_filter]
        constructor
        · intro hj
          obtain ⟨hj', k, e1, e2⟩ := pb_some l j h hj
          refine ⟨(en l.1).symm ⟨j, hj'⟩, ?_, ?_⟩
          · rw [e1]
            exact congrArg some (Fin.ext (congrArg Fin.val e2 : k.val = h.val))
          · simp
        · rintro ⟨j', e1, rfl⟩
          have m : ((en l.1) j').1 ∈ Kr R l.1.1 := ((en l.1) j').2
          change pbf l ((en l.1) j').1 = some h
          simp only [hpbf]
          rw [dif_pos m]
          have : (en l.1).symm ⟨((en l.1) j').1, m⟩ = j' := by
            rw [Subtype.coe_eta, Equiv.symm_apply_apply]
          rw [this, e1]
          rfl
      rw [e, card_map]
      exact (hgood l.1 l.2).1 h'
    · have : univ.filter (fun j => pbf l j = some h) = ∅ := by
        apply filter_false_of_mem
        intro j _ hj
        obtain ⟨_, k, _, e2⟩ := pb_some l j h hj
        have : k.val = h.val := congrArg Fin.val e2
        have := k.isLt
        omega
      rw [this]; simp
  obtain ⟨N, G, w, p, D, S, hD, hbip, hread, hinj, hpD, hw, hlt, huniq, hsame, hcount⟩ :=
    host d n (n/2) (Qc R) σ blk hQ hsign
  refine ⟨N, G, w, p, D, S, hD, hbip, hread, ?_, ?_, hinj, hpD, hw, hlt, huniq⟩
  swap
  · intro C B hC hB htr τ1 τ2 r1' r2' i
    obtain ⟨A, x, y, h1, h2⟩ := hsame C B hC hB htr
    rw [h1 τ1 r1', h2 τ2 r2']
    refine ⟨(rho blk A y).symm (rho blk A x i), ?_, ?_⟩
    · have half : ∀ (z : Fin (n/2) → Bool) (k : Fin n), (rho blk A z k).val/2 = k.val/2 := by
        intro z k
        unfold rho
        rw [sw_apply]
        unfold swf
        split
        · split
          · exact partner_half k
          · rfl
        · rfl
      have a := half y ((rho blk A y).symm (rho blk A x i))
      rw [Equiv.apply_symm_apply, half x] at a
      exact a.symm
    · unfold piA
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  intro π
  rw [hcount π]
  have hκmem : canon R π ∈ Reps := mem_filter.2 ⟨mem_univ _, canon_canon R π⟩
  set κ : Reps := ⟨canon R π, hκmem⟩ with hκ
  have Kκ : Kr R κ.1 = Kr R π := Kr_canon R π
  set o : Fin (Kr R κ.1).card → Bool := fun j' => flag R π ((en κ) j').1 with ho
  refine (hcov κ o).trans ?_
  refine card_le_card_of_injOn (fun i => ι ⟨κ, i⟩) ?_ ?_
  swap
  · intro a _ b _ h
    have := ι.injective h
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  intro i hi
  rw [mem_coe, mem_filter] at hi
  rw [mem_coe, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨x, hx⟩ := hi.2
  set l : Λ := ⟨κ, i⟩ with hl
  set x' : Fin (n/2) → Bool := fun h =>
    (if hh : h.val < (Kr R κ.1).card then x ⟨h.val, hh⟩ else false)
      && decide (act blk (ι l) h) with hx'
  have valid : Valid blk (ι l) x' := by
    intro h e
    simp only [hx', Bool.and_eq_true, decide_eq_true_eq] at e
    exact e.2
  refine ⟨x', valid, ?_⟩
  unfold piA rho
  rw [σι, mul_assoc, sw_mul]
  have key : (fun j => xor (Uf l j) ((blk (ι l) j).elim false x')) = flag R π := by
    funext j
    by_cases hj : j ∈ Kr R κ.1
    · set j' := (en κ).symm ⟨j, hj⟩ with hj'
      have oj : o j' = flag R π j := by
        simp only [ho, hj', Equiv.apply_symm_apply]
      have hxj := hx j'
      have Uj : Uf l j = (code κ i).2 j' := by
        simp only [hUf]
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
      have Bj : blk (ι l) j = ((code κ i).1 j').map (Fin.castLE (gle κ.1)) := by
        rw [blkι]
        simp only [hpbf]
        rw [dif_pos (show j ∈ Kr R l.1.1 from hj)]
      rw [← oj, hxj, Uj]
      cases hc : (code κ i).1 j' with
      | none =>
        rw [Bj, hc]
        simp
      | some h =>
        have hu := (hgood κ i).2 j' h hc
        have Bj' : blk (ι l) j = some (Fin.castLE (gle κ.1) h) := by rw [Bj, hc]; rfl
        rw [Bj', hu]
        simp only [Option.elim_some, Bool.false_xor]
        have a : act blk (ι l) (Fin.castLE (gle κ.1) h) := ⟨j, Bj'⟩
        simp only [hx', Fin.val_castLE]
        rw [dif_pos h.isLt, decide_eq_true a, Bool.and_true]
    · have Uj : Uf l j = false := by
        simp only [hUf]
        exact decide_eq_false (fun ⟨h, _⟩ => hj h)
      have Bj : blk (ι l) j = none := by
        rw [blkι]
        simp only [hpbf]
        rw [dif_neg (show j ∉ Kr R l.1.1 from hj)]
      have fj : flag R π j = false := by
        unfold flag
        rw [decide_eq_false (show j ∉ Kr R π by rwa [← Kκ]), Bool.false_and]
      rw [Uj, Bj, fj]
      rfl
  rw [key]
  change canon R π * sw (flag R π) = π
  unfold canon
  rw [mul_assoc, sw_sw, mul_one]

end PEqualNP.Outside.L_pcx_585

theorem PEqualNP.Outside.L_pcx_585 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d b : Nat, 0 < b →
  let q := n/2
  let V := Fin n
  let Port := Option (V × V)
  let price : ℝ := (n.factorial : ℝ) * ((2+Real.sqrt 2)/4)^q
  let host := fun (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val/2 = t.val ∧ p (some (i,j)) ∈ C
      (∀ C, sel C → ∃ σ, reads C σ) ∧
      (∀ σ : Equiv.Perm V, b ≤ (D.powerset.filter (fun Z =>
        ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card) ∧
      (∀ C B, sel C → sel B → C ∩ D = B ∩ D → ∀ t j, used C t j ↔ used B t j) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        ∀ σ C B, sel C → sel B → reads C σ → reads B σ → C ∩ D = B ∩ D → C = B)
  (host false → (b : ℝ)*price ≤ 2*((q+1 : Nat) : ℝ)*(2 : ℝ)^d) ∧
    (64*((b+q+1 : Nat) : ℝ)*price ≤ (2 : ℝ)^d → host true) := by
  intro n d b hb q V Port price host
  let inst : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have eprice : (2+Real.sqrt 2)/4 = (1+PEqualNP.Outside.L_pcx_585.rr)/2 := by
    unfold PEqualNP.Outside.L_pcx_585.rr; ring
  have hsign : ∀ σ : Equiv.Perm (Fin n),
      @Equiv.Perm.sign (Fin n) (fun a b => inst (a = b)) (Fin.fintype n) σ =
        @Equiv.Perm.sign (Fin n) (instDecidableEqFin n) (Fin.fintype n) σ := by
    intro σ
    exact congrArg (fun dec : DecidableEq (Fin n) =>
      @Equiv.Perm.sign (Fin n) dec (Fin.fintype n) σ) (Subsingleton.elim _ _)
  have hint : ∀ {M : ℕ} (A B : Finset (Fin M)),
      @min (Finset (Fin M)) (@Finset.instMin (Fin M) (fun a b => inst (a = b))) A B
        = @min (Finset (Fin M)) (@Finset.instMin (Fin M) (instDecidableEqFin M)) A B := by
    intro M A B
    exact congrArg (fun dec : DecidableEq (Fin M) =>
      @min (Finset (Fin M)) (@Finset.instMin (Fin M) dec) A B) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨N, G, w, p, D, S, I, O, hD, hbip, hread, hcnt, hused, _⟩
    have key := PEqualNP.Outside.L_pcx_585.lower_core (n := n) d b G w p D S I O hD hbip
      (fun C hC => by
        obtain ⟨σ, hσ⟩ := hread C hC
        refine ⟨σ, hσ.1, ?_⟩
        rw [← hsign]; exact hσ.2)
      (fun σ => by
        refine (hcnt σ).trans (le_of_eq ?_)
        refine congrArg Finset.card ?_
        ext Z
        simp only [Finset.mem_filter]
        refine and_congr Iff.rfl (exists_congr fun C => and_congr Iff.rfl
          (and_congr (by rw [hint]) ?_))
        unfold PEqualNP.Outside.L_pcx_585.rd
        rw [← hsign])
      (fun C B hC hB htr σ τ rC rB j col => by
        have h := hused C B hC hB (by rw [hint, hint]; exact htr) j col
        have conv : ∀ (X : Finset (Fin N)) (π : Equiv.Perm (Fin n)),
            PEqualNP.Outside.L_pcx_585.rd p X π →
            ((∃ i : Fin n, i.val/2 = j.val ∧ p (some (i,col)) ∈ X) ↔
              (π (PEqualNP.Outside.L_pcx_585.r0 j) = col ∨
                π (PEqualNP.Outside.L_pcx_585.r1 j) = col)) := by
          intro X π r
          constructor
          · rintro ⟨i, hi, hp⟩
            have e := (r.1 i col).1 hp
            rcases PEqualNP.Outside.L_pcx_585.row_cases i j hi with h' | h'
            · exact Or.inl (h' ▸ e)
            · exact Or.inr (h' ▸ e)
          · rintro (e | e)
            · exact ⟨_, PEqualNP.Outside.L_pcx_585.r0_half j, (r.1 _ _).2 e⟩
            · exact ⟨_, PEqualNP.Outside.L_pcx_585.r1_half j, (r.1 _ _).2 e⟩
        exact (conv C σ rC).symm.trans (h.trans (conv B τ rB)))
    change (b:ℝ) * ((n.factorial : ℝ) * ((2+Real.sqrt 2)/4)^(n/2))
      ≤ 2*((n/2+1 : ℕ) : ℝ)*(2:ℝ)^d
    rw [eprice]
    exact key
  · intro hbound
    change 64*((b+n/2+1 : ℕ) : ℝ) * ((n.factorial : ℝ) * ((2+Real.sqrt 2)/4)^(n/2))
      ≤ (2:ℝ)^d at hbound
    rw [eprice] at hbound
    obtain ⟨N, G, w, p, D, S, hD, hbip, hread, hcnt, hused, hinj, hpD, hw, hlt, huniq⟩ :=
      PEqualNP.Outside.L_pcx_585.upper_core n d b hbound
    have rd_iff : ∀ (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)),
        ((∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔
          @Equiv.Perm.sign (Fin n) (fun a b => inst (a = b)) (Fin.fintype n) σ = -1)) ↔
        PEqualNP.Outside.L_pcx_585.rd p C σ := by
      intro C σ
      unfold PEqualNP.Outside.L_pcx_585.rd
      rw [hsign]
    refine ⟨N, G, w, p, D, S, ∅, ∅, hD, hbip, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨π, hπ⟩ := hread C hC
      exact ⟨π, (rd_iff C π).2 hπ⟩
    · intro σ
      refine (hcnt σ).trans (le_of_eq ?_)
      refine congrArg Finset.card ?_
      ext Z
      simp only [Finset.mem_filter]
      exact and_congr Iff.rfl (exists_congr fun C => and_congr Iff.rfl
        (and_congr (by rw [hint]) (rd_iff C σ).symm))
    · intro C B hC hB htr t j
      obtain ⟨σ, rC⟩ := hread C hC
      obtain ⟨τ, rB⟩ := hread B hB
      constructor
      · rintro ⟨i, hi, hp⟩
        have e := (rC.1 i j).1 hp
        obtain ⟨i', h1, h2⟩ := hused C B hC hB
          (((hint C D).symm.trans htr).trans (hint B D)) σ τ rC rB i
        exact ⟨i', h1.trans hi, (rB.1 i' j).2 (h2.trans e)⟩
      · rintro ⟨i, hi, hp⟩
        have e := (rB.1 i j).1 hp
        obtain ⟨i', h1, h2⟩ := hused B C hB hC
          (((hint C D).symm.trans htr).trans (hint B D)).symm τ σ rB rC i
        exact ⟨i', h1.trans hi, (rC.1 i' j).2 (h2.trans e)⟩
    · intro _
      refine ⟨rfl, rfl, hinj, hpD, hw, hlt, ?_⟩
      intro σ C B hC hB rC rB htr
      exact huniq σ C B hC hB ((rd_iff C σ).1 rC) ((rd_iff B σ).1 rB)
        (((hint C D).symm.trans htr).trans (hint B D))
