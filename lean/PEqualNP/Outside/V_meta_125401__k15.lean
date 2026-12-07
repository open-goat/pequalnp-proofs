import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125401__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbi : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbi k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbi k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbi k (insert z av))
def vai : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vai u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vai u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vai u (insert z av0) av)
def vgn (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbc (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgn bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbc bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vcb {k n : ℕ} {av : Finset α} (h : vbi bop uop goal k av) (hle : k ≤ n) :
    vbi bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb3 {k : ℕ} {av1 av2 : Finset α} (h : vbi bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbi bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va6 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vai bop uop u av0 av1) (hsub : av2 ⊆ av1) : vai bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd2 {u m : ℕ} {av0 av : Finset α}
    (hr : vai bop uop u av0 av) (hb : vbi bop uop goal m av) :
    vbi bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb3 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcd {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av) :
    vai bop uop (u + 1) av0 av := Or.inl h
theorem vcu {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vcv {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vai bop uop u av0 s) (hs : vbc bop uop s z s') :
    vai bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcu hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcv hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdm {k : ℕ} {av : Finset α} (h : vbi bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vm bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    vbi bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vb3 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vb3 hb hsub⟩)
theorem v8 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem vbv (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v8 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def vdr (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgn bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbd : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdr bop uop ls s z s' ∧ vbd z zs s'
variable {bop uop goal}
theorem vp {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbd bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbc bop uop s0 z1 s1) (h2 : vbc bop uop s1 z2 s2)
    (hnot : ¬ vdr bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbc bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbc bop uop s0 z2 sm ∧ vbc bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def vef : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vef xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vef xs ys) :
    vef (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vef ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def v3 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbc bop uop s0 z sm ∧ v3 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : v3 bop uop q s1 s2) :
    v3 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vbc bop uop s1 z s2) :
    v3 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vm bop uop goal q s1) :
    vm bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v3 bop uop p s0 s) :
    vai bop uop p.length av0 s := by
  have h0 : vai bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vai bop uop u av0 s1 → v3 bop uop p s1 s2 → vai bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ vef ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v3 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbd bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdr bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, v3 bop uop prev_rev.reverse s0 s_prev ∧ vbc bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v3 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v3 bop uop L s_cur s_prev ∧ vbc bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v3 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v3 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbc bop uop s_cur u sm ∧ v3 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vai bop uop prev_rev.reverse.length av0 s' :=
            va6 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbi bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbi bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd2 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdm hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vef ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v3 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdo {k : ℕ} {av0 : Finset ℕ} (h : vbi bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbd bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdm h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vm bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vak {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgl {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma vy (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma vab (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vep (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def vf (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vdb (x l : ℕ) : vf x l = (x / 64 ^ l) % 64 := by
  unfold vf
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : vf x 0 = x % 64 := by rw [vdb]; simp
lemma vw (x l : ℕ) : vf x (l + 1) = vf (x / 64) l := by
  rw [vdb, vdb, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vat (x y l : ℕ) : vf (x &&& y) l = vf x l &&& vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbu (x y l : ℕ) : vf (x ||| y) l = vf x l ||| vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb4 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, vf x l + vf y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, vf (x + y) l = vf x l + vf y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [vx] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (x / 64) l + vf (y / 64) l < 64 := fun l hl => by
      simpa [vw] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vx, vx, vx, hmod]
      | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vi : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, vf y l ≤ vf x l) →
    x - y < 64 ^ L ∧ ∀ l < L, vf (x - y) l = vf x l - vf y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [vx] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (y / 64) l ≤ vf (x / 64) l := fun l hl => by
      simpa [vw] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, vf b l ≤ vf a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [vx] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vx, vx, vx, hmod]
    | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vk : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vk L
def v2 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v2 K rest
lemma vae : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vk L = vk L ↔ ∀ l < L, 32 ≤ vf x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vk]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold vk
    have hm : (32 + 64 * vk L) % 64 = 32 := by omega
    have hd : (32 + 64 * vk L) / 64 = vk L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vx]; exact h0
      | succ l => rw [vw]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vx] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbk (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v2 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (v2 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v2], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v2
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vx]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vw]
        have hdiv : ((32 + K - p.2) + 64 * v2 K rest) / 64 = v2 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vag {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vf5 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ve8 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma vaw {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vq (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgh (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vr (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v4 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbf {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vau {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vce {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vq M' av (a &&& M')) (hb : vq M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vq M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vr] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vr]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v4] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcf {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vq M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vq M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbf hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vg (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vg M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vg; simp
theorem vaj {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vq M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vg M' w = true)).card ≤ zs.length ∧
        vbi (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vg M' target = false := by
      cases h : vg M' target
      · rfl
      · rcases (vv M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vg M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, vq M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card +
          (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vg M' w = true))
          (rest.filter (fun w => vg M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vg M' w = true)).card ≤
            (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vg M' a = true → vg M' b = true → vg M' z = true := by
        intro hfa hfb
        rw [vv] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vr]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v4]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vg M' a = true ∨ vg M' b = true ∨ vg M' z = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vg M' a <;> cases hfb : vg M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vg M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vg M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vg M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vce av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : vg M' z = vg M' a := by
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbf hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vg M' a = true then {a} else ∅)
          (rest.filter (fun w => vg M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vg M' a = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases (vv M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vcf hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem vdt (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma vdz {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdt, vdz]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdt, vdz]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v6, v6, v6]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v6, v6, v6]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v5, v5, v5]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v5, v5, v5]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v6]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v5]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vax (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcn (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vax M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vax, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem vfd (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbx (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vfa (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgk ls a b s = true := by
  unfold vgk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vfa ls a s = true := by
  unfold vfa; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def v0 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbm (d : Bool) : v0 d [] = 0 := rfl
theorem vaq (d : Bool) (w : W) (ws : List W) : v0 d (w :: ws) = (wsep d w) ||| v0 d ws := rfl
theorem ven (d : Bool) (l1 l2 : List W) : v0 d (l1 ++ l2) = v0 d l1 ||| v0 d l2 := by
  induction l1 with
  | nil => simp [vbm]
  | cons x xs ih => simp [vaq, ih, Nat.or_assoc]
theorem vcm (d : Bool) (ws : List W) (r : ℕ) :
    (v0 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbm]
  | cons w ws ih => simp [vaq, ih]
def vbr (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v0 true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def vc9 (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbr m60 ws 0 0) true (Nat.beq (v0 false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def va3 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd0 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va3 cell z ws = true := by
  unfold va3; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem viu (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcj (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vda (target : ℕ) (ws : List W) : vcj target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcj]; rfl
    | cons _ _ => simp [vcj]
def vbo (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc4 (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem vit (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc2 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc9 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v0 false c) m60))
    chkT
def vkh (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc2 m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vki (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkh m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vki cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgk ls a.tt b.tt tt)
def vhx (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def vhy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vkj (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vkk (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkj m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkk cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfa ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgm (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcj target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhy cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhy cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v0 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfn (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ => vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb6 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v0 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc9 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf0 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc2 m60 chkT chkS next ls pz c = (vb6 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc2 vb6; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v0 false c) m60 <;> cases vc9 m60 c <;> simp
def vbb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v0 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb6 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbe (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vap (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vap cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vck (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfa ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v0 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vf7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vf7 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vf6 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v0 false st0.ws) m60 then vap cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vap cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vf7 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdq {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vip (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vki vkh vbb rOfW
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
  · cases vgk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbe cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vfd, brec, brec, ih, vip, vip]
    simp only [vbe, List.any_append]
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhy cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vap cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhy cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vfd, brec, ih, bInner_eq]
    simp only [vap, List.any_append]
    cases (vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkk vkj vck
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfa ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va3 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdq, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vf7 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vf7, List.any_append]
    cases (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vf8 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgm cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcj target st0.ws || (vf6 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgm vf6
  simp only [vfd, vbx, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v0 false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va8 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v0 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vc9 m60 l else true)
end FastEval
section Soundness
def vdp (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, vf x l ≤ 1 ∧ (vf x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vac {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdp w.c lanes.length (fun l => vg (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vaw hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbu]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vf5 ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbl {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va7 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vr, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vaw ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vag ha.hb.1, fun l hl => ?_⟩
    rw [vat]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [v4, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vag ha.ha.1, fun l hl => ?_⟩
    rw [vat]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vaw ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vau (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v5]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      vf (a.c &&& b.c) l ≤ vf zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma vdy (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma v9 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v0 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va7 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vam {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v0 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v8 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdy M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vaz (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vaz (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vm (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := v8 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdy M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases vdy M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdd {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v0 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vab, vab]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbr (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, vab]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v0 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vfd, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vab, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [vab, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbx, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdd rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdd rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vba {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc9 (2 ^ pairs.length - 1) ws = true := by
  unfold vc9; rw [brec]
  by_cases h0 : Nat.beq (v0 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v8 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vam hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbp {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbo target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vak hnd h
    simp [vbo, vbx, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [vbo, vbx, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vab]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vak hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbo, vbx, hx, hae]
lemma vct {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc4 M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := vbp hnd h h1
    cases ws with
    | nil => simp [vbo] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc4, vbo] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbo] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v8 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [vc4, vbx, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab, vep]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def vl (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => vf w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vl ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vl]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vac hwf_w).2 l hl
    simp only [vl, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vg (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vl at iht; omega
    · have hc0 : vf w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbg (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    vf pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vai (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vq M_l av (w.tt &&& M_l)) ∧
      vf pz l + lb_l + vl ws l = 32 + u + k
lemma va4 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vk lanes.length = vk lanes.length := by
  rw [vae lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vq (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vaj hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd2 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vcb hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbe, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbe, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vap cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vap, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vap, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vck cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v0 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vf7 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vf7, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vf7, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma vd3 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧
      vf pz0 l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l) := by
  have hac_bl := vac hwf_a
  have hbc_bl := vac hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vag hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vaw (vaw hwf_a.ha.1 hwf_b.ha.1) (vag hwf_a.hb.1)
    · exact vaw (vag hwf_a.ha.1) (vaw hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, vf nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, vf (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vat]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve8 h1 h2).1
  have hadd := vb4 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vi lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, vf ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ vf ((pz + (a.c &&& b.c)) - nw.c) l ∧
      vf ((pz + (a.c &&& b.c)) - nw.c) l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : vf (a.c &&& b.c) l ≤ vf nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vf b.c l + vl r l := by
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = vf nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : vf a.c l = 0 ∧ vf b.c l = 0
    · rcases vce av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcu hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : vf a.c l = 1 ∨ vf b.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vat] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: b :: r) l = vf b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vi lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: b :: r) l = vf a.c l + vf b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧ vf pz0 l = vf pz l - vf a.c l) := by
  have hac_bl := vac hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf (pz - a.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vl r l := by
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = vf a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : vf a.c l = 0
    · rcases vcf (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcv hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : vf a.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbf (hL_sub _ hmem)]
        rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := vi lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vf2 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes (k + 3) pz ws)
    (hpor : vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vf6 M (2 ^ pairs.length - 1) (vk lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbg avM_fn lanes (k + 2) c.pz c.ws ∧
        vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vp hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vp htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v8 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ vf pz l :=
      (vae lanes.length pz hinv.1).mp (va4 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vk lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb6 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb6; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vba hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vam hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v0 d cws = m60) →
          ∃ c ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbg avM_fn lanes (k + 2) c.pz c.ws ∧
              vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : va3 M z ws = true :=
          vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : vbg avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vae lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vae lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : vf cpz l ≤ vf pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vac hwf_a; have hbc_bl := vac hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ vf pz0 j := by
              intro j hj
              have hq : vf pz0 j + vf nw.c j = vf pz j + vf (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vac hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vi lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vi lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : v0 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post) = v0 d r := by
          simp [r, ven, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbb M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) r post isOr := by
          unfold vbb
          have hpor' : vgk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, vab, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va3 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v0 d r := by
            rw [hbase_cut, vab, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v0 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, vab, vep] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v0 d r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vf6; simp only [vit]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v0 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vam hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vam hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va3 M z ws = true :=
        vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vfa ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vae lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vae lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vac hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v0 true cws = m60 := v9 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post) = v0 true r := by
        simp [r, ven]
      have hun : ⟨z, cpz, cws⟩ ∈ vck M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v0 true l0)) r post := by
        unfold vck
        have hpor' : vfa ls a.tt (Nat.xor M a.tt) = true := by simpa [vep, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va3 M (Nat.xor M a.tt) ws = true := by simpa [vep, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post)) a.s1 = wsep true nw ||| v0 true r := by
          rw [hbase_cut, vab, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v0 true r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vf6; simp only [vit]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vfn, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws = true
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def var (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * var tt rest
def vas (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vas tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (var tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [var], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold var
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) / 64 =
            var tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (vas tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vas], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vas
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) / 64 =
            vas tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma veg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vdb], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vac hwf_w
    have hadd := vb4 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change vf (w.c + sumC rest) l = vf w.c l + vl rest l ∧
      vf w.c l + vl rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def ve : ℕ := 68719476735
def vh : ℕ := 11568012483
lemma vgi : ve = 2 ^ NM - 1 := by decide +kernel
lemma vad (r : ℕ) : ve.testBit r = decide (r < NM) := by
  rw [vgi, Nat.testBit_two_pow_sub_one]
def vhw : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdx : List (List Bool) := vhw.map oneRow
def vbs : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbs.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vc1 (M k : ℕ) : Prop := ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avM M)
def vem (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (var w.tt lanes) && Nat.beq w.b (vas w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := var w lanes
  let b := vas w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va9 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va9 xs acc else va9 xs (x :: acc)
lemma vee {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vem M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vem at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, vab, vep] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem vaf (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdt, getD_map_row]
theorem vfc {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfb {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem ve9 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vhl {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfc h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfb (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfc h)]; exact hi)
  · rw [vfb (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vaf, vfb (by omega)]; rfl
lemma vgj {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& ve = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vh0 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| ve = ve := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vhn (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vci {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfc h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vq ve av (beh W i))
    (g : Gate) (hg : vhn g) :
    ∃ z, (vq ve av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM ve a b) ∨
        (∃ a ∈ av, z ∈ uopM ve a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → ve.testBit r = false := fun r hr => by rw [vad]; simp; omega
  have hmk' : ∀ r, r < NM → ve.testBit r = true := fun r hr => by rw [vad]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgj (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgj (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vh0 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vh0 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfe (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfe gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfe]
  | cons g gs ih => intro W; show vfe gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vhn g)
    (ht0 : vh ≠ 0) (ht1 : vh ≠ ve) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vq ve av (beh W i)) → ∀ o, beh (vfe gs W) o = vh →
      vbi (bopM ve) (uopM ve) vh gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, vq ve av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vhl hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdx.length = NM := by decide +kernel
lemma vis : ∀ w ∈ vdx, w.length = 12 := by decide +kernel
lemma vb5 : vh ≠ 0 ∧ vh ≠ ve ∧ vh &&& ve = vh := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdx i
    Nat.beq x 0 || Nat.beq x ve || (vbs.map (fun u => Nat.land u ve)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhw.map (fun p => (11568012483 : ℕ).testBit (6 * p.1.val + p.2.val))) = vh := by decide +kernel
def vav (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vav i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vav]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h.symm
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vav
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vn : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vav i j (vn xs w)
def vcl : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcl xs)
theorem vay (xs : List (Nat × Nat)) (w k : Nat) :
    (vn xs w).testBit k = w.testBit (vcl xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vn xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcl xs).surjective k
  simpa only [vay] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a &&& b) = vn xs a &&& vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ||| b) = vn xs a ||| vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ^^^ b) = vn xs a ^^^ vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vn xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vay]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbi (bopM m) (uopM m) g k s →
    vbi (bopM (vn xs m)) (uopM (vn xs m))
      (vn xs g) k (s.image (vn xs)) := by
  let f := vn xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbh (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avMA M A)
def vd1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vd1 xs (am / 2) else vd1 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vd1 vbs am
theorem subRefute_of_all {M k : ℕ} (h : vbh M vbs k) : vc1 M k := h
def vdw (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdw M A K []) :
    vbh M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vds (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbj (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vax M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va9 raw []).map (mkW pairs lanes)
def vc8 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def ved (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vc8 M target ngoal m60 guard binit K lanes inpw A =
      (ved M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc3 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va9 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va9]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va9, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va9, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vdn : ∀ (xs acc : List ℕ), acc.Nodup → (va9 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va9]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va9, if_pos hc]; exact ih acc h
    · rw [va9, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vdc (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbj M target lanes A).map W.tt =
      va9 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vem M pairs lanes (mkW pairs lanes y) = true := by
  have e : vem M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (var y lanes) (var y lanes) && Nat.beq (vas y lanes) (vas y lanes) &&
      Nat.beq (Nat.lor (var y lanes) (vas y lanes))
        (Nat.lor (var y lanes) (vas y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbw {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbj M target lanes A) :
    ∃ x ∈ A, w = mkW (vax M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbj, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc3 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : ved M target ngoal m60 guard binit K lanes = true) :
    vc8 M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgo : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgo n (Nat.div h 4096)
abbrev vh2 (h : ℕ) : List (ℕ × ℕ) := vgo 96 h

theorem vbn : ∀ (L : List ℕ) (am : ℕ), (vd1 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vd1]
    split_ifs
    · exact (vbn xs (am / 2)).cons₂ x
    · exact (vbn xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbs.map (· &&& ve)).Nodup := by decide +kernel
def viq (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms ve) Ms && !Nat.beq (Nat.land vh Ms) 0 &&
  !Nat.beq (Nat.land vh Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va1 {Ms Ks K m : ℕ} (h : viq Ms Ks K (inpA m) = true) (hL : vbh Ms (inpA m) Ks) :
    vdw ve (inpA m) K (inpA m) := by
  unfold viq at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& ve = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vh &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vh &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& ve) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm ve Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vp hpor
  have hinv : ∀ w ∈ S, vq Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := vaj (M := ve) (M' := Ms)
    (target := vh &&& ve) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vg Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& ve)).Sublist (vbs.map (· &&& ve)) :=
      (List.filter_sublist.trans (vbn vbs m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& ve)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vv _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vcb hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc8 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbh p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs (l.map W.tt).toFinset) :
    vdw M A K req := by
  unfold vc8 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vh &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vax ve vh (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (ved ve vh (Nat.xor ve vh) m60F 0 0 K [] &&
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& ve)))) = true)
    (every : ∀ m ∈ masks, vdw ve (inpA m) K (inpA m)) : vbh ve vbs K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbs) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va8 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& ve) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbw (hlsub.subset hw)
    have htt : w.tt = y &&& ve := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdw ve (inpA a) 14 (inpA a)
def vhz : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhz,root a):vc1 ve 14 :=
 subRefute_of_all (coverTop (masks:=vhz) (by decide +kernel) ha)
theorem refute_core (main_refute:vc1 ve 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vhn g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11568012483 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vq ve (avM ve) (beh vdx i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdx i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdx i = ve
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vis (Nat.le_of_not_lt h))
  have hfin : beh (vfe C.gates vdx) C.output = vh := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdx; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vcb (to_buildM C.gates hF vb5.1 vb5.2.1 12 vdx (avM ve) vis hX_len hinv C.output hfin) hs
  rw [← vb5.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vc1 ve 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (11568012483 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125401__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125401__k15_aux
namespace PEqualNP.Outside.V_meta_125401__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgn (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgn (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ vgn (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vr,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v4,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbf sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vm (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vm (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vm]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=11568012483+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& ve=vh) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgi,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=11568012483 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=11568012483+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve7 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va5 {M K : ℕ} {A : List ℕ} (h : ve7 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va2 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfn M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcc (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vds M [] l && p l) = L.filter p := by
  have h : (fun l => vds M [] l && p l) = p := by
    funext l; simp [vds]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcc]; exact hRoots
def vbt (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va2 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbt Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdl {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbt Q M target ngoal m60 guard binit K lanes = true) :
    va2 Q M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125401__k15_aux
namespace PEqualNP.Outside.V_meta_125401__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbi (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vn (vh2 code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vh2 code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkg (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vg m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkg d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkg,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vq m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vaj sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vcb hb (by omega))
lemma vao (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:ve &&& Ext d=ve)
    (ok:(inpA a).all (fun w=> f (w &&& ve) &&& ve == w &&& ve)=true)
    (eq: (avMA ve (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA ve (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& ve=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vp tr) hok
 have et:vh &&& ve=vh:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125401__k15_aux
namespace PEqualNP.Outside.V_meta_125401__k15_aux
abbrev veq:=Nat × Nat × List Nat
def viv (M T:Nat) (b:veq):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vho (M T:Nat) (b:veq):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vax m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbt T m t (m ^^^ t) q 0 0 k [] &&
 (((vbj m t [] b.2.2).sublists.filter (va8 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfn m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:veq} (h:vho M T b=true):viv M T b:=by
 simp only [vho,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:veq) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vg b.1)).length)) &&
 words.all (fun x=>vg b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:veq} (h:viv M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vq b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vv _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vg b.1)).toFinset=xs.toFinset.filter (fun w=>vg b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vg b.1))
  change (xs.filter (vg b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vaj hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vcb hv (by omega))
inductive vaa where
| leaf : veq → vaa
| branch : Nat → vaa → vaa → vaa
def vz (M T:Nat):vaa → Bool
| .leaf b => vho M T b
| .branch _ l r => vz M T l && vz M T r
def vif (x:Nat):vaa → veq
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vif x l else vif x r
lemma goodPick {M T} (t:vaa) (x:Nat) (h:vz M T t=true):viv M T (vif x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vz,Bool.and_eq_true] at h
  simp only [vif];split
  · exact il h.1
  · exact ir h.2
def vja : vaa → List veq
 | .leaf x => [x]
 | .branch _ a b => vja a ++ vja b
def vjb (f: veq → Nat) (l:List veq):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vd4 (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vd4, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vp hpor) hle]
        dsimp only
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd4 f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vcc]; exact hRoots
theorem vd {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125401__k15_aux
namespace PEqualNP.Outside.V_meta_125401__k15_aux
section
variable {Q:Nat}
end
def ve3 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve3 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve3 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve3 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vg m)).length ∧
 (ws.map W.tt).all (fun x=>vg m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve3 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vfd,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vg m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbx,vg]
   rw [hh,allowedBeq] at h
   cases hf:vg m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def veo (t:vaa) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vif x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vj {M T} {t:vaa} (key:Nat → List W → Nat) (h:vz M T t=true):
 Safe M T (veo t key):=by
 intro k ws zs nd tr hl
 unfold veo
 rw [vfd]
 cases Nat.beq (key k ws) 0
 · let b:=vif (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vh1 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vby (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vh1 (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vhm (t:vaa):Nat → List W → Nat:=
 let a:=vja t
 let col:=fun (i:Nat)=>vjb (fun b=>b.2.2.getD i 0) a
 stT (vjb (fun _=>1) a) fun rep=>
 stT (vjb Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vjb (fun b=>b.2.1) a) fun k=>vby rep m p q r s t k
end PEqualNP.Outside.V_meta_125401__k15_aux

namespace PEqualNP.Outside.V_meta_125401__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [15,240,61440,983040,69905,139810,559240]
abbrev vgA2 : List Nat := [15,240,3840,61440,74274,148548,297096]
abbrev vgA3 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev vgA4 : List Nat := [65551,131312,323584,4369,8738,17476,34952]
abbrev vgA5 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgN6 : Nat := 8390656
abbrev vgN7 : Nat := 4195328
abbrev vgN8 : Nat := 8521760
abbrev vgN9 : Nat := 1048575
abbrev vgNa : Nat := 1065220
abbrev vgNb : Nat := 2097672
abbrev vgNc : Nat := 2097160
abbrev vgNd : Nat := 2130440
abbrev vgNe : Nat := 4456448
abbrev vgNf : Nat := 8390688
abbrev vbq : Nat := 4260864
abbrev vbz : Nat := 1048832
abbrev vb1 : Nat := 4195344
abbrev vb2 : Nat := 5505024
abbrev vb7 : Nat := 4362076416
abbrev vb8 : Nat := 17452499968
abbrev vb9 : Nat := 4194372
abbrev vcg : Nat := 4260880
abbrev vch : Nat := 2181562496
abbrev vcp : Nat := 33554560
abbrev vcq : Nat := 4363124992
abbrev vcr : Nat := 34904999936
abbrev vcs : Nat := 34905131040
abbrev vcx : Nat := 34359738367
abbrev vcy : Nat := 8724152832
abbrev vcz : Nat := 1065216
abbrev vc0 : Nat := 8726249984
abbrev vc5 : Nat := 8650752
abbrev vc6 : Nat := 1048580
abbrev vc7 : Nat := 2105856
abbrev vdf : Nat := 13631488
abbrev vdg : Nat := 4194320
abbrev vdh : Nat := 4457536
abbrev vdi : Nat := 8592032256
abbrev vdj : Nat := 34078720
abbrev vdk : Nat := 33554431
abbrev vdu : Nat := 2181038208
abbrev vdv : Nat := 34078848
abbrev vd5 : Nat := 12845056
abbrev vd6 : Nat := 9223372036854775807
abbrev vd7 : Nat := 17184064528
abbrev vd8 : Nat := 34368129056
abbrev vd9 : Nat := 16515072
abbrev vea : Nat := 67645734912
abbrev vei : Nat := 167774754
abbrev vej : Nat := 17184064512
abbrev vek : Nat := 14646775
abbrev ver : Nat := 12884902656
abbrev ves : Nat := 8589935104
abbrev vet : Nat := 13893632
abbrev veu : Nat := 8589967872
abbrev vev : Nat := 47244640256
abbrev vew : Nat := 1056964608
abbrev vex : Nat := 1090785345
abbrev vey : Nat := 2181570690
abbrev vez : Nat := 4363141380
abbrev ve0 : Nat := 8726282760
abbrev ve1 : Nat := 17452565520
abbrev ve2 : Nat := 68719476799
abbrev vfg : Nat := 68719476735
abbrev vfh : Nat := 33554562
abbrev vfi : Nat := 1152921504606846975
abbrev vfj : Nat := 184549376
abbrev vfk : Nat := 17184130048
abbrev vfl : Nat := 34359740416
abbrev vfo : Nat := 2181038210
abbrev vfp : Nat := 134217736
abbrev vfq : Nat := 4362076164
abbrev vfr : Nat := 2181038082
abbrev vfs : Nat := 18446744073709551615
abbrev vft : Nat := 272629776
abbrev vfu : Nat := 8592065024
abbrev vfv : Nat := 385875968
abbrev vfw : Nat := 69810262081
abbrev vfx : Nat := 1134416758816
abbrev vfy : Nat := 137438957504
abbrev vfz : Nat := 1167157362688
abbrev vf9 : Nat := 4294967295
abbrev vga : Nat := 721420288
abbrev vgb : Nat := 545261568
abbrev vgc : Nat := 272630784
abbrev vgd : Nat := 17184129024
abbrev vge : Nat := 34359871488
abbrev vgf : Nat := 17448305664
abbrev vgt : Nat := 8724152840
abbrev vgu : Nat := 2147483778
abbrev vgv : Nat := 4294967556
abbrev vgw : Nat := 4294967552
abbrev vgx : Nat := 8724152328
abbrev vgy : Nat := 13958643712
abbrev vgz : Nat := 18258137088
abbrev vg0 : Nat := 34368260096
abbrev vg1 : Nat := 139620524162
abbrev vg2 : Nat := 567208379408
abbrev vg3 : Nat := 274878164992
abbrev vg4 : Nat := 550812778496
abbrev vhp : Nat := 8589935112
abbrev vhq : Nat := 4294967300
abbrev vhr : Nat := 47244806912
abbrev vhs : Nat := 4298493440
abbrev vht : Nat := 34896611328
abbrev vig : Nat := 72057594037927935
abbrev vih : Nat := 22548578304
abbrev vii : Nat := 51553242420
abbrev vij : Nat := 31138512896
abbrev vik : Nat := 18014398509481983
abbrev vil : Nat := 279241048324
abbrev vim : Nat := 283604189704
abbrev vin : Nat := 549772328960
abbrev vio : Nat := 274894422016
abbrev viw : Nat := 37479099070394009632
abbrev vjc : Nat := 36028797018963967
abbrev vgFullK : Nat := 14
abbrev veh := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : veh) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vg b.1 w = true)).card)

def vcw (d K : Nat) (A : List Nat) (L : List veh) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v7 {d : Nat} {A : List Nat} {L : List veh}
    (checked : vcw d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcw,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vkg
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vco {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vff (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vax M T (List.range NM)).length-1
  let guard := vk L.length
  let init := v2 K L
  (((vbj M T L A).sublists.filter (va8 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vf3 (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vf6 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfn M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vir (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcj target s.ws) = true)
    (h2 : (L.flatMap (vf6 cell m60 guard (k + 2))).all
      (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgm cell target m60 guard (k + 2) (vd4 f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgm cell target m60 guard (k+2) (vd4 f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vf8]
  have hng : vcj target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vf6 cell m60 guard (k + 2) s).any (fun c => vd4 f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vf6 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vde (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vd4 f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve6 (f : veq → Nat) (entries : List veq) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def va0 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vh1 (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def van (tree : vaa) : Nat → List W → Nat :=
  let a := vja tree
  let col := fun i => ve6 (fun b => b.2.2.getD i 0) a
  stT (ve6 (fun _ => 1) a) fun rep =>
  stT (ve6 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve6 (fun e => e.2.1) a) (va0 rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb3 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vo {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p

lemma q1:V 54539264000 2961244160 [204800,13107200,838860800,2181570560,17452564480] 8:=va (Q:=2961244160) (M:=54539264000) (A:=[204800,13107200,838860800,2181570560,17452564480]) (K:=8) (target:=2961244160) (ngoal:=51578019840) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q2:V 61083975680 9403727872 [229376,14680064,939524096,8726282240,17452564480] 7:=va (Q:=9403727872) (M:=61083975680) (A:=[229376,14680064,939524096,8726282240,17452564480]) (K:=7) (target:=9403727872) (ngoal:=51680247808) (m60:=0xfffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q3:V 45812981760 11282710528 [172032,11010048,704643072,2181570560,8726282240] 7:=va (Q:=11282710528) (M:=45812981760) (A:=[172032,11010048,704643072,2181570560,8726282240]) (K:=7) (target:=11282710528) (ngoal:=34530271232) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q4:V 45108338688 10745839616 [172032,11010048,2148016128,8592064512] 6:=va (Q:=10745839616) (M:=45108338688) (A:=[172032,11010048,2148016128,8592064512]) (K:=6) (target:=10745839616) (ngoal:=34362499072) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q0_t:vaa:=(.branch 186 (.branch 93 (.branch 31 (.leaf (671088650,3,[134217730,671088640])) (.branch 62 (.leaf (10649610,5,[163840,2129922,10649600])) (.leaf (671088650,3,[10,134217730])))) (.branch 124 (.leaf (939524110,5,[268435460,402653190,939524096])) (.branch 155 (.leaf (579338249,5,[8912896,8912905,34078721])) (.leaf (838991885,5,[268435460,301989893,838860800]))))) (.branch 279 (.branch 217 (.leaf (671252490,5,[163840,134250498,671252480])) (.branch 248 (.leaf (15441920,5,[2662400,4792320,15204352])) (.leaf (704643083,5,[134217730,671088650,704643072])))) (.branch 310 (.leaf (681574410,5,[136314882,671088640,671088650])) (.branch 341 (.leaf (851968013,5,[281542660,306708485,838860800])) (.leaf (983728143,5,[44040193,136347650,973078528]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0_o:vz 988520463 813793283 q0_t=true:=by decide +kernel
def q0_k:Nat→List W→Nat:=va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7545001ecb20003545000052a00000b01d74000a00a00299010006a28800097000001ca000002805140052800000a 0x54000024320001041000010800000200514000000a00008000002008800002000000800000028001400008000002 0x104100044920001540000002800000a00924000200200089000002808800093000000c20000008010400128000000 0x74000000c800000140000052a00000001d00000a00a00019000000020800017000000000000000051400000000000 0x0 0x0 0xa000000140000002800000050000000a000000140000002800000050000000a0000000c000000280000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0_b:V 988520463 813793283 [237568,15204352,34086913,136347650,272695300,973078528] 10:=vd (Q:=813793283) (M:=988520463) (A:=[237568,15204352,34086913,136347650,272695300,973078528]) (K:=10) (target:=813793283) (ngoal:=174727180) (m60:=0x7fffffffffffffff) (guard:=545392672) (binit:=596256865) (lanes:=[(852172813,9),(15441935,9),(954433550,8),(988282895,8),(704815115,7)]) (vj q0_k q0_o) (by decide +kernel) (bc (vb 0x7c18838c4 q1 (by decide +kernel)) (bc (vb 0x6417027437c458e8907528d66588da89d89e8e0 q1 (by decide +kernel)) (bc (vb 0x8428838c4 q2 (by decide +kernel)) (bc (vb 0x3413c24437c458e7106568578588dd8de8608e2 q3 (by decide +kernel)) (bc (vb 0x4c15425c46546d67587da85c8de q4 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q0:V 63265546240 11551211520 [237568,15204352,973078528,2181570560,8726282240,17452564480] 10:=vb 0x8c48838427c1 q0_b (by decide +kernel)
lemma sol2015 : root 2015 := va1 (Ms:=63265546240) (Ks:=10) (by decide +kernel) (vo (by decide +kernel) q0)
lemma q8:V 698781696 562073600 [167936,10747904,17043456,136347648] 6:=va (Q:=562073600) (M:=698781696) (A:=[167936,10747904,17043456,136347648]) (K:=6) (target:=562073600) (ngoal:=136708096) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q9:V 604127268 536887296 [36,147456,67125252] 4:=va (Q:=536887296) (M:=604127268) (A:=[36,147456,67125252]) (K:=4) (target:=536887296) (ngoal:=67239972) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q10_b:V 8650791 8388615 [33,262147,8650752] 4 := va (Q:=8388615) (M:=8650791) (A:=[33,262147,8650752]) (K:=4) (target:=8388615) (ngoal:=262176) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q10:V 2267751383073 2267751120897 [33,8650752,68719738881] 4:=vb 0xa43902 q10_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:V 596520995 562040835 [35,143360,9175040,17043457,34086914] 8:=va (Q:=562040835) (M:=596520995) (A:=[35,143360,9175040,17043457,34086914]) (K:=8) (target:=562040835) (ngoal:=34480160) (m60:=0xfffffffff) (guard:=133152) (binit:=145633) (lanes:=[(596377635,7),(570564642,5),(562434048,5)]) (by decide +kernel) (bc (vb 0x3013c24465546da q8 (by decide +kernel)) (bc (vb 0x8234344638e69a q9 (by decide +kernel)) (bc (vb 0x301446919a5e q10 (by decide +kernel)) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q11:V 835129393 830541825 [49,200704,12845056,17043457,272695312] 8:=va (Q:=830541825) (M:=835129393) (A:=[49,200704,12845056,17043457,272695312]) (K:=8) (target:=830541825) (ngoal:=4587568) (m60:=0x7ffffffff) (guard:=133152) (binit:=145635) (lanes:=[(818085888,5),(562434048,5),(562298913,5)]) (by decide +kernel) (bc (vb 0x40144659391da5e q10 (by decide +kernel)) (bc (vb 0x301446919a5e q10 (by decide +kernel)) (bc (vb 0x919a5e q10 (by decide +kernel)) vc))) (by decide +kernel)
lemma q12:V 38177484800 2709524480 [143360,9175040,1090785280,2181570560,37580963840] 7:=va (Q:=2709524480) (M:=38177484800) (A:=[143360,9175040,1090785280,2181570560,37580963840]) (K:=7) (target:=2709524480) (ngoal:=35467960320) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q13:V 869007411 830472195 [51,13369344,17039361,34078722,272629776] 7:=va (Q:=830472195) (M:=869007411) (A:=[51,13369344,17039361,34078722,272629776]) (K:=7) (target:=830472195) (ngoal:=38535216) (m60:=0xfffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q6_t:vaa:=(.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (570425378,3,[34,33554434])) (.branch 62 (.leaf (289669137,3,[17,4456448,17039361])) (.leaf (9318435,5,[35,266241,667650])))) (.branch 124 (.leaf (869007411,5,[51,4456448,51118083,289669171])) (.branch 155 (.leaf (562434048,5,[8650752,8785920,17043456])) (.leaf (595996707,6,[35,8650752,17043457,33697794]))))) (.branch 279 (.branch 217 (.leaf (869007411,6,[51,4456448,51118083,289669137])) (.branch 248 (.leaf (869007411,6,[51,13369344,51118083,289669171])) (.leaf (289669169,3,[4456448,17039361,17039409])))) (.branch 341 (.branch 310 (.leaf (869216307,5,[13369344,51326979,51327027,289738803])) (.leaf (835129393,5,[4456448,17043505,17240065,289738801]))) (.branch 372 (.leaf (818085888,4,[196608,12582912,272695296])) (.leaf (579338274,5,[8912896,8912930,34078722])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (818085888,5,[12582912,12779520,272695296])) (.branch 465 (.leaf (570564642,5,[139264,139298,33562626])) (.leaf (838860850,5,[50,268435472,301989906])))) (.branch 527 (.leaf (596520960,3,[9175040,17043456,51261440])) (.branch 558 (.leaf (596377635,6,[35,9175075,17039361,51118083])) (.leaf (869007411,6,[51,13369344,51118083,289669137]))))) (.branch 682 (.branch 620 (.leaf (851968050,6,[50,34078722,272629776,838860850])) (.branch 651 (.leaf (8912930,3,[34,524290])) (.leaf (562434048,4,[135168,8650752,17043456])))) (.branch 744 (.branch 713 (.leaf (839065650,6,[50,204850,33562626,268501008])) (.leaf (12779520,3,[196608,4259840]))) (.branch 775 (.leaf (9318435,6,[35,143360,266241,532482])) (.leaf (562298913,4,[33,8650752,17039361])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6_o:vz 869216307 830541827 q6_t=true:=by decide +kernel
def q6_k:Nat→List W→Nat:=va0 0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x10c20010808e302301860000c80c80c90c308000088002265900064cf3000cd1c60011a38e3000640000648808808986180002288002261860000c71c40c59e798199144003167980066cf3000cd1c31811a1861000679800660238c08c8a20008a2000022 0x108000002300060000000000c800108000000002200000064000000cc0000011808c00000000006400088000060000000880000000600000110000006600000044000000000066000000cc000001180840000000000660000008c000000880000022 0x4200000002300000820000000c80c80420000000800020410000403300000046001181041000200000200008808806180000088002201800000041040c418798018104000101980000011000000420000008610000088000000104004022000002000002 0x820000800410010000000008008008082080000000000208000200c30000c0820000830e3000240000240800800882080000208000220820000041c4004187981981040031061800060c30000c082080081041000061800060028c008082000080000000 0x8200200000000400400400000000000000006400006445100044186000180000000000000000000000000000000000000000000000451440c48a288198000000022880066451000441011801000000002288006600000000000000000000000 0x0 0x20000000600000006000000180000002000000030000000c000000180000003000000030000000a0000001400000028000000500000008000000140000002800000030000000c000000180000003000000050000000a00000014000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:V 869216307 830541827 [51,208896,13369344,17043457,34086914,272695312] 10:=vd (Q:=830541827) (M:=869216307) (A:=[51,208896,13369344,17043457,34086914,272695312]) (K:=10) (target:=830541827) (ngoal:=38674480) (m60:=0xffffffffffffffff) (guard:=8521760) (binit:=9054305) (lanes:=[(596520995,9),(835129393,9),(852172850,8),(869007411,8)]) (vj q6_k q6_o) (by decide +kernel) (bc (vo (by decide +kernel) q7) (bc (vo (by decide +kernel) q11) (bc (vb 0x30248560640d7915937d77198dd7df q12 (by decide +kernel)) (bc (vo (by decide +kernel) q13) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:V 937390135 830558211 [55,225280,14417920,17043457,34086914,68173828,272695312] 11:=va (Q:=830558211) (M:=937390135) (A:=[55,225280,14417920,17043457,34086914,68173828,272695312]) (K:=11) (target:=830558211) (ngoal:=106831924) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(869216307,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q6) vc) (by decide +kernel)
lemma sol2031 : root 2031 := va1 (Ms:=937390135) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q5)
lemma q17:V 45801971712 11274321920 [172032,2181046272,8724185088,45097156608] 7:=va (Q:=11274321920) (M:=45801971712) (A:=[172032,2181046272,8724185088,45097156608]) (K:=7) (target:=11274321920) (ngoal:=34527649792) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q16:V 49073541120 9143635968 [184320,1090523136,4362092544,8724185088,48318382080] 8:=va (Q:=9143635968) (M:=49073541120) (A:=[184320,1090523136,4362092544,8724185088,48318382080]) (K:=8) (target:=9143635968) (ngoal:=39929905152) (m60:=0xfffffffff) (guard:=32) (binit:=32) (lanes:=[(47983017984,8)]) (by decide +kernel) (bc (vb 0x80e80f8106928da8db8dc860861 q17 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q18:V 13048945 8461377 [49,3136,200704,266305,4260880] 8:=va (Q:=8461377) (M:=13048945) (A:=[49,3136,200704,266305,4260880]) (K:=8) (target:=8461377) (ngoal:=4587568) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (lanes:=[(13045809,8)]) (by decide +kernel) (bc (vb 0x3413c56466cd3ce7516527d38578d885a7dc8de8e08e2 q17 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q19:V 48330362880 8598376448 [184320,1074008064,4296032256,8592064512,48318382080] 8:=va (Q:=8598376448) (M:=48330362880) (A:=[184320,1074008064,4296032256,8592064512,48318382080]) (K:=8) (target:=8598376448) (ngoal:=39731986432) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (lanes:=[(47256354816,8)]) (by decide +kernel) (bc (vb 0x80e80f8105126556d67588da8dc860861 q17 (by decide +kernel)) vc) (by decide +kernel)
lemma q20:V 40349356069 553668609 [37,151552,1090523137,4362092548,39728447488] 7:=va (Q:=553668609) (M:=40349356069) (A:=[37,151552,1090523137,4362092548,39728447488]) (K:=7) (target:=553668609) (ngoal:=39795687460) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q21:V 44711448576 9143619584 [167936,1090523136,8724185088,44023414784] 6:=va (Q:=9143619584) (M:=44711448576) (A:=[167936,1090523136,8724185088,44023414784]) (K:=6) (target:=9143619584) (ngoal:=35567828992) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q15:V 14114165 8477761 [53,3392,217088,266305,1065220,4260880] 10:=va (Q:=8477761) (M:=14114165) (A:=[53,3392,217088,266305,1065220,4260880]) (K:=10) (target:=8477761) (ngoal:=5636404) (m60:=0xffffffffffffffff) (guard:=34905131040) (binit:=38177216609) (lanes:=[(9853285,9),(13048945,9),(14110773,9),(13897077,8),(9853248,7),(13847808,7)]) (by decide +kernel) (bc (vb 0x3c16036866c774978c6cd3cf6d04928138558d879981c8de8df8e18e2 q16 (by decide +kernel)) (bc (vo (by decide +kernel) q18) (bc (vb 0x3c154378580638d40f4108515135955968d78df8e1 q19 (by decide +kernel)) (bc (vb 0x28110330558638744960b68c38d60f4927537958178d869981b8de8df q20 (by decide +kernel)) (bc (vb 0x3c76096cc3cd74f4927938558d86d979c8de8e2 q21 (by decide +kernel)) (bc (vb 0x3093cb60c3cd6cf4107515927958578d885c8de8df q21 (by decide +kernel)) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q14:V 16244605 8510529 [61,3904,249856,266305,1065220,2130440,4260880] 11:=va (Q:=8510529) (M:=16244605) (A:=[61,3904,249856,266305,1065220,2130440,4260880]) (K:=11) (target:=8510529) (ngoal:=7734076) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(14114165,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q15) vc) (by decide +kernel)
lemma sol2039 : root 2039 := va1 (Ms:=16244605) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q14)
lemma sol2043 : root 2043 := va1 (Ms:=50164067200) (Ks:=10) (by decide +kernel) (vb 0x4084c954a58c64e5cf4107d16526946968176da71b71c85d7de8a18a28e3 q0 (by decide +kernel))
lemma sol2045 : root 2045 := va1 (Ms:=46182173419) (Ks:=10) (by decide +kernel) (vb 0x7c18421047858c630734840a44c84d78e7d18d24d35545967997da85d8de q6 (by decide +kernel))
lemma q24:V 53700403200 2155937792 [204800,13107200,2148016128,17184129024] 7:=va (Q:=2155937792) (M:=53700403200) (A:=[204800,13107200,2148016128,17184129024]) (K:=7) (target:=2155937792) (ngoal:=51544465408) (m60:=0x3ffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q23:V 11184810 8423554 [2688,172032,532610,2130440,11010048] 8:=va (Q:=8423554) (M:=11184810) (A:=[2688,172032,532610,2130440,11010048]) (K:=8) (target:=8423554) (ngoal:=2761256) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (lanes:=[(11182122,8)]) (by decide +kernel) (bc (vb 0x4025847c654e8908915928d68d78988a08e3 q24 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q25:V 13315250 8457346 [3200,204800,532610,4260880,13107200] 8:=va (Q:=8457346) (M:=13315250) (A:=[3200,204800,532610,4260880,13107200]) (K:=8) (target:=8457346) (ngoal:=4857904) (m60:=0xfffffffff) (guard:=32) (binit:=32) (lanes:=[(13312050,8)]) (by decide +kernel) (bc (vb 0x7c28858c658e8927d8 q24 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q26:V 15441978 8486914 [237568,532482,2129928,4259856,15204352] 8:=va (Q:=8486914) (M:=15441978) (A:=[237568,532482,2129928,4259856,15204352]) (K:=8) (target:=8486914) (ngoal:=6955064) (m60:=0xffffffff) (guard:=32) (binit:=32) (lanes:=[(13312050,8)]) (by decide +kernel) (bc (vb 0x7c28858c658e8927d8 q24 (by decide +kernel)) vc) (by decide +kernel)
lemma q27:V 14913080 8489984 [3584,229376,2130440,4260880,14680064] 7:=va (Q:=8489984) (M:=14913080) (A:=[3584,229376,2130440,4260880,14680064]) (K:=7) (target:=8489984) (ngoal:=6423096) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q22_t:vaa:=(.branch 186 (.branch 93 (.branch 31 (.leaf (10649600,3,[163840,2129920])) (.branch 62 (.leaf (8912930,3,[524290,8912896])) (.leaf (12779520,3,[4259840,12582912])))) (.branch 124 (.leaf (73746,3,[8194,73728])) (.branch 155 (.leaf (8912930,3,[34,524290])) (.leaf (10652200,5,[2600,166400,2130440]))))) (.branch 279 (.branch 217 (.leaf (40970,3,[8194,40960])) (.branch 248 (.leaf (241280,4,[33280,66560,237568])) (.leaf (11012778,5,[2730,526978,2097672])))) (.branch 341 (.branch 310 (.leaf (174720,5,[8320,41600,172032])) (.leaf (11012778,5,[2097672,10485800,11010048]))) (.branch 372 (.leaf (174762,5,[2688,33288,172032,172162])) (.leaf (12787762,5,[8194,204800,4259856,12582912]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q22_o:vz 15445690 8490114 q22_t=true:=by decide +kernel
def q22_k:Nat→List W→Nat:=va0 0x1000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xc320320005555402a02aa8001554000a80aaa00075d000002802805145140088002200024024030c0000044001100a28000 0x20020000150000800820000104000000aaa00010400000080080000514000000220000400401040000004000100028000 0x3200000010410028000a0000514000080a8200020800000280000014500000800020002400003000000044000000208000 0x4100100005400002a0000000150000020020800074000000000000104104000000000000000000000000000000000000000 0xc00000000541040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0 0x50000000a00000014000000280000005000000080000000c000000280000003000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q22:V 15445690 8490114 [3712,237568,532610,2130440,4260880,15204352] 10:=vd (Q:=8490114) (M:=15445690) (A:=[3712,237568,532610,2130440,4260880,15204352]) (K:=10) (target:=8490114) (ngoal:=6955576) (m60:=0x7fffffffffffffff) (guard:=8521760) (binit:=9050209) (lanes:=[(11184810,9),(13315250,9),(15441978,9),(14913080,8)]) (vj q22_k q22_o) (by decide +kernel) (bc (vo (by decide +kernel) q23) (bc (vo (by decide +kernel) q25) (bc (vo (by decide +kernel) q26) (bc (vo (by decide +kernel) q27) vc)))) (by decide +kernel)
lemma sol2046 : root 2046 := va1 (Ms:=15445690) (Ks:=10) (by decide +kernel) (vo (by decide +kernel) q22)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q28_b:V 9318447 8392719 [35,143360,266245,532482,9175040] 8 := va (Q:=8392719) (M:=9318447) (A:=[35,143360,266245,532482,9175040]) (K:=8) (target:=8392719) (ngoal:=925728) (m60:=0x3fffffff) (guard:=2080) (binit:=2275) (lanes:=[(8785932,5),(8650797,5)]) (by decide +kernel) (bc (vb 0x30130314444690da52 q10 (by decide +kernel)) (bc (vb 0x903a44 q10 (by decide +kernel)) vc)) (by decide +kernel)
lemma q28:V 2267752050723 2267751124995 [35,143360,532482,9175040,68719742977] 8:=vb 0xa44903 q28_b (by decide +kernel)
lemma q29_b:V 9701703 8390723 [2368,262209,1048834,9699328] 7 := va (Q:=8390723) (M:=9701703) (A:=[2368,262209,1048834,9699328]) (K:=7) (target:=8390723) (ngoal:=1310980) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q29:V 2542630340928 343605774400 [2368,9699328,68719738944,274878955776] 7:=vb 0xa43982901 q29_b (by decide +kernel)
lemma q30_b:V 153927 22598 [2368,4161,16642,151552] 7 := va (Q:=22598) (M:=153927) (A:=[2368,4161,16642,151552]) (K:=7) (target:=22598) (ngoal:=131329) (m60:=0x3ffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q30:V 2542620793152 2473901185088 [2368,151552,68719480896,274877923584] 7:=vb 0xa43982901 q30_b (by decide +kernel)
lemma q32_b:V 447 170 [7,146,292,392] 6 := va (Q:=170) (M:=447) (A:=[7,146,292,392]) (K:=6) (target:=170) (ngoal:=277) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q32:V 26594437497222 17729624998018 [68719476742,137438953856,8796093022338,17592186044676] 6:=vb 0xb06ac5944901 q32_b (by decide +kernel)
def q31_t:vaa:=(.branch 93 (.branch 31 (.leaf (9584704,3,[147456,1065024])) (.branch 62 (.leaf (10223704,5,[786456,1310792,10223616])) (.leaf (9699437,4,[262153,1048677,9699328])))) (.branch 155 (.branch 124 (.leaf (9850952,5,[151552,266248,1065024,9699328])) (.leaf (9850952,5,[151624,266248,413704,1065024]))) (.branch 186 (.leaf (9175099,5,[35,262153,524306,9175040])) (.leaf (9175099,5,[59,262153,262187,524306])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q31_o:vz 10383487 8409099 q31_t=true:=by decide +kernel
def q31_k:Nat→List W→Nat:=va0 0x40000000800000010000000200000004000000080000001 0x23000ec046001d80965048012ca090025001b404e002c00924040 0xec0000011800250480004a00000100024006000c00024000 0x100024002000480041008000820100040019400a002400104040 0x1000ac004000900065008002080800250000004e000000000000 0x2000480460000001040400128000000000000000000000000000 0x0 0x140000002800000050000000a00000010000000280000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q31_b:V 10383487 8409099 [39,159744,266249,532498,1065028,10223616] 9:=vd (Q:=8409099) (M:=10383487) (A:=[39,159744,266249,532498,1065028,10223616]) (K:=9) (target:=8409099) (ngoal:=1974388) (m60:=0x3fffffffffffff) (guard:=2080) (binit:=2210) (lanes:=[(9850952,7),(9175099,7)]) (vj q31_k q31_o) (by decide +kernel) (bc (vb 0x38250338450730848948f912953ad5b18ae5 q32 (by decide +kernel)) (bc (vb 0x814c31c42059064c8489953ad4b18965ae6 q32 (by decide +kernel)) vc)) (by decide +kernel)
lemma q31:V 481046720551 68727885827 [39,159744,10223616,68719742977,137439485954,274878971908] 9:=vb 0x987945904 q31_b (by decide +kernel)
lemma q34_b:V 45801971775 11274321922 [42,172032,704643072,2181046275,8724185100,45097156608] 8 := va (Q:=11274321922) (M:=45801971775) (A:=[42,172032,704643072,2181046275,8724185100,45097156608]) (K:=8) (target:=11274321922) (ngoal:=34527649853) (m60:=0x3ffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q34:V 2932019994666 11274321922 [42,172032,704643072,45097156608,139619999746,558479998984] 8:=vb 0xa459c3941 q34_b (by decide +kernel)
lemma q35_b:V 50164064271 11274338304 [188416,771751936,2181046273,4362092546,8724185092,49392123904] 8 := va (Q:=11274338304) (M:=50164064271) (A:=[188416,771751936,2181046273,4362092546,8724185092,49392123904]) (K:=8) (target:=11274338304) (ngoal:=38889725967) (m60:=0x7fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q35:V 3211259994112 11274338304 [188416,771751936,49392123904,139619999744,279239999488,558479998976] 8:=vb 0xa449c3982941 q35_b (by decide +kernel)
lemma q36_b:V 50163876095 11274289154 [46,771751936,2181038083,4362076180,8724152392,49392123904] 7 := va (Q:=11274289154) (M:=50163876095) (A:=[46,771751936,2181038083,4362076180,8724152392,49392123904]) (K:=7) (target:=11274289154) (ngoal:=38889586941) (m60:=0xffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q36:V 3211259805742 11274289154 [46,771751936,49392123904,139619991554,279239983108,558479966216] 7:=vb 0xa489c7985941 q36_b (by decide +kernel)
lemma q37_b:V 637689919 536887298 [38,155648,33562627,67125260,637534208] 6 := va (Q:=536887298) (M:=637689919) (A:=[38,155648,33562627,67125260,637534208]) (K:=6) (target:=536887298) (ngoal:=100802621) (m60:=0x7ffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q37:V 2611977805862 536887298 [38,155648,637534208,137472516098,274945032196] 6:=vb 0xa45984941 q37_b (by decide +kernel)
lemma q38_b:V 45801799743 11274289154 [42,704643072,2181038083,8724152332,45097156608] 6 := va (Q:=11274289154) (M:=45801799743) (A:=[42,704643072,2181038083,8724152332,45097156608]) (K:=6) (target:=11274289154) (ngoal:=34527510589) (m60:=0xffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q38:V 2932019822634 11274289154 [42,704643072,45097156608,139619991554,558479966216] 6:=vb 0xa459c3941 q38_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q33_b:V 50164064511 11274338306 [46,188416,771751936,2181046275,4362092564,8724185160,49392123904] 10 := va (Q:=11274338306) (M:=50164064511) (A:=[46,188416,771751936,2181046275,4362092564,8724185160,49392123904]) (K:=10) (target:=11274338306) (ngoal:=38889726205) (m60:=0xfffffffffffffffffffff) (guard:=545392672) (binit:=596519009) (lanes:=[(45801971947,9),(50164064465,9),(50163876095,8),(637690039,7),(47983018192,7)]) (by decide +kernel) (bc (vb 0x9419c7a48 q34 (by decide +kernel)) (bc (vb 0x9419859c7a48 q35 (by decide +kernel)) (bc (vb 0x9419859c7a48 q36 (by decide +kernel)) (bc (vb 0x941985a48 q37 (by decide +kernel)) (bc (vb 0x8428048458c68078c864f7d09526da9db9dca619e2964a66 q38 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q33:V 3211259994158 11274338306 [46,188416,771751936,49392123904,139619999746,279239999492,558479998984] 10:=vb 0xa489c7985941 q33_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=vao 2047 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2267752050723,2267751124995,8),(2405181829155,2199023259651,7),(2542630338597,274886295553,7),(2542630340928,343605774400,7),(2611350233088,137447358464,7),(2542620790821,2199023276033,7),(2542620793152,2473901185088,7),(3435986947250,1099520019586,8),(481046720551,68727885827,9),(2817509294121,549764202497,7),(3211259994158,11274338306,10)]) (by decide +kernel) (bc (vo (by decide +kernel) q28) (bc (vb 0x3c16426c674d65095295aa5ea60962924a65 q17 (by decide +kernel)) (bc (vb 0x34140344640e4d35145959a0923a649a5 q24 (by decide +kernel)) (bc (vo (by decide +kernel) q29) (bc (vb 0x40f5959609a3a64 q24 (by decide +kernel)) (bc (vb 0x3413c36466cd3ce74f65299a91ca5ea609229a4a65a67 q17 (by decide +kernel)) (bc (vo (by decide +kernel) q30) (bc (vb 0xa02945a4628894ea11a52594 q25 (by decide +kernel)) (bc (vo (by decide +kernel) q31) (bc (vb 0x34140444640e4d35545969e0923a649e5 q24 (by decide +kernel)) (bc (vo (by decide +kernel) q33) vc))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q41:V 32715573120 11005854848 [1920,503316480,2181038208,4362076416,8724152832] 8:=va (Q:=11005854848) (M:=32715573120) (A:=[1920,503316480,2181038208,4362076416,8724152832]) (K:=8) (target:=11005854848) (ngoal:=21709718272) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (lanes:=[(28353496704,8)]) (by decide +kernel) (bc (vb 0x1c72492cb6536d57189209a2a63 q29 (by decide +kernel)) vc) (by decide +kernel)
lemma q43:V 54526156800 2952855552 [204800,838860800,2181046272,17448370176] 6:=va (Q:=2952855552) (M:=54526156800) (A:=[204800,838860800,2181046272,17448370176]) (K:=6) (target:=2952855552) (ngoal:=51573301248) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q44_b:V 20401172487 2147553281 [77824,1073745921,2147491842,20401094656] 5 := va (Q:=2147553281) (M:=20401172487) (A:=[77824,1073745921,2147491842,20401094656]) (K:=5) (target:=2147553281) (ngoal:=18253619206) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q44:V 2425582858240 70867030016 [77824,20401094656,69793222656,139586445312] 5:=vb 0xa43942901 q44_b (by decide +kernel)
lemma q45_b:V 2151 2115 [33,2082,2112] 4 := va (Q:=2115) (M:=2151) (A:=[33,2082,2112]) (K:=4) (target:=2115) (ngoal:=36) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q45:V 3298534885473 1099511629889 [33,2112,1099511629856] 4:=vb 0xa43a02 q45_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42:V 60144455168 8598424576 [3584,229376,14680064,8592065024,34368260096] 8:=va (Q:=8598424576) (M:=60144455168) (A:=[3584,229376,14680064,8592065024,34368260096]) (K:=8) (target:=8598424576) (ngoal:=51546030592) (m60:=0xfffffffff) (guard:=133152) (binit:=145569) (lanes:=[(60144225792,7),(60144451584,6),(25769903616,5)]) (by decide +kernel) (bc (vb 0x34a40b44c54e5d15926567177588608e3 q43 (by decide +kernel)) (bc (vb 0x3cd44e7967d7918920962923a64965a66 q44 (by decide +kernel)) (bc (vb 0x28124640728a3cc410a22a63 q45 (by decide +kernel)) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q46:V 63250341888 11542822912 [237568,973078528,2181046272,8724185088,34896740352] 8:=va (Q:=11542822912) (M:=63250341888) (A:=[237568,973078528,2181046272,8724185088,34896740352]) (K:=8) (target:=11542822912) (ngoal:=51707518976) (m60:=0xfffffffff) (guard:=32) (binit:=32) (lanes:=[(28353601536,8)]) (by decide +kernel) (bc (vb 0x3c734940c3ce6d36557186da9209a2a639a5 q29 (by decide +kernel)) vc) (by decide +kernel)
lemma q47:V 63265308672 11551113216 [15204352,973078528,2181562368,8726249472,34904997888] 7:=va (Q:=11551113216) (M:=63265308672) (A:=[15204352,973078528,2181562368,8726249472,34904997888]) (K:=7) (target:=11551113216) (ngoal:=51714195456) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q40:V 63265546240 11551211520 [237568,15204352,973078528,2181570560,8726282240,34905128960] 10:=va (Q:=11551211520) (M:=63265546240) (A:=[237568,15204352,973078528,2181570560,8726282240,34905128960]) (K:=10) (target:=11551211520) (ngoal:=51714334720) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=37069658209) (lanes:=[(28360417280,9),(54539264000,9),(61083975680,9),(62292467712,9),(63250341888,9),(63265308672,8)]) (by decide +kernel) (bc (vb 0x3c85496ca84b3ce5506d185469681769a85b85c7dd860 q41 (by decide +kernel)) (bc (vb 0x4ce5d159275d8e3 q1 (by decide +kernel)) (bc (vb 0x6ca70b74c q42 (by decide +kernel)) (bc (vb 0x4025848863c854a84c44e5d08d28d48d67d88a08a28e3 q23 (by decide +kernel)) (bc (vo (by decide +kernel) q46) (bc (vo (by decide +kernel) q47) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q39:V 63265546298 11551211522 [58,237568,15204352,973078528,2181570562,8726282248,34905128992] 11:=va (Q:=11551211522) (M:=63265546298) (A:=[58,237568,15204352,973078528,2181570562,8726282248,34905128992]) (K:=11) (target:=11551211522) (ngoal:=51714334776) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(63265546240,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q40) vc) (by decide +kernel)
lemma sol3039 : root 3039 := va1 (Ms:=63265546298) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q39)
lemma q50:V 920346624 813776896 [221184,14155776,34086912,68173824,545390592] 7:=va (Q:=813776896) (M:=920346624) (A:=[221184,14155776,34086912,68173824,545390592]) (K:=7) (target:=813776896) (ngoal:=106569728) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q51:V 443023386 268435458 [26,6815744,34078722,136314888] 5:=va (Q:=268435458) (M:=443023386) (A:=[26,6815744,34078722,136314888]) (K:=5) (target:=268435458) (ngoal:=174587928) (m60:=0x3fff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q49:V 988520506 813793282 [58,237568,15204352,34086914,136347656,545390624] 9:=va (Q:=813793282) (M:=988520506) (A:=[58,237568,15204352,34086914,136347656,545390624]) (K:=9) (target:=813793282) (ngoal:=174727224) (m60:=0xfffffffffffffff) (guard:=545392672) (binit:=595990625) (lanes:=[(852172850,8),(954433592,8),(973316154,8),(988520448,8),(443023386,6)]) (by decide +kernel) (bc (vb 0x3024856065cd4ce7915925937d77987598dd8de8df8e0 q12 (by decide +kernel)) (bc (vb 0x3443854c64ce5cf5107515556566d76586db q50 (by decide +kernel)) (bc (vb 0x3024844c55c63cd48e6107916d26d35d475879975a7dc8dd8de7df q12 (by decide +kernel)) (bc (vb 0x3cf5556db q50 (by decide +kernel)) (bc (vo (by decide +kernel) q51) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q53:V 46892494848 11291103232 [176128,1090523136,2181046272,8724185088,46170898432] 8:=va (Q:=11291103232) (M:=46892494848) (A:=[176128,1090523136,2181046272,8724185088,46170898432]) (K:=8) (target:=11291103232) (ngoal:=35601391616) (m60:=0xfffffffff) (guard:=32) (binit:=32) (lanes:=[(45801971712,8)]) (by decide +kernel) (bc (vo (by decide +kernel) q17) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q52:V 28360417306 11005952002 [26,106496,6815744,2181570562,8726282248,27917287424] 9:=va (Q:=11005952002) (M:=28360417306) (A:=[26,106496,6815744,2181570562,8726282248,27917287424]) (K:=9) (target:=11005952002) (ngoal:=17354465304) (m60:=0x3fffffffffffff) (guard:=32) (binit:=32) (lanes:=[(28353601562,9)]) (by decide +kernel) (bc (vb 0x3024446053cd44e8507516d275975a89c79d79e89f8608e3 q53 (by decide +kernel)) vc) (by decide +kernel)
lemma q56:V 886259712 813776896 [212992,13631488,68173824,545390592] 6:=va (Q:=813776896) (M:=886259712) (A:=[212992,13631488,68173824,545390592]) (K:=6) (target:=813776896) (ngoal:=72482816) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q55:V 61083975680 9403727872 [229376,14680064,8726282240,34905128960,60129542144] 8:=va (Q:=9403727872) (M:=61083975680) (A:=[229376,14680064,8726282240,34905128960,60129542144]) (K:=8) (target:=9403727872) (ngoal:=51680247808) (m60:=0xfffffffff) (guard:=133152) (binit:=145505) (lanes:=[(61069295616,7),(954433536,7),(26178748416,5)]) (by decide +kernel) (bc (vb 0x3cd8508516d26d38d675885989c89d89e8e2 q8 (by decide +kernel)) (bc (vb 0x3cf5556db q56 (by decide +kernel)) (bc (vb 0x54358684f8926db85c89d89e q9 (by decide +kernel)) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q54:V 61083975736 9403727872 [56,229376,14680064,8726282248,34905128992,60129542144] 9:=va (Q:=9403727872) (M:=61083975736) (A:=[56,229376,14680064,8726282248,34905128992,60129542144]) (K:=9) (target:=9403727872) (ngoal:=51680247864) (m60:=0x3fffffffffffff) (guard:=32) (binit:=32) (lanes:=[(61083975680,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q55) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q57:V 46903767040 11299491840 [176128,11272192,1090785280,2181570560,8726282240,46170898432] 9:=va (Q:=11299491840) (M:=46903767040) (A:=[176128,11272192,1090785280,2181570560,8726282240,46170898432]) (K:=9) (target:=11299491840) (ngoal:=35604275200) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(46892494848,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q53) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q59:V 47983018028 9126854656 [44,180224,4362092548,8724185096,47244640256] 8:=va (Q:=9126854656) (M:=47983018028) (A:=[44,180224,4362092548,8724185096,47244640256]) (K:=8) (target:=9126854656) (ngoal:=38856163372) (m60:=0xffffffff) (guard:=32) (binit:=32) (lanes:=[(47983017984,8)]) (by decide +kernel) (bc (vb 0x80e80f8106928da8db8dc860861 q17 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q58:V 63265308730 11551113218 [58,15204352,2181562370,8726249480,34904997920,62277025792] 9:=va (Q:=11551113218) (M:=63265308730) (A:=[58,15204352,2181562370,8726249480,34904997920,62277025792]) (K:=9) (target:=11551113218) (ngoal:=51714195512) (m60:=0xfffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(28360310810,9)]) (by decide +kernel) (bc (vb 0x825434c414558684f7d08928547d689769a6db75d8208618e3 q59 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q60:V 63265546240 11551211520 [237568,15204352,2181570560,8726282240,34905128960,62277025792] 9:=va (Q:=11551211520) (M:=63265546240) (A:=[237568,15204352,2181570560,8726282240,34905128960,62277025792]) (K:=9) (target:=11551211520) (ngoal:=51714334720) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(61083975680,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q55) vc) (by decide +kernel)
lemma q61:V 54539264050 2961244162 [50,204800,13107200,2181570562,34905128992,53687091200] 8:=va (Q:=2961244162) (M:=54539264050) (A:=[50,204800,13107200,2181570562,34905128992,53687091200]) (K:=8) (target:=2961244162) (ngoal:=51578019888) (m60:=0x3fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q48_t:vaa:=(.branch 31 (.leaf (301989953,3,[65,33554433])) (.branch 62 (.leaf (10723328,5,[2129920,10493952,10649600])) (.leaf (402653252,3,[68,134217732]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q48_o:vz 988520703 813793287 q48_t=true:=by decide +kernel
def q48_k:Nat→List W→Nat:=va0 0x4000000080000001 0x60000110051d00012000041 0x110010400000000041 0x20000010050100002000001 0x51400000000000 0x0 0x0 0xc000000280000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q48_b:V 988520703 813793287 [58,197,237568,15204352,34086915,136347660,545390752] 11:=vd (Q:=813793287) (M:=988520703) (A:=[58,197,237568,15204352,34086915,136347660,545390752]) (K:=11) (target:=813793287) (ngoal:=174727416) (m60:=0xffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2372458125409) (lanes:=[(988520506,10),(443129951,10),(954433788,10),(973316351,10),(988283135,10),(988520645,10),(852173043,9)]) (vj q48_k q48_o) (by decide +kernel) (bc (vb 0x0 q49 (by decide +kernel)) (bc (vb 0x7c1843887 q52 (by decide +kernel)) (bc (vb 0x8438878c8 q54 (by decide +kernel)) (bc (vb 0x3014824c35445c56067877c83cd54e4d08516d26d36147d675885975a79c8dd8de7df q57 (by decide +kernel)) (bc (vb 0x7c18438878c8 q58 (by decide +kernel)) (bc (vb 0x7c18438878c8 q60 (by decide +kernel)) (bc (vb 0x7c18878c8 q61 (by decide +kernel)) vc))))))) (by decide +kernel)
lemma q48:V 63265546298 11551211522 [58,237568,15204352,2181570562,8726282248,34905128992,62277025792] 11:=vb 0x8c88878437c1 q48_b (by decide +kernel)
lemma sol3055 : root 3055 := va1 (Ms:=63265546298) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q48)
lemma q63:V 13578291 8458243 [51,208896,266241,532482,8519712] 8:=va (Q:=8458243) (M:=13578291) (A:=[51,208896,266241,532482,8519712]) (K:=8) (target:=8458243) (ngoal:=5120048) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q62_t:vaa:=(.branch 217 (.branch 93 (.branch 31 (.leaf (13312000,4,[204800,532480,8519680])) (.branch 62 (.leaf (73733,3,[8193,73728])) (.leaf (8912905,3,[9,8388616])))) (.branch 155 (.branch 124 (.leaf (851968013,5,[13,34078721,545259528,838860800])) (.leaf (73733,3,[5,8193]))) (.branch 186 (.leaf (10485770,3,[10,8388616])) (.leaf (15204367,5,[15,8912905,10485770]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (301989893,3,[5,33554433])) (.leaf (13312000,5,[204800,532480,4792320]))) (.branch 310 (.leaf (851968013,4,[13,34078721,847249416])) (.leaf (302063621,5,[73728,73733,33562625])))) (.branch 403 (.branch 372 (.leaf (10649600,3,[163840,8519680])) (.leaf (306782213,5,[73733,34086913,301989893]))) (.branch 434 (.leaf (204813,5,[13,131080,139273])) (.leaf (818085888,5,[196608,12779520,545390592]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q62_o:vz 988520463 813793283 q62_t=true:=by decide +kernel
def q62_k:Nat→List W→Nat:=va0 0x4000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xc30c00000019006924920050145000048048015964000680cb20002400000a03a0003c0500005000120056590001a02200024000900280cb2000 0xc000000000068001200500050000000480000000006800320000000000a0000003c0000005000000050000001a00000024000100080032000 0x30c0000001000402082001010400000004801410400008008200004000002022000240400004000020010410000202000020000900000082000 0x82080000001100492000005000000000800800594000040049200000000000028000280000000000000004100001000000000000000000820000 0x6400000000000000000000000000000 0x0 0x14000000280000005000000060000001400000020000000500000006000000140000001800000030000000a0000000c000000180000004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q62_b:V 988520463 813793283 [15,237568,34086913,136347650,545390600,973078528] 10:=vd (Q:=813793283) (M:=988520463) (A:=[15,237568,34086913,136347650,545390600,973078528]) (K:=10) (target:=813793283) (ngoal:=174727180) (m60:=0x7fffffffffffffff) (guard:=8521760) (binit:=9050209) (lanes:=[(852172813,9),(954433550,9),(15441935,9),(443129863,8)]) (vj q62_k q62_o) (by decide +kernel) (bc (vb 0x415c21434c458674864a70c4ce5d075159259459665775871a75d q23 (by decide +kernel)) (bc (vb 0x2422832c444a40b3cc7507116d27567176d885c89d8de q42 (by decide +kernel)) (bc (vb 0x411031443cd553 q63 (by decide +kernel)) (bc (vb 0xc11021434c454558634a3cb40c4d05515926566d7718 q27 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q62:V 63265546240 11551211520 [237568,973078528,2181570560,8726282240,34905128960,62277025792] 10:=vb 0x8c48838427c1 q62_b (by decide +kernel)
lemma sol3063 : root 3063 := va1 (Ms:=63265546240) (Ks:=10) (by decide +kernel) (vo (by decide +kernel) q62)
lemma sol3067 : root 3067 := va1 (Ms:=58888252800) (Ks:=10) (by decide +kernel) (vb 0x1c17c26453467c964b34c34d8ce8cf7517d38146978d865989a7db8208e3 q6 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q66:V 27924211328 10737517696 [106496,6815744,2148016256,8592065024,27917287424] 8:=va (Q:=10737517696) (M:=27924211328) (A:=[106496,6815744,2148016256,8592065024,27917287424]) (K:=8) (target:=10737517696) (ngoal:=17186693632) (m60:=0xfffffffff) (guard:=32) (binit:=32) (lanes:=[(27917395584,8)]) (by decide +kernel) (bc (vb 0x7c77c834934a2cb7cc84d84e3cf4518529209a2a63a65 q30 (by decide +kernel)) vc) (by decide +kernel)
def q67_t:vaa:=(.branch 31 (.leaf (74883,4,[3,8321,73728])) (.branch 62 (.leaf (12782592,4,[196608,8521728,12582912])) (.leaf (74883,5,[8321,73728,73731]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q67_o:vz 13315207 8457345 q67_t=true:=by decide +kernel
def q67_k:Nat→List W→Nat:=va0 0x4000000080000001 0x4920c061860000012483 0x8204001800000000003 0x48000041040000002081 0x4800c060000000012000 0x0 0x0 0x14000000200000004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q67_b:V 13315207 8457345 [7,204800,532609,8521732,13107200] 8:=vd (Q:=8457345) (M:=13315207) (A:=[7,204800,532609,8521732,13107200]) (K:=8) (target:=8457345) (ngoal:=4857862) (m60:=0xfffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vj q67_k q67_o) (by decide +kernel) vc (by decide +kernel)
lemma q67:V 53700406400 2155940992 [204800,13107200,2148016256,34368260096,53687091200] 8:=vb 0x8c38827c1 q67_b (by decide +kernel)
lemma q68:V 28353603200 11005953152 [106496,436207616,2181046400,8724185600,27917287424] 8:=va (Q:=11005953152) (M:=28353603200) (A:=[106496,436207616,2181046400,8724185600,27917287424]) (K:=8) (target:=11005953152) (ngoal:=17347650048) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q69:V 23991510400 2416002176 [90112,369098752,2181046400,4362092800,23622320128] 7:=va (Q:=2416002176) (M:=23991510400) (A:=[90112,369098752,2181046400,4362092800,23622320128]) (K:=7) (target:=2416002176) (ngoal:=21575508224) (m60:=0xfffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q65_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (73733,3,[5,8193])) (.leaf (1542,3,[6,514]))) (.branch 93 (.leaf (204813,4,[8193,131080,204800])) (.branch 124 (.leaf (12779520,3,[196608,8519680])) (.leaf (108160,4,[8320,33280,106496]))))) (.branch 217 (.branch 186 (.leaf (4793477,5,[1157,73733,532609])) (.leaf (1542,3,[514,1536]))) (.branch 248 (.leaf (6292998,3,[6,1028])) (.branch 279 (.leaf (12782592,4,[196608,8521728,12582912])) (.leaf (12782592,5,[196608,8521728,12779520]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q65_o:vz 15445647 8490115 q65_t=true:=by decide +kernel
def q65_k:Nat→List W→Nat:=va0 0x8000000100000002000000040000000800000010000000200000004000000080000001 0x61860000c30c0000c00c0c0000181802492428001a68001860000000c8034000030300012005 0x18000000300000000000c000008080000242800020800006000000008004000000300000005 0x4104000082080000000808000018000009002800082000104000000080020000010100002001 0x61800000c00000000000000000000000410408001a00000000000000c8000000000000000000 0x0 0x0 0x280000004000000060000000c0000002800000040000000600000010000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q65_b:V 15445647 8490115 [15,237568,532609,2130434,8521736,15204352] 10:=vd (Q:=8490115) (M:=15445647) (A:=[15,237568,532609,2130434,8521736,15204352]) (K:=10) (target:=8490115) (ngoal:=6955532) (m60:=0xffffffffffffffff) (guard:=545392672) (binit:=579213409) (lanes:=[(6923911,9),(13315213,9),(14913038,9),(241295,9),(15445632,8)]) (vj q65_k q65_o) (by decide +kernel) (bc (vb 0x7c1842883 q66 (by decide +kernel)) (bc (vb 0x7c18838c4 q67 (by decide +kernel)) (bc (vb 0x6c270374484a88b8cc85c89d8de q55 (by decide +kernel)) (bc (vb 0x6416c27037c440870a84c65089289a7dc85d8a08a2 q68 (by decide +kernel)) (bc (vb 0x40858958a38c44e5cf6505d16927147d681789869a71b89d8a08a1 q69 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q65:V 62292471424 10745908352 [237568,15204352,2148016256,8592065024,34368260096,62277025792] 10:=vb 0x8c48838427c1 q65_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q64:V 66588503936 10745924736 [253952,16252928,2148016256,4296032512,8592065024,34368260096,66571993088] 11:=va (Q:=10745924736) (M:=66588503936) (A:=[253952,16252928,2148016256,4296032512,8592065024,34368260096,66571993088]) (K:=11) (target:=10745924736) (ngoal:=55842579200) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(62292471424,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q65) vc) (by decide +kernel)
lemma sol3069 : root 3069 := va1 (Ms:=66588503936) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q71:V 57996438912 2155957376 [3456,221184,14155776,2148016256,4296032512,34368260096] 9:=va (Q:=2155957376) (M:=57996438912) (A:=[3456,221184,14155776,2148016256,4296032512,34368260096]) (K:=9) (target:=2155957376) (ngoal:=55840481536) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(53700406400,9)]) (by decide +kernel) (bc (vb 0x7c28c58862cb4ce5d15928e3 q25 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q73:V 23991510400 2416002176 [1408,90112,369098752,2181046400,4362092800] 8:=va (Q:=2416002176) (M:=23991510400) (A:=[1408,90112,369098752,2181046400,4362092800]) (K:=8) (target:=2416002176) (ngoal:=21575508224) (m60:=0xfffffffff) (guard:=133152) (binit:=145633) (lanes:=[(23991508992,7),(19629343872,5),(19327427712,5)]) (by decide +kernel) (bc (vb 0x68e3cf4518126546967d87dd8618e3 q4 (by decide +kernel)) (bc (vb 0x70164628770864b70ca20a63 q45 (by decide +kernel)) (bc (vb 0x40134628740834b40ca20a63 q45 (by decide +kernel)) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q72:V 23997277568 2416002176 [1408,90112,5767168,369098752,2181570688,4363141376] 9:=va (Q:=2416002176) (M:=23997277568) (A:=[1408,90112,5767168,369098752,2181570688,4363141376]) (K:=9) (target:=2416002176) (ngoal:=21581275392) (m60:=0x3fffffffffffff) (guard:=32) (binit:=32) (lanes:=[(23991510400,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q73) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q74:V 852176050 813763714 [3200,204800,13107200,34087042,545392672,838860800] 9:=va (Q:=813763714) (M:=852176050) (A:=[3200,204800,13107200,34087042,545392672,838860800]) (K:=9) (target:=813763714) (ngoal:=38412336) (m60:=0xffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(13315250,9)]) (by decide +kernel) (bc (vb 0x1452cb4ce5d1592 q25 (by decide +kernel)) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q75:V 58888252800 2952875136 [3456,221184,905969664,2181046400,4362092800,34896742400] 9:=va (Q:=2952875136) (M:=58888252800) (A:=[3456,221184,905969664,2181046400,4362092800,34896742400]) (K:=9) (target:=2952875136) (ngoal:=55935377664) (m60:=0xffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(23991510400,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q73) vc) (by decide +kernel)
lemma q78:V 53687296000 2147549184 [204800,2147491840,34359869440] 4:=va (Q:=2147549184) (M:=53687296000) (A:=[204800,2147491840,34359869440]) (K:=4) (target:=2147549184) (ngoal:=51539746816) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q77:V 58888249344 2952871936 [221184,905969664,2181046272,4362092544,34896740352] 8:=va (Q:=2952871936) (M:=58888249344) (A:=[221184,905969664,2181046272,4362092544,34896740352]) (K:=8) (target:=2952871936) (ngoal:=55935377408) (m60:=0x7ffffffff) (guard:=8521760) (binit:=9320545) (lanes:=[(54526156800,7),(23991508992,7),(53687296000,5),(23991418880,5)]) (by decide +kernel) (bc (vb 0x44e7507518d28d46567d88da8dd7de8e28e3 q4 (by decide +kernel)) (bc (vb 0x68e3cf4518126546967d87dd8618e3 q4 (by decide +kernel)) (bc (vo (by decide +kernel) q78) (bc (vb 0x64e71169271b8e1 q78 (by decide +kernel)) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q76:V 988520506 813793282 [237568,15204352,34086914,136347656,545390624,973078528] 9:=va (Q:=813793282) (M:=988520506) (A:=[237568,15204352,34086914,136347656,545390624,973078528]) (K:=9) (target:=813793282) (ngoal:=174727224) (m60:=0xfffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(973316154,9)]) (by decide +kernel) (bc (vb 0x3826847c58063cf8906db8dc8a08e1 q77 (by decide +kernel)) vc) (by decide +kernel)
lemma q79:V 988286650 813698178 [3712,15204352,34078850,136315400,545261600,973078528] 8:=va (Q:=813698178) (M:=988286650) (A:=[3712,15204352,34078850,136315400,545261600,973078528]) (K:=8) (target:=813698178) (ngoal:=174588472) (m60:=0x7fffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q80:V 54526160000 2952858752 [3200,204800,838860800,2181046400,34896742400] 7:=va (Q:=2952858752) (M:=54526160000) (A:=[3200,204800,838860800,2181046400,34896742400]) (K:=7) (target:=2952858752) (ngoal:=51573301248) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q70_t:vaa:=(.branch 186 (.branch 93 (.branch 31 (.leaf (301989906,3,[33554434,301989888])) (.branch 62 (.leaf (939753472,4,[229376,134250496,537001984])) (.leaf (12779520,3,[196608,8519680])))) (.branch 124 (.leaf (204850,4,[8194,131104,204800])) (.branch 155 (.leaf (306708498,5,[4718592,4718610,34078722])) (.leaf (302063634,5,[73728,73746,33562626]))))) (.branch 279 (.branch 217 (.leaf (570425378,3,[33554434,570425344])) (.branch 248 (.leaf (232960,4,[33280,133120,229376])) (.leaf (204850,5,[131104,196656,204800])))) (.branch 310 (.leaf (12782592,5,[196608,8521728,12779520])) (.branch 341 (.leaf (108160,5,[8320,41600,106496])) (.leaf (436207642,5,[134217736,402653208,436207616]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70_o:vz 988524218 813796482 q70_t=true:=by decide +kernel
def q70_k:Nat→List W→Nat:=va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x3400003400069a0006186000003203200071c008800008890090091248001200064064030c0001c01c00012000012 0x1000001000008200001800000020020000104000800000800090000048000000004004000c0000001c00002000002 0x3000003000028a0004104000003003000041000880000000009009004800120004004002080000400400012000000 0x340000000006800006180000003200000070000000000001001001020800020006400000000001001000000000000 0x0 0x0 0xa00000014000000280000005000000080000000c000000280000005000000080000000c000000200000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70:V 988524218 813796482 [3712,237568,15204352,34087042,136348168,545392672,973078528] 11:=vd (Q:=813796482) (M:=988524218) (A:=[3712,237568,15204352,34087042,136348168,545392672,973078528]) (K:=11) (target:=813796482) (ngoal:=174727736) (m60:=0x7ffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2442251343969) (lanes:=[(15445690,10),(443131546,10),(852176050,10),(973319866,10),(988520506,10),(988286650,9),(839068850,8)]) (vj q70_k q70_o) (by decide +kernel) (bc (vb 0x2023845057c624980a3cf8905558d68208a18e3 q71 (by decide +kernel)) (bc (vb 0x20238450524968a3cf7d05558166db89c8a08a1 q72 (by decide +kernel)) (bc (vo (by decide +kernel) q74) (bc (vb 0x2023846857c624980a3cf8906db8dc8208a18e3 q75 (by decide +kernel)) (bc (vo (by decide +kernel) q76) (bc (vo (by decide +kernel) q79) (bc (vb 0x7c28858c6 q80 (by decide +kernel)) vc))))))) (by decide +kernel)
lemma sol3070 : root 3070 := va1 (Ms:=988524218) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q70)
lemma q82_b:V 27917395587 10737517696 [1664,106496,2147491969,8589967872,27917287424] 7 := va (Q:=10737517696) (M:=27917395587) (A:=[1664,106496,2147491969,8589967872,27917287424]) (K:=7) (target:=10737517696) (ngoal:=17179877891) (m60:=0x3fffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q82:V 2364379604608 10737517696 [1664,106496,8589967872,27917287424,139586445440] 7:=vb 0xa42941 q82_b (by decide +kernel)
lemma q83_b:V 57375 49155 [14,8194,32777,57344] 5 := va (Q:=49155) (M:=57375) (A:=[14,8194,32777,57344]) (K:=5) (target:=49155) (ngoal:=8220) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q83:V 2473901219854 274877956098 [14,8194,57344,274877939720] 5:=vb 0xa45981 q83_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q81_b:V 28991141575 10737521857 [1728,110592,1073745985,2147491970,8589967872,28991029248] 9 := va (Q:=10737521857) (M:=28991141575) (A:=[1728,110592,1073745985,2147491970,8589967872,28991029248]) (K:=9) (target:=10737521857) (ngoal:=18253619718) (m60:=0x3fffffffffffff) (guard:=133152) (binit:=145633) (lanes:=[(27917395590,8),(20401172487,6),(26843547205,6)]) (by decide +kernel) (bc (vb 0x942a43 q82 (by decide +kernel)) (bc (vb 0x901942a43 q44 (by decide +kernel)) (bc (vb 0x4184288378478734a38b7909a2a63 q83 (by decide +kernel)) vc))) (by decide +kernel)
lemma q81:V 2434172827328 79456998592 [1728,110592,8589967872,28991029248,69793222720,139586445440] 9:=vb 0xa43942901 q81_b (by decide +kernel)
lemma q85_b:V 38168166463 2701131779 [35,587202560,1090519045,2181038090,37580963840] 6 := va (Q:=2701131779) (M:=38168166463) (A:=[35,587202560,1090519045,2181038090,37580963840]) (K:=6) (target:=2701131779) (ngoal:=35467034684) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q85:V 2443349852195 2701131779 [35,587202560,37580963840,69809995777,139619991554] 6:=vb 0xa45944903 q85_b (by decide +kernel)
def q84_t:vaa:=(.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (1786,3,[224,546,1114])) (.leaf (76466,5,[8738,73746,73888]))) (.branch 93 (.leaf (3834,3,[224,546,1114,2176])) (.branch 124 (.leaf (402653376,3,[134217792,402653184])) (.leaf (110304,4,[224,33856,67712,107040]))))) (.branch 217 (.branch 186 (.leaf (80659,4,[19,4353,8706,78338])) (.leaf (436317722,5,[106496,33563138,134251546,167814682,436207616]))) (.branch 248 (.leaf (80659,4,[19,4353,8723,78338])) (.branch 279 (.leaf (42720,3,[224,8736,33856,40960])) (.leaf (436317722,5,[33563138,33661442,134251546,436207616])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (134328058,5,[224,8738,106496,134251610])) (.leaf (80823,5,[19,4517,8738,78370]))) (.branch 403 (.leaf (436211450,5,[224,33554978,134218842,167773818,436207616])) (.branch 434 (.leaf (4095,4,[228,546,1115,2437])) (.leaf (436207642,4,[33554434,134217736,436207616]))))) (.branch 527 (.branch 496 (.leaf (73888,3,[160,8224])) (.leaf (402653376,3,[192,134217792]))) (.branch 558 (.leaf (301992626,5,[33554978,301989906,301990048])) (.branch 589 (.leaf (73746,3,[8194,73728])) (.leaf (12324,3,[8224,12288])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q84_o:vz 453099519 285315171 q84_t=true:=by decide +kernel
def q84_k:Nat→List W→Nat:=va0 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x6048000480489000559180000c0000241406800006800007ff9a000efa0002776e2006bbe8d00d70d0000a6e0000276266806b8680009d898001aee03000018000003be80009559000006fa 0x4040000080081000111000000c000000140080000080000072000000e000000026000003801001101000000e000000026000680000000009800000e010000080000003800001111000000e0 0x60000004800090000090800004000004040200000200000111020002220000234a00008888100d1010000222000002202080088080000880800084403000000000000888000900900000222 0x9000050000000000000000068000000000022d8800045a0000444400068000400420d000084400000442620021068000110100010880000000000000116800090500000045a 0x4c28a00067a0002644420021168d0000000000a000000264042802986800099010001a2200000000000002200000000000000000 0x1a000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000 0x60000000c00000028000000300000006000000100000002000000050000000a000000140000002800000030000000800000014000000200000004000000060000000c000000280000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q84_b:V 453099519 285315171 [27,228,110592,16781573,33563170,134251592,452984832] 10:=vd (Q:=285315171) (M:=453099519) (A:=[27,228,110592,16781573,33563170,134251592,452984832]) (K:=10) (target:=285315171) (ngoal:=167784348) (m60:=0x7ffffffffffffffffffffffff) (guard:=133152) (binit:=145634) (lanes:=[(436317920,8),(80823,7),(318770103,7)]) (vj q84_k q84_o) (by decide +kernel) (bc (vb 0x2442852c624728834a3cb40c44e4104516566d7718 q27 (by decide +kernel)) (bc (vb 0x6036456467487897ca8cc90d94ea5191995aa5e91f960a64 q85 (by decide +kernel)) (bc (vb 0x7437857867c88c990a94ca5da5ea5fa60a64a65a66 q85 (by decide +kernel)) vc))) (by decide +kernel)
lemma q84:V 2984381624347 11022733315 [27,110592,452984832,28991029248,69809999873,139619999746,558479998984] 10:=vb 0xa4c9cb94a9098888477c6783 q84_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=vao 3071 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2364815704090,2347468062722,8),(3435974041650,1099511693314,7),(3435987148800,137447407616,7),(3436812902400,1237755953152,7),(2425582780435,2201170739203,7),(2611709214742,275146342402,7),(2914135310362,2209760673794,7),(2914135312000,2759516488832,7),(2886218131098,549755913346,8),(2434172827328,79456998592,9),(2984381624347,11022733315,10)]) (by decide +kernel) (bc (vb 0x7c18427c414588684d7ce8926536d471885a7dc89d860965 q28 (by decide +kernel)) (bc (vb 0x4c25855c65ce4d15925945d7a20963a64a26 q24 (by decide +kernel)) (bc (vb 0x4ce5d1592960a23a64 q24 (by decide +kernel)) (bc (vb 0x747449a0c74e451a1265375595875d95e965a27 q29 (by decide +kernel)) (bc (vb 0x3413c244578e79091289a91ca5e89f8a2923964a65a66 q17 (by decide +kernel)) (bc (vb 0x34240344540e69465771869a9a0963a649a6 q24 (by decide +kernel)) (bc (vb 0x3423c44453ce9da95ca5e8609e39e4a68 q17 (by decide +kernel)) (bc (vb 0x1c72492cb7cd84f8929659e7 q30 (by decide +kernel)) (bc (vb 0x2c244454558858c5ce5d25d65d79e2a639649e6a68 q42 (by decide +kernel)) (bc (vo (by decide +kernel) q81) (bc (vo (by decide +kernel) q84) vc))))))))))))
lemma sol3551 : root 3551 := va1 (Ms:=62159818809) (Ks:=10) (by decide +kernel) (vb 0x14314430744940b3cc60d74f6107116d27938d58978586d971c8e2 q15 (by decide +kernel))
lemma sol3567 : root 3567 := va1 (Ms:=63250341946) (Ks:=10) (by decide +kernel) (vb 0x4c25445855c644e4105d45968da89c85d7de q40 (by decide +kernel))
lemma q88:V 11814088715 10737455107 [11,45056,1074008065,2148016130,11811160064] 7:=va (Q:=10737455107) (M:=11814088715) (A:=[11,45056,1074008065,2148016130,11811160064]) (K:=7) (target:=10737455107) (ngoal:=1076633608) (m60:=0xfffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q87_t:vaa:=(.branch 217 (.branch 93 (.branch 31 (.leaf (581,3,[5,65])) (.branch 62 (.leaf (41600,3,[8320,40960])) (.leaf (170573,5,[13,133128,168001])))) (.branch 155 (.branch 124 (.leaf (798915,5,[195,12291,532610])) (.leaf (798915,5,[12291,12480,266305]))) (.branch 186 (.leaf (8785920,3,[135168,8519680])) (.leaf (12291,3,[3,8194]))))) (.branch 310 (.branch 248 (.leaf (12291,3,[4097,12288])) (.branch 279 (.leaf (10652160,5,[2560,166400,8521728])) (.leaf (10488332,5,[2560,2572,8390664])))) (.branch 372 (.branch 341 (.leaf (8912906,3,[10,8388616])) (.leaf (174734,5,[8334,133128,172032]))) (.branch 403 (.leaf (11012750,5,[14,524418,8390664,8391304])) (.leaf (10918464,5,[167936,266304,8521728,8522304]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87_o:vz 11451087 8427718 q87_t=true:=by decide +kernel
def q87_k:Nat→List W→Nat:=va0 0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x534d2000a80a8e0005551c02200028050050600a28a00000060060000c00c0430800000c30c300186186000a6934000514000000245 0x148000000000e0000411c00000028000050000000a00000020020000000c0010800000030030000018600000034000104000000005 0x20820000800820004101002000020000050600028a0000006000000080080410000000030c00000600600082020000500000000041 0x410400008008080005400000000000040040400820800000000000000000000000000004104100104104000a4104000000000000000 0x41052000800a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0 0x2800000050000000a0000000c000000280000005000000060000000c0000001800000050000000a00000014000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87_b:V 11451087 8427718 [15,2752,176128,266305,532610,8521736] 10:=vd (Q:=8427718) (M:=11451087) (A:=[15,2752,176128,266305,532610,8521736]) (K:=10) (target:=8427718) (ngoal:=3023369) (m60:=0xffffffffffffffff) (guard:=8521760) (binit:=9320609) (lanes:=[(11448335,9),(2929351,8),(11184768,7),(10750541,7)]) (vj q87_k q87_o) (by decide +kernel) (bc (vb 0x38140264368470d44e70f7507517d38148968d869a71b8e08e1 q77 (by decide +kernel)) (bc (vb 0x1811c20c32447877c884a q88 (by decide +kernel)) (bc (vb 0x40864a70c7504d27d48968d87da8de8e08e3 q43 (by decide +kernel)) (bc (vb 0x34140344464770a74c6514927d38968d87da75d8de8e3 q43 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q87:V 46182349504 10745845952 [2752,176128,1074008128,2148016256,34368260096,46170898432] 10:=vb 0x8c48437c2781 q87_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q86:V 50478382016 10745862336 [3008,192512,1074008128,2148016256,4296032512,34368260096,50465865728] 11:=va (Q:=10745862336) (M:=50478382016) (A:=[3008,192512,1074008128,2148016256,4296032512,34368260096,50465865728]) (K:=11) (target:=10745862336) (ngoal:=39732519680) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(46182349504,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q87) vc) (by decide +kernel)
lemma sol3575 : root 3575 := va1 (Ms:=50478382016) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q86)
lemma sol3579 : root 3579 := va1 (Ms:=732871360) (Ks:=10) (by decide +kernel) (vb 0x1c14c36453464894ca60b30c64e5cf6507514d35556166d765865975a75c q15 (by decide +kernel))
def q89_t:vaa:=(.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (1668,3,[132,1152])) (.leaf (591,5,[9,15,67]))) (.branch 93 (.leaf (10486020,3,[8388864,10485760])) (.leaf (10488580,5,[8390912,10485760,10486020])))) (.branch 186 (.branch 155 (.leaf (582,3,[6,66])) (.leaf (1734,5,[134,1152,1668]))) (.branch 217 (.leaf (3972,5,[388,1152,1668])) (.leaf (79,3,[6,67]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (1692,5,[24,1168,1560])) (.leaf (4457553,3,[17,262209,4456448]))) (.branch 341 (.leaf (2820,3,[260,2304])) (.leaf (1734,5,[66,134,582])))) (.branch 434 (.branch 403 (.leaf (1759,5,[67,134,159,1235])) (.leaf (10486020,3,[260,8388864]))) (.branch 465 (.leaf (4028,5,[388,1208,2360])) (.leaf (3972,5,[388,2304,2820]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q89_o:vz 14946303 8391749 q89_t=true:=by decide +kernel
def q89_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1f0800003ef00500082000006df00000d8c00002c1002202288000069c0000009e00003e100000363000002460140160802800410000012780000684 0x3080000061000000820000004300000084000004100000008800000180000000c000006100000043000000060100120002000400000000480000084 0x1200000012e00400080000000860000010c0000240000200208000049000000086000012000000240000000420140000002800000000000780000480 0x1608000024e000000000000009f0000048c000000000220000000006180000000000001a100000342000000000140020800000000000002180000000 0x4d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x0 0xa000000140000001800000050000000a0000000c00000018000000500000006000000140000002800000030000000a0000000c000000280000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q89_b:V 14946303 8391749 [57,390,262211,4195472,8390944,14942208] 10:=vd (Q:=8391749) (M:=14946303) (A:=[57,390,262211,4195472,8390944,14942208]) (K:=10) (target:=8391749) (ngoal:=6554554) (m60:=0xfffffffffffffff) (guard:=545392672) (binit:=596523233) (lanes:=[(10750831,9),(1759,7),(2927,7),(10750790,7),(14684036,7)]) (vj q89_k q89_o) (by decide +kernel) (bc (vb 0x34138240344464668770974a7cc38e6914928138968d871a71b7dd8de8e3 q77 (by decide +kernel)) (bc (vb 0x3413c24434c45455c77c884a8cb54e5504d27d47d88e08e2 q4 (by decide +kernel)) (bc (vb 0x3413c24434c45465c77c984a8cc54e5504d27d47d88e08e2 q4 (by decide +kernel)) (bc (vb 0x3423c34474c97ca84c48e5d05528d38d48d68e0 q4 (by decide +kernel)) (bc (vb 0x3433c84494ca7cb84c58e5d05525d48d78d8 q4 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q89:V 61218229881 8598326337 [57,14942208,1074004033,17184064528,34368129056,61203283968] 10:=vb 0x8c9888843782 q89_b (by decide +kernel)
lemma sol3581 : root 3581 := va1 (Ms:=61218229881) (Ks:=10) (by decide +kernel) (vo (by decide +kernel) q89)
lemma sol3582 : root 3582 := va1 (Ms:=732868651) (Ks:=10) (by decide +kernel) (vb 0x1013c25446c554630848a60b6cc44e5d07515525546576da75c q22 (by decide +kernel))
lemma q91_b:V 11811205151 10737455107 [11,45056,1073745925,2147491858,11811160064] 7 := va (Q:=10737455107) (M:=11811205151) (A:=[11,45056,1073745925,2147491858,11811160064]) (K:=7) (target:=10737455107) (ngoal:=1073750044) (m60:=0x3fffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q91:V 217969635339 10737455107 [11,45056,11811160064,69793222657,139586445314] 7:=vb 0x945903 q91_b (by decide +kernel)
def q90_t:vaa:=(.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (77,3,[5,9])) (.leaf (951,3,[35,405,530]))) (.branch 93 (.leaf (144163,3,[35,4353,8706,143360])) (.leaf (172760,4,[208,8720,139920,172032])))) (.branch 186 (.branch 155 (.leaf (762,4,[42,208,530,690])) (.leaf (176939,5,[43,4353,8706,144171,176128]))) (.branch 217 (.leaf (799,3,[11,277,530])) (.leaf (863,5,[11,277,530]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (45835,5,[11,4353,12802])) (.leaf (586,3,[10,514]))) (.branch 341 (.leaf (77,3,[5,68])) (.leaf (762,3,[42,72,208,530])))) (.branch 434 (.branch 403 (.leaf (33033,3,[9,257])) (.leaf (762,4,[208,530,690,720]))) (.branch 465 (.leaf (41482,3,[8,10,8706])) (.leaf (40970,3,[8194,40960]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q90_o:vz 177151 36947 q90_t=true:=by decide +kernel
def q90_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1401400028828000017d00008109000005f40000013400001250000b30b000006be00000c7c0015995800002fa000545b00008cc8c00001db8000004d 0x400400000020000006800000009000000540000001400000050000000b000000160000002c00000158000002a000001a00000008c000001180000005 0x140000000002800001090000010100000090000001100000101000011010000022a000004540000880800000d0000044200000440400000ca80000009 0x8808000015900000000000001a00000000000000000000320200000424000008480001101000002120004452000008808000010900000000 0x16800000000000004240000000000000000000000000000000000000000011995800002b2000540000008c000000000000000000 0x15800000000000000000000000000000000000000000 0x60000000c000000200000003000000060000000c0000001800000050000000a0000000c000000280000004000000080000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q90_b:V 177151 36947 [43,212,4357,8722,131232,176128] 9:=vd (Q:=36947) (M:=177151) (A:=[43,212,4357,8722,131232,176128]) (K:=9) (target:=36947) (ngoal:=140204) (m60:=0xffffffffffff) (guard:=32) (binit:=33) (lanes:=[(45919,8)]) (vj q90_k q90_o) (by decide +kernel) (bc (vb 0x7837c584790994a q91 (by decide +kernel)) vc) (by decide +kernel)
lemma q90:V 252329504811 10737455107 [43,176128,34359869472,46170898432,69793222657,139586445314] 9:=vb 0x94a9098c88477c5783 q90_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=vao 3583 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336462383786,2336462243970,8),(252329504811,10737455107,9),(3435985018880,137447374848,7),(2416992845835,2278480150531,7),(3411277942784,1176821075968,7),(3411288522752,77317799936,7),(3435985018922,1236959002626,8)]) (by decide +kernel) (bc (vb 0x1c12c21c424630848a4cc4cd48e5d04d2965 q28 (by decide +kernel)) (bc (vo (by decide +kernel) q90) (bc (vb 0x4ce4105d1552596960a23a64 q24 (by decide +kernel)) (bc (vb 0x1812022c47c778984c78d7cf8529659a6 q30 (by decide +kernel)) (bc (vb 0x3074493cc4507938d58588e2a27 q29 (by decide +kernel)) (bc (vb 0x48e5d15527945d68d785885f920a23a64a65a69 q24 (by decide +kernel)) (bc (vb 0x3824046466909514d27147567d871a71ba1d7dea20961a63a24a69 q77 (by decide +kernel)) vc))))))))
lemma sol3807 : root 3807 := va1 (Ms:=49404373888) (Ks:=10) (by decide +kernel) (vb 0x40858964a6cc4ce70f4107d14d251475559681771881a81c85d7de8608a18a28e3 q62 (by decide +kernel))
lemma sol3823 : root 3823 := va1 (Ms:=42530402343) (Ks:=10) (by decide +kernel) (vb 0xc138210380468630878a80b60c78f7d07916526548d669775881981a7db79e81f8e08e1 q22 (by decide +kernel))
lemma q94:V 26850100825 8589935681 [25,1600,6553600,1074004033,8592032264] 7:=va (Q:=8589935681) (M:=26850100825) (A:=[25,1600,6553600,1074004033,8592032264]) (K:=7) (target:=8589935681) (ngoal:=18260165144) (m60:=0xffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
def q93_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (24582,3,[8194,24576])) (.leaf (24656,3,[8208,24576]))) (.branch 93 (.leaf (8912930,3,[34,8388640])) (.leaf (8912930,3,[34,524290])))) (.branch 186 (.branch 155 (.leaf (9986256,5,[208,24576,532496,8388736])) (.leaf (1597526,5,[24582,24656,532498]))) (.branch 217 (.leaf (9699565,4,[37,262345,8388768])) (.branch 248 (.leaf (9584868,5,[147492,147648,8519840])) (.leaf (8650785,3,[33,8388640]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93_o:vz 10383615 8409107 q93_t=true:=by decide +kernel
def q93_k:Nat→List W→Nat:=va0 0x100000002000000040000000800000010000000200000004000000080000001 0x840021012481c8025003b400c302b009860d00110004402200088000302800006006 0x2100048048000000940003003000000d00000004400000088000100800002002 0x80002000048180001003240003028000060000010000402000080000300000006000 0x1040140020002800041009000820100000000000000000000000000000000 0x8000800000000000000000000000000000000 0x0 0x30000000a00000010000000280000005000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93_b:V 10383615 8409107 [39,216,159744,266249,532498,8519840] 10:=vd (Q:=8409107) (M:=10383615) (A:=[39,216,159744,266249,532498,8519840]) (K:=10) (target:=8409107) (ngoal:=1974508) (m60:=0xfffffffffffffff) (guard:=133152) (binit:=141474) (lanes:=[(9851117,8),(10117158,8),(10117328,8)]) (vj q93_k q93_o) (by decide +kernel) (bc (vb 0x10314424630728844a38b54d58f7927938555968988a2 q94 (by decide +kernel)) (bc (vb 0x4025837c67ce88f5925948d57d78988a0 q24 (by decide +kernel)) (bc (vb 0x4055877c888f4d28d57d78a0 q24 (by decide +kernel)) vc))) (by decide +kernel)
lemma q93:V 41886314535 2155892739 [39,159744,1074008065,2148016130,34368258080,41875931136] 10:=vb 0x8c88077c5784 q93_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q92:V 41886317031 2155894979 [39,2496,159744,1074008129,2148016258,34368260128,41875931136] 11:=va (Q:=2155894979) (M:=41886317031) (A:=[39,2496,159744,1074008129,2148016258,34368260128,41875931136]) (K:=11) (target:=2155894979) (ngoal:=39730422052) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(41886314535,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q93) vc) (by decide +kernel)
lemma sol3831 : root 3831 := va1 (Ms:=41886317031) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q92)
lemma sol3835 : root 3835 := va1 (Ms:=664697280) (Ks:=10) (by decide +kernel) (vb 0x1c14c364534648960b30c4ce5cf75165469765975b q15 (by decide +kernel))
def q95_t:vaa:=(.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (24960,3,[8320,24576])) (.branch 62 (.leaf (149760,3,[133120,147456])) (.leaf (13634868,4,[52,4195344,8390688,13631488])))) (.branch 124 (.leaf (8915106,4,[34,8390688,8912896])) (.branch 155 (.leaf (14159286,6,[54,524418,4195344,8390688,14155776])) (.leaf (8915106,4,[34,524418,8912896]))))) (.branch 279 (.branch 217 (.leaf (91542,6,[8322,66576,90112,90134])) (.branch 248 (.leaf (157858,4,[8354,133152,155648])) (.leaf (5768598,4,[524418,524438,4195344,5767168])))) (.branch 341 (.branch 310 (.leaf (13847860,5,[52,83220,4408336,8521760])) (.leaf (14159286,6,[524418,524470,4195344,8390688,14155776]))) (.branch 372 (.leaf (74898,5,[8322,73728,73746])) (.leaf (91158,5,[8194,90112,90134])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (10119552,5,[24960,155648,532608,9054336])) (.branch 465 (.leaf (216502,6,[54,66576,133152,213122])) (.leaf (9584640,3,[147456,8519680])))) (.branch 527 (.leaf (216372,5,[66576,133152,212992,213044])) (.branch 558 (.leaf (91542,6,[22,8322,74898,90112])) (.leaf (14372278,6,[54,4408336,4932754,8521760,14155776]))))) (.branch 682 (.branch 620 (.leaf (10119552,6,[2432,155648,532608,8521728])) (.branch 651 (.leaf (91520,5,[8320,24960,90112])) (.leaf (9070720,4,[155648,532608,9046016])))) (.branch 744 (.branch 713 (.leaf (91542,6,[8322,66576,90112,90262])) (.leaf (14380416,6,[532608,4416512,8521728,14155776]))) (.branch 775 (.leaf (13847808,6,[212992,4260864,8521728,13844480])) (.leaf (13847808,6,[212992,8521728,12782592,13631488])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95_o:vz 14380470 8473730 q95_t=true:=by decide +kernel
def q95_k:Nat→List W→Nat:=va0 0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x69a68000d34d0001b6db00000596580453440000165800134d300036d36d8000b2cb00034d3401248000000d36d804d34c00001641600024924036036d8069a69a005805960004d14400059658044045100d80db601101144034034d0001248000006180 0x1a00000034000001041000000820800130000000208000001300000000d8000000b0001041000048000000000d800030c0000020020000410400200208000001a00080082000041440000820800000110000003600000044000000d0001040000002080 0x410400004104000086c800000410400041040000061800004c000010d1040000104100020820010400000004104000130000001600000024000002002d8000a28a0008009600041040000410400040041000800820100104001001040001200000006000 0x61860000820800010410000005800004504000001600000104100012d124800092490003400000000000000820800041040000160160002402401001040021a208004004100004c000000580000440000004004100110000002002080000000000000000 0x68000000d3400001b00000000582580000000000000000104100002082080000b0000003403400000000000d0208045144000000000000000000200208004104100058000000000000000580580000000008008200000000003400000000000000000000 0x3600000000000000000000000000000000000000000000000000000000000036000000000000000000000000000000000000000000000d800000000000000000000000000000000000 0x3000000060000000c000000180000002000000050000000c0000001800000030000000500000006000000180000002800000050000000a0000001800000028000000400000008000000180000002000000060000000800000010000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95:V 14380470 8473730 [54,221184,532610,4260880,8521760,14155776] 10:=vd (Q:=8473730) (M:=14380470) (A:=[54,221184,532610,4260880,8521760,14155776]) (K:=10) (target:=8473730) (ngoal:=5906740) (m60:=0x7fffffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(224694,9),(10119590,9),(14380416,9)]) (vj q95_k q95_o) (by decide +kernel) (bc (vb 0x6426837057c640870980c64f89289a7db81d8a08a1 q73 (by decide +kernel)) (bc (vb 0x4026436867087497cc40f7114d28148958d881a7dd8de8e3 q77 (by decide +kernel)) (bc (vb 0x40858964c44e5cf6516927147d581789869a71b8a08a1 q73 (by decide +kernel)) vc))) (by decide +kernel)
lemma sol3837 : root 3837 := va1 (Ms:=14380470) (Ks:=10) (by decide +kernel) (vo (by decide +kernel) q95)
lemma sol3838 : root 3838 := va1 (Ms:=920346678) (Ks:=10) (by decide +kernel) (vb 0x70174268370564640d44e71365469571775879a7db81d8de81f8e08e1 q93 (by decide +kernel))
lemma q97_b:V 2479 2186 [38,131,2080,2432] 6 := va (Q:=2186) (M:=2479) (A:=[38,131,2080,2432]) (K:=6) (target:=2186) (ngoal:=293) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q97:V 2336462211494 2199023257730 [38,2080,2432,137438953602] 6:=vb 0xa44941 q97_b (by decide +kernel)
lemma q98_b:V 9961519 8388618 [38,524291,8388640,9961472] 5 := va (Q:=8388618) (M:=9961519) (A:=[38,524291,8388640,9961472]) (K:=5) (target:=8388618) (ngoal:=1572901) (m60:=0x7fff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q98:V 2336472170534 2199031644162 [38,8388640,9961472,137439477762] 5:=vb 0xa44941 q98_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q96_b:V 9963951 8390794 [38,2432,524419,8390688,9961472] 8 := va (Q:=8390794) (M:=9963951) (A:=[38,2432,524419,8390688,9961472]) (K:=8) (target:=8390794) (ngoal:=1573157) (m60:=0x3fffffff) (guard:=133152) (binit:=145569) (lanes:=[(2479,7),(9961519,6),(1573257,5)]) (by decide +kernel) (bc (vb 0x941a44 q97 (by decide +kernel)) (bc (vb 0x941a44 q98 (by decide +kernel)) (bc (vb 0x814c3144506388449694755 q9 (by decide +kernel)) vc))) (by decide +kernel)
lemma q96:V 2336472172966 2199031646338 [38,2432,8390688,9961472,137439477890] 8:=vb 0xa44941 q96_b (by decide +kernel)
lemma q100_b:V 158119 18562 [38,2432,8322,133152,155648] 6 := va (Q:=18562) (M:=158119) (A:=[38,2432,8322,133152,155648]) (K:=6) (target:=18562) (ngoal:=139557) (m60:=0xffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q100:V 2199023413670 18562 [38,2432,8322,133152,155648] 6:=vb 0xa41 q100_b (by decide +kernel)
def q99_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (149776,3,[133120,147456])) (.leaf (183057,4,[2320,2816,133120]))) (.branch 93 (.leaf (149760,3,[2304,133120])) (.branch 124 (.leaf (57375,5,[14,8194,40971,57344])) (.leaf (24598,3,[8194,24576]))))) (.branch 217 (.branch 186 (.leaf (183057,5,[33281,133120,180224,180241])) (.leaf (182785,3,[2560,133120]))) (.branch 248 (.leaf (57375,5,[14,32777,49181,57344])) (.branch 279 (.leaf (24960,3,[8320,24576])) (.leaf (183057,5,[2816,35585,133120,180224]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99_o:vz 191423 51331 q99_t=true:=by decide +kernel
def q99_k:Nat→List W→Nat:=va0 0x8000000100000002000000040000000800000010000000200000004000000080000001 0x16588800061800001c03e000b28040016588800060160001c03e00092400001658880024910 0x580000020800000001c000028000004100800020020000001c00002400000048800020800 0x45808000600000010012000820000010400000060000000400400082000000058000024000 0x10400000000000001803a000000000016000000000000001401600000000001040000000000 0x16000000000000001c000000000000016008800000000001c00000000000000000000000000 0x0 0x2800000030000000a0000000c0000002800000030000000a0000000c000000200000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99_b:V 191423 51331 [46,2944,8322,33289,133152,188416] 9:=vd (Q:=51331) (M:=191423) (A:=[46,2944,8322,33289,133152,188416]) (K:=9) (target:=51331) (ngoal:=140092) (m60:=0xffffffffffff) (guard:=8521760) (binit:=9320674) (lanes:=[(158134,7),(57375,6),(183057,6),(58257,6)]) (vj q99_k q99_o) (by decide +kernel) (bc (vb 0xa45 q100 (by decide +kernel)) (bc (vb 0x981a45 q83 (by decide +kernel)) (bc (vb 0x412c220324420524934a98c44ea52 q83 (by decide +kernel)) (bc (vb 0x411c2203244205248989a4aa67 q83 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q99:V 2473901353902 274877958274 [46,2944,8322,133152,188416,274877940232] 9:=vb 0xa45981 q99_b (by decide +kernel)
lemma q101_b:V 10117167 8405003 [38,155648,532483,8519720,9961472] 8 := va (Q:=8405003) (M:=10117167) (A:=[38,155648,532483,8519720,9961472]) (K:=8) (target:=8405003) (ngoal:=1712164) (m60:=0x3fffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q101:V 1236960698406 1236958986242 [38,155648,9961472,137439485954,1099520147488] 8:=vb 0xa04941 q101_b (by decide +kernel)
lemma q104:V 28998108891 10737419459 [27,1728,1074004033,2148008066,17184064528,28991029248] 8:=va (Q:=10737419459) (M:=28998108891) (A:=[27,1728,1074004033,2148008066,17184064528,28991029248]) (K:=8) (target:=10737419459) (ngoal:=18260689432) (m60:=0x7fffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q105_b:V 587345983 553652227 [35,143360,16781317,33562634,587202560] 6 := va (Q:=553652227) (M:=587345983) (A:=[35,143360,16781317,33562634,587202560]) (K:=6) (target:=553652227) (ngoal:=33693756) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q105:V 2405769031715 553652227 [35,143360,587202560,68736258049,137472516098] 6:=vb 0xa45944903 q105_b (by decide +kernel)
def q103_t:vaa:=(.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (821605,3,[37,2368,32833,264224])) (.branch 62 (.leaf (149760,3,[133120,147456])) (.leaf (361531,4,[35,1048,65554,328754])))) (.branch 155 (.branch 124 (.leaf (503843,3,[35,36865,208898])) (.leaf (615312,5,[24960,25104,73872]))) (.branch 186 (.leaf (973157,5,[37,2112,36929,151552,432225])) (.leaf (952677,3,[2368,32833,395301]))))) (.branch 310 (.branch 248 (.leaf (855952,3,[2432,65680,265744,524544])) (.branch 279 (.leaf (1048536,6,[1560,2496,110808,159744,470160])) (.leaf (1047015,6,[39,2496,36929,225410,506083])))) (.branch 372 (.branch 341 (.leaf (330930,3,[2210,3216,65682])) (.leaf (614790,5,[24582,24960,73858]))) (.branch 403 (.leaf (631327,3,[7,33305,73746])) (.leaf (974701,6,[37,2368,38473,151552,433769])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (974701,6,[37,2368,38473,151552,433257])) (.branch 496 (.leaf (888792,4,[1560,2496,98520,330896,557896])) (.leaf (24582,3,[8194,24576])))) (.branch 589 (.branch 558 (.leaf (614934,5,[24582,25104,73746])) (.leaf (330150,3,[2432,65666,264230]))) (.branch 620 (.leaf (25104,3,[8208,24576])) (.leaf (361531,3,[35,1048,32777,65554]))))) (.branch 744 (.branch 682 (.leaf (1047015,6,[39,2496,36929,225410,469159])) (.branch 713 (.leaf (651712,4,[448,36928,94336,110784])) (.leaf (936228,5,[2340,147492,395296])))) (.branch 806 (.branch 775 (.leaf (1046950,6,[2432,2470,73858,159744,395296])) (.leaf (652248,6,[448,536,28672,61512,73872]))) (.branch 837 (.leaf (1011600,6,[2432,73872,155648,396816])) (.leaf (973157,6,[37,2368,36929,151552,577861])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103_o:vz 1048575 22739 q103_t=true:=by decide +kernel
def q103_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1db2ca003dbe40004f9ec000ff9a6001c92480027c700007fcf38005843b0000c42000142698004b10b00006006001b1fb0003b7db40076fb68009a21f0012c30c001432c8007fcf3800fffd8001a1f20003a25940076cb280096390000f6046001610ec0012480000c8965 0x4a0000260000000e0000009800000124800000700000001380000023000040200000260000030030000200200000c30000000940000012800000070000c00c000022880000013800006180000130000002500000001280006180000000460000008c001040000000025 0x128000048240000010c000009a6000480480002410000004e0000004180000c00000040208000310800006000000013800000250000004a0000082190000c3000000324000004e0000009c000020120000201040000420000062100001200200001060001200000000940 0x1208200098000000380000012082000c10400005c2000004820800080090000000000102098000900900000000000301b0000259240004b2480012012000241040004024800048208001b0d800081c20001820940004820800120900006600400040048000000000008041 0x4a00000183840000782400027000000000000006c300001b841000100120000000000000000000000000000000000a1920000940000012800000000000000000000000000001b84100027000001002000000000000128000000000000000000001410c8000000000040820 0x11a28a000000000009048000608200000000000000000003945380000000000000000000000000000000000000000110690001a71a40034f34800000000000000000000000003dc7180072c9000000000000000000034c30800000000000000000000000000000000000000 0xc000000180000003000000060000000a00000010000000300000003000000060000000c00000028000000300000008000000180000003000000030000000a0000000c000000300000006000000060000000c0000002800000050000000600000010000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103_b:V 1048575 22739 [39,1560,2496,36937,73874,159744,396320] 10:=vd (Q:=22739) (M:=1048575) (A:=[39,1560,2496,36937,73874,159744,396320]) (K:=10) (target:=22739) (ngoal:=1025836) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=596523233) (lanes:=[(1047015,9),(651807,7),(652248,7),(973157,7),(1011600,7)]) (vj q103_k q103_o) (by decide +kernel) (bc (vb 0x410c31451c72492cb54d58e78f7d08518928537d47d685785f q104 (by decide +kernel)) (bc (vb 0x14360464574a78d7ce8cf910951a547997da8de q85 (by decide +kernel)) (bc (vb 0x1811c21841c520620760864974a78d7ce8cf910951a547997da8de7df q85 (by decide +kernel)) (bc (vb 0x1812c22c320634760964c34d60e74f910652953a54 q105 (by decide +kernel)) (bc (vb 0x10228424628824964a6cb74c7ce84f8d19529d3a547da95c85e960964 q38 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q103:V 3546569406951 2147506371 [39,2496,159744,41875931136,69793222721,139586445442,1133871499296] 10:=vb 0xa54a139519108cb80a7c5784 q103_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q102_b:V 41886318591 2155894979 [39,2496,159744,10223616,1074008137,2148016274,34368260640,41875931136] 11 := va (Q:=2155894979) (M:=41886318591) (A:=[39,2496,159744,10223616,1074008137,2148016274,34368260640,41875931136]) (K:=11) (target:=2155894979) (ngoal:=39730423612) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(41876094975,11)]) (by decide +kernel) (bc (vb 0x904945a0aa4b q103 (by decide +kernel)) vc) (by decide +kernel)
lemma q102:V 3546579630567 2155894979 [39,2496,159744,10223616,41875931136,69793484865,139586969730,1133879887904] 11:=vb 0xa4ba0a945904 q102_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q106_b:V 24696156415 2147569739 [23,94208,1073745929,2147491874,17179934800,24696061952] 9 := va (Q:=2147569739) (M:=24696156415) (A:=[23,94208,1073745929,2147491874,17179934800,24696061952]) (K:=9) (target:=2147569739) (ngoal:=22548586676) (m60:=0xffffffffffffffff) (guard:=8521760) (binit:=9320673) (lanes:=[(24696062207,8),(90358,6),(7516221608,6),(23622410464,6)]) (by decide +kernel) (bc (vb 0x2412822c38042c51c63c740878a78b80c7d07917928968177d88a0 q27 (by decide +kernel)) (bc (vb 0x3027837c588690794840da4fa517dfa60a63a66 q44 (by decide +kernel)) (bc (vb 0x40488690894f951a61a63965a66 q44 (by decide +kernel)) (bc (vb 0x30678790840d94f95189fa61a63a65 q44 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q106:V 2979633655831 620622860291 [23,94208,24696061952,69793222657,139586445314,566935748624] 9:=vb 0xa489c7946904 q106_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q109_b:V 42540468687 2709522625 [2496,10223616,654311424,1090781249,2181562498,34904999940,41875931136] 9 := va (Q:=2709522625) (M:=42540468687) (A:=[2496,10223616,654311424,1090781249,2181562498,34904999940,41875931136]) (K:=9) (target:=2709522625) (ngoal:=39830946062) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q109:V 3547233782208 71428999360 [2496,10223616,654311424,41875931136,69810257984,139620515968,1134416627712] 9:=vb 0xa44a03942901 q109_b (by decide +kernel)
lemma q111_b:V 14421471 8391873 [3520,262209,524418,4195332,8390664,14417920] 7 := va (Q:=8391873) (M:=14421471) (A:=[3520,262209,524418,4195332,8390664,14417920]) (K:=7) (target:=8391873) (ngoal:=6029598) (m60:=0x3fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q111:V 4054463548864 68727868608 [3520,14417920,68719738944,137439477888,549760009216,1099520018432] 7:=vb 0xa45a049c3942901 q111_b (by decide +kernel)
lemma q112_b:V 903089487 830475329 [3392,13893632,17039425,272630786,545261572,889192448] 7 := va (Q:=830475329) (M:=903089487) (A:=[3392,13893632,17039425,272630786,545261572,889192448]) (K:=7) (target:=830475329) (ngoal:=72614158) (m60:=0xffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q112:V 3917913263424 69549952064 [3392,13893632,889192448,68736516160,550028444672,1100056889344] 7:=vb 0xa44a039c2901 q112_b (by decide +kernel)
lemma q113_b:V 24696066047 2147484875 [23,1472,1073741897,2147483810,17179870736,24696061952] 7 := va (Q:=2147484875) (M:=24696066047) (A:=[23,1472,1073741897,2147483810,17179870736,24696061952]) (K:=7) (target:=2147484875) (ngoal:=22548581172) (m60:=0x7fffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q113:V 2979633563095 70866961603 [23,1472,24696061952,69793218625,139586437250,566935684112] 7:=vb 0xa4c9ca946904 q113_b (by decide +kernel)
lemma q114_b:V 41875935231 2147485891 [39,2496,1073741897,2147483794,34359740960,41875931136] 6 := va (Q:=2147485891) (M:=41875935231) (A:=[39,2496,1073741897,2147483794,34359740960,41875931136]) (K:=6) (target:=2147485891) (ngoal:=39728449340) (m60:=0xfffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q114:V 3546569247207 2147485891 [39,2496,41875931136,69793218625,139586437250,1133871368224] 6:=vb 0xa4ba0a945904 q114_b (by decide +kernel)
lemma q115_b:V 117448703 16777427 [15,464,16777793,33555586,67111172,117440544] 6 := va (Q:=16777427) (M:=117448703) (A:=[15,464,16777793,33555586,67111172,117440544]) (K:=6) (target:=16777427) (ngoal:=100671276) (m60:=0xfffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q115:V 313567089787335 137455730883 [68719476743,137438953920,1099629068288,4398063288385,8796126576770,17592253153540] 6:=vb 0xc0db0cacba8aa06945904 q115_b (by decide +kernel)
def q110_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (369100182,3,[1408,33554562,268436484,369098752])) (.leaf (1495,3,[195,1093,1472]))) (.branch 93 (.leaf (637536666,3,[2432,536872968,637534338])) (.branch 124 (.leaf (374867350,5,[5767168,5768576,34078850,272630788,369098752])) (.leaf (9701721,4,[264513,8390664,9699328,9699393]))))) (.branch 217 (.branch 186 (.leaf (9963930,3,[2328,2432,8390664,9961602])) (.leaf (13897053,5,[3392,262209,8390664,13893632,13894725]))) (.branch 248 (.leaf (10226139,5,[2496,262209,8390664,10223616,10223811])) (.branch 279 (.leaf (10226139,5,[262209,264641,8390664,10223616,10223746])) (.leaf (10226139,5,[2496,262209,8390664,10223746,10223811]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q110_o:vz 937168351 830475457 q110_t=true:=by decide +kernel
def q110_k:Nat→List W→Nat:=va0 0x8000000100000002000000040000000800000010000000200000004000000080000001 0x4e04ed809c09db013813b60350357404c04cd009409592cb00b2c9800266800002eb96000596 0x4e0000400410000138000003500000048c0004094100b0000000002600000006180000580 0x20020800409c1000800820010010400004c00080080800b00b0080002020000022282000082 0x400404008008080100101002002020040040400940000041001049800020800002e010000404 0x4e0041009c0000013800000350000004c0041009400412080080800000000000000016000000 0x4e0061809c008201380186035011140000000000000002c00000000000000000000000000000 0x2800000050000000a000000140000001800000040000000a0000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q110_b:V 937168351 830475457 [3520,14417920,17039425,34078850,272630788,545261576,922746880] 9:=vd (Q:=830475457) (M:=937168351) (A:=[3520,14417920,17039425,34078850,272630788,545261576,922746880]) (K:=9) (target:=830475457) (ngoal:=106692894) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=579475553) (lanes:=[(14421471,8),(903089501,8),(664537563,8),(920128926,7),(391906775,7)]) (vj q110_k q110_o) (by decide +kernel) (bc (vb 0x9019429c3a04a45 q111 (by decide +kernel)) (bc (vb 0x9019c3a04a45 q112 (by decide +kernel)) (bc (vb 0x6017426836846452c82cb7937d481589891995a9dba5e8a09e6a68 q113 (by decide +kernel)) (bc (vb 0x7017426837041456462872c87947d58178d891a95ba1da5e81f8e08e1965a26a69 q114 (by decide +kernel)) (bc (vb 0x28170258390560848994ba13a94ad5b17a9bc1db25c29c2bc2cc2d q115 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q110:V 4055386295744 69549952192 [3520,14417920,922746880,68736516160,137473032320,550028444672,1100056889344] 9:=vb 0xa45a049c3942901 q110_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116_b:V 59070221791 2155875521 [3520,14417920,1074004033,2148008066,17184064516,34368129032,59055800320] 9 := va (Q:=2155875521) (M:=59070221791) (A:=[3520,14417920,1074004033,2148008066,17184064516,34368129032,59055800320]) (K:=9) (target:=2155875521) (ngoal:=56914346270) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q116:V 4113519349184 70875352256 [3520,14417920,59055800320,69793480768,139586961536,566939878400,1133879756800] 9:=vb 0xa45a049c3942901 q116_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q117_b:V 59992965151 2977955841 [14417920,922746880,1090781185,2181562370,17452498948,34904997896,59055800320] 9 := va (Q:=2977955841) (M:=59992965151) (A:=[14417920,922746880,1090781185,2181562370,17452498948,34904997896,59055800320]) (K:=9) (target:=2977955841) (ngoal:=57015009310) (m60:=0xfffffffffffffffffffff) (guard:=2080) (binit:=2210) (lanes:=[(903086109,7),(41886154779,7)]) (by decide +kernel) (bc (vb 0x7415c25c314430570d58e5d25935d565791895ba5d965 q105 (by decide +kernel)) (bc (vb 0x817c24c31443457c68ce5cf7d25d37d465569879a7de7df9609a1a649a6 q37 (by decide +kernel)) vc)) (by decide +kernel)
lemma q117:V 4114442092544 71697432576 [14417920,922746880,59055800320,69810257920,139620515840,567208312832,1134416625664] 9:=vb 0xa45a049c3942901 q117_b (by decide +kernel)
lemma q118_b:V 385970431 285298691 [23,94208,16781321,33562658,268501072,385875968] 7 := va (Q:=285298691) (M:=385970431) (A:=[23,94208,16781321,33562658,268501072,385875968]) (K:=7) (target:=285298691) (ngoal:=100671740) (m60:=0x7fffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q118:V 2955323469847 285298691 [23,94208,385875968,68736258049,137472516098,550024314896] 7:=vb 0xa489c7946904 q118_b (by decide +kernel)
def q108_t:vaa:=(.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (369121152,3,[1408,33555072,268440576,369098752])) (.leaf (637561728,4,[2432,26880,536881152]))) (.branch 93 (.leaf (22414,3,[642,1408,5134])) (.leaf (2401,3,[97,2049])))) (.branch 186 (.branch 155 (.leaf (22511,6,[97,642,1505,5135])) (.leaf (391927776,6,[1472,17039456,39584384,272634880,385875968]))) (.branch 217 (.leaf (1852391,6,[7,262241,262625,1835650])) (.branch 248 (.leaf (27639,5,[97,642,2496,10263,10903])) (.leaf (637561728,3,[2432,33555072,536881152,637534208])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (32125,4,[3392,5149,5245,10256])) (.leaf (27542,3,[642,2432,10262,16640]))) (.branch 372 (.leaf (22511,5,[642,1472,5135,5231])) (.leaf (22511,6,[15,739,1505,5128])))) (.branch 465 (.branch 434 (.leaf (9726304,4,[2368,8398848,9699328,9699424])) (.leaf (8658976,3,[262176,8650752]))) (.branch 496 (.leaf (9989014,6,[2432,524930,8398864,9961472,9961494])) (.branch 527 (.leaf (5789582,6,[524930,4199432,5767182,5768576])) (.leaf (22511,6,[15,739,1472,5225]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (22511,6,[97,739,1472,5135])) (.leaf (6051823,6,[1472,524930,6029409,6034447]))) (.branch 651 (.leaf (27639,5,[642,2496,10263,10359])) (.leaf (385897007,6,[15,50332195,301994506,385875968])))) (.branch 744 (.branch 713 (.leaf (9726325,6,[262241,264545,8398869,9699328])) (.leaf (13925756,6,[3392,262240,4199432,8398876,13893632]))) (.branch 775 (.leaf (22511,6,[642,739,1472,5135])) (.branch 806 (.leaf (630480949,6,[9699328,17039393,85213216,620756992])) (.leaf (8661088,4,[2112,8398848,8650752])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (27639,6,[23,97,642,2496,10256])) (.leaf (630480928,5,[9461760,9699328,17039392,545267712]))) (.branch 930 (.leaf (13925728,6,[3392,8661088,12598272,13893632])) (.leaf (547,3,[3,514])))) (.branch 1023 (.branch 992 (.leaf (9989014,6,[524930,8398864,9961472,9961494,9963926])) (.leaf (547,3,[3,33]))) (.branch 1054 (.leaf (4985387,4,[11,262177,4981250])) (.branch 1085 (.leaf (263520,3,[262240,263168])) (.leaf (27639,6,[642,739,2496,10263]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q108_o:vz 937197567 830475490 q108_t=true:=by decide +kernel
def q108_k:Nat→List W→Nat:=va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xd7ee001015800260915800002230130d72c0000088c06a3eb0259460200000d7ee0210a1812ca301a800057ef01a8faf80251a5d4b80291780006bf700b8afde00015fbc0002bf78058578e0130d72c0210808004a34b0000057ef0000afde0001ae580003ebea6006b800000d7ee00710f9cbae2bf0000057ef000012c200015e3930035c016005780 0x50400100180000000580000003001005040000000c00006a0009060000000002e0000210004a00000000028200001a800010018400000078000028200000b8000000184000000780080282000013000010008000004a00000000f0000050400000a0800006a000000980000000c20000001c00002e000000061000000c200000a0800004c000000580 0x5c6001010000020010800000210100502000000808042143000940000000000c20200a0000820010800002e3000800c0001025841800111800009c00010050400000b8c00001718040140800100504021000000401400000002e300000b80000026000000a0e8200028000000504001001840820030000002820000100200001600000348002000280 0x13800000000002601010000000001300000000000000601e0001040020000005040210000028a2010000005c0008028100200a05490009050000281700b800c20000170000002e00058000e010050200000000004a0000000005e10000281e0000a0580000a3ea0002800000013800010078412e0140000005e10000000000005039000140010001400 0x502e000000000000000000000000130002c0000000006a000020802000000013800000000128000000000140f0100503802500000b8000000000287700b8281e0000503c0000a3480580580013000000000000004a003000001408000028de000104000001408260000000000502e00700a088200a000000140f0000000000000000000000016000000 0x130132c00000000000000000000000000050200000000000000000000000001a800000000000000000000000000000000000000000000000000000000000130002c0000000000000000000000000000000000000000000000000000000000552e00000000b800000000000000000000000000000000000000000000 0xc0000000c0000002000000030000000c0000000c0000003000000050000000c000000100000003000000060000000c000000180000003000000050000000c000000180000003000000060000000c0000000c0000002000000060000000a0000000c0000002000000030000000a00000018000000300000006000000060000000c000000200000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q108_b:V 937197567 830475490 [31,3520,14417920,17039457,34079362,272634888,545269776,922746880] 11:=vd (Q:=830475490) (M:=937197567) (A:=[31,3520,14417920,17039457,34079362,272634888,545269776,922746880]) (K:=11) (target:=830475490) (ngoal:=106722077) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=34905131040) (binit:=38176954465) (lanes:=[(664562679,10),(937197536,10),(14450687,10),(937194047,10),(385898479,8),(664562656,8)]) (vj q108_k q108_o) (by decide +kernel) (bc (vb 0x7817c28038c590694aa0ea4f q109 (by decide +kernel)) (bc (vb 0x90694a9cda0ea4f q110 (by decide +kernel)) (bc (vb 0x7817c28038848c590694a9cda0ea4f q116 (by decide +kernel)) (bc (vb 0x7817c28038848c590694a9cda0ea4f q117 (by decide +kernel)) (bc (vb 0x1c12431046453464079089499caa4b40d90e90f611a59a5b9659e6a68 q118 (by decide +kernel)) (bc (vb 0x6017426836456062c874a2cb68c64e68f7937d481589891995a9dba5e8a0a68 q113 (by decide +kernel)) vc)))))) (by decide +kernel)
lemma q108:V 4114442096064 71697435840 [3520,14417920,922746880,59055800320,69810257984,139620515968,567208313856,1134416627712] 11:=vb 0xa4fa0e9cd94a9068c58848037c2781 q108_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q107_b:V 59992997887 2977959115 [55,3520,14417920,922746880,1090781257,2181563010,17452504080,34905008160,59055800320] 12 := va (Q:=2977959115) (M:=59992997887) (A:=[55,3520,14417920,922746880,1090781257,2181563010,17452504080,34905008160,59055800320]) (K:=12) (target:=2977959115) (ngoal:=57015038772) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(59992997832,12)]) (by decide +kernel) (bc (vb 0x90494a9cda0ea4f q108 (by decide +kernel)) vc) (by decide +kernel)
lemma q107:V 4114442096119 71697435843 [55,3520,14417920,922746880,59055800320,69810257985,139620515970,567208313872,1134416627744] 12:=vb 0xa4fa0e9cd94a904 q107_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=vao 3839 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336462367142,2336462227586,8),(2336472172966,2199031646338,8),(2473901353902,274877958274,9),(3435973992486,1099511644162,7),(3435983953920,137447358464,7),(1236960698406,1236958986242,8),(3546579630567,2155894979,11),(2979633655831,620622860291,9),(4114442096119,71697435843,12)]) (by decide +kernel) (bc (vb 0x1c12c21c32063084894cc4cd48e5cf4d2965 q28 (by decide +kernel)) (bc (vo (by decide +kernel) q96) (bc (vo (by decide +kernel) q99) (bc (vb 0x4024c358658e5cf4d2a20963a64a26 q24 (by decide +kernel)) (bc (vb 0x4ce40f5d1512595960a23a64 q24 (by decide +kernel)) (bc (vo (by decide +kernel) q101) (bc (vo (by decide +kernel) q102) (bc (vo (by decide +kernel) q106) (bc (vo (by decide +kernel) q107) vc))))))))))
lemma sol3935 : root 3935 := va1 (Ms:=46182173419) (Ks:=10) (by decide +kernel) (vb 0x2c15c21041458c630734840a44c48e4517927935545968d78587998da85d7de8e0 q6 (by decide +kernel))
lemma sol3951 : root 3951 := va1 (Ms:=50164067200) (Ks:=10) (by decide +kernel) (vb 0x4084c954a58c80e5cf8507d18d26946d665775869a71b7dd7de8a1 q62 (by decide +kernel))
lemma sol3959 : root 3959 := va1 (Ms:=57996438912) (Ks:=10) (by decide +kernel) (vb 0x5c25045854c62c85c95ca44e50f5108d45958168977d88e08e1 q22 (by decide +kernel))
lemma sol3963 : root 3963 := va1 (Ms:=49404373888) (Ks:=10) (by decide +kernel) (vb 0x40858964a6cc80e70f8507d18d251475575775a75c7dd8a1 q40 (by decide +kernel))
lemma sol3965 : root 3965 := va1 (Ms:=46182349504) (Ks:=10) (by decide +kernel) (vb 0x28728840d78e8507d18d259359489f q65 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120:V 55616679987 2969636867 [208896,855638016,1090523137,17448370192,34896740384,54760833024] 10:=va (Q:=2969636867) (M:=55616679987) (A:=[208896,855638016,1090523137,17448370192,34896740384,54760833024]) (K:=10) (target:=2969636867) (ngoal:=52647043120) (m60:=0xffffffffffffffff) (guard:=8521760) (binit:=9320609) (lanes:=[(38168309795,9),(839065650,8),(20401172499,7),(20719861779,7)]) (by decide +kernel) (bc (vb 0x60174264644e7938d47d88e0 q7 (by decide +kernel)) (bc (vb 0x3c26c57c644e4108517da8dd85e8608e2 q17 (by decide +kernel)) (bc (vb 0x3c144248554e4105d15527938967d87d979c89e7df q8 (by decide +kernel)) (bc (vb 0x3013c244560d7106527938967d879a79c89d89e7df q8 (by decide +kernel)) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q119:V 55630049331 2978025475 [208896,13369344,855638016,1090785281,17452564496,34905128992,54760833024] 11:=va (Q:=2978025475) (M:=55630049331) (A:=[208896,13369344,855638016,1090785281,17452564496,34905128992,54760833024]) (K:=11) (target:=2978025475) (ngoal:=52652023856) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(55616679987,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q120) vc) (by decide +kernel)
lemma sol3966 : root 3966 := va1 (Ms:=55630049331) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q119)
lemma q122_b:V 44711448579 9143619584 [167937,1090523136,8724185088,34896740352,44023414784] 7 := va (Q:=9143619584) (M:=44711448579) (A:=[167937,1090523136,8724185088,34896740352,44023414784]) (K:=7) (target:=9143619584) (ngoal:=35567828995) (m60:=0x3fffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q122:V 2518612611072 9143619584 [1090523136,8724185088,34896740352,44023414784,274878074880] 7:=vb 0xa42981 q122_b (by decide +kernel)
lemma q123_b:V 7516221455 2147504131 [7,28672,1073745921,4294983684,7516192768] 7 := va (Q:=2147504131) (M:=7516221455) (A:=[7,28672,1073745921,4294983684,7516192768]) (K:=7) (target:=2147504131) (ngoal:=5368717324) (m60:=0x1ffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q123:V 2206539476999 2147504131 [7,28672,1073745921,4294983684,7516192768] 7:=vb 0xa44 q123_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q121_b:V 16106188863 10737471491 [15,61440,1073745921,4294983684,8589967384,16106127360] 9 := va (Q:=10737471491) (M:=16106188863) (A:=[15,61440,1073745921,4294983684,8589967384,16106127360]) (K:=9) (target:=10737471491) (ngoal:=5368717372) (m60:=0x1ffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(15032442942,8),(11811205179,8),(7516221479,8)]) (by decide +kernel) (bc (vb 0x3024436046c574684d78e8cf6127d979c85e81f9a0a618e29a4a67 q122 (by decide +kernel)) (bc (vb 0x1c124228440588684878a7cb94d7ce850791a5f860962963a66 q82 (by decide +kernel)) (bc (vb 0xa46 q123 (by decide +kernel)) vc))) (by decide +kernel)
lemma q121:V 2490007351311 10737471491 [15,61440,1073745921,4294983684,16106127360,283467874312] 9:=vb 0xa46985 q121_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=vao 3967 6 [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2749148258326,2749047586818,8),(2490007351311,10737471491,9),(3023656978074,824633721986,7),(2886218114432,2336462292096,7),(2886587211776,2199291772928,7),(3573423803050,274886297730,8),(3435973839270,1236950583426,7),(3435973992486,1099511644162,7)]) (by decide +kernel) (bc (vb 0x40138240314534670d68e70f45165269365471869a9e5 q28 (by decide +kernel)) (bc (vo (by decide +kernel) q121) (bc (vb 0x1822042c52874882c950a5cb9cc5139d59989e5 q29 (by decide +kernel)) (bc (vb 0x2872882cb40d40e4519e59e69e7 q30 (by decide +kernel)) (bc (vb 0x68e3cf4519526db75da5ea609629e4a66a68 q17 (by decide +kernel)) (bc (vb 0x34240444658864a70c54e5d14d25d47565d77589a0a23a64 q1 (by decide +kernel)) (bc (vb 0x1824835062c75c8509a0c513958965a27 q29 (by decide +kernel)) (bc (vb 0x4024c358644e5cf5d1594a20963a64a26 q24 (by decide +kernel)) vc)))))))))
lemma sol3999 : root 3999 := va1 (Ms:=42530402343) (Ks:=10) (by decide +kernel) (vb 0x10138280380568630878980b60c7cf7d16526548d569775879981a79b7de81f8e0 q95 (by decide +kernel))
lemma q127:V 587202595 553648131 [35,16777217,33554434] 4:=va (Q:=553648131) (M:=587202595) (A:=[35,16777217,33554434]) (K:=4) (target:=553648131) (ngoal:=33554464) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q126:V 27917395610 10737517698 [1664,106496,8589967880,17179935760,27917287424] 8:=va (Q:=10737517698) (M:=27917395610) (A:=[1664,106496,8589967880,17179935760,27917287424]) (K:=8) (target:=10737517698) (ngoal:=17179877912) (m60:=0x7ffffffff) (guard:=8521760) (binit:=9320545) (lanes:=[(27917393946,7),(108186,7),(10737459210,5),(74898,5)]) (by decide +kernel) (bc (vb 0x30244460584d6ce7517d985e89f8a08e3 q21 (by decide +kernel)) (bc (vb 0x3024446056c874a78b78d84e4108d16126d985c79e8e2 q21 (by decide +kernel)) (bc (vb 0x8413c284484684e6107d985a7de860 q127 (by decide +kernel)) (bc (vb 0x28140228528628860b64e751 q127 (by decide +kernel)) vc)))) (by decide +kernel)
def q125_t:vaa:=(.branch 155 (.branch 62 (.branch 31 (.leaf (671088832,3,[192,134217792])) (.leaf (570425378,3,[34,33554434]))) (.branch 93 (.leaf (570564642,5,[139264,139298,33562626])) (.branch 124 (.leaf (671252520,5,[40,163880,134250504])) (.leaf (50331668,3,[20,16777220]))))) (.branch 217 (.branch 186 (.leaf (704815312,5,[208,33726480,134250560])) (.leaf (45067,5,[8194,40970,45056]))) (.branch 248 (.leaf (45067,5,[11,32776,40970])) (.branch 279 (.leaf (50343956,5,[12288,12308,33562640])) (.leaf (150995021,5,[9,77,134217800]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q125_o:vz 721596671 553685075 q125_t=true:=by decide +kernel
def q125_k:Nat→List W→Nat:=va0 0x8000000100000002000000040000000800000010000000200000004000000080000001 0x480002683003014000160160002c02d50150680300001450050050880880891000011280000c0 0x480003000000000160000800800000680000001400000050000880000000011000000c0 0x268000301400010010000280281015008010000040005005000088088100000108000040 0x400002402002010000140140002c0004004020000000001001001008008008000000000000000 0x0 0x0 0x2800000050000000a000000140000002800000030000000a00000014000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q125_b:V 721596671 553685075 [43,212,176128,33562642,134250568,537002144] 10:=vd (Q:=553685075) (M:=721596671) (A:=[43,212,176128,33562642,134250568,537002144]) (K:=10) (target:=553685075) (ngoal:=167911596) (m60:=0xffffffffffffffff) (guard:=8521760) (binit:=9320545) (lanes:=[(721596459,9),(184594527,9),(587202743,7),(688033988,7)]) (vj q125_k q125_o) (by decide +kernel) (bc (vb 0x1c12822c440630860b30c4cd44e5907517527546576187da89c8de q67 (by decide +kernel)) (bc (vb 0x1c16022436c46452876ca60b40d6ce6106517d985a89c860 q126 (by decide +kernel)) (bc (vb 0x3013c24434855465c83cd4906525535d67587596da q8 (by decide +kernel)) (bc (vb 0x4835475c83cd5506d26d35d6758759 q8 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q125:V 46892494891 11291103235 [43,176128,2181046274,8724185096,34896740384,46170898432] 10:=vb 0x8c88477c5783 q125_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q124:V 51254587439 11291119619 [47,192512,2181046274,4362092548,8724185096,34896740384,50465865728] 11:=va (Q:=11291119619) (M:=51254587439) (A:=[47,192512,2181046274,4362092548,8724185096,34896740384,50465865728]) (K:=11) (target:=11291119619) (ngoal:=39963467820) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(46892494891,11)]) (by decide +kernel) (bc (vo (by decide +kernel) q125) vc) (by decide +kernel)
lemma sol4015 : root 4015 := va1 (Ms:=51254587439) (Ks:=11) (by decide +kernel) (vo (by decide +kernel) q124)
lemma sol4023 : root 4023 := va1 (Ms:=732868651) (Ks:=10) (by decide +kernel) (vb 0x814c31046453464c848960b30c4cd5cf4907516136545556566d761875a75c q95 (by decide +kernel))
lemma sol4027 : root 4027 := va1 (Ms:=42530404800) (Ks:=10) (by decide +kernel) (vb 0x1c17c26453461c77c864934c34d8ce40f7516538146977587d979a79b7dd8de81f8208e1 q6 (by decide +kernel))
lemma sol4029 : root 4029 := va1 (Ms:=46182349504) (Ks:=10) (by decide +kernel) (vb 0x28740d59389f q65 (by decide +kernel))
lemma sol4030 : root 4030 := va1 (Ms:=869216307) (Ks:=10) (by decide +kernel) (vb 0x7415c244570d58e653 q6 (by decide +kernel))
lemma q129_b:V 151599 20483 [37,16388,131106,151552] 6 := va (Q:=20483) (M:=151599) (A:=[37,16388,131106,151552]) (K:=6) (target:=20483) (ngoal:=131116) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q129:V 3298535034917 1099511648257 [37,16388,151552,1099511758880] 6:=vb 0xa44a02 q129_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q128_b:V 153967 22595 [37,2368,16644,133154,151552] 8 := va (Q:=22595) (M:=153967) (A:=[37,2368,16644,133154,151552]) (K:=8) (target:=22595) (ngoal:=131372) (m60:=0x3fffffff) (guard:=133152) (binit:=145633) (lanes:=[(151599,7),(137290,5),(2155,5)]) (by decide +kernel) (bc (vb 0xa02a44 q129 (by decide +kernel)) (bc (vb 0x301302144446a0da52 q45 (by decide +kernel)) (bc (vb 0xa02a44 q45 (by decide +kernel)) vc))) (by decide +kernel)
lemma q128:V 3298535037285 1099511650369 [37,2368,16644,151552,1099511760928] 8:=vb 0xa44a02 q128_b (by decide +kernel)
lemma q131_b:V 153967 22593 [37,2368,16646,133152,151552] 6 := va (Q:=22593) (M:=153967) (A:=[37,2368,16646,133152,151552]) (K:=6) (target:=22593) (ngoal:=131374) (m60:=0x3fffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q131:V 2336462362981 22593 [37,2368,133152,151552,137438970116] 6:=vb 0xa44942 q131_b (by decide +kernel)
lemma q132_b:V 145603 6337 [2240,8321,133120,143360] 5 := va (Q:=6337) (M:=145603) (A:=[2240,8321,133120,143360]) (K:=5) (target:=6337) (ngoal:=139266) (m60:=0x7fff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q132:V 2267742877888 68719483072 [2240,133120,143360,68719485056] 5:=vb 0xa42901 q132_b (by decide +kernel)
lemma q133_b:V 143407 4103 [35,8198,131104,143360] 5 := va (Q:=4103) (M:=143407) (A:=[35,8198,131104,143360]) (K:=5) (target:=4103) (ngoal:=139304) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q133:V 2267742875683 68719480835 [35,131104,143360,68719484930] 5:=vb 0xa44903 q133_b (by decide +kernel)
lemma q134_b:V 28735 20491 [7,8202,16404,28672] 5 := va (Q:=20491) (M:=28735) (A:=[7,8202,16404,28672]) (K:=5) (target:=20491) (ngoal:=8244) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q134:V 2405181714439 68719497219 [7,28672,68719484930,137438969860] 5:=vb 0xa46945904 q134_b (by decide +kernel)
lemma q135_b:V 12495 4295 [3,192,8326,12288] 5 := va (Q:=4295) (M:=12495) (A:=[3,192,8326,12288]) (K:=5) (target:=4295) (ngoal:=8200) (m60:=0xfff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q135:V 2267742744771 68719481027 [3,192,12288,68719485058] 5:=vb 0xa44903 q135_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q130_b:V 162815 22731 [39,2496,8330,16660,133152,159744] 9 := va (Q:=22731) (M:=162815) (A:=[39,2496,8330,16660,133152,159744]) (K:=9) (target:=22731) (ngoal:=140084) (m60:=0xffffffffffffff) (guard:=34905131040) (binit:=38177487074) (lanes:=[(154485,7),(146120,6),(143915,6),(29215,6),(13003,6),(29656,6)]) (by decide +kernel) (bc (vb 0x945a4a q131 (by decide +kernel)) (bc (vb 0x904a4a q132 (by decide +kernel)) (bc (vb 0x904a4a q133 (by decide +kernel)) (bc (vb 0x904945a4a q134 (by decide +kernel)) (bc (vb 0x904a4a q135 (by decide +kernel)) (bc (vb 0x1811c22031841c5207908949a4a965 q134 (by decide +kernel)) vc)))))) (by decide +kernel)
lemma q130:V 2405181848039 68719499459 [39,2496,133152,159744,68719485058,137438970116] 9:=vb 0xa4a945904 q130_b (by decide +kernel)
def q136_t:vaa:=(.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (77,3,[68,72])) (.leaf (174032,3,[208,8464,33344,172032]))) (.branch 93 (.leaf (12564,3,[20,8464])) (.leaf (2042,3,[208,274,618])))) (.branch 186 (.branch 155 (.leaf (178132,5,[212,8464,33344,174036,176128])) (.leaf (144679,4,[35,8450,140578,143360]))) (.branch 217 (.leaf (1463,4,[35,148,274,1458])) (.branch 248 (.leaf (169668,3,[4292,33344,167936])) (.leaf (862,3,[84,274,586])))))) (.branch 434 (.branch 341 (.branch 310 (.leaf (863,5,[84,274,586])) (.leaf (1463,3,[5,35,148,274]))) (.branch 372 (.leaf (45908,5,[84,33344,41232])) (.branch 403 (.leaf (277,3,[20,272])) (.leaf (169668,3,[196,4100,33344,167936]))))) (.branch 496 (.branch 465 (.leaf (174032,4,[8464,33344,172032,173824])) (.leaf (4676,3,[68,576]))) (.branch 527 (.leaf (77,3,[9,72])) (.branch 558 (.leaf (12308,3,[8208,12288])) (.leaf (12567,4,[3,5,20,8466])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136_o:vz 178175 36947 q136_t=true:=by decide +kernel
def q136_k:Nat→List W→Nat:=va0 0x40000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xc45c000180a0000004d00002488000a9f400014b6200000115000166a8000016dc00001af8000035e00052d88000016dc0011a938002b7d400000ff40000c45000153e80000004d 0xc0001008000000090000008800008440000006200000014000000a800000014000002a00000054000021880000008c0000011800000d4000001a000000050000006800000044 0x140001800000000480000048000020900000080200000110000104800000008c00000890000011200010480000002500001081000021100000022400008440000108800000048 0x5000000000000000000000000000a8000000412000000000000142200000025000001250000024a0005200000000448001129100008240000004d400000000000412000000000 0x844800000000000000000000000000a9c00001480000000000000000000000044800000000000000000000000000016c800118000002a7d40000000000000000001500000000000 0x2b0000000000000000000000000000000000 0x1000000018000000300000006000000100000001800000030000000a0000000c0000002800000030000000600000010000000200000005000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136_b:V 178175 36947 [43,212,8466,33352,132256,176128] 9:=vd (Q:=36947) (M:=178175) (A:=[43,212,8466,33352,132256,176128]) (K:=9) (target:=36947) (ngoal:=141228) (m60:=0x3fffffffffffff) (guard:=32) (binit:=33) (lanes:=[(45919,8)]) (vj q136_k q136_o) (by decide +kernel) (bc (vb 0x1011827837847c584790994a84d78e7d0 q91 (by decide +kernel)) vc) (by decide +kernel)
lemma q136:V 1489280086059 10737455107 [43,176128,46170898432,70866968578,283467874312,1133871497248] 9:=vb 0xa0b98a9098c88477c5783 q136_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=vao 4031 6 [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816] (fun w : Nat => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3298535037285,1099511650369,8),(3435983536165,137447342081,7),(2554431799307,2484638580739,7),(2554431844352,2278480187392,7),(2554431844363,2209760710659,8),(1418423697449,1382987857921,8),(3573412960873,274877945921,8),(3617446955584,2482499487808,8),(3050500522009,558345748481,7),(2405181848039,68719499459,9),(1489280086059,10737455107,9)]) (by decide +kernel) (bc (vo (by decide +kernel) q128) (bc (vb 0x34140344650e5d14924d35d45955d7960a23a64 q24 (by decide +kernel)) (bc (vb 0x1812022c42072c97cd84f7927df860 q30 (by decide +kernel)) (bc (vb 0x3c734930c84d3ce7cf79285f9a5 q30 (by decide +kernel)) (bc (vb 0x101a4298490590898aa4b90d78e8507d199f9209a3a65a67 q126 (by decide +kernel)) (bc (vb 0x415c248348454654e5cf4925538d47955d685885f8e2a26a27 q101 (by decide +kernel)) (bc (vb 0x1c12042863473c844938a30b40c64d38e40f69071271a71b9a0a21a63 q73 (by decide +kernel)) (bc (vb 0x3c740a44c4504515938d6797858a1ca5d99ea1fa23a67a69 q55 (by decide +kernel)) (bc (vb 0x34140444588e8517927948578989e09a3a64 q24 (by decide +kernel)) (bc (vo (by decide +kernel) q130) (bc (vo (by decide +kernel) q136) vc))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=vao 4063 6 [68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2363305756249,2345052144705,8),(355411472395,10737455107,9),(2430951491096,77309412352,7),(2614561353920,2476048650432,7),(3060173250560,277033779200,7),(2552284352521,2276332703745,7),(2827164581897,558345748481,7),(2828238585866,629212708866,7),(2860458704936,77317799936,7)]) (by decide +kernel) (bc (vb 0x18118218414578630734a44b44d78e8927938948588a2965 q28 (by decide +kernel)) (bc (vb 0x3027844867d04d28d69a6 q90 (by decide +kernel)) (bc (vb 0x34440544a4cb40e4d18928978589208a2963a64965 q24 (by decide +kernel)) (bc (vb 0x1c72083497cc34d7ce7cf7927df965 q30 (by decide +kernel)) (bc (vb 0x44e5d18d28d48d77d89a09e3a64a68 q24 (by decide +kernel)) (bc (vb 0x1812043c784c3cf85079285f9a5 q30 (by decide +kernel)) (bc (vb 0x34140448e4917927935547978589e0923a649e5 q24 (by decide +kernel)) (bc (vb 0x18220490c4d39145559169d89209e29e7 q29 (by decide +kernel)) (bc (vb 0x34440640e5d18d25d48d68d78589209e3a64a65a68 q24 (by decide +kernel)) vc))))))))))
lemma q138_b:V 9814708227 8606748674 [36865,1090523136,8724185088,9663676416] 6 := va (Q:=8606748674) (M:=9814708227) (A:=[36865,1090523136,8724185088,9663676416]) (K:=6) (target:=8606748674) (ngoal:=1207959553) (m60:=0x7fff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q138:V 2483715870720 2207630004224 [1090523136,8724185088,9663676416,274877943808] 6:=vb 0xa42981 q138_b (by decide +kernel)
lemma q139_b:V 3271569411 2164264962 [12289,1090523136,2181046272,3221225472] 5 := va (Q:=2164264962) (M:=3271569411) (A:=[12289,1090523136,2181046272,3221225472]) (K:=5) (target:=2164264962) (ngoal:=1107304449) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q139:V 2477172731904 2201187520512 [1090523136,2181046272,3221225472,274877919232] 5:=vb 0xa42981 q139_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q137_b:V 11995754499 10754232322 [45057,1090523136,2181046272,8724185088,11811160064] 8 := va (Q:=10754232322) (M:=11995754499) (A:=[45057,1090523136,2181046272,8724185088,11811160064]) (K:=8) (target:=10754232322) (ngoal:=1241522177) (m60:=0x3fffffff) (guard:=133152) (binit:=145569) (lanes:=[(9814708227,7),(3271569411,6),(167813123,5)]) (by decide +kernel) (bc (vb 0x981a42 q138 (by decide +kernel)) (bc (vb 0x981a42 q139 (by decide +kernel)) (bc (vb 0x8114234364638e3cf4506d269a6db75c q9 (by decide +kernel)) vc))) (by decide +kernel)
lemma q137:V 2485896916992 2209777487872 [1090523136,2181046272,8724185088,11811160064,274877952000] 8:=vb 0xa42981 q137_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q140_b:V 44711451207 9143621697 [2625,167938,1090523200,8724185600,34896742400,44023414784] 9 := va (Q:=9143621697) (M:=44711451207) (A:=[2625,167938,1090523200,8724185600,34896742400,44023414784]) (K:=9) (target:=9143621697) (ngoal:=35567829510) (m60:=0xffffffffffffff) (guard:=8521760) (binit:=9320673) (lanes:=[(44711448582,8),(671255047,6),(43620764165,6),(9814671941,6)]) (by decide +kernel) (bc (vb 0x982a43 q122 (by decide +kernel)) (bc (vb 0x30134240378a7cc7cd44e89075191295ca5e8a0963965 q44 (by decide +kernel)) (bc (vb 0x418426c324434c8ce74f8d075c8de9a2a64 q83 (by decide +kernel)) (bc (vb 0x418426c324424734a78e60f79079c99fa62a67 q83 (by decide +kernel)) vc)))) (by decide +kernel)
lemma q140:V 2656051567168 146582575168 [1090523200,8724185600,34896742400,44023414784,137438956096,274878074880] 9:=vb 0xa43982941 q140_b (by decide +kernel)
def q141_t:vaa:=(.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (167813414,3,[262,33595426,134250500])) (.leaf (167814438,3,[262,33595426,134218752,134250500]))) (.branch 93 (.leaf (184595751,5,[263,50376739,151031813])) (.branch 124 (.leaf (704816430,5,[270,33726498,33726766,134250500,537001992])) (.leaf (50333139,4,[208,16777539,33554562,33554819]))))) (.branch 217 (.branch 186 (.leaf (587347243,5,[267,16781313,33697826,33698091,537001992])) (.leaf (184595751,4,[16781575,33599522,134250500,150995968]))) (.branch 248 (.leaf (50333139,4,[208,259,16777539,33554562])) (.branch 279 (.leaf (587347243,5,[267,16781579,33697826,537001992])) (.leaf (150994949,3,[5,16777217])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (570428826,4,[266,2192,33554562,536873226])) (.leaf (141754,4,[266,133128,139426,139562]))) (.branch 403 (.leaf (50333139,3,[208,16777539,16778320,33554562])) (.branch 434 (.leaf (184551383,5,[263,50331843,150995669])) (.leaf (704816430,5,[270,33726498,134250500,536870920]))))) (.branch 527 (.branch 496 (.leaf (12291,3,[3,4097])) (.leaf (671252480,3,[163840,134250496]))) (.branch 558 (.leaf (570564618,4,[10,139264,537001992])) (.branch 589 (.leaf (704644366,5,[270,570425354,671088652])) (.leaf (184551383,5,[263,16777543,33554562,134218452])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q141_o:vz 721600511 553687238 q141_t=true:=by decide +kernel
def q141_k:Nat→List W→Nat:=va0 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x16000faea800143910110052802800000006006a80a94b858003eb830005d300045374880036684800002a302352b06000ba62c02d49d1811a95830005d354054a5c2c02d49c50052930a00a126 0x20e0000043800000050002800000000006000004380000083800000d0000002140000042800000028000010b000001a00400441c0000085800000d00000021c0000041c000008300000106 0x200028e8800002800110000800800000002002080a8088180006181000143000410100000224008000008100110b000002060802c088080080081000143040540440c02c08c10050110200a022 0x4000104a00000310010004000000000000000020020010480016a81000450000441440800020800000000202302202000286200200101011811020000820405425c24024014400020008008004 0x100005a8000000000000000000000000000000080000020000000002000082000442548000242800000002002000804000104240010001011895820001831001000800000000400400200000000 0x10010004000000004004001000000000000000000000000 0xa000000140000002000000030000000600000014000000280000003000000080000001000000018000000500000008000000100000002800000040000000a00000014000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q141_b:V 721600511 553687238 [271,2768,176160,16781377,33562754,134251012,537004040] 10:=vd (Q:=553687238) (M:=721600511) (A:=[271,2768,176160,16781377,33562754,134251012,537004040]) (K:=10) (target:=553687238) (ngoal:=167913273) (m60:=0x7ffffffffffffffffffffffff) (guard:=133152) (binit:=145634) (lanes:=[(688035117,8),(184551383,7),(704647070,7)]) (vj q141_k q141_o) (by decide +kernel) (bc (vb 0x1012432041452862c928a30b60c40d4106d26166d7758 q27 (by decide +kernel)) (bc (vb 0x1c11437456467877c88c990a94b7997daa5c79e91fa64a66 q85 (by decide +kernel)) (bc (vb 0x1c11c31446056467887c98ca90b94c959a5c8df8e0a64965a66 q85 (by decide +kernel)) vc))) (by decide +kernel)
lemma q141:V 3757744241344 11291105472 [1090523200,2181046400,8724185600,34896742400,137438956224,274878083072,1145682526208] 10:=vb 0xa4ba099869458c48437c2781 q141_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=vao 4079 6 [68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(344235073574,344134270978,8),(2485896916992,2209777487872,8),(2543191203874,275414777858,7),(2543224766500,69256364032,7),(2817805254674,550024249346,7),(3370525917187,3300699144195,7),(3378159550474,2209760673794,7),(3613762146304,1100065296384,8),(2656051567168,146582575168,9),(3757744241344,11291105472,10)]) (by decide +kernel) (bc (vb 0x64334674f654695758965a27 q101 (by decide +kernel)) (bc (vo (by decide +kernel) q137) (bc (vb 0x4024c66526546577589a0923a649a5 q24 (by decide +kernel)) (bc (vb 0x3434064cf4d16926977589209a3a64 q24 (by decide +kernel)) (bc (vb 0x3424054ce4d16525947189e0923a649e5 q24 (by decide +kernel)) (bc (vb 0x18120278960c78d7cf65279a7dfa27 q30 (by decide +kernel)) (bc (vb 0x3423c43ce9126daa5e860a24a69 q17 (by decide +kernel)) (bc (vb 0x34d80e40f6928d46977588d979a81d8de8dfa208e19a3a64a67 q1 (by decide +kernel)) (bc (vo (by decide +kernel) q140) (bc (vo (by decide +kernel) q141) vc)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q143_b:V 14114815 8477761 [55,3400,217216,266305,1065220,4260880,8521760] 10 := va (Q:=8477761) (M:=14114815) (A:=[55,3400,217216,266305,1065220,4260880,8521760]) (K:=10) (target:=8477761) (ngoal:=5637054) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=596523233) (lanes:=[(13049595,9),(12848763,7),(9851559,7),(9853896,7),(13848456,7)]) (by decide +kernel) (bc (vb 0x4012825844c630730848a40b54c78d7d18527935947967d789885f8608a2 q104 (by decide +kernel)) (bc (vb 0x18118230434548644760a64b74c64d592913957a5875991aa5e q105 (by decide +kernel)) (bc (vb 0xc13826436445066c874a7cd84f8d29539d5a588da9dca5e8e29649e6 q38 (by decide +kernel)) (bc (vb 0x18130218448630748860964a74c78d7cf8d2913955a587598daa5ea5f964a65a66 q85 (by decide +kernel)) (bc (vb 0x28140228458640858960a64b74c78f7d18d2915957a587598daa5e95f960924 q85 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q143:V 2680073706869 8477761 [266305,1065220,4260880,8521760,68719476789,137438956864,274878124032] 10:=vb 0xa4a988944902 q143_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q142_b:V 56922439679 8477761 [55,3400,217216,1074008129,4296032516,17184130064,34368260128,56908317184] 11 := va (Q:=8477761) (M:=56922439679) (A:=[55,3400,217216,1074008129,4296032516,17184130064,34368260128,56908317184]) (K:=11) (target:=8477761) (ngoal:=56913961918) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(14122495,11)]) (by decide +kernel) (bc (vb 0x902944988a4e q143 (by decide +kernel)) vc) (by decide +kernel)
lemma q142:V 3836493651317 8477761 [1074008129,4296032516,17184130064,34368260128,68719476789,137438956864,274878124032,1156419944448] 11:=vb 0xa4ea0a988944902 q142_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=vao 4087 6 [68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2267744595975,2199023276035,8),(2267752050723,2267751124995,8),(2383718566656,146037327872,9),(2542629691426,274886295554,7),(2542630223908,68727881728,7),(343607500838,343605788674,8),(3402696491041,1099520016385,7),(3836493651317,8477761,11)]) (by decide +kernel) (bc (vb 0x1414c334634848930c34d48e48f5d3965 q96 (by decide +kernel)) (bc (vb 0x3024864d2 q28 (by decide +kernel)) (bc (vb 0x3825032048063c854984c44e5cf8508d25d55d69a6 q99 (by decide +kernel)) (bc (vb 0x4025864d29a0923a649a5 q24 (by decide +kernel)) (bc (vb 0x3434064cf4d15125959209a3a64 q24 (by decide +kernel)) (bc (vb 0x4c33465cf965a27 q101 (by decide +kernel)) (bc (vb 0x34140678e7914928d47978dfa20923a64a65 q24 (by decide +kernel)) (bc (vo (by decide +kernel) q142) vc)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=vao 4091 6 [68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336462367142,2336462227586,8),(3326452278938,10737517698,9),(2405181760658,2267742798978,7),(2405181827234,2199023257730,7),(3381213057037,1108101615617,8),(2405181768980,206158513152,7),(2405181835556,68719495168,7)]) (by decide +kernel) (bc (vb 0x1c11c33463084894cc4cd5cf965 q28 (by decide +kernel)) (bc (vb 0x28140210388428528830a38b38d40f7d07918a1a27 q121 (by decide +kernel)) (bc (vb 0x1822052872c830b40c40d38e40f4519659a6 q30 (by decide +kernel)) (bc (vb 0x3c26466c874c64e91291a91ca5ea60922964a65a66 q17 (by decide +kernel)) (bc (vb 0x1c12032848482893cb34d78e84f41079181a79b85d81fa20921922a63 q73 (by decide +kernel)) (bc (vb 0x1832c52872c948b40c50f5d15d35d59659a6 q29 (by decide +kernel)) (bc (vb 0x3434064c958c40e5cf591594920963a64 q24 (by decide +kernel)) vc))))))))
lemma q145_b:V 21474919711 82952 [21,81922,4294983940,17179935760,21474836488] 7 := va (Q:=82952) (M:=21474919711) (A:=[21,81922,4294983940,17179935760,21474836488]) (K:=7) (target:=82952) (ngoal:=21474836759) (m60:=0xfffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q145:V 1327144977684 1099511710720 [4294983940,17179935760,68719476756,137439035392,1120986464256] 7:=vb 0xa04942901 q145_b (by decide +kernel)
lemma q146_b:V 18253612119 1093 [19,1073741889,17179870224,18253611012] 5 := va (Q:=1093) (M:=18253612119) (A:=[19,1073741889,17179870224,18253611012]) (K:=5) (target:=1093) (ngoal:=18253611026) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q146:V 1186484716625 1099511628865 [1073741889,17179870224,68719476753,1117765238784] 5:=vb 0xa03902 q146_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q144_b:V 22548665727 87137 [23,86024,1073745985,4294983940,17179935760,22548578336] 9 := va (Q:=87137) (M:=22548665727) (A:=[23,86024,1073745985,4294983940,17179935760,22548578336]) (K:=9) (target:=87137) (ngoal:=22548578590) (m60:=0xffffffffffffff) (guard:=133152) (binit:=145569) (lanes:=[(21474919742,8),(5368729960,7),(18253612147,6)]) (by decide +kernel) (bc (vb 0x902944a06 q145 (by decide +kernel)) (bc (vb 0x3828033848061c730878990d94fadfb21ae5ae6 q32 (by decide +kernel)) (bc (vb 0x902a06 q146 (by decide +kernel)) vc))) (by decide +kernel)
lemma q144:V 1328218723669 1099511714881 [1073745985,4294983940,17179935760,68719476757,137439039488,1122060206080] 9:=vb 0xa06944902 q144_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093:root 4093:=vao 4093 6 [68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 63 then 68719476799 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336462417074,137439022210,8),(2383707032320,2345052194816,8),(2405181835556,68719495168,7),(3445637550656,3307124854848,7),(3448858788608,2207613239296,7),(2611341713792,274877923456,7),(2886335492544,549772611776,8),(1328218723669,1099511714881,9),(1523642577600,10737455296,9)]) (by decide +kernel) (bc (vb 0x2c12c214314544628728844944b40c44d44e40fa26 q128 (by decide +kernel)) (bc (vb 0x3c18422463c984a84c38d80e8108128138d48588e2965 q28 (by decide +kernel)) (bc (vb 0x3434064c958c5cf5d14d25d45d7920963a64 q24 (by decide +kernel)) (bc (vb 0x30778978a30c3cd84f79285f965a27 q30 (by decide +kernel)) (bc (vb 0x34944a80e64f650812a1a95ca5e860961a22964a66 q17 (by decide +kernel)) (bc (vb 0x40844950e58f5915d55d79a0963a649a6 q24 (by decide +kernel)) (bc (vb 0x9c2945a469c760894930b9cca4d68ea4fa519526546976189d9a5a95ba66a68 q25 (by decide +kernel)) (bc (vo (by decide +kernel) q144) (bc (vb 0x18130278448630878a7d04d28d6965a27 q136 (by decide +kernel)) vc))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=vao 4094 6 [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2336462425396,2199023340544,8),(2336831397910,2336730726402,8),(2611340914691,412316864515,7),(2611341713414,274877923330,7),(2611349168162,137447342082,7),(2886318710790,549755830274,7),(3443490058247,1101659131907,8),(1248764669963,10737455107,9)]) (by decide +kernel) (bc (vb 0x38238520640838940b40c4cf5115d25d45d5 q96 (by decide +kernel)) (bc (vb 0x40170240314538d68e45169365471869a965 q28 (by decide +kernel)) (bc (vb 0x18120230734994c94d50e5d45d5998965 q29 (by decide +kernel)) (bc (vb 0x40244350e58f5915d55d79a0963a649a6 q24 (by decide +kernel)) (bc (vb 0x40258644e5d15925949609a3a64 q24 (by decide +kernel)) (bc (vb 0x40244368e4cf4d165469765869a9e0963a649e6 q24 (by decide +kernel)) (bc (vb 0x2412822c378a78b30c3cd40e44f7d07917928167d779881fa22a63964a26a69 q42 (by decide +kernel)) (bc (vb 0x3c184254678e4925535548d6965a26 q90 (by decide +kernel)) vc)))))))))
lemma q147_b:V 1119 1097 [17,69,1040,1090] 6 := va (Q:=1097) (M:=1119) (A:=[17,69,1040,1090]) (K:=6) (target:=1097) (ngoal:=22) (m60:=0xfff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q147:V 286010462176337 281474976711745 [17,1040,137438954560,4398046511169] 6:=vb 0xc04a83942 q147_b (by decide +kernel)
lemma q148_b:V 1311 1027 [21,262,1040,1280] 6 := va (Q:=1027) (M:=1311) (A:=[21,262,1040,1280]) (K:=6) (target:=1027) (ngoal:=284) (m60:=0xfff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q148:V 299135882233108 17660905522176 [1040,1280,68719476756,17592186044676] 6:=vb 0xc04b02901 q148_b (by decide +kernel)
lemma q150_b:V 9054339 8390786 [2177,139266,532608,8521728,8912896] 6 := va (Q:=8390786) (M:=9054339) (A:=[2177,139266,532608,8521728,8912896]) (K:=6) (target:=8390786) (ngoal:=663553) (m60:=0xffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q150:V 412325914752 274886297728 [532608,8521728,8912896,137438955648,274878046208] 6:=vb 0x982941 q150_b (by decide +kernel)
lemma q151_b:V 12487 4294 [193,4164,8320,12290] 4 := va (Q:=4294) (M:=12487) (A:=[193,4164,8320,12290]) (K:=4) (target:=4294) (ngoal:=8193) (m60:=0x3ff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q151:V 4810363384000 4672924422336 [8320,137438953664,274877919232,4398046515264] 4:=vb 0xa83982941 q151_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q149_b:V 9320647 8394950 [2241,143362,266308,532608,8521728,9175040] 8 := va (Q:=8394950) (M:=9320647) (A:=[2241,143362,266308,532608,8521728,9175040]) (K:=8) (target:=8394950) (ngoal:=925697) (m60:=0x7ffffffff) (guard:=133152) (binit:=145633) (lanes:=[(9054339,7),(137287,5),(12487,5)]) (by decide +kernel) (bc (vb 0x941982 q150 (by decide +kernel)) (bc (vb 0x1c13429432c898c44ea929a6aa7 q151 (by decide +kernel)) (bc (vb 0x941982a83 q151 (by decide +kernel)) vc))) (by decide +kernel)
lemma q149:V 4810372692160 4672932812992 [532608,8521728,9175040,137438955712,274878050304,4398046777408] 8:=vb 0xa83982941 q149_b (by decide +kernel)
def q152_t:vaa:=(.branch 62 (.branch 31 (.leaf (73871,4,[129,8320,65540,73730])) (.leaf (17679,4,[1028,1281,16386,16640]))) (.branch 93 (.leaf (1293,3,[256,1028,1281])) (.leaf (74895,5,[9345,66564,73730]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q152_o:vz 91535 83083 q152_t=true:=by decide +kernel
def q152_k:Nat→List W→Nat:=va0 0x200000004000000080000001 0x2491e0000143400022878001208f 0x490200000400000020200000081 0x2080800001010000028080002080 0x2400400001404000200100010004 0x208000012002 0x0 0xa0000000c000000200000004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q152_b:V 91535 83083 [1409,8320,16640,66564,90114] 7:=vd (Q:=83083) (M:=91535) (A:=[1409,8320,16640,66564,90114]) (K:=7) (target:=83083) (ngoal:=8452) (m60:=0x1fffff) (guard:=0) (binit:=0) (lanes:=[]) (vj q152_k q152_o) (by decide +kernel) vc (by decide +kernel)
lemma q152:V 352256037840256 281887293654144 [8320,16640,137438954880,274877997056,70368744244224] 7:=vb 0xc04b83982941 q152_b (by decide +kernel)
lemma q153_b:V 145663 6347 [35,2244,4177,8322,133152,143368] 8 := va (Q:=6347) (M:=145663) (A:=[35,2244,4177,8322,133152,143368]) (K:=8) (target:=6347) (ngoal:=139316) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q153:V 4810363517155 274877913283 [35,8322,133152,137438955712,274878050304,4398046515265] 8:=vb 0xa85984943 q153_b (by decide +kernel)
lemma q155_b:V 149807 18433 [37,2304,16646,133152,147456] 6 := va (Q:=18433) (M:=149807) (A:=[37,2304,16646,133152,147456]) (K:=6) (target:=18433) (ngoal:=131374) (m60:=0x3ffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q155:V 299135882381604 68719495168 [2304,133152,147456,68719476772,17592186061060] 6:=vb 0xc04b02901 q155_b (by decide +kernel)
lemma q156_b:V 147503 16385 [37,16390,131104,147456] 4 := va (Q:=16385) (M:=147503) (A:=[37,16390,131104,147456]) (K:=4) (target:=16385) (ngoal:=131118) (m60:=0x3ff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q156:V 299135882379300 68719493120 [131104,147456,68719476772,17592186060804] 4:=vb 0xc04b02901 q156_b (by decide +kernel)
lemma q157_b:V 1343 1025 [21,262,1048,1280] 4 := va (Q:=1025) (M:=1343) (A:=[21,262,1048,1280]) (K:=4) (target:=1025) (ngoal:=318) (m60:=0xfff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q157:V 369504626410772 68719477760 [1280,68719476756,17592186044676,70368744178704] 4:=vb 0xc06b84b02901 q157_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q154_b:V 216447 84993 [53,3328,16646,66584,133152,212992] 8 := va (Q:=84993) (M:=216447) (A:=[53,3328,16646,66584,133152,212992]) (K:=8) (target:=84993) (ngoal:=131454) (m60:=0xffffffffff) (guard:=133152) (binit:=145633) (lanes:=[(149863,7),(196729,5),(1375,5)]) (by decide +kernel) (bc (vb 0x901b02c07 q155 (by decide +kernel)) (bc (vb 0x81103384905b0740fc11c2d q156 (by decide +kernel)) (bc (vb 0x901b02b84c07 q157 (by decide +kernel)) vc))) (by decide +kernel)
lemma q154:V 369504626625844 68719561728 [3328,133152,212992,68719476788,17592186061060,70368744244240] 8:=vb 0xc07b84b02901 q154_b (by decide +kernel)
lemma q159_b:V 10748031 8388625 [43,262145,2097176,8388640,10747908] 6 := va (Q:=8388625) (M:=10748031) (A:=[43,262145,2097176,8388640,10747908]) (K:=6) (target:=8388625) (ngoal:=2359406) (m60:=0x1fffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q159:V 317277834838057 35184380477441 [262145,8388640,68719476777,549766561792,35184374185992] 6:=vb 0xc07b459c3902 q159_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q158_b:V 10750975 8390849 [43,2628,262209,2097800,8390688,10747920] 8 := va (Q:=8390849) (M:=10750975) (A:=[43,2628,262209,2097800,8390688,10747920]) (K:=8) (target:=8390849) (ngoal:=2360126) (m60:=0x1fffffffffff) (guard:=133152) (binit:=145633) (lanes:=[(10748347,7),(2360276,5),(2990,5)]) (by decide +kernel) (bc (vb 0x9029c5b48c09 q159 (by decide +kernel)) (bc (vb 0x543245287908489b0ab93c16c2f q157 (by decide +kernel)) (bc (vb 0x1020c3284245906b08909b8a2cbc0cb25badc2f q157 (by decide +kernel)) vc))) (by decide +kernel)
lemma q158:V 317415273794153 35184380479553 [262209,8390688,68719476777,137438956096,549766561792,35184374186504] 8:=vb 0xc09b489c5943902 q158_b (by decide +kernel)
lemma q160_b:V 9052223 8388630 [35,139268,532498,8519712,8912904] 7 := va (Q:=8388630) (M:=9052223) (A:=[35,139268,532498,8519712,8912904]) (K:=7) (target:=8388630) (ngoal:=663593) (m60:=0xffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q160:V 9689455271970 9070979317762 [8519712,68719476770,274878046208,549764726784,8796093554690] 7:=vb 0xac59c4983901 q160_b (by decide +kernel)
lemma q161_b:V 3221237823 2147487771 [7,12296,1073745953,2147491842,3221225488] 7 := va (Q:=2147487771) (M:=3221237823) (A:=[7,12296,1073745953,2147491842,3221225488]) (K:=7) (target:=2147487771) (ngoal:=1073750052) (m60:=0xffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q161:V 6943888388099 2476048650243 [2147491842,68719476739,274877919232,2202244481024,4399120257025] 7:=vb 0xa86a45984903 q161_b (by decide +kernel)
lemma q163:V 45801799722 11274289154 [42,2181038082,8724152328,34896609312,45097156608] 6:=va (Q:=11274289154) (M:=45801799722) (A:=[42,2181038082,8724152328,34896609312,45097156608]) (K:=6) (target:=11274289154) (ngoal:=34527510568) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q164:V 9318400 8392704 [143360,266240,532480,9175040] 4:=va (Q:=8392704) (M:=9318400) (A:=[143360,266240,532480,9175040]) (K:=4) (target:=8392704) (ngoal:=925696) (m60:=0xff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q162:V 46182346752 10745843712 [176128,11272192,1074008064,2148016128,8592064512,46170898432] 8:=va (Q:=10745843712) (M:=46182346752) (A:=[176128,11272192,1074008064,2148016128,8592064512,46170898432]) (K:=8) (target:=10745843712) (ngoal:=35436503040) (m60:=0x7ffffffff) (guard:=8521760) (binit:=9320545) (lanes:=[(45108338688,7),(44034330624,7),(37590138880,5),(9318400,5)]) (by decide +kernel) (bc (vb 0x7c23444c67ce7d04d26546d67588da8dc860 q163 (by decide +kernel)) (bc (vb 0x3027844867904926536d67588dc7df q163 (by decide +kernel)) (bc (vb 0x7cd78e8d24d37df q164 (by decide +kernel)) (bc (vo (by decide +kernel) q164) vc)))) (by decide +kernel)
lemma q166_b:V 798751 4107 [7,12288,266241,532498,786440] 6 := va (Q:=4107) (M:=798751) (A:=[7,12288,266241,532498,786440]) (K:=6) (target:=4107) (ngoal:=794644) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q166:V 9414569111555 549755817987 [12288,266241,68719476739,549756600320,8796093554690] 6:=vb 0xac59c4903 q166_b (by decide +kernel)
lemma q167_b:V 1331231 20489 [7,20480,266241,1064980,1310728] 5 := va (Q:=20489) (M:=1331231) (A:=[7,20480,266241,1064980,1310728]) (K:=5) (target:=20489) (ngoal:=1310742) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q167:V 18210662666245 549755834369 [20480,266241,68719476741,549757124608,17592187109380] 5:=vb 0xb059c4902 q167_b (by decide +kernel)
lemma q168_b:V 1572927 10 [7,524306,1048612,1572872] 4 := va (Q:=10) (M:=1572927) (A:=[7,524306,1048612,1572872]) (K:=4) (target:=10) (ngoal:=1572917) (m60:=0xfff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q168:V 27006755930118 549755813890 [68719476742,549757386752,8796093546498,17592187092996] 4:=vb 0xb06ac59c4901 q168_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q165_b:V 1863807 20499 [15,28672,266241,532514,1065028,1835024] 8 := va (Q:=20499) (M:=1863807) (A:=[15,28672,266241,532514,1065028,1835024]) (K:=8) (target:=20499) (ngoal:=1843308) (m60:=0xffffffffff) (guard:=133152) (binit:=145569) (lanes:=[(798779,7),(1331293,6),(1572990,5)]) (by decide +kernel) (bc (vb 0x9049c5ac6 q166 (by decide +kernel)) (bc (vb 0x9049c5b07 q167 (by decide +kernel)) (bc (vb 0x9049c5ac6b07 q168 (by decide +kernel)) vc))) (by decide +kernel)
lemma q165:V 27006756220935 549755834371 [28672,266241,68719476743,549757648896,8796093554690,17592187109380] 8:=vb 0xb07ac69c5904 q165_b (by decide +kernel)
lemma q169_b:V 1791 1251 [27,69,552,1168,1600] 7 := va (Q:=1251) (M:=1791) (A:=[27,69,552,1168,1600]) (K:=7) (target:=1251) (ngoal:=540) (m60:=0xffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q169:V 110019882255961 105621835744321 [1600,68719476761,4398046511169,35184372089352,70368744178704] 7:=vb 0xb88b46a83902 q169_b (by decide +kernel)
lemma q171_b:V 798927 4302 [193,12288,266306,532612,786432] 6 := va (Q:=4302) (M:=798927) (A:=[193,12288,266306,532612,786432]) (K:=6) (target:=4302) (ngoal:=794625) (m60:=0xffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q171:V 294806555996352 294669116248256 [12288,786432,137438953664,4398046777408,8796093554816] 6:=vb 0xc04ac3a82941 q171_b (by decide +kernel)
lemma q172_b:V 9054343 8390790 [2177,139264,532610,8521728,8912896] 6 := va (Q:=8390790) (M:=9054343) (A:=[2177,139264,532610,8521728,8912896]) (K:=6) (target:=8390790) (ngoal:=663553) (m60:=0xfffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q172:V 290408517740672 290271078123648 [139264,8521728,8912896,137438955648,8796093554816] 6:=vb 0xc03ac2941 q172_b (by decide +kernel)
lemma q173_b:V 8788039 8394822 [2113,135168,266306,8521728,8650752] 6 := va (Q:=8394822) (M:=8788039) (A:=[2113,135168,266306,8521728,8650752]) (K:=6) (target:=8394822) (ngoal:=393217) (m60:=0x3ffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q173:V 286010470963264 285873031616576 [135168,8521728,8650752,137438955584,4398046777408] 6:=vb 0xc03a82941 q173_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q170_b:V 9320655 8394958 [2241,143360,266306,532612,8521728,9175040] 8 := va (Q:=8394958) (M:=9320655) (A:=[2241,143360,266306,532612,8521728,9175040]) (K:=8) (target:=8394958) (ngoal:=925697) (m60:=0xffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(798927,7),(9054349,7),(8788043,7)]) (by decide +kernel) (bc (vb 0x941a82ac3c04 q171 (by decide +kernel)) (bc (vb 0x941ac3c04 q172 (by decide +kernel)) (bc (vb 0x941a82c04 q173 (by decide +kernel)) vc))) (by decide +kernel)
lemma q170:V 294806564518080 294669124638912 [143360,8521728,9175040,137438955712,4398046777408,8796093554816] 8:=vb 0xc04ac3a82941 q170_b (by decide +kernel)
lemma q174_b:V 155775 16459 [39,8194,16404,131168,155656] 7 := va (Q:=16459) (M:=155775) (A:=[39,8194,16404,131168,155656]) (K:=7) (target:=16459) (ngoal:=139316) (m60:=0x1ffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q174:V 158673271939110 141081085755394 [8194,68719476774,274878062592,17592186060804,140737488486432] 7:=vb 0xbc7b05984901 q174_b (by decide +kernel)
lemma q175_b:V 9439551 8390675 [37,2306,1048852,8390688,9437192] 7 := va (Q:=8390675) (M:=9439551) (A:=[37,2306,1048852,8390688,9437192]) (K:=7) (target:=8390675) (ngoal:=1048876) (m60:=0x1ffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q175:V 18348109728036 17798352865280 [8390688,68719476772,137438955776,549765251072,17592187093252] 7:=vb 0xb059c4942901 q175_b (by decide +kernel)
lemma q176_b:V 2887679 3571 [15,720,262465,525442,2099720,2883616] 8 := va (Q:=3571) (M:=2887679) (A:=[15,720,262465,525442,2099720,2883616]) (K:=8) (target:=3571) (ngoal:=2884108) (m60:=0x3fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q176:V 49134428750539 49065706389699 [68719476747,137438954176,549758697472,4398046773313,8796093546626,35184374186504] 8:=vb 0xb4cacba899c6945903 q176_b (by decide +kernel)
def q177_t:vaa:=(.branch 62 (.branch 31 (.leaf (12583354,5,[50,4194448,8388896,12582920])) (.leaf (8650795,4,[262145,8388640,8650760]))) (.branch 93 (.leaf (12583304,3,[4194432,12582920,12583176])) (.leaf (12583354,5,[50,4194448,12582920,12583208]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q177_o:vz 12848639 8391887 q177_t=true:=by decide +kernel
def q177_k:Nat→List W→Nat:=va0 0x200000004000000080000001 0x180037403000620042001580c001ba 0x6401000200002000080000032 0x80012003000020040001000400090 0x180001003000420042000400800120 0x180025000000000000000000c00008 0x0 0xa0000000c000000200000005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q177_b:V 12848639 8391887 [51,3140,262209,4195472,8390944,12845064] 8:=vd (Q:=8391887) (M:=12848639) (A:=[51,3140,262209,4195472,8390944,12845064]) (K:=8) (target:=8391887) (ngoal:=4456752) (m60:=0x1fffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vj q177_k q177_o) (by decide +kernel) vc (by decide +kernel)
lemma q177:V 211862159625329 71124666813505 [262209,68719476785,137438956608,549768658944,70368748373008,140737496746016] 8:=vb 0xbc9b889c4943902 q177_b (by decide +kernel)
lemma q178_b:V 637690367 536887307 [38,155649,33562642,67125316,537002144,637534216] 8 := va (Q:=536887307) (M:=637690367) (A:=[38,155649,33562642,67125316,537002144,637534216]) (K:=8) (target:=536887307) (ngoal:=100803060) (m60:=0x3ffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q178:V 449975771357222 1374926422018 [38,274878062592,1100149161984,8796126584834,17592253169668,140738025357344] 8:=vb 0xc09bc8b07ac5a04981 q178_b (by decide +kernel)
lemma q179_b:V 45097329151 10737451138 [43,172036,2147491858,8589967432,34359869600,45097156608] 8 := va (Q:=10737451138) (M:=45097329151) (A:=[43,172036,2147491858,8589967432,34359869600,45097156608]) (K:=8) (target:=10737451138) (ngoal:=34359878013) (m60:=0x3ffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q179:V 466581624889386 140748225806338 [45097156608,68719476778,274878078976,8798240514050,35192962056200,140771848224800] 8:=vb 0xc09bc8b47ac5983901 q179_b (by decide +kernel)
lemma q181_b:V 2929663 37375 [705,45058,266312,532624,2130464,2883588] 7 := va (Q:=37375) (M:=2929663) (A:=[705,45058,266312,532624,2130464,2883588]) (K:=7) (target:=37375) (ngoal:=2892288) (m60:=0x7fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q181:V 330815563936448 330815561044160 [137438954176,274877952000,549758697472,4398046777408,8796093554816,35184374219264] 7:=vb 0xc09b46ac5a849c3982941 q181_b (by decide +kernel)
lemma q182_b:V 5775359 7915 [23,1416,524482,1049348,4197392,5767200] 7 := va (Q:=7915) (M:=5775359) (A:=[23,1416,524482,1049348,4197392,5767200]) (K:=7) (target:=7915) (ngoal:=5767444) (m60:=0xfffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q182:V 378987919967638 378987914200194 [68719476758,137438954880,549761581056,8796093546626,17592187093252,70368748373008] 7:=vb 0xc0db8cb0aac79c6944901 q182_b (by decide +kernel)
def q180_t:vaa:=(.branch 124 (.branch 62 (.branch 31 (.leaf (32509216,4,[1312,3145984,5244928,12583936])) (.leaf (20220256,4,[295264,1312768,3145984]))) (.branch 93 (.leaf (30017562,4,[655386,4720640,12582928])) (.leaf (30017562,4,[26,655362,4720640,12582928])))) (.branch 186 (.branch 155 (.leaf (20580366,4,[655374,1574912,3145732])) (.leaf (29658233,5,[296033,296057,4458496,12583952]))) (.branch 217 (.leaf (20580366,4,[14,655362,1574912,3145732])) (.leaf (30018746,5,[656546,656570,4720640,12583952])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q180_o:vz 33554431 27516651 q180_t=true:=by decide +kernel
def q180_k:Nat→List W→Nat:=va0 0x2000000040000000800000010000000200000004000000080000001 0x394197404e820380e2463c813a080e039410340728206809a44b001f00d20 0x140944000000380024230800a000e000000340028006800240b000000520 0x14097400280008002423c80180800001400040120200000a040000300100 0x901000006020000220400003000040090100003000040018008000500800 0x180082000c000100600208000000000180002000000000000000000c00400 0x0 0xa000000100000002800000040000000800000010000000200000004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q180_b:V 33554431 27516651 [31,1504,94720,299073,663682,3162372,6031360,12649488] 10:=vd (Q:=27516651) (M:=33554431) (A:=[31,1504,94720,299073,663682,3162372,6031360,12649488]) (K:=10) (target:=27516651) (ngoal:=6037780) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=545392672) (binit:=579479714) (lanes:=[(33255328,8),(32804221,8),(33164734,8),(20904463,8),(30390811,8)]) (vj q180_k q180_o) (by decide +kernel) (bc (vb 0x18628730930a3cb48c40d94f9509919d2593a95a96ad7b58c19ae8b6b q181 (by decide +kernel)) (bc (vb 0x411c44c690790894c9d0ad3ad4b16b98c19ae6ae8 q182 (by decide +kernel)) (bc (vb 0x9049469ccad2b16b98c19 q182 (by decide +kernel)) (bc (vb 0x1811c294398494a9cca8fa90ad2b55b56c199a6 q181 (by decide +kernel)) (bc (vb 0x1811c254494594a98c4109d1a92596ad7b58c19ae6ae7ae8aeb q181 (by decide +kernel)) vc))))) (by decide +kernel)
lemma q180:V 383660844742103 383660838704323 [68719476759,137438954944,274878001152,549761843200,4398046777409,8796093554818,17592187109636,70368748438544] 10:=vb 0xc19b98b16ad2a909cc98a946904 q180_b (by decide +kernel)
lemma q183_b:V 10119615 8407211 [2433,155650,532616,1065216,8521744,9961476] 8 := va (Q:=8407211) (M:=10119615) (A:=[2433,155650,532616,1065216,8521744,9961476]) (K:=8) (target:=8407211) (ngoal:=1712404) (m60:=0xffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q183:V 431970640882048 290683395000448 [1065216,137438955904,274878062592,549765775360,8796093554816,140737496877056] 8:=vb 0xc06bc5ac49c3982941 q183_b (by decide +kernel)
lemma q184_b:V 2047 1739 [23,97,388,1352,1552] 7 := va (Q:=1739) (M:=2047) (A:=[23,97,388,1352,1552]) (K:=7) (target:=1739) (ngoal:=308) (m60:=0xfffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q184:V 92565135164757 88167088653377 [68719476757,137438954816,4398046511169,17592186044676,70368744178704] 7:=vb 0xb8ab08a86944902 q184_b (by decide +kernel)
def q186_t:vaa:=(.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (50400779,3,[11,16778241,33556482,50332160])) (.leaf (80939,3,[11,5121,14370]))) (.branch 93 (.leaf (80939,3,[11,5121,10242,12320])) (.leaf (119853,3,[5121,20512,49165,87072])))) (.branch 186 (.branch 155 (.leaf (50400779,3,[11,16778241,50334210])) (.leaf (84006768,5,[336,20512,16782400,83936000]))) (.branch 217 (.leaf (84006432,3,[20512,70688,16782336,83935744])) (.leaf (119853,3,[5121,20512,49165,70688]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (130095,4,[5121,28704,49167,80930])) (.leaf (120189,5,[336,5185,16397,20512,49412]))) (.branch 341 (.leaf (119853,3,[5121,20512,49165,65568])) (.leaf (16844377,4,[9,89,16777728,16778305])))) (.branch 434 (.branch 403 (.leaf (120189,4,[5185,20512,49501,70768])) (.leaf (117542415,5,[15,33556482,67141636,83919877,117441024]))) (.branch 465 (.leaf (120189,5,[349,5185,20512,49421])) (.leaf (16688,3,[272,16640]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q186_o:vz 117571583 16797907 q186_t=true:=by decide +kernel
def q186_k:Nat→List W→Nat:=va0 0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x8260000755f4380c7078001d57d02020cb2000750b4000eabe8001fc2f0003a85a14075880280ebb803010e0b0003a85a0004f0ac0009e1583010e0b 0x22000000574000000780001441000000120000500400000a800001401000028020001408000000a80000000b000028020000002c00000058000000b 0x820000005104100040100005020000000b2000140800000a20800070200000a040000450800002810010004010000a040000050040000a0081000401 0x1408020040020000c15d020004000003003400020068000c00f0001801a040050000800a2003000a020001801a0000a0080001c1102000802 0x304342804202800114700200088200040080000281000013c2200022840140308002806180000000000002a8400000c080000000003000200 0x380010000000000000000000000000000060820000000000000000000000000000000000000000000000000000000000000000000000 0x600000014000000280000004000000080000000c000000280000004000000060000000c000000280000003000000060000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q186_b:V 117571583 16797907 [15,464,28704,16782401,33564802,67158276,117441024] 9:=vd (Q:=16797907) (M:=117571583) (A:=[15,464,28704,16782401,33564802,67158276,117441024]) (K:=9) (target:=16797907) (ngoal:=100773676) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2145) (lanes:=[(84006781,8),(130559,8)]) (vj q186_k q186_o) (by decide +kernel) (bc (vb 0x1c12c34844c550628958a60b30c5cd90f9509d16135d4955697918a19a5ba26a68 q111 (by decide +kernel)) (bc (vb 0x30138214360434564668770890994b9cc68d90e90fa5071169991d965a66 q118 (by decide +kernel)) vc)) (by decide +kernel)
lemma q186:V 313841967722951 137455751363 [68719476743,137438953920,274877935616,1099629068288,4398063292481,8796126584962,17592253169924] 9:=vb 0xc11b10acca8ba0a986945904 q186_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q185_b:V 253755391 16830691 [31,992,62464,16846913,33693826,67387652,134775304,251660288] 10 := va (Q:=16830691) (M:=253755391) (A:=[31,992,62464,16846913,33693826,67387652,134775304,251660288]) (K:=10) (target:=16830691) (ngoal:=236924700) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(186367739,10)]) (by decide +kernel) (bc (vb 0xc320538624968a90b94c3cf990a11a92ad4b156dbc1cc259a6c27c29c2bc2cc2d q186 (by decide +kernel)) vc) (by decide +kernel)
lemma q185:V 349026474062799 137455784131 [68719476751,137438954432,274877968384,1099763286016,4398063292481,8796126584962,17592253169924,35184506339848] 10:=vb 0xc15b54b13ad2a91a0c98b946905 q185_b (by decide +kernel)
lemma q187_b:V 37590141135 2155874498 [2241,9175040,1074004034,2148008068,34368129032,37580963840] 8 := va (Q:=2155874498) (M:=37590141135) (A:=[2241,9175040,1074004034,2148008068,34368129032,37580963840]) (K:=8) (target:=2155874498) (ngoal:=35434266637) (m60:=0x3ffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q187:V 154106656983232 4400202385600 [9175040,37580963840,137438955712,4399120515136,8798241030272,140771856484352] 8:=vb 0xbc4ac3a82941 q187_b (by decide +kernel)
lemma q190_b:V 98303 70851 [23,1224,4417,8834,68624,77856] 6 := va (Q:=70851) (M:=98303) (A:=[23,1224,4417,8834,68624,77856]) (K:=6) (target:=70851) (ngoal:=27452) (m60:=0x7fffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q190:V 365518896837843 70851 [68719476755,137438954688,274877984768,4398046515265,8796093030530,70368744244240] 6:=vb 0xc0fb8cacaa89986944903 q190_b (by decide +kernel)
lemma q191_b:V 32212258815 10737419394 [30,1920,2147483779,8589935144,17179870288,32212254720] 6 := va (Q:=10737419394) (M:=32212258815) (A:=[30,1920,2147483779,8589935144,17179870288,32212254720]) (K:=6) (target:=10737419394) (ngoal:=21474839421) (m60:=0x7fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q191:V 3193308186526 10737419394 [30,1920,32212254720,139586437250,283467842056,566935684112] 6:=vb 0xa4c9c7986941 q191_b (by decide +kernel)
lemma q192_b:V 32767 3267 [55,321,642,3272,5136,10272] 5 := va (Q:=3267) (M:=32767) (A:=[55,321,642,3272,5136,10272]) (K:=5) (target:=3267) (ngoal:=29500) (m60:=0x3fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q192:V 505981507210483 3267 [68719476787,137438956736,4398046511169,8796093022338,70368744178704,140737488357408] 5:=vb 0xc0fbceb8dacaa89944903 q192_b (by decide +kernel)
lemma q193_b:V 3221238015 2147487747 [7,12296,1073745953,2147491906,3221225488] 4 := va (Q:=2147487747) (M:=3221238015) (A:=[7,12296,1073745953,2147491906,3221225488]) (K:=4) (target:=2147487747) (ngoal:=1073750268) (m60:=0xffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q193:V 297214958120963 2147487747 [68719476739,274877919232,2202244481024,4399120257025,8798240514050] 4:=vb 0xc08ac7a86a45984903 q193_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q189_b:V 1048575 72899 [55,3272,4673,24706,99344,209152,395296] 8 := va (Q:=72899) (M:=1048575) (A:=[55,3272,4673,24706,99344,209152,395296]) (K:=8) (target:=72899) (ngoal:=975676) (m60:=0xffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2442268121185) (lanes:=[(653279,7),(949231,7),(1023869,7),(1043902,7),(1048520,6),(839423,6),(652055,5)]) (by decide +kernel) (bc (vb 0x903944989a8aacfb90c14 q190 (by decide +kernel)) (bc (vb 0x417841c77897ca80d8ce90f952a13a548df8208e1964 q114 (by decide +kernel)) (bc (vb 0x4012823c32841c51c630730824978a7cb40c80d8d0911952a13a5495f920a21a24965 q114 (by decide +kernel)) (bc (vb 0x2c24831444452462883c944a40b7cc80e84f8909519929d3a549608619629639a69e7 q191 (by decide +kernel)) (bc (vb 0x30140230434544628840934a44d90e94fa90ad1b92bd3c14ae5ba6aeb q192 (by decide +kernel)) (bc (vb 0x903944a8aacfb90bd3c14 q192 (by decide +kernel)) (bc (vb 0x3027837c590998aa4fa90ad1c147dfae09a5a67aaaaeb q193 (by decide +kernel)) vc))))))) (by decide +kernel)
lemma q189:V 506256385326323 72899 [68719476787,137438956736,274878115840,4398046515265,8796093030530,70368744244240,140737488488480] 8:=vb 0xc14bd3b90acfa8a989944903 q189_b (by decide +kernel)
lemma q195_b:V 41876091135 2147504131 [39,159744,1073745929,2147491858,4294983748,41875931136] 6 := va (Q:=2147504131) (M:=41876091135) (A:=[39,159744,1073745929,2147491858,4294983748,41875931136]) (K:=6) (target:=2147504131) (ngoal:=39728587004) (m60:=0x7fffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q195:V 2721935683623 2147504131 [39,159744,41875931136,69793222657,139586445314,279172890628] 6:=vb 0xa48987945904 q195_b (by decide +kernel)
lemma q196_b:V 13311 4291 [7,200,4193,8578,12304] 4 := va (Q:=4291) (M:=13311) (A:=[7,200,4193,8578,12304]) (K:=4) (target:=4291) (ngoal:=9020) (m60:=0x7ffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) vc (by decide +kernel)
lemma q196:V 295150152593603 4291 [68719476739,137438953664,274877919232,4398046515265,8796093030530] 4:=vb 0xc0aac9a86985944903 q196_b (by decide +kernel)
def q194_t:vaa:=(.branch 62 (.branch 31 (.leaf (703168,3,[704,36928,145536])) (.leaf (994944,3,[1664,75776,139392,328704]))) (.branch 93 (.leaf (994944,3,[1664,206976,328704])) (.leaf (702723,3,[259,14336,36865,139266]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q194_o:vz 1048575 70859 q194_t=true:=by decide +kernel
def q194_k:Nat→List W→Nat:=va0 0x200000004000000080000001 0x157206003cba000079740000abac0 0x20600001a000000340000002c0 0x7000000ca200000940000009040 0x1200200141000001104000023880 0x4400400000000002820000000000 0x0 0x60000000c000000180000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q194_b:V 1048575 70859 [275,1728,16428,36933,79872,139402,328752] 8:=vd (Q:=70859) (M:=1048575) (A:=[275,1728,16428,36933,79872,139402,328752]) (K:=8) (target:=70859) (ngoal:=977716) (m60:=0xffffffffffffffffffffffff) (guard:=34905131040) (binit:=38177478753) (lanes:=[(968703,7),(1032147,7),(1046847,7),(995218,5),(719564,5),(892753,5)]) (vj q194_k q194_o) (by decide +kernel) (bc (vb 0x2032c47857862497ca80b80c8cf910952a13a547df8208e1 q114 (by decide +kernel)) (bc (vb 0x90994a98ca90ad2b93c14 q190 (by decide +kernel)) (bc (vb 0x1037847c52068098cc40f9109518d2993a547df964 q195 (by decide +kernel)) (bc (vb 0x1c12821c53087897ca90b98c90d90ea51a92ad3c1491fa60a65a67 q193 (by decide +kernel)) (bc (vb 0x1811c21831c47877c890a98ca4fa90ad2c14 q193 (by decide +kernel)) (bc (vb 0x18128228530740840934a90b94c90e990a91ad3c14aa7 q196 (by decide +kernel)) vc)))))) (by decide +kernel)
lemma q194:V 367738321188051 2147554499 [68719476755,137438954688,274877984768,2219424350208,4399120257089,8798240514178,70385924113424] 8:=vb 0xc14b93ad2a90a4f98c94a9098867c4783 q194_b (by decide +kernel)
def q188_t:vaa:=(.branch 1643 (.branch 806 (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (20213763,3,[16387,1052673,2105346,2371586])) (.branch 62 (.leaf (26646592,3,[34880,397312,1052736,8521728])) (.leaf (27822728,3,[34944,524808,2097288,8391168])))) (.branch 124 (.leaf (28852783,3,[35,524812,1048581,2097162])) (.branch 155 (.leaf (28360803,3,[16419,1048641,2129986])) (.leaf (23118994,3,[33920,2097282,4211730]))))) (.branch 279 (.branch 217 (.leaf (1606981,3,[1281,33856,1048645])) (.branch 248 (.leaf (20463631,3,[16387,1048581,1572877,2097162])) (.leaf (11534895,3,[35,1049101,2097162])))) (.branch 341 (.branch 310 (.leaf (23643546,4,[50322,558472,2097290,4195600])) (.leaf (52337,3,[1105,2145,35904]))) (.branch 372 (.leaf (27715746,3,[16418,34944,2105474,8521760])) (.leaf (22368273,3,[81937,331776,1052673])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (26265697,3,[16417,34880,1048641,8390688])) (.branch 465 (.leaf (574805,3,[69,1296,16401,33856])) (.leaf (23438464,3,[33920,2139264,2433152,4260864])))) (.branch 527 (.leaf (22368273,3,[331776,1052673,4259856,4276241])) (.branch 558 (.leaf (22368273,3,[16401,331776,1052673,4276241])) (.leaf (26663009,4,[16417,51297,432192,1052737,8521760]))))) (.branch 682 (.branch 620 (.leaf (3190976,3,[32960,1052736,2109568])) (.branch 651 (.leaf (9574497,3,[2145,137280,1052737])) (.leaf (7417875,3,[1052673,2174978,4259859])))) (.branch 744 (.branch 713 (.leaf (23438464,3,[33920,2105472,2171008,4260864])) (.leaf (24507603,4,[16403,1086657,2105474,2471106,5313617]))) (.branch 775 (.leaf (24507603,4,[16403,1086657,2471106,3158211,4260880])) (.leaf (20213763,3,[16387,274432,1052673,2105346]))))))) (.branch 1209 (.branch 992 (.branch 899 (.branch 837 (.leaf (23643546,4,[33920,2097290,4211986,4719896])) (.branch 868 (.leaf (559820,3,[68,204,2696,35008])) (.leaf (20463631,3,[16387,524300,1048581,2097162])))) (.branch 930 (.leaf (31507602,3,[16402,33920,2097282,4195344])) (.branch 961 (.leaf (519346,4,[8322,16434,35968,66560,133152])) (.leaf (30921744,3,[50192,462848,1086464,4260880]))))) (.branch 1085 (.branch 1023 (.leaf (7418143,4,[19,1052677,2174986,4260124])) (.branch 1054 (.leaf (24436883,3,[16403,1081473,2105474])) (.leaf (23454866,6,[16402,33920,352274,2105474,4260880])))) (.branch 1147 (.branch 1116 (.leaf (24692191,4,[33984,2097290,3145935,4211987,5784927])) (.leaf (26265697,3,[34880,1048641,8407073]))) (.branch 1178 (.leaf (3178700,3,[32960,1048652,2097288])) (.leaf (7419091,4,[19,1216,1052737,2175106,4260880])))))) (.branch 1426 (.branch 1302 (.branch 1240 (.leaf (29854720,3,[35840,458752,4260864,8521728])) (.branch 1271 (.leaf (5346385,3,[17,103488,1052737,4260880])) (.leaf (1480769,3,[34881,133120,397312,1052737])))) (.branch 1364 (.branch 1333 (.leaf (29276876,4,[440512,559820,1052740,2105480,8522240])) (.leaf (7417875,3,[19,1052673,2174978,5312529]))) (.branch 1395 (.leaf (7341535,4,[19,1216,1048645,2097290,5244253])) (.leaf (20213763,3,[16387,274432,1052673,2371586]))))) (.branch 1519 (.branch 1457 (.leaf (27822728,4,[34944,2097288,18907264])) (.branch 1488 (.leaf (28852783,3,[33,16419,1573389,2097162])) (.leaf (24998175,4,[16403,339968,3158031,5837085,6365466])))) (.branch 1581 (.branch 1550 (.leaf (24692191,5,[16403,33984,1573197,2097290,5768541])) (.leaf (27822728,3,[34944,2097288,8915464]))) (.branch 1612 (.leaf (20213763,3,[16387,1052673,2121731,2371586])) (.leaf (2549922,3,[16418,34944,133152,2498690])))))))) (.branch 2480 (.branch 2046 (.branch 1829 (.branch 1736 (.branch 1674 (.leaf (7340319,3,[268,1048581,2097162,4194579])) (.branch 1705 (.leaf (24675788,4,[524556,1082564,2097288,4228544,5244228])) (.leaf (29854720,3,[35840,460800,4260864])))) (.branch 1767 (.leaf (574805,3,[69,17681,33856])) (.branch 1798 (.leaf (29854720,3,[35840,4260864,8587264])) (.leaf (27314338,3,[18466,34944,2097282]))))) (.branch 1922 (.branch 1860 (.leaf (26663009,4,[51297,397312,432192,1052737,8521760])) (.branch 1891 (.leaf (20480204,3,[32960,1081540,1572940,2097288])) (.leaf (20496591,4,[16387,1081541,1572941,2097290,2130122])))) (.branch 1984 (.branch 1953 (.leaf (26265697,4,[34880,1048641,17858624])) (.leaf (24998175,5,[339968,1052677,2105354,4276499,4784412]))) (.branch 2015 (.leaf (24507603,4,[16403,103616,1086657,2105474,5313617])) (.leaf (7348511,3,[19,268,1048581,2105354])))))) (.branch 2263 (.branch 2139 (.branch 2077 (.leaf (576101,3,[69,18977,34880])) (.branch 2108 (.leaf (22070353,3,[16401,33856,1048641,4211729])) (.leaf (22368273,3,[16401,331776,1052673,4259856])))) (.branch 2201 (.branch 2170 (.leaf (7341535,4,[19,1216,1048645,2097290,4195612])) (.leaf (6325640,3,[33920,2097288,4195592]))) (.branch 2232 (.leaf (7340319,3,[19,1048845,2097162,4194576])) (.leaf (3179724,3,[12,33984,1049668,2097288]))))) (.branch 2356 (.branch 2294 (.leaf (10488490,3,[2210,2696,2097290])) (.branch 2325 (.leaf (576101,3,[69,2592,16417,34880])) (.leaf (24692191,5,[16403,33984,1573197,2097290,5244245])))) (.branch 2418 (.branch 2387 (.leaf (24507603,5,[16403,373952,1086657,2105474,5313617])) (.leaf (28768483,4,[51427,1052737,2537666,3551427,8521760]))) (.branch 2449 (.leaf (24692191,5,[33984,1048645,2097290,4211987,4736287])) (.leaf (28362979,4,[16419,1083585,2132162,3145923,8390688]))))))) (.branch 2883 (.branch 2666 (.branch 2573 (.branch 2511 (.leaf (24962527,4,[50387,524556,1082565,2105482,5244245])) (.branch 2542 (.leaf (20246723,4,[16387,32960,1052737,2388099,2404546])) (.leaf (3190976,3,[12288,32960,1052736,2105472])))) (.branch 2604 (.leaf (5276753,3,[33856,1048641,4195345])) (.branch 2635 (.leaf (8841378,3,[8322,34944,436352,8538146])) (.leaf (28362979,4,[16419,1048641,1083585,2132162,10487970]))))) (.branch 2759 (.branch 2697 (.leaf (24692191,4,[50387,1082565,2097290,5768541])) (.branch 2728 (.leaf (28768483,5,[16419,35008,1052737,2502786,10627234])) (.leaf (24507603,5,[50387,1052737,1086657,2437250,4260880])))) (.branch 2821 (.branch 2790 (.leaf (24998175,5,[16403,339968,1577229,2105354,5312789])) (.leaf (23454866,6,[33920,335872,352274,2105474,4260880]))) (.branch 2852 (.leaf (386194,4,[8322,16402,33920,66576,335872])) (.leaf (23627144,3,[33920,2097288,4228480,4719880])))))) (.branch 3100 (.branch 2976 (.branch 2914 (.leaf (5277013,3,[17,33856,1048645,4195604])) (.branch 2945 (.leaf (519346,4,[8322,52402,66576,133152,502912])) (.leaf (4769247,4,[69,138,16403,33984,4736287])))) (.branch 3038 (.branch 3007 (.leaf (2147482,3,[1040,16410,33920,2097290])) (.leaf (30461041,4,[16433,35904,5243985,9439329]))) (.branch 3069 (.leaf (4769247,4,[69,138,16403,33984,4719900])) (.leaf (2147482,3,[1040,16402,33928,2097290]))))) (.branch 3193 (.branch 3131 (.leaf (26646592,3,[34880,1052736,8787968])) (.branch 3162 (.leaf (27314338,3,[34944,2097282,8407074])) (.leaf (20213763,3,[16387,1052673,1323009,2371586])))) (.branch 3255 (.branch 3224 (.leaf (29854720,3,[35840,4260864,8849408])) (.leaf (13848625,3,[200704,1052673,4276273]))) (.branch 3286 (.leaf (1422528,3,[8320,33984,339968,1119296])) (.leaf (24473619,5,[16403,2437122,4259856,5312529])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_o:vz 33554431 72907 q188_t=true:=by decide +kernel
def q188_k:Nat→List W→Nat:=va0 0x400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x5d5c04c00ada6000d35031038f180004d1c00c0d0645101969840004189340123177c0e866388020c49a00918bbe001fb2c802842aa81688588000bc924059792480beb88f8175f4d3036df1c605e3177c0d864718086e8a200a108a200c2c30009a7861817ce5df036191c605e3177c0db7c718175f4d302f18bbe002329940500555003084cc00e0023e0182162003802ef8155501102a188a200232994038108f8175f4d302fae23e0643218409c6067813880cc032db0c2068322880e3c6000008c555038f180005e21730038008f8026e8a20268e00606a22a200bc62ef817d711f0370845e06a22a2009a3801807005df00e2602606faeb3000b4c2080519451038f180001c4d34c01840660190c86102f18bbe059792480ba70498071311f03afa820001fb2c80f062490138400f0011159805a3166809a38018175f4d302ebe9a60596920003898098092186100616180065b61840aaa8088155501102cb4900002315540c8643081555011034dd144000331c40b462cd00b0022f0270801e006215140b0624901b0c0630370845e06a22a200cb4c2001347003 0x1004c000104000031000000118000001000c00044400000884000000820000001140002018800004100000008a00008208000000880008480000041040002120000020098000c4d3000080460003134c000201180002082000108800000c00000020018000c4d30000804600021300000647180004013000080260000011400004510000000c00000026000212000000009800040110000802200000114000000980004013000a6000000221000002001800080c0000190c20001208800046000000004500011800002004300000086000040220000800600022200000200980004013000000420002220000020018000001300000026001ae300000442080000011000118000000004c000406000008840000109800001004800020098000001300018820000082080002009000040030000008800021200000200180004013000080260002120000808008000086100010180000100840002008800510000001090000000114000201080014011000080440000114400062490000002300008006000014040004240000040230000004600022200000442000004003 0x94c0080004260001010010082080000404004010004100101040000080240000022800046200000401a00000114000332c800042200020008800008024001480000029800001010410001118000421314008002080008880002000820002030000040600008010c002111820040011400808208005b4c000010980000028800000544000084c00020021a0080022000002600005100000010880000128840000086000194c00020200a004001040084062801080c4000c200000022200020820000004511000e100000421310008000280008880002020020080022000042600005300000008046008002200021800000004c00020200200222b30001040000019440000e0000000013000080026001000410040011400021200008404080101005000e2000000100c800042400008000c00000198008002280021800001094c1002129820080820001098010002184000202080000321840028800001010010041490000001440000442000051000000111000000218400442c40010020d0020000a000211000100041001000410010041800200820003080000101001 0x1040040002980000414031010e10000050c004040241100861800000109100001004c0280228800084800000802600041040008002280408580000109000015804800c0886801094c1002020820080022800844608006a88000800822004041000080820801084c500411184008002280135c61001094c10030029a00010084010004500100444004000140100142000800228010100100200082000221000080002801094c1004040140442010000c00268018004c000d30800080020804184000000844000820800008002200100005000208200040c0060220282000c00a68030300f0030041a04820200008080080100045004260040040411000308000010104100820800004041040100044008048210060019e0015804801010410021300a0021280000023200010004100100005000015100101144800808008025b4c2004041040084820002080098010104100406100001a6100008080080410010004a410000010044008002080101001004041040002310001000450020000a0030001a004001140202209002080420020000a00800220008082000202002 0x14440440088a2000000000000000000090c008000000000000000004001140002130004804308020008a0001098000082080020028a004805080002082000808208010100500253082004c610401601574010446100824822000000000080820001238418020208a006001860101144c01b186180202082004001140002210000000000020008800800220000000000100045004100100080882200000000010100500202082008282260000000001000450020008800202082000000000000000000000000000000001021700020008980262082004860040000000001000450059111d004000140000000001218010020008a00a2202200808220008082080410410010410000084c20800000000000000000808a260080820800000000041011c008208200004100002002080020000a00011180012014600101001003030c3004b6984010410000000000000000000000000000404104020a008804140110082080000021100040041000000000010410400000000002002880000000000400014000000000000000000000000040001402002800041040000243002 0x120147000000000000000000908a3e001eb200000000000000000000a400001041040028888a8041041001445144000000000500451000000000000000000000000012586100500555010010400121147c04104100051145100a00aaa000000000000000000000000000000000000000020028e000000000000000000000000000000000511451009202380000000001040650000000001041040000000000000000000000000000000001401510000000000000000000000000000000002c02ae8061211a000000000000000000000000050055d0000000002082800000000000000000000000000104104000000000000000000b08abe010410400000000000000000000000000082080000000000000000000000000000000000000000041041000a228a20000000000000000000000000000000020820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x14000000180000003000000060000000c0000001800000030000000600000010000000200000003000000080000001000000018000000300000008000000180000002800000050000000a00000010000000200000003000000060000000c00000020000000400000008000000140000002000000050000000a0000000c000000180000003000000060000000c000000200000003000000060000000c0000001800000040000000a00000010000000200000003000000080000000c0000001800000030000000600000010000000180000003000000060000000c000000280000004000000060000001000000018000000400000006000000100000001800000030000000600000010000000180000003000000080000001800000018000000400000006000000100000001800000030000000600000010000000180000004000000080000000c0000001800000030000000600000010000000180000003000000060000000c000000180000003000000060000000c000000200000003000000060000000c000000180000003000000060000000c000000180000003
abbrev q188_p:List (Nat×Nat):=[(33029363,9),(25032159,9),(32485256,7),(28768483,7),(30923889,7),(31976626,7),(28887791,7),(24998175,7)]
abbrev q188_r:=vff 33554431 72907 10 [16435,36032,471040,525068,1052741,2105482,4261136,8522272] q188_p
abbrev q188_q:=vf3 33554431 0xffffffffffffffffffffffffffffffffffff 142971416741920 10 q188_r
abbrev q188_s:=vde (veo q188_t q188_k) 33554431 72907 0xffffffffffffffffffffffffffffffffffff 142971416741920 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c0:((q188_q.drop 0).take 6).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c1:((q188_q.drop 6).take 6).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c2:((q188_q.drop 12).take 6).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c3:((q188_q.drop 18).take 6).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c4:((q188_q.drop 24).take 6).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_c5:(q188_q.drop 30).all q188_s=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_slv:q188_r.all (vde (veo q188_t q188_k) 33554431 72907 0xffffffffffffffffffffffffffffffffffff 142971416741920 10)=true:=vir (veo q188_t q188_k) 33554431 72907 33481524 0xffffffffffffffffffffffffffffffffffff 142971416741920 7 q188_r (by decide +kernel) (vco (xs:=q188_q) (p:=q188_s) (d:=0) q188_c0 (vco (xs:=q188_q) (p:=q188_s) (d:=6) q188_c1 (vco (xs:=q188_q) (p:=q188_s) (d:=12) q188_c2 (vco (xs:=q188_q) (p:=q188_s) (d:=18) q188_c3 (vco (xs:=q188_q) (p:=q188_s) (d:=24) q188_c4 q188_c5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q188_b:V 33554431 72907 [16435,36032,471040,525068,1052741,2105482,4261136,8522272] 10:=vd (Q:=72907) (M:=33554431) (A:=[16435,36032,471040,525068,1052741,2105482,4261136,8522272]) (K:=10) (target:=72907) (ngoal:=33481524) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=142971416741920) (binit:=156374987061345) (lanes:=q188_p) (vj q188_k q188_o) (by decide +kernel) (bc (vb 0x90f950993a95ad6b97bd8c19 q189 (by decide +kernel)) (bc (vb 0x7837c488990f950993a54a95ad6b97c19 q194 (by decide +kernel)) (bc (vb 0x2c25c344424554934a44b5ce5d07d18128538949569979d8a598209a19a29639e6 q191 (by decide +kernel)) (bc (vb 0x413831c73c938d3ce78f7d08128d3915956a18a597df8e1965 q114 (by decide +kernel)) (bc (vb 0x40128258328528630730850958b40c50f7907d18128d3915957a18a5981fa21964965a26 q114 (by decide +kernel)) (bc (vb 0x2c25c31444455c628858944a40b5cc58e44f7d08118528939569979d8a598209619e29a39e7 q191 (by decide +kernel)) (bc (vb 0x3832043c978a7cf8108d4915956a18a597df8208e1 q114 (by decide +kernel)) (bc (vb 0x10314444538678940f7d14928138d4915956997a5981f q195 (by decide +kernel)) vc)))))))) q188_slv
lemma q188:V 508510169414899 2147556547 [68719476787,137438956736,274878115840,2253784088576,4399120257089,8798240514178,70385924113424,140771848226848] 10:=vb 0xc19bd8b97ad6a95a5499395090f8ca8897c4783 q188_b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=vao 4095 13 [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368] (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = 34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(286010462176337,281474976711745,6),(299135882233108,17660905522176,6),(4810372692160,4672932812992,8),(79330193442458,70516920550530,8),(5786612846592,5506164903936,8),(290820826345472,9345848840192,6),(352118598878464,281474976793600,6),(352256037840256,281887293654144,7),(422487343112226,141012366262274,6),(79322677249235,70370891662531,8),(369504626625844,68719561728,8),(292195811602432,8796655063040,8),(423312538992640,281475538747392,6),(9689455271970,9070979317762,7),(7768572428291,3300699144195,7),(3588680114176,1110249095168,8),(4824322069312,4544075452480,8),(286972820062225,281475261923329,6),(26594437497222,17729624998018,6),(299273330887013,17592194435137,8),(27006756220935,549755834371,8),(318869109514240,281485714161664,6),(110019882255961,105621835744321,7),(294806564518080,294669124638912,8),(351912452948016,70437472043008,6),(158673271939110,141081085755394,7),(18348109728036,17798352865280,7),(49134428750539,49065706389699,8),(317415273794153,35184380479553,8),(39788577030729,35321811042369,6),(211862159625329,71124666813505,8),(449975771357222,1374926422018,8),(466581624889386,140748225806338,8),(325799039246346,290545947672578,6),(383660844742103,383660838704323,10),(431970640882048,290683395000448,8),(88304527687700,70437463736320,6),(288107488608256,6597078155264,6),(11418170598016,423054311552,7),(92565135164757,88167088653377,7),(6943888388099,2476048650243,7),(349026474062799,137455784131,10),(4810363517155,274877913283,8),(11152956327123,2201170740419,8),(154106656983232,4400202385600,8),(508510169414899,2147556547,10)]) (by decide +kernel) (bc (vo (by decide +kernel) q147) (bc (vo (by decide +kernel) q148) (bc (vo (by decide +kernel) q149) (bc (vb 0x1822c43051c734a44b7cc44d44e8928937d48588a08a2ae6ba7aebbac q149 (by decide +kernel)) (bc (vb 0x3073883cc60d68e60f6106d27938148589a6a27 q149 (by decide +kernel)) (bc (vb 0x4c348534930b4cd48e9e5b2c q148 (by decide +kernel)) (bc (vb 0x28120540728938b9a6bab q147 (by decide +kernel)) (bc (vo (by decide +kernel) q152) (bc (vb 0x8244334534634944b9a5bed q148 (by decide +kernel)) (bc (vb 0x1811821457861c72cb7cc7cd78e8927dfae6ba7aebbac q153 (by decide +kernel)) (bc (vo (by decide +kernel) q154) (bc (vb 0x30134444660764a74c61461665975a9a5a26b6c q158 (by decide +kernel)) (bc (vb 0x5c148574760b5d3759a26beb q147 (by decide +kernel)) (bc (vo (by decide +kernel) q160) (bc (vb 0x60d64ea27 q161 (by decide +kernel)) (bc (vb 0x38d9926936546d6a1899a99c81f9a1a64a27 q162 (by decide +kernel)) (bc (vb 0x3073883892ca3cc38e4507938148589a6 q149 (by decide +kernel)) (bc (vb 0x60770ba26 q147 (by decide +kernel)) (bc (vo (by decide +kernel) q32) (bc (vb 0x1012055062875092cb5cc50f5d14925135d5b25ba6 q154 (by decide +kernel)) (bc (vo (by decide +kernel) q165) (bc (vb 0x3c13458477cb3ce860a66b6b q147 (by decide +kernel)) (bc (vo (by decide +kernel) q169) (bc (vo (by decide +kernel) q170) (bc (vb 0x1031455895cbbad q148 (by decide +kernel)) (bc (vo (by decide +kernel) q174) (bc (vo (by decide +kernel) q175) (bc (vo (by decide +kernel) q176) (bc (vo (by decide +kernel) q158) (bc (vb 0x410c31c7249aebb6d q32 (by decide +kernel)) (bc (vo (by decide +kernel) q177) (bc (vo (by decide +kernel) q178) (bc (vo (by decide +kernel) q179) (bc (vb 0x38240444e510ad1ad5b57ad891bc1d99eb65ae7b6cc2e q56 (by decide +kernel)) (bc (vo (by decide +kernel) q180) (bc (vo (by decide +kernel) q183) (bc (vb 0x38238540838940fb25ba6ba7bac q32 (by decide +kernel)) (bc (vb 0x7838c54895cb7938d8a65b2b q148 (by decide +kernel)) (bc (vb 0x7c18427c884a7cd84e7d085fa65a66a67aeb q161 (by decide +kernel)) (bc (vo (by decide +kernel) q184) (bc (vo (by decide +kernel) q161) (bc (vo (by decide +kernel) q185) (bc (vo (by decide +kernel) q153) (bc (vb 0x411451c72cb7cd78e8927dfa67aeb q153 (by decide +kernel)) (bc (vo (by decide +kernel) q187) (bc (vo (by decide +kernel) q188) vc)))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll:vc1 ve 14:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vhk : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[1,9]⟩,⟨.or,[5,10]⟩,⟨.or,[2,7]⟩,⟨.or,[8,12]⟩,⟨.or,[6,14]⟩,⟨.or,[0,15]⟩,⟨.or,[4,12]⟩,⟨.or,[6,13]⟩,⟨.or,[14,18]⟩,⟨.and,[19,20]⟩,⟨.and,[16,17]⟩,⟨.or,[21,22]⟩,⟨.or,[3,18]⟩,⟨.and,[11,24]⟩,⟨.or,[23,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125401__k15_aux
theorem PEqualNP.Outside.V_meta_125401__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125401__k15_aux.vhk, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125401__k15_aux.vhk], by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125401__k15_aux.lower PEqualNP.Outside.V_meta_125401__k15_aux.vgAll C hf rb hr
