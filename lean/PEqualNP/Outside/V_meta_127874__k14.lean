import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_127874__k14_aux
namespace A
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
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
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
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
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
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
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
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
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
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
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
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
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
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
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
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
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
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
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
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
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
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
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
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
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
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
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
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
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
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
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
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
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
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
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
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
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 64
def CELL_FULL : ℕ := 18446744073709551615
def TARGET_FULL : ℕ := 12655339255444607317
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List Nat := List.range 64
def point (p : Nat) : Fin 6 → Bool := fun i => p.testBit i.val
def oneRow (p : Nat) : List Bool := List.ofFn (point p)
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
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
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 6 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 6).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (point p)))) = TARGET_FULL := by decide +kernel
def runNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)
theorem prove_node {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (h : runNode M target ngoal m60 guard binit K lanes = true) : SubRefute M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2
end CircP
end A
namespace A
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core {K : Nat} (main_refute : SubRefute CELL_FULL K) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ K)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep (point p)
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 6 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
theorem lower {K : Nat} (h : SubRefute CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : K+1 ≤ C.size := by
  by_contra! hlt
  exact refute_core h C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end A
namespace A.Bank
def avM (stock : List ℕ) (M : ℕ) : Finset ℕ := (stock.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (stock : List ℕ) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM stock M)
def mkInpw (stock : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (stock.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  stock.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (stock.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_submat {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute stock M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def runNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw stock M target lanes
  checkNode stock M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)
theorem prove_node {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (h : runNode stock M target ngoal m60 guard binit K lanes = true) : SubRefute stock M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2
end A.Bank
namespace A
namespace Supports
structure Claim where
  mask : Nat
  stock : List Nat
  budget : Nat
  deriving Inhabited
def Valid (c : Claim) : Prop := Bank.SubRefute c.stock c.mask c.budget
def compatible (c : Claim) (w : Nat) := inAvailM c.mask (Bank.avM c.stock c.mask) (w &&& c.mask)
instance (c : Claim) (w : Nat) : Decidable (compatible c w) := by unfold compatible inAvailM; infer_instance
def fits (M T K : Nat) (ws : List Nat) (c : Claim) : Bool := decide (
  c.mask &&& M = c.mask ∧ T &&& c.mask = TARGET_FULL &&& c.mask ∧
  T &&& c.mask ≠ 0 ∧ T &&& c.mask ≠ c.mask ∧
  (∀ w ∈ ws, compatible c w) ∧ K ≤ c.budget + (ws.toFinset.filter (isFlatOn c.mask · = true)).card)
theorem denied {M T K : Nat} {ws : List Nat} {c : Claim} (ok : fits M T K ws c = true)
    (valid : Valid c) {zs : List Nat} (len : zs.length ≤ K)
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  have ⟨sm,eq,p0,p1,co,sz⟩ := of_decide_eq_true ok
  obtain ⟨n,hn,bu⟩ := liveTrace_proj_submat sm p0 p1 zs _ (Bank.avM c.stock c.mask) tr
    (fun w hw => co _ (List.mem_toFinset.mp hw))
  rw [eq] at bu
  exact valid (build_mono bu (by omega))
def badPair (M T : Nat) (ws : List Nat) (p n : Nat) : Bool :=
  M.testBit p && M.testBit n && (T.testBit p != T.testBit n) && ws.all (fun w => w.testBit p == w.testBit n)
theorem badDenied {M T p n : Nat} {ws : List Nat} (h : badPair M T ws p n = true) {zs : List Nat}
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  simp only [badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := h
  obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
    (bopM_sep M p n) (uopM_sep M p n hp hn) tr
  exact sep (re w (List.mem_toFinset.mp hw))
def tag (M : Nat) (ws : List Nat) : Nat := INP_ALL.foldr (fun w acc => 2*acc + (ws.contains (w &&& M)).toNat) 0
def leafTest (M T K : Nat) (cuts : List Claim) (table : Nat → Nat) (ws : List Nat) : Bool :=
  let k := table (tag M ws)
  if k < 1296 then badPair M T ws (k/36) (k%36)
  else if h : k-1296 < cuts.length then fits M T K ws cuts[k-1296] else false
theorem combine {M K : Nat} {stock raws : List Nat} {cuts : List Claim} {table : Nat → Nat}
    (coverage : Bank.avM stock M ⊆ raws.toFinset) (valid : ∀ c ∈ cuts, Valid c)
    (checked : raws.sublists.all (leafTest M (TARGET_FULL &&& M) K cuts table) = true) :
    Bank.SubRefute stock M K := by
  intro hb
  obtain ⟨zs,hlen,S,hsub,tr⟩ := compress_trace hb
  let l := raws.filter (fun w => w ∈ S)
  have eq : l.toFinset = S := by
    ext w
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun hw => ⟨List.mem_toFinset.mp (coverage (hsub hw)), hw⟩⟩
  rw [← eq] at tr
  have mem : l ∈ raws.sublists := List.mem_sublists.mpr List.filter_sublist
  have ok := List.all_eq_true.mp checked l mem
  simp only [leafTest] at ok
  split at ok
  · exact badDenied ok tr
  · split at ok
    · exact denied ok (valid _ (List.getElem_mem _)) hlen tr
    · contradiction
end Supports
end A
namespace A.Tree
open Supports
inductive Plan where
 | bad (p n : Nat)
 | cut (i : Nat)
 | branch (off on_ : Plan)
def check (M T K : Nat) (cuts : List Claim) : Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cuts.length then fits M T K lo cuts[i] else false
 | .branch off on_, lo, w :: rem => check M T K cuts off lo rem && check M T K cuts on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cuts : List Claim} (hv : ∀ c ∈ cuts, Valid c) (p : Plan) (lo rem : List Nat)
  (ok : check M T K cuts p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : liveTrace (bopM M) (uopM M) T zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) tr
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        rw [← eq] at tr
        exact denied ok (hv _ (List.getElem_mem _)) len tr
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cuts : List Claim} {p : Plan} (hv : ∀ c ∈ cuts, Valid c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cuts p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := compress_trace hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
end A.Tree
namespace A.Dispatch
open Supports
def Exact (M T K : Nat) (ws : List Nat) := ∀ {zs : List Nat}, zs.length ≤ K → ¬livePor (bopM M) (uopM M) T 0 zs ws.toFinset
inductive Entry where
  | cut (c : Claim)
  | exact (stock : List Nat)
  deriving Inhabited
def Valid (M T K : Nat) : Entry → Prop
  | .cut c => Supports.Valid c
  | .exact stock => Exact M T K stock
def accepts (M T K : Nat) (ws : List Nat) : Entry → Bool
  | .cut c => fits M T K ws c
  | .exact stock => decide (ws.toFinset = stock.toFinset)
theorem leaf {M T K : Nat} {ws : List Nat} (e : Entry) (h : Valid M T K e) (ok : accepts M T K ws e = true) : Exact M T K ws := by
  intro zs len tr
  cases e with
  | cut c => exact denied ok h len (livePor_to_trace tr)
  | exact stock => apply h len; rwa [← of_decide_eq_true ok]
def check (M T K : Nat) (cs : List Entry) : Tree.Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cs.length then accepts M T K lo cs[i] else false
 | .branch off on_, lo, w :: rem => check M T K cs off lo rem && check M T K cs on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cs : List Entry} (hv : ∀ c ∈ cs, Valid M T K c) (p : Tree.Plan) (lo rem : List Nat)
  (ok : check M T K cs p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : livePor (bopM M) (uopM M) T 0 zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) (livePor_to_trace tr)
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        exact leaf _ (hv _ (List.getElem_mem _)) ok len (eq ▸ tr)
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cs : List Entry} {p : Tree.Plan} (hv : ∀ c ∈ cs, Valid CELL_FULL (TARGET_FULL &&& CELL_FULL) K c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cs p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := exists_min_por hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
theorem bankClose {M K : Nat} {stock raws : List Nat} {cs : List Entry} {p : Tree.Plan}
    (hv : ∀ c ∈ cs, Valid M (TARGET_FULL &&& M) K c)
    (ok : check M (TARGET_FULL &&& M) K cs p [] raws = true)
    (cov : Bank.avM stock M ⊆ raws.toFinset) : Bank.SubRefute stock M K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := exists_min_por hb
  exact sound hv p [] raws ok (by simp) (sub.trans cov) len tr
end A.Dispatch
namespace A.Slice
structure Cfg where
 m : Nat
 t : Nat
 ng : Nat
 f : Nat
 gd : Nat
 bi : Nat
 k : Nat
 ls : List (Nat × Nat)
def word (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def ww (w : W) := [w.tt,w.lo,w.hi,w.s0,w.s1,w.a,w.b,w.c]
theorem wordInj : Function.Injective ww := by
  rintro ⟨t,l,h,p,q,a,b,c⟩ ⟨u,v,w,x,y,g,z,r⟩ e
  simpa [ww] using e
def ss (s : St) := (s.ls,s.pz,s.ws.map ww)
theorem stInj : Function.Injective ss := by
  rintro ⟨i,j,l⟩ ⟨a,b,q⟩ h
  simp [ss] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain rfl := List.map_injective_iff.mpr wordInj h
  rfl
def test (p : Cfg) (k : Nat) (s : St) := !noptF p.m p.t p.ng p.f p.gd k s.ls s.pz s.ws
abbrev Deny (p : Cfg) (k : Nat) (xs : List St) := xs.all (test p k) = true
theorem join {p : Cfg} {k} {a b : List St} (x : Deny p k a) (y : Deny p k b) : Deny p k (a++b) := by
  simpa [Deny,List.all_append] using Bool.and_eq_true_iff.mpr ⟨x,y⟩
theorem branch (p : Cfg) {k} (s : St) {xs : List St} (hd : Deny p (k+2) xs)
    (eq : (kidsL p.m p.f p.gd (k+2) s).map ss = xs.map ss)
    (hg : isGoalW p.t s.ws = false) : Deny p (k+3) [s] := by
  have eq' := List.map_injective_iff.mpr stInj eq
  rw [← eq'] at hd
  exact expand_refute p.m p.t p.ng p.f p.gd k [s] (by simp [hg]) (by simpa [Deny,test] using hd)
def roots (p : Cfg) (stock : List Nat) := ((Bank.mkInpw stock p.m p.t p.ls).sublists.filter (okRoot p.f p.gd p.bi p.k)).map fun l => (⟨0,p.bi-sumC l,l⟩ : St)
theorem close (p : Cfg) {stock : List Nat} {xs : List St}
    (hs : ∀ q ∈ p.ls, Bank.SubRefute stock q.1 (q.2-1)) (hd : Deny p p.k xs)
    (eq : (roots p stock).all (fun s => (xs.map ss).contains (ss s)) = true)
    (ck : Bank.checkNode stock p.m p.t p.ng p.f p.gd p.bi p.k p.ls (Bank.mkInpw stock p.m p.t p.ls) = true) :
    Bank.SubRefute stock p.m p.k := by
  apply Bank.prove_submat ck hs
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hm))
  exact stInj he ▸ List.all_eq_true.mp hd j hj
end A.Slice
namespace A.Bank
theorem semantic {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List Nat,
      (l.map W.tt).Nodup → (∀ w ∈ l, WWF M (mkPairs M target (List.range NM)) lanes w) →
      LaneInv (avM stock) lanes K (binit - sumC l) l →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → zs.length ≤ K → False) : SubRefute stock M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact hRoots l hl_root zs hl_nd hwf_l hinv_l hpor' hzs_le
theorem semanticExact {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (same : (inpw.map W.tt).toFinset = stock.toFinset)
    (terminal : ∀ zs : List Nat, (inpw.map W.tt).Nodup → (∀ w ∈ inpw, WWF M (mkPairs M target (List.range NM)) lanes w) → LaneInv (avM stock) lanes K (binit-sumC inpw) inpw → livePor (bopM M) (uopM M) target 0 zs (inpw.map W.tt).toFinset → zs.length ≤ K → False) : Dispatch.Exact M target K stock := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs hzs_le hpor
  let l := inpw
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := same ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  exact terminal zs hl_nd hwf_l hinv_l hpor' hzs_le
end A.Bank
namespace A
namespace FrontPlan
structure Chart where
  stock : List Nat
  m : Nat
  mask : Nat
  guard : Nat
  init : Nat
  lanes : List (Nat × Nat)
def tgt (c : Chart) := TARGET_FULL &&& c.m
def prs (c : Chart) := mkPairs c.m (tgt c) (List.range NM)
structure Good (c : Chart) : Prop where
  nonzero : tgt c ≠ 0
  nonfull : tgt c ≠ c.m
  f : c.mask = 2 ^ (prs c).length - 1
  g : c.guard = packedGuard c.lanes.length
  ls : ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tgt c &&& p.1) (p.2 - 1) (Bank.avM c.stock p.1)
def Alive (c : Chart) (k : Nat) (s : St) : Prop := (s.ws.map W.tt).Nodup ∧ (∀ w ∈ s.ws, WWF c.m (prs c) c.lanes w) ∧ LaneInv (Bank.avM c.stock) c.lanes k s.pz s.ws ∧ ∃ zs : List Nat, livePor (bopM c.m) (uopM c.m) (tgt c) s.ls zs (s.ws.map W.tt).toFinset ∧ zs.length ≤ k
def common (m k : Nat) (ws : List Nat) : Bool :=
  let t := TARGET_FULL &&& m
  let f := 2 ^ (mkPairs m t (List.range NM)).length - 1
  Bank.runNode ws m t (m ^^^ t) f 0 0 k []
def probe (c : Chart) (k m : Nat) (ws : List Nat) :=
  let leaves := (ws.filter (isFlatOn m)).length
  Nat.beq (Nat.land m c.m) m && !(Nat.beq (Nat.land (tgt c) m) 0) && !(Nat.beq (Nat.land (tgt c) m) m) && common m (k-leaves) ws
theorem probe_sound {c : Chart} {k m : Nat} {s : St} (h : probe c k m (s.ws.map W.tt) = true) : ¬ Alive c k s := by
  rintro ⟨nd,_,_,zs,tr,le⟩
  simp only [probe,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq] at h
  obtain ⟨⟨⟨sub,z⟩,u⟩,hc⟩ := h
  have np : tgt c &&& m ≠ 0 := fun q => by simp [q] at z
  have nf : tgt c &&& m ≠ m := fun q => by simp [q] at u
  let ws := s.ws.map W.tt
  have av : ∀ w ∈ ws.toFinset, inAvailM m (Bank.avM ws m) (w &&& m) := by
    intro w hw
    by_cases a : w &&& m = 0
    · exact Or.inl a
    by_cases b : w &&& m = m
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),a,b⟩))
  obtain ⟨j,sz,b⟩ := liveTrace_proj_submat sub np nf zs _ _ (livePor_to_trace tr) av
  have ef : (ws.toFinset.filter (fun w => isFlatOn m w = true)) = (ws.filter (isFlatOn m)).toFinset := by ext; simp
  rw [ef,List.toFinset_card_of_nodup (nd.filter _)] at sz
  have te : tgt c &&& m = TARGET_FULL &&& m := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m m,sub]
  rw [te] at b
  exact Bank.prove_node ball_nil hc (build_mono b (by omega))
inductive Plan where
  | endp
  | cut (m : Nat)
  | known (p : Supports.Claim) (proof : Supports.Valid p)
  | split (ls : List Plan)
def fact (m k : Nat) (ws : List Nat) (h : common m k ws = true := by decide +kernel) : Plan :=
  .known ⟨m,ws,k⟩ (Bank.prove_node ball_nil h)
def both {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && both f xs ys
  | _, _ => false
theorem both_ok {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β} (h : both f xs ys = true) : ∀ y ∈ ys, ∃ x ∈ xs, f x y = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [both]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨a,by simp,ab⟩
      · obtain ⟨x,hx,v⟩ := ih tail y mem; exact ⟨x,List.mem_cons_of_mem _ hx,v⟩
def leaf (c : Chart) (k : Nat) (s : St) := !noptF c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard k s.ls s.pz s.ws
def eval (c : Chart) : Nat → Plan → St → Bool
  | k, .endp, s => leaf c k s
  | k, .cut m, s => probe c k m (s.ws.map W.tt)
  | k, .known p _, s => Supports.fits c.m (tgt c) k (s.ws.map W.tt) p
  | n+3, .split xs, s => !isGoalW (tgt c) s.ws && both (eval c (n+2)) xs (kidsL c.m c.mask c.guard (n+2) s)
  | _, .split _, _ => false
theorem sound {c : Chart} (g : Good c) : ∀ (k : Nat) (x : Plan) (s : St), eval c k x s = true → ¬ Alive c k s := by
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x s h al
    obtain ⟨nd,wf,inv,zs,tr,le⟩ := al
    cases x with
    | endp =>
      simp only [eval,leaf] at h
      rw [g.f,g.g,noptF_complete g.nonzero g.nonfull hp g.ls k s.ls s.pz zs s.ws nd wf inv tr le] at h
      contradiction
    | cut m =>
      simp only [eval] at h
      exact probe_sound (s:=s) h ⟨nd,wf,inv,zs,tr,le⟩
    | known p hP =>
      simp only [eval] at h
      exact Supports.denied h hP le (livePor_to_trace tr)
    | split xs =>
      cases k with
      | zero => contradiction
      | succ k => cases k with
        | zero => contradiction
        | succ k => cases k with
          | zero => contradiction
          | succ n =>
            obtain ⟨ng,ok⟩ := Bool.and_eq_true_iff.mp h
            have notg : s.ws.map W.tt ≠ [tgt c] := by
              intro one; simp [isGoalW_eq,one] at ng
            obtain ⟨child,hch,zs',le',nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
            rw [←g.g,←g.f] at hch
            obtain ⟨p,_,cert⟩ := both_ok ok child hch
            exact ih (n+2) (by omega) p child cert ⟨nd',wf',inv',zs',tr',le'⟩
def initial (c : Chart) (k : Nat) := ((Bank.mkInpw c.stock c.m (tgt c) c.lanes).sublists.filter (okRoot c.mask c.guard c.init k)).map fun l => (⟨0,c.init - sumC l,l⟩ : St)
theorem closeNode {c : Chart} {k : Nat} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true)
    (ds : ∀ s ∈ initial c k, ¬ Alive c k s) : Bank.SubRefute c.stock c.m k := by
  apply Bank.semantic hc prev
  intro l mem zs nd wf inv tr le
  exact ds ⟨0,c.init - sumC l,l⟩ (List.mem_map.mpr ⟨l,mem,rfl⟩) ⟨nd,wf,inv,zs,tr,le⟩
theorem good {c : Chart} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (a : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true) : Good c := by
  obtain ⟨z,u,m,g,ps⟩ := of_decide_eq_true a
  refine ⟨z,u,m,g,?_⟩
  intro p hp
  obtain ⟨sub,zn,un,le⟩ := ps p hp
  have eq : tgt c &&& p.1 = TARGET_FULL &&& p.1 := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m p.1,sub]
  exact ⟨sub,zn,un,le,eq ▸ prev _ hp⟩
end FrontPlan
end A
namespace A.FrontPlan
abbrev Safe (c : Chart) (k : Nat) (s : St) := Good c → ¬ Alive c k s
abbrev SafeList (c : Chart) (k : Nat) (l : List St) := ∀ s ∈ l, Safe c k s
theorem chain {c : Chart} {k : Nat} {l : List St} {i : Nat} (n : Nat)
    (a : SafeList c k ((l.drop i).take n)) (b : SafeList c k (l.drop (i+n))) : SafeList c k (l.drop i) := by
  intro s hs; rw [← List.take_append_drop n (l.drop i),List.mem_append] at hs
  rcases hs with h | h
  · exact a s h
  · exact b s (by simpa [List.drop_drop] using h)
theorem group {c : Chart} {k : Nat} {l : List St} {i : Nat} (xs : List Plan) (b : SafeList c k (l.drop (i+xs.length)))
    (ok : both (eval c k) xs ((l.drop i).take xs.length) = true := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain xs.length _ b
  intro s hs g
  obtain ⟨p,_,h⟩ := both_ok ok s hs
  exact sound g k p s h
theorem one {c : Chart} {k : Nat} {l : List St} {i : Nat} {s : St} (h : Safe c k s) (b : SafeList c k (l.drop (i+1)))
    (eq : ((l.drop i).take 1).map Slice.ss = [Slice.ss s] := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain 1 _ b
  have eql : (l.drop i).take 1 = [s] := List.map_injective_iff.mpr Slice.stInj eq
  simpa [SafeList,eql] using h
theorem done {c : Chart} {k : Nat} {l : List St} {i : Nat}
    (e : (l.drop i).isEmpty = true := by decide +kernel) : SafeList c k (l.drop i) := by
  simpa [SafeList,List.isEmpty_iff.mp e]
def childList (c : Chart) (n : Nat) (s : St) := kidsL c.m c.mask c.guard n s
theorem childSafe {c : Chart} {n : Nat} {s : St} (a : SafeList c (n+2) (childList c (n+2) s))
    (ng : isGoalW (tgt c) s.ws = false := by decide +kernel) : Safe c (n+3) s := by
  rintro g ⟨nd,wf,inv,zs,tr,le⟩
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  have notg : s.ws.map W.tt ≠ [tgt c] := by intro one; simp [isGoalW_eq,one] at ng
  obtain ⟨child,hch,zz,cz,nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
  rw [←g.g,←g.f] at hch
  exact a child hch g ⟨nd',wf',inv',zz,tr',cz⟩
theorem rootsBound {c : Chart} {k : Nat} {rr : List St}
    (a : SafeList c k rr) (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (eq : (initial c k).all (fun s => (rr.map Slice.ss).contains (Slice.ss s)) = true := by decide +kernel)
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : Bank.SubRefute c.stock c.m k := by
  apply closeNode prev hc
  intro s hs
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hs))
  exact Slice.stInj he ▸ a j hj (good prev gg)
def exactRoot (c : Chart) := let l := Bank.mkInpw c.stock c.m (tgt c) c.lanes; (⟨0,c.init-sumC l,l⟩ : St)
theorem exactBound {c : Chart} {k : Nat} {s : St} (a : Safe c k s) (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (eq : Slice.ss (exactRoot c) = Slice.ss s := by decide +kernel)
    (same : (Bank.mkInpw c.stock c.m (tgt c) c.lanes |>.map W.tt).toFinset = c.stock.toFinset := by decide +kernel)
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : Dispatch.Exact c.m (tgt c) k c.stock := by
  apply Bank.semanticExact hc prev same
  intro zs nd wf inv tr le
  have h : Safe c k (exactRoot c) := Slice.stInj eq ▸ a
  exact h (good prev gg) ⟨nd,wf,inv,zs,tr,le⟩
end A.FrontPlan
namespace A.FrontPlan
def subStock957 {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::xs => let z := subStock957 xs; z ++ z.map (a :: ·)
def rootStock957 (c : Chart) (k : Nat) : List St := ((subStock957 (Bank.mkInpw c.stock c.m (tgt c) c.lanes)).filter (okRoot c.mask c.guard c.init k)).map fun l => ⟨0,c.init - sumC l,l⟩
end A.FrontPlan
namespace A
open FrontPlan
def z930 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],17294086455919964160,(2^60-1),packedGuard 0,packedBInit 9 [],[]⟩
abbrev r930 := rootStock957 z930 9
abbrev s930x1 := r930.getD 0 ⟨0,0,[]⟩
abbrev k930x1 := childList z930 8 s930x1
theorem w930x2y19 : SafeList z930 8 (k930x1.drop 19) := group (List.replicate 1 Plan.endp) (done)
theorem w930x2y18 : SafeList z930 8 (k930x1.drop 18) := group (List.replicate 1 Plan.endp) (w930x2y19)
theorem w930x2y17 : SafeList z930 8 (k930x1.drop 17) := group (List.replicate 1 Plan.endp) (w930x2y18)
theorem w930x2y16 : SafeList z930 8 (k930x1.drop 16) := group (List.replicate 1 Plan.endp) (w930x2y17)
theorem w930x2y14 : SafeList z930 8 (k930x1.drop 14) := group (List.replicate 2 Plan.endp) (w930x2y16)
theorem w930x2y11 : SafeList z930 8 (k930x1.drop 11) := group (List.replicate 3 Plan.endp) (w930x2y14)
theorem w930x2y7 : SafeList z930 8 (k930x1.drop 7) := group (List.replicate 4 Plan.endp) (w930x2y11)
theorem w930x2y4 : SafeList z930 8 (k930x1.drop 4) := group (List.replicate 3 Plan.endp) (w930x2y7)
theorem w930x2y1 : SafeList z930 8 (k930x1.drop 1) := group (List.replicate 3 Plan.endp) (w930x2y4)
theorem w930x2y0 : SafeList z930 8 (k930x1.drop 0) := group (List.replicate 1 Plan.endp) (w930x2y1)
set_option maxRecDepth 100000 in
theorem h930x1 : Safe z930 9 s930x1 := childSafe w930x2y0 (by decide +kernel)
theorem w930x3y0 : SafeList z930 9 (r930.drop 0) := one h930x1 (done)
theorem F930 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 17294086455919964160 9 := by
  apply @rootsBound z930 9 r930
  · exact w930x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z931 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],13889313184910721216,(2^64-1),packedGuard 0,packedBInit 8 [],[]⟩
abbrev r931 := rootStock957 z931 8
abbrev s931x1 := r931.getD 0 ⟨0,0,[]⟩
abbrev k931x1 := childList z931 7 s931x1
theorem w931x2y17 : SafeList z931 7 (k931x1.drop 17) := group (List.replicate 3 Plan.endp) (done)
theorem w931x2y13 : SafeList z931 7 (k931x1.drop 13) := group (List.replicate 4 Plan.endp) (w931x2y17)
theorem w931x2y6 : SafeList z931 7 (k931x1.drop 6) := group (List.replicate 7 Plan.endp) (w931x2y13)
theorem w931x2y0 : SafeList z931 7 (k931x1.drop 0) := group (List.replicate 6 Plan.endp) (w931x2y6)
set_option maxRecDepth 100000 in
theorem h931x1 : Safe z931 8 s931x1 := childSafe w931x2y0 (by decide +kernel)
theorem w931x3y0 : SafeList z931 8 (r931.drop 0) := one h931x1 (done)
theorem F931 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 13889313184910721216 8 := by
  apply @rootsBound z931 8 r931
  · exact w931x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z932 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],13848780169779658800,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
abbrev r932 := rootStock957 z932 9
abbrev s932x1 := r932.getD 0 ⟨0,0,[]⟩
abbrev k932x1 := childList z932 8 s932x1
abbrev s932x2 := k932x1.getD 17 ⟨0,0,[]⟩
abbrev k932x2 := childList z932 7 s932x2
theorem w932x3y22 : SafeList z932 7 (k932x2.drop 22) := group (List.replicate 12 Plan.endp) (done)
theorem w932x3y10 : SafeList z932 7 (k932x2.drop 10) := group (List.replicate 12 Plan.endp) (w932x3y22)
theorem w932x3y0 : SafeList z932 7 (k932x2.drop 0) := group (List.replicate 10 Plan.endp) (w932x3y10)
set_option maxRecDepth 100000 in
theorem h932x2 : Safe z932 8 s932x2 := childSafe w932x3y0 (by decide +kernel)
theorem w932x4y19 : SafeList z932 8 (k932x1.drop 19) := group (List.replicate 1 Plan.endp) (done)
theorem w932x4y18 : SafeList z932 8 (k932x1.drop 18) := group (List.replicate 1 Plan.endp) (w932x4y19)
theorem w932x4y17 : SafeList z932 8 (k932x1.drop 17) := one h932x2 (w932x4y18)
theorem w932x4y16 : SafeList z932 8 (k932x1.drop 16) := group (List.replicate 1 Plan.endp) (w932x4y17)
theorem w932x4y14 : SafeList z932 8 (k932x1.drop 14) := group (List.replicate 2 Plan.endp) (w932x4y16)
theorem w932x4y11 : SafeList z932 8 (k932x1.drop 11) := group (List.replicate 3 Plan.endp) (w932x4y14)
theorem w932x4y8 : SafeList z932 8 (k932x1.drop 8) := group (List.replicate 3 Plan.endp) (w932x4y11)
theorem w932x4y5 : SafeList z932 8 (k932x1.drop 5) := group (List.replicate 3 Plan.endp) (w932x4y8)
theorem w932x4y2 : SafeList z932 8 (k932x1.drop 2) := group (List.replicate 3 Plan.endp) (w932x4y5)
theorem w932x4y0 : SafeList z932 8 (k932x1.drop 0) := group (List.replicate 2 Plan.endp) (w932x4y2)
set_option maxRecDepth 100000 in
theorem h932x1 : Safe z932 9 s932x1 := childSafe w932x4y0 (by decide +kernel)
theorem w932x5y0 : SafeList z932 9 (r932.drop 0) := one h932x1 (done)
theorem F932 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 13848780169779658800 9 := by
  apply @rootsBound z932 9 r932
  · exact w932x5y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z933 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],17294086451909099760,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
abbrev r933 := rootStock957 z933 9
abbrev s933x1 := r933.getD 0 ⟨0,0,[]⟩
abbrev k933x1 := childList z933 8 s933x1
abbrev s933x2 := k933x1.getD 17 ⟨0,0,[]⟩
abbrev k933x2 := childList z933 7 s933x2
theorem w933x3y25 : SafeList z933 7 (k933x2.drop 25) := group (List.replicate 11 Plan.endp) (done)
theorem w933x3y13 : SafeList z933 7 (k933x2.drop 13) := group (List.replicate 12 Plan.endp) (w933x3y25)
theorem w933x3y1 : SafeList z933 7 (k933x2.drop 1) := group (List.replicate 12 Plan.endp) (w933x3y13)
theorem w933x3y0 : SafeList z933 7 (k933x2.drop 0) := group (List.replicate 1 Plan.endp) (w933x3y1)
set_option maxRecDepth 100000 in
theorem h933x2 : Safe z933 8 s933x2 := childSafe w933x3y0 (by decide +kernel)
abbrev s933x4 := k933x1.getD 19 ⟨0,0,[]⟩
abbrev k933x4 := childList z933 7 s933x4
theorem w933x5y22 : SafeList z933 7 (k933x4.drop 22) := group (List.replicate 12 Plan.endp) (done)
theorem w933x5y10 : SafeList z933 7 (k933x4.drop 10) := group (List.replicate 12 Plan.endp) (w933x5y22)
theorem w933x5y0 : SafeList z933 7 (k933x4.drop 0) := group (List.replicate 10 Plan.endp) (w933x5y10)
set_option maxRecDepth 100000 in
theorem h933x4 : Safe z933 8 s933x4 := childSafe w933x5y0 (by decide +kernel)
theorem w933x6y19 : SafeList z933 8 (k933x1.drop 19) := one h933x4 (done)
theorem w933x6y18 : SafeList z933 8 (k933x1.drop 18) := group (List.replicate 1 Plan.endp) (w933x6y19)
theorem w933x6y17 : SafeList z933 8 (k933x1.drop 17) := one h933x2 (w933x6y18)
theorem w933x6y16 : SafeList z933 8 (k933x1.drop 16) := group (List.replicate 1 Plan.endp) (w933x6y17)
theorem w933x6y15 : SafeList z933 8 (k933x1.drop 15) := group (List.replicate 1 Plan.endp) (w933x6y16)
theorem w933x6y14 : SafeList z933 8 (k933x1.drop 14) := group (List.replicate 1 Plan.endp) (w933x6y15)
theorem w933x6y13 : SafeList z933 8 (k933x1.drop 13) := group (List.replicate 1 Plan.endp) (w933x6y14)
theorem w933x6y11 : SafeList z933 8 (k933x1.drop 11) := group (List.replicate 2 Plan.endp) (w933x6y13)
theorem w933x6y8 : SafeList z933 8 (k933x1.drop 8) := group (List.replicate 3 Plan.endp) (w933x6y11)
theorem w933x6y5 : SafeList z933 8 (k933x1.drop 5) := group (List.replicate 3 Plan.endp) (w933x6y8)
theorem w933x6y4 : SafeList z933 8 (k933x1.drop 4) := group (List.replicate 1 Plan.endp) (w933x6y5)
theorem w933x6y2 : SafeList z933 8 (k933x1.drop 2) := group (List.replicate 2 Plan.endp) (w933x6y4)
theorem w933x6y0 : SafeList z933 8 (k933x1.drop 0) := group (List.replicate 2 Plan.endp) (w933x6y2)
set_option maxRecDepth 100000 in
theorem h933x1 : Safe z933 9 s933x1 := childSafe w933x6y0 (by decide +kernel)
theorem w933x7y0 : SafeList z933 9 (r933.drop 0) := one h933x1 (done)
theorem F933 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 17294086451909099760 9 := by
  apply @rootsBound z933 9 r933
  · exact w933x7y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z934 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],5787213827046133840,(2^60-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r934 := rootStock957 z934 7
theorem w934x1y0 : SafeList z934 7 (r934.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F934 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 5787213827046133840 7 := by
  apply @rootsBound z934 7 r934
  · exact w934x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z935 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],13889313182485327920,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
abbrev r935 := rootStock957 z935 9
abbrev s935x1 := r935.getD 0 ⟨0,0,[]⟩
abbrev k935x1 := childList z935 8 s935x1
theorem w935x2y19 : SafeList z935 8 (k935x1.drop 19) := group (List.replicate 1 Plan.endp) (done)
theorem w935x2y18 : SafeList z935 8 (k935x1.drop 18) := group (List.replicate 1 Plan.endp) (w935x2y19)
theorem w935x2y16 : SafeList z935 8 (k935x1.drop 16) := group (List.replicate 2 Plan.endp) (w935x2y18)
theorem w935x2y15 : SafeList z935 8 (k935x1.drop 15) := group (List.replicate 1 Plan.endp) (w935x2y16)
theorem w935x2y14 : SafeList z935 8 (k935x1.drop 14) := group (List.replicate 1 Plan.endp) (w935x2y15)
theorem w935x2y13 : SafeList z935 8 (k935x1.drop 13) := group (List.replicate 1 Plan.endp) (w935x2y14)
theorem w935x2y11 : SafeList z935 8 (k935x1.drop 11) := group (List.replicate 2 Plan.endp) (w935x2y13)
theorem w935x2y9 : SafeList z935 8 (k935x1.drop 9) := group (List.replicate 2 Plan.endp) (w935x2y11)
theorem w935x2y7 : SafeList z935 8 (k935x1.drop 7) := group (List.replicate 2 Plan.endp) (w935x2y9)
theorem w935x2y5 : SafeList z935 8 (k935x1.drop 5) := group (List.replicate 2 Plan.endp) (w935x2y7)
theorem w935x2y3 : SafeList z935 8 (k935x1.drop 3) := group (List.replicate 2 Plan.endp) (w935x2y5)
theorem w935x2y1 : SafeList z935 8 (k935x1.drop 1) := group (List.replicate 2 Plan.endp) (w935x2y3)
theorem w935x2y0 : SafeList z935 8 (k935x1.drop 0) := group (List.replicate 1 Plan.endp) (w935x2y1)
set_option maxRecDepth 100000 in
theorem h935x1 : Safe z935 9 s935x1 := childSafe w935x2y0 (by decide +kernel)
theorem w935x3y0 : SafeList z935 9 (r935.drop 0) := one h935x1 (done)
theorem F935 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 13889313182485327920 9 := by
  apply @rootsBound z935 9 r935
  · exact w935x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z936 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],11574339349564641360,(2^60-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r936 := rootStock957 z936 7
theorem w936x1y0 : SafeList z936 7 (r936.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F936 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 11574339349564641360 7 := by
  apply @rootsBound z936 7 r936
  · exact w936x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z937 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],4629771061636907072,(2^15-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r937 := rootStock957 z937 5
theorem w937x1y0 : SafeList z937 5 (r937.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F937 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 4629771061636907072 5 := by
  apply @rootsBound z937 5 r937
  · exact w937x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z938 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],4026593280,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r938 := rootStock957 z938 5
theorem w938x1y0 : SafeList z938 5 (r938.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F938 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 4026593280 5 := by
  apply @rootsBound z938 5 r938
  · exact w938x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z939 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],4042322160,(2^63-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r939 := rootStock957 z939 6
theorem w939x1y0 : SafeList z939 6 (r939.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F939 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 4042322160 6 := by
  apply @rootsBound z939 6 r939
  · exact w939x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z940 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],3472328296227680304,(2^55-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r940 := rootStock957 z940 6
theorem w940x1y0 : SafeList z940 6 (r940.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F940 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 3472328296227680304 6 := by
  apply @rootsBound z940 6 r940
  · exact w940x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z941 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],5764695485306654720,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r941 := rootStock957 z941 5
theorem w941x1y0 : SafeList z941 5 (r941.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F941 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 5764695485306654720 5 := by
  apply @rootsBound z941 5 r941
  · exact w941x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z942 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],11529303009683066880,(2^15-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r942 := rootStock957 z942 6
theorem w942x1y0 : SafeList z942 6 (r942.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F942 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 11529303009683066880 6 := by
  apply @rootsBound z942 6 r942
  · exact w942x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z943 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],3458817291183992832,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r943 := rootStock957 z943 5
theorem w943x1y0 : SafeList z943 5 (r943.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F943 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 3458817291183992832 5 := by
  apply @rootsBound z943 5 r943
  · exact w943x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z944 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],4616260056593219600,(2^15-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r944 := rootStock957 z944 5
theorem w944x1y0 : SafeList z944 5 (r944.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F944 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 4616260056593219600 5 := by
  apply @rootsBound z944 5 r944
  · exact w944x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z945 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],11551909312352788560,(2^64-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r945 := rootStock957 z945 7
theorem w945x1y0 : SafeList z945 7 (r945.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F945 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 11551909312352788560 7 := by
  apply @rootsBound z945 7 r945
  · exact w945x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z946 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],10416984888683040912,(2^64-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r946 := rootStock957 z946 7
theorem w946x1y0 : SafeList z946 7 (r946.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F946 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 10416984888683040912 7 := by
  apply @rootsBound z946 7 r946
  · exact w946x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z947 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],264913582878960,(2^55-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r947 := rootStock957 z947 5
theorem w947x1y0 : SafeList z947 5 (r947.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F947 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 264913582878960 5 := by
  apply @rootsBound z947 5 r947
  · exact w947x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z948 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],88304527626320,(2^16-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r948 := rootStock957 z948 4
theorem w948x1y0 : SafeList z948 4 (r948.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F948 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 88304527626320 4 := by
  apply @rootsBound z948 4 r948
  · exact w948x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z949 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],67553994426286080,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r949 := rootStock957 z949 4
theorem w949x1y0 : SafeList z949 4 (r949.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F949 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 67553994426286080 4 := by
  apply @rootsBound z949 4 r949
  · exact w949x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z950 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],263882790727680,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r950 := rootStock957 z950 4
theorem w950x1y0 : SafeList z950 4 (r950.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F950 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 263882790727680 4 := by
  apply @rootsBound z950 4 r950
  · exact w950x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z951 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],13511005043687472,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r951 := rootStock957 z951 4
theorem w951x1y0 : SafeList z951 4 (r951.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F951 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 13511005043687472 4 := by
  apply @rootsBound z951 4 r951
  · exact w951x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z952 : Chart := ⟨[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],13835269161527279808,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r952 := rootStock957 z952 5
theorem w952x1y0 : SafeList z952 5 (r952.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F952 : Bank.SubRefute [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] 13835269161527279808 5 := by
  apply @rootsBound z952 5 r952
  · exact w952x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A.Pivot
open A
open FrontPlan
def ct : Chart := ⟨[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320],17361641481138401520,(2^247-1),packedGuard 23,packedBInit 12 [(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)],[(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)]⟩
abbrev base := exactRoot ct
abbrev kids := childList ct 11 base
abbrev ends (n : Nat) := List.replicate n Plan.endp
end A.Pivot
namespace A.Pivot
open FrontPlan
abbrev blank : St := ⟨0,0,[]⟩
theorem g {k i : Nat} {l : List St} (n : Nat) (tail : SafeList ct k (l.drop (i+n)))
    (ok : both (eval ct k) (ends n) ((l.drop i).take n) = true := by decide +kernel) : SafeList ct k (l.drop i) := by
  apply group (ends n) _ _
  · simpa [ends] using tail
  · simpa [ends] using ok
theorem fork {n i : Nat} {l : List St} (sub : SafeList ct (n+2) (childList ct (n+2) (l.getD i blank))) (tail : SafeList ct (n+3) (l.drop (i+1)))
    (ng : isGoalW (tgt ct) (l.getD i blank).ws = false := by decide +kernel)
    (eq : ((l.drop i).take 1).map Slice.ss = [Slice.ss (l.getD i blank)] := by decide +kernel) : SafeList ct (n+3) (l.drop i) :=
  one (childSafe sub ng) tail eq
end A.Pivot
namespace A.Pivot
open FrontPlan
def rb : St := ⟨0,((10089764441 * 4503599627370496 + 1769275577148562) * 4503599627370496 + 1286740585883809),[⟨(2570 * 4503599627370496 + 176611750092960),((((549755813887 * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4222125187530751) * 4503599627370496 + 4494803534348288) * 4503599627370496 + 0),((((22740511086 * 4503599627370496 + 372580533634379) * 4503599627370496 + 1981967978650666) * 4503599627370496 + 1610048871241441) * 4503599627370496 + 1457688910779575),((((527015302801 * 4503599627370496 + 4131019093736116) * 4503599627370496 + 2251800328348629) * 4503599627370496 + 2885118511284224) * 4503599627370496 + 0),((((527015302801 * 4503599627370496 + 4131019093736116) * 4503599627370496 + 2263443447817173) * 4503599627370496 + 2885482359461601) * 4503599627370496 + 1457688910779575),(72057598332911616 * 4503599627370496 + 4398063288320),0,(72057598332911616 * 4503599627370496 + 4398063288320)⟩,⟨(3084 * 4503599627370496 + 211934100111552),((((549754765313 * 4503599627370496 + 4503582447534079) * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4503599610593280) * 4503599627370496 + 274877382656),((((350336201269 * 4503599627370496 + 1236308694225297) * 4503599627370496 + 2994121902156428) * 4503599627370496 + 2486103611482964) * 4503599627370496 + 1766540598122778),((((199419232256 * 4503599627370496 + 3267284701294190) * 4503599627370496 + 1509477725214067) * 4503599627370496 + 2017496009801728) * 4503599627370496 + 99709616128),((((199419900468 * 4503599627370496 + 3267295649279598) * 4503599627370496 + 1509477725214067) * 4503599627370496 + 2017496020493140) * 4503599627370496 + 1766465139972378),((4194304 * 4503599627370496 + 67109120) * 4503599627370496 + 0),((268435456 * 4503599627370496 + 0) * 4503599627370496 + 4398046511168),((272629760 * 4503599627370496 + 67109120) * 4503599627370496 + 4398046511168)⟩,⟨(3840 * 4503599627370496 + 263886817259520),((((549755813886 * 4503599627370496 + 32767) * 4503599627370496 + 4503599627369472) * 4503599627370496 + 31) * 4503599627370496 + 4503324749463552),((((438586622905 * 4503599627370496 + 2682203602314781) * 4503599627370496 + 3602256071455536) * 4503599627370496 + 4193957664537497) * 4503599627370496 + 2382860990702044),((((111169190982 * 4503599627370496 + 6626) * 4503599627370496 + 901343555914752) * 4503599627370496 + 6) * 4503599627370496 + 2120683052072960),((((111169190983 * 4503599627370496 + 2682203602295266) * 4503599627370496 + 901343555915568) * 4503599627370496 + 4193957664537478) * 4503599627370496 + 2120902345384412),((4195328 * 4503599627370496 + 0) * 4503599627370496 + 0),((65536 * 4503599627370496 + 68173824) * 4503599627370496 + 281474976710657),((4260864 * 4503599627370496 + 68173824) * 4503599627370496 + 281474976710657)⟩,⟨(3855 * 4503599627370496 + 4042260480),((((549755813887 * 4503599627370496 + 4503599627337728) * 4503599627370496 + 536870911) * 4503599627370496 + 4503599627370464) * 4503599627370496 + 0),((((515900376001 * 4503599627370496 + 3948912133044254) * 4503599627370496 + 264140992512960) * 4503599627370496 + 4230379056675870) * 4503599627370496 + 132199345521120),((((33855437886 * 4503599627370496 + 554687494324224) * 4503599627370496 + 33061951) * 4503599627370496 + 273220570694624) * 4503599627370496 + 0),((((33855437886 * 4503599627370496 + 554687494354974) * 4503599627370496 + 264140521765951) * 4503599627370496 + 273220570694654) * 4503599627370496 + 132199345521120),((65552 * 4503599627370496 + 1125899906842624) * 4503599627370496 + 0),(4611686018427387904 * 4503599627370496 + 0),((66576 * 4503599627370496 + 1125899906842624) * 4503599627370496 + 0)⟩,⟨(3855 * 4503599627370496 + 264913582817280),((((549755813887 * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4503599090499584) * 4503599627370496 + 0) * 4503599627370496 + 0),((((549219990529 * 4503599627370496 + 4494820697472992) * 4503599627370496 + 281200635151359) * 4503599627370496 + 8787519848479) * 4503599627370496 + 4363136749010432),((((535823358 * 4503599627370496 + 8778929897503) * 4503599627370496 + 4222398991695872) * 4503599627370496 + 0) * 4503599627370496 + 0),((((535823358 * 4503599627370496 + 8778929897503) * 4503599627370496 + 4222399528043519) * 4503599627370496 + 8787519848479) * 4503599627370496 + 4363136749010432),18295873486192640,0,18295873486192640⟩]⟩
abbrev rk := childList ct 11 rb
abbrev zeroW : W := ⟨0,0,0,0,0,0,0,0⟩
def mv (s : St) (code : Nat) : St :=
  let i := code % 16
  let j := code / 16 % 16
  let op := code / 256 % 4
  let keep := code / 1024
  let a := s.ws.getD i zeroW
  let b := s.ws.getD j zeroW
  let rest := ((s.ws.zipIdx.filter (fun z => z.2 != i && z.2 != j)).map Prod.fst)
  let rem := (if keep.testBit 0 then [a] else []) ++ (if keep.testBit 1 then [b] else []) ++ rest
  if op == 2 then
    let tt := ct.m ^^^ a.tt
    let w : W := ⟨tt,ct.mask ^^^ a.lo,ct.mask ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
    ⟨tt,s.pz - a.c - (if keep.testBit 0 then a.c else 0),w :: rem⟩
  else
    let comb := fun (x y : Nat) => if op == 0 then x &&& y else x ||| y
    let tt := comb a.tt b.tt
    let lo := comb a.lo b.lo
    let hi := comb a.hi b.hi
    let s1 := lo ^^^ hi
    let na := if op == 0 then a.a ||| b.a else a.a &&& b.a
    let nb := comb a.b b.b
    let c := na ||| nb
    let w : W := ⟨tt,lo,hi,lo &&& s1,s1,na,nb,c⟩
    let p := s.pz + (a.c &&& b.c) - c - (if keep.testBit 0 then a.c else 0) - (if keep.testBit 1 then b.c else 0)
    ⟨tt,p,w :: rem⟩
theorem branch {n : Nat} {s : St} (h : SafeList ct (n+2) ((childList ct (n+2) s).drop 0))
    (ng : isGoalW (tgt ct) s.ws = false := by decide +kernel) : Safe ct (n+3) s := childSafe h ng
end A.Pivot
namespace A.Pivot.R0
open FrontPlan
def s1 := mv rb 3088
def s2 := mv s1 2112
theorem h2 : Safe ct 10 s2 := branch (g 2 (g 1 (g 3 (g 3 done))))
def s3 := mv s1 2368
def s4 := mv s3 512
theorem h4 : Safe ct 9 s4 := branch (g 3 (g 7 (g 11 done)))
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 6 (g 3 (g 3 (one h4 (g 1 done))))))
def s5 := mv s1 3392
theorem h5 : Safe ct 10 s5 := branch (g 5 (g 5 done))
def s6 := mv s1 2384
def s7 := mv s6 2128
theorem h7 : Safe ct 9 s7 := branch (g 4 (g 10 (g 6 done)))
def s8 := mv s6 3152
theorem h8 : Safe ct 9 s8 := branch (g 7 (g 9 (g 6 done)))
def s9 := mv s6 2385
theorem h9 : Safe ct 9 s9 := branch (g 5 (g 8 done))
def s10 := mv s6 512
theorem h10 : Safe ct 9 s10 := branch (g 3 (g 5 (g 4 (g 6 (g 6 (g 5 (g 4 (g 3 done))))))))
def s11 := mv s6 1536
theorem h11 : Safe ct 9 s11 := branch (g 1 (g 3 (g 3 (g 4 (g 4 (g 4 (g 4 done)))))))
theorem h6 : Safe ct 10 s6 := branch (g 1 (g 2 (g 2 (g 1 (one h7 (one h8 (g 1 (g 2 (one h9 (g 1 (one h10 (one h11 done))))))))))))
def s12 := mv s1 3408
def s13 := mv s12 512
theorem h13 : Safe ct 9 s13 := branch (g 5 (g 7 (g 6 done)))
theorem h12 : Safe ct 10 s12 := branch (g 3 (g 5 (one h13 (g 1 done))))
def s14 := mv s1 3393
theorem h14 : Safe ct 10 s14 := branch (g 9 (g 2 done))
def s15 := mv s1 3409
def s16 := mv s15 512
theorem h16 : Safe ct 9 s16 := branch (g 1 (g 5 (g 6 (g 6 done))))
theorem h15 : Safe ct 10 s15 := branch (g 3 (g 6 (one h16 (g 1 done))))
def s17 := mv s1 2098
def s18 := mv s17 2368
theorem h18 : Safe ct 9 s18 := branch (g 6 (g 9 done))
def s19 := mv s17 2386
theorem h19 : Safe ct 9 s19 := branch (g 5 (g 7 done))
theorem h17 : Safe ct 10 s17 := branch (g 1 (g 1 (g 2 (g 2 (one h18 (g 2 (g 1 (g 1 (one h19 (g 2 (g 2 (g 2 done))))))))))))
def s20 := mv s1 3122
theorem h20 : Safe ct 10 s20 := branch (g 2 (g 3 (g 3 (g 5 done))))
def s21 := mv s1 2370
def s22 := mv s21 64
theorem h22 : Safe ct 9 s22 := branch (g 3 (g 6 (g 2 (g 4 done))))
def s23 := mv s21 2386
theorem h23 : Safe ct 9 s23 := branch (g 8 (g 4 done))
theorem h21 : Safe ct 10 s21 := branch (one h22 (g 1 (g 1 (one h23 (g 2 done)))))
def s24 := mv s1 3154
theorem h24 : Safe ct 10 s24 := branch (g 3 (g 3 (g 6 done)))
def s25 := mv s1 3139
theorem h25 : Safe ct 10 s25 := branch (g 5 (g 5 (g 5 (g 3 done))))
def s26 := mv s1 3155
theorem h26 : Safe ct 10 s26 := branch (g 3 (g 3 (g 3 (g 3 (g 6 (g 4 done))))))
def s27 := mv s1 3156
theorem h27 : Safe ct 10 s27 := branch (g 3 (g 6 (g 8 (g 4 done))))
def s28 := mv s1 3412
def s29 := mv s28 512
theorem h29 : Safe ct 9 s29 := branch (g 4 (g 5 (g 6 (g 5 (g 6 (g 5 done))))))
theorem h28 : Safe ct 10 s28 := branch (g 1 (g 3 (g 6 (g 1 (g 1 (one h29 (g 1 done)))))))
def s30 := mv s1 512
theorem h30 : Safe ct 10 s30 := branch (g 2 (g 2 (g 6 done)))
theorem h1 : Safe ct 11 s1 := branch (g 1 (one h2 (one h3 (one h5 (g 1 (one h6 (one h12 (g 1 (one h14 (one h15 (one h17 (one h20 (g 1 (one h21 (one h24 (one h25 (one h26 (one h27 (one h28 (one h30 done))))))))))))))))))))
end A.Pivot.R0
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part0 : FrontPlan.Safe ct 11 (rk.getD 0 blank) := R0.h1
end A.Pivot
namespace A.Pivot.R1
open FrontPlan
def s1 := mv rb 3344
def s2 := mv s1 2096
def s3 := mv s2 2336
theorem h3 : Safe ct 9 s3 := branch (g 1 (g 8 (g 7 done)))
def s4 := mv s2 2368
theorem h4 : Safe ct 9 s4 := branch (g 1 (g 7 (g 8 done)))
theorem h2 : Safe ct 10 s2 := branch (g 2 (one h3 (g 1 (g 2 (one h4 (g 2 (g 2 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 done)))))))))))))))
def s5 := mv s1 2112
theorem h5 : Safe ct 10 s5 := branch (g 6 (g 3 (g 2 (g 5 (g 2 (g 1 (g 2 done)))))))
def s6 := mv s1 2128
def s7 := mv s6 2336
theorem h7 : Safe ct 9 s7 := branch (g 2 (g 8 (g 8 done)))
theorem h6 : Safe ct 10 s6 := branch (g 2 (one h7 (g 1 (g 3 (g 2 (g 2 (g 4 (g 2 (g 1 (g 1 done))))))))))
def s8 := mv s1 3393
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 6 (g 5 (g 2 done))))
def s9 := mv s1 3409
def s10 := mv s9 48
theorem h10 : Safe ct 9 s10 := branch (g 2 (g 8 (g 8 done)))
def s11 := mv s9 512
theorem h11 : Safe ct 9 s11 := branch (g 5 (g 4 (g 5 (g 6 done))))
theorem h9 : Safe ct 10 s9 := branch (one h10 (g 1 (g 2 (g 4 (g 3 (one h11 (g 1 done)))))))
def s12 := mv s1 3139
theorem h12 : Safe ct 10 s12 := branch (g 5 (g 7 (g 4 done)))
def s13 := mv s1 3155
theorem h13 : Safe ct 10 s13 := branch (g 1 (g 5 (g 6 (g 4 done))))
def s14 := mv s1 3156
theorem h14 : Safe ct 10 s14 := branch (g 5 (g 10 (g 2 done)))
def s15 := mv s1 3412
def s16 := mv s15 48
theorem h16 : Safe ct 9 s16 := branch (g 5 (g 9 (g 8 done)))
def s17 := mv s15 512
theorem h17 : Safe ct 9 s17 := branch (g 2 (g 6 (g 6 (g 7 done))))
theorem h15 : Safe ct 10 s15 := branch (one h16 (g 1 (g 3 (g 2 (g 3 (one h17 (g 1 done)))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h6 (one h8 (one h9 (one h12 (one h13 (one h14 (one h15 done)))))))))
end A.Pivot.R1
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part1 : FrontPlan.Safe ct 11 (rk.getD 1 blank) := R1.h1
end A.Pivot
namespace A.Pivot.R2
open FrontPlan
def s1 := mv rb 3104
def s2 := mv s1 2368
theorem h2 : Safe ct 10 s2 := branch (g 7 (g 7 (g 3 done)))
def s3 := mv s1 2384
def s4 := mv s3 512
theorem h4 : Safe ct 9 s4 := branch (g 5 (g 6 (g 8 (g 7 (g 5 done)))))
def s5 := mv s3 1536
theorem h5 : Safe ct 9 s5 := branch (g 2 (g 4 (g 6 (g 5 done))))
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 2 (g 2 (g 3 (g 3 (g 2 (one h4 (one h5 done))))))))
def s6 := mv s1 3409
theorem h6 : Safe ct 10 s6 := branch (g 6 (g 2 (g 1 done)))
def s7 := mv s1 3139
theorem h7 : Safe ct 10 s7 := branch (g 1 (g 8 (g 6 done)))
def s8 := mv s1 3155
theorem h8 : Safe ct 10 s8 := branch (g 5 (g 6 (g 7 done)))
def s9 := mv s1 3156
theorem h9 : Safe ct 10 s9 := branch (g 2 (g 10 (g 8 done)))
def s10 := mv s1 3412
theorem h10 : Safe ct 10 s10 := branch (g 2 (g 5 (g 3 done)))
theorem h1 : Safe ct 11 s1 := branch (g 1 (g 1 (group [(.cut 4665800408420073664),Plan.endp] (one h2 (g 2 (one h3 (g 1 (group [(.cut 4665800408420073664),Plan.endp] (one h6 (one h7 (g 1 (one h8 (g 1 (one h9 (one h10 (g 1 done))))))))))))))))
end A.Pivot.R2
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part2 : FrontPlan.Safe ct 11 (rk.getD 2 blank) := R2.h1
end A.Pivot
namespace A.Pivot.R3
open FrontPlan
def s1 := mv rb 3120
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 1 (g 1 (g 1 (g 2 (g 1 (g 2 (g 4 done)))))))
def s3 := mv s1 2352
def s4 := mv s3 2112
theorem h4 : Safe ct 9 s4 := branch (g 8 (g 9 done))
theorem h3 : Safe ct 10 s3 := branch (g 1 (one h4 (g 1 (g 3 (g 3 done)))))
def s5 := mv s1 3376
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 1 (g 2 (g 7 done))))
def s6 := mv s1 320
theorem h6 : Safe ct 10 s6 := branch (g 2 (g 2 (g 2 done)))
def s7 := mv s1 1344
theorem h7 : Safe ct 10 s7 := branch (g 1 (g 4 done))
def s8 := mv s1 2128
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 5 (g 5 done)))
def s9 := mv s1 2384
def s10 := mv s9 2112
theorem h10 : Safe ct 9 s10 := branch (g 1 (g 6 (g 6 (g 6 (g 6 done)))))
def s11 := mv s9 3136
theorem h11 : Safe ct 9 s11 := branch (g 3 (g 5 (g 6 (g 6 done))))
def s12 := mv s9 2128
theorem h12 : Safe ct 9 s12 := branch (g 3 (g 9 (g 10 done)))
def s13 := mv s9 512
theorem h13 : Safe ct 9 s13 := branch (g 2 (g 4 (g 4 (g 4 (g 6 (g 8 (g 4 (g 3 (g 4 done)))))))))
def s14 := mv s9 1536
theorem h14 : Safe ct 9 s14 := branch (g 2 (g 4 (g 3 (g 4 (g 5 (g 4 done))))))
theorem h9 : Safe ct 10 s9 := branch (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (one h10 (one h11 (g 2 (one h12 (g 1 (g 2 (g 2 (one h13 (one h14 done)))))))))))))))
def s15 := mv s1 3408
def s16 := mv s15 512
theorem h16 : Safe ct 9 s16 := branch (g 4 (g 5 (g 6 (g 5 done))))
theorem h15 : Safe ct 10 s15 := branch (g 1 (g 5 (g 1 (g 1 (g 4 (one h16 (g 1 done)))))))
def s17 := mv s1 2337
theorem h17 : Safe ct 10 s17 := branch (g 8 (g 4 done))
def s18 := mv s1 3361
theorem h18 : Safe ct 10 s18 := branch (g 1 (g 5 (g 4 done)))
def s19 := mv s1 3377
theorem h19 : Safe ct 10 s19 := branch (g 1 (g 1 (g 1 (g 4 (g 5 done)))))
def s20 := mv s1 2385
def s21 := mv s20 512
theorem h21 : Safe ct 9 s21 := branch (g 4 (g 5 (g 6 (g 8 (g 6 (g 3 (g 4 done)))))))
def s22 := mv s20 1536
theorem h22 : Safe ct 9 s22 := branch (g 3 (g 3 (g 3 (g 4 (g 4 (g 4 (g 3 done)))))))
theorem h20 : Safe ct 10 s20 := branch (g 2 (g 2 (g 2 (g 2 (one h21 (one h22 done))))))
def s23 := mv s1 3409
def s24 := mv s23 512
theorem h24 : Safe ct 9 s24 := branch (g 1 (g 4 (g 5 (g 6 (g 5 done)))))
theorem h23 : Safe ct 10 s23 := branch (g 3 (g 3 (g 3 (one h24 (g 1 done)))))
def s25 := mv s1 3122
theorem h25 : Safe ct 10 s25 := branch (g 2 (g 6 (g 3 (g 5 (g 5 (g 3 (g 2 (g 3 done))))))))
def s26 := mv s1 3378
def s27 := mv s26 80
theorem h27 : Safe ct 9 s27 := branch (g 3 (g 3 (g 6 (g 4 done))))
def s28 := mv s26 2128
theorem h28 : Safe ct 9 s28 := branch (g 8 (g 7 done))
theorem h26 : Safe ct 10 s26 := branch (one h27 (one h28 (g 1 (g 3 done))))
def s29 := mv s1 2114
theorem h29 : Safe ct 10 s29 := branch (g 1 (g 5 (g 5 (g 2 (g 2 (g 1 (g 1 done)))))))
def s30 := mv s1 3138
theorem h30 : Safe ct 10 s30 := branch (g 3 (g 3 (g 4 (g 3 (g 6 (g 3 (g 2 (g 3 done))))))))
def s31 := mv s1 3154
theorem h31 : Safe ct 10 s31 := branch (g 3 (g 5 (g 3 (g 6 (g 6 (g 2 (g 4 (g 2 done))))))))
def s32 := mv s1 3410
def s33 := mv s32 2128
theorem h33 : Safe ct 9 s33 := branch (g 6 (g 6 (g 8 (g 6 done))))
def s34 := mv s32 512
theorem h34 : Safe ct 9 s34 := branch (g 3 (g 4 (g 6 (g 7 (g 6 (g 5 done))))))
theorem h32 : Safe ct 10 s32 := branch (g 4 (one h33 (g 3 (g 2 (one h34 (g 1 done))))))
def s35 := mv s1 3139
def s36 := mv s35 304
theorem h36 : Safe ct 9 s36 := branch (g 2 (g 8 (g 7 (g 5 done))))
def s37 := mv s35 2352
theorem h37 : Safe ct 9 s37 := branch (g 1 (g 7 (g 7 done)))
def s38 := mv s35 2384
theorem h38 : Safe ct 9 s38 := branch (g 1 (g 5 (g 8 done)))
def s39 := mv s35 82
theorem h39 : Safe ct 9 s39 := branch (g 4 (g 5 (g 7 (g 5 done))))
def s40 := mv s35 2130
theorem h40 : Safe ct 9 s40 := branch (g 5 (g 8 (g 8 done)))
def s41 := mv s35 2403
theorem h41 : Safe ct 9 s41 := branch (g 4 (g 4 (g 5 (g 5 done))))
def s42 := mv s35 512
theorem h42 : Safe ct 9 s42 := branch (g 1 (g 10 (g 8 (g 8 done))))
theorem h35 : Safe ct 10 s35 := branch (g 2 (one h36 (g 1 (one h37 (g 1 (g 1 (g 1 (g 1 (g 3 (one h38 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 2 (one h39 (one h40 (one h41 (g 2 (g 3 (g 3 (one h42 (g 1 done)))))))))))))))))))))))))
def s43 := mv s1 3155
def s44 := mv s43 304
theorem h44 : Safe ct 9 s44 := branch (g 2 (g 7 (g 8 (g 6 done))))
theorem h43 : Safe ct 10 s43 := branch (g 2 (one h44 (g 1 (g 2 (g 1 (g 2 (g 2 (g 2 (g 2 (g 6 (g 6 (g 4 (g 1 (g 1 done))))))))))))))
def s45 := mv s1 3411
theorem h45 : Safe ct 10 s45 := branch (g 1 (g 1 (g 2 done)))
def s46 := mv s1 3156
def s47 := mv s46 304
theorem h47 : Safe ct 9 s47 := branch (g 4 (g 9 (g 9 done)))
theorem h46 : Safe ct 10 s46 := branch (g 2 (one h47 (g 2 (g 3 (g 4 (g 4 (g 5 (g 8 (g 1 (g 1 done))))))))))
def s48 := mv s1 512
theorem h48 : Safe ct 10 s48 := branch (g 2 (g 2 (g 1 (g 1 (g 1 (g 2 (g 3 (g 1 (g 2 done)))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h5 (g 1 (one h6 (one h7 (one h8 (one h9 (one h15 (g 1 (one h17 (one h18 (one h19 (one h20 (one h23 (one h25 (one h26 (one h29 (one h30 (one h31 (one h32 (one h35 (one h43 (one h45 (one h46 (one h48 done))))))))))))))))))))))))))
end A.Pivot.R3
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part3 : FrontPlan.Safe ct 11 (rk.getD 3 blank) := R3.h1
end A.Pivot
namespace A.Pivot.R4
open FrontPlan
def s1 := mv rb 3376
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 1 (g 4 (g 7 (g 1 (g 5 (g 4 (g 3 done)))))))
def s3 := mv s1 3120
theorem h3 : Safe ct 10 s3 := branch (g 7 (g 6 (g 8 done)))
def s4 := mv s1 2352
def s5 := mv s4 64
theorem h5 : Safe ct 9 s5 := branch (g 3 (g 8 done))
theorem h4 : Safe ct 10 s4 := branch (one h5 (g 1 (g 1 (g 2 done))))
def s6 := mv s1 3376
theorem h6 : Safe ct 10 s6 := branch (g 1 (g 4 done))
def s7 := mv s1 2112
theorem h7 : Safe ct 10 s7 := branch (g 3 (g 4 (g 6 (g 2 (g 3 (g 4 (g 2 done)))))))
def s8 := mv s1 3136
theorem h8 : Safe ct 10 s8 := branch (g 9 (g 7 done))
def s9 := mv s1 2128
def s10 := mv s9 512
theorem h10 : Safe ct 9 s10 := branch (g 3 (g 9 (g 12 done)))
theorem h9 : Safe ct 10 s9 := branch (g 2 (g 3 (g 6 (g 5 (g 5 (one h10 (g 1 done)))))))
def s11 := mv s1 3152
theorem h11 : Safe ct 10 s11 := branch (g 4 (g 9 (g 8 done)))
def s12 := mv s1 2384
def s13 := mv s12 2112
theorem h13 : Safe ct 9 s13 := branch (g 5 (g 11 (g 9 done)))
def s14 := mv s12 512
theorem h14 : Safe ct 9 s14 := branch (g 3 (g 7 (g 8 (g 7 (g 6 done)))))
theorem h12 : Safe ct 10 s12 := branch (one h13 (g 1 (g 4 (one h14 (g 1 done)))))
def s15 := mv s1 3408
theorem h15 : Safe ct 10 s15 := branch (g 2 (g 3 done))
def s16 := mv s1 3409
def s17 := mv s16 2128
theorem h17 : Safe ct 9 s17 := branch (g 1 (g 6 (g 7 (g 7 done))))
def s18 := mv s16 512
theorem h18 : Safe ct 9 s18 := branch (g 4 (g 3 (g 4 (g 3 (g 3 (g 4 (g 4 (g 3 (g 2 (g 3 done))))))))))
def s19 := mv s16 1536
theorem h19 : Safe ct 9 s19 := branch (g 3 (g 3 (g 3 done)))
theorem h16 : Safe ct 10 s16 := branch (g 2 (g 3 (g 4 (g 5 (one h17 (g 3 (g 2 (g 4 (one h18 (one h19 done))))))))))
def s20 := mv s1 3378
theorem h20 : Safe ct 10 s20 := branch (g 5 (g 4 done))
def s21 := mv s1 3410
theorem h21 : Safe ct 10 s21 := branch (g 1 (g 7 (g 4 (g 3 (g 2 done)))))
def s22 := mv s1 3411
theorem h22 : Safe ct 10 s22 := branch (g 1 (g 3 (g 2 (g 3 done))))
def s23 := mv s1 512
def s24 := mv s23 2320
theorem h24 : Safe ct 9 s24 := branch (g 2 (g 6 (g 7 (g 8 done))))
def s25 := mv s23 2096
theorem h25 : Safe ct 9 s25 := branch (g 6 (g 9 (g 8 done)))
def s26 := mv s23 2112
theorem h26 : Safe ct 9 s26 := branch (g 3 (g 8 (g 9 (g 7 done))))
def s27 := mv s23 2128
theorem h27 : Safe ct 9 s27 := branch (g 2 (g 8 (g 10 (g 6 done))))
def s28 := mv s23 3155
theorem h28 : Safe ct 9 s28 := branch (g 4 (g 6 (g 7 done)))
def s29 := mv s23 563
theorem h29 : Safe ct 9 s29 := branch (g 5 (g 6 (g 9 (g 9 done))))
def s30 := mv s23 580
theorem h30 : Safe ct 9 s30 := branch (g 5 (g 11 (g 9 done)))
theorem h23 : Safe ct 10 s23 := branch (g 1 (one h24 (g 1 (g 3 (one h25 (g 3 (one h26 (g 1 (one h27 (g 1 (g 1 (g 4 (g 5 (g 2 (g 5 (one h28 (g 3 (g 3 (g 2 (one h29 (g 1 (one h30 done))))))))))))))))))))))
def s31 := mv s1 1536
theorem h31 : Safe ct 10 s31 := branch (g 1 (g 2 (g 4 (g 3 (g 6 (g 6 (g 3 (g 2 done))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h6 (one h7 (one h8 (one h9 (one h11 (one h12 (one h15 (one h16 (one h20 (one h21 (one h22 (one h23 (one h31 done))))))))))))))))
end A.Pivot.R4
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part4 : FrontPlan.Safe ct 11 (rk.getD 4 blank) := R4.h1
end A.Pivot
namespace A.Pivot.R5
open FrontPlan
def s1 := mv rb 3136
def s2 := mv s1 2352
def s3 := mv s2 2112
theorem h3 : Safe ct 9 s3 := branch (g 7 (g 7 done))
theorem h2 : Safe ct 10 s2 := branch (g 1 (one h3 (g 1 (g 2 (g 4 done)))))
def s4 := mv s1 2128
theorem h4 : Safe ct 10 s4 := branch (g 4 (g 4 done))
def s5 := mv s1 2384
def s6 := mv s5 512
theorem h6 : Safe ct 9 s6 := branch (g 7 (g 10 (g 9 done)))
theorem h5 : Safe ct 10 s5 := branch (g 1 (g 4 (g 4 (g 5 (g 3 (one h6 (g 1 done)))))))
def s7 := mv s1 1313
theorem h7 : Safe ct 10 s7 := branch (g 4 (g 1 (g 1 done)))
def s8 := mv s1 2337
def s9 := mv s8 512
theorem h9 : Safe ct 9 s9 := branch (g 4 (g 4 (g 10 (g 9 (g 4 done)))))
def s10 := mv s8 1536
theorem h10 : Safe ct 9 s10 := branch (g 2 (g 4 (g 5 (g 7 (g 5 done)))))
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 6 (one h9 (one h10 done))))
def s11 := mv s1 3361
def s12 := mv s11 512
theorem h12 : Safe ct 9 s12 := branch (g 4 (g 5 (g 8 (g 6 done))))
theorem h11 : Safe ct 10 s11 := branch (g 1 (g 3 (g 6 (one h12 (g 1 done)))))
def s13 := mv s1 3122
theorem h13 : Safe ct 10 s13 := branch (g 4 (g 6 done))
def s14 := mv s1 3138
theorem h14 : Safe ct 10 s14 := branch (g 4 (g 6 done))
def s15 := mv s1 3410
def s16 := mv s15 512
theorem h16 : Safe ct 9 s16 := branch (g 1 (g 5 (g 7 (g 7 (g 6 done)))))
theorem h15 : Safe ct 10 s15 := branch (g 1 (g 2 (g 1 (g 4 (one h16 (g 1 done))))))
def s17 := mv s1 3139
def s18 := mv s17 304
theorem h18 : Safe ct 9 s18 := branch (g 8 (g 7 done))
def s19 := mv s17 2403
theorem h19 : Safe ct 9 s19 := branch (g 4 (g 7 (g 8 done)))
theorem h17 : Safe ct 10 s17 := branch (g 2 (one h18 (g 1 (g 4 (g 4 (g 1 (g 2 (g 3 (g 2 (one h19 (g 2 (g 4 (g 1 (g 1 done))))))))))))))
def s20 := mv s1 3155
theorem h20 : Safe ct 10 s20 := branch (g 3 (g 8 (g 8 done)))
def s21 := mv s1 3411
theorem h21 : Safe ct 10 s21 := branch (g 3 (g 3 done))
def s22 := mv s1 3156
theorem h22 : Safe ct 10 s22 := branch (g 3 (g 4 (g 6 (g 8 done))))
def s23 := mv s1 512
theorem h23 : Safe ct 10 s23 := branch (g 2 (g 3 (g 4 done)))
theorem h1 : Safe ct 11 s1 := branch (g 1 (one h2 (g 2 (one h4 (one h5 (g 1 (one h7 (one h8 (one h11 (group [(.cut 4629771064331788512)] (g 1 (one h13 (group [(.cut 5787213828932550848)] (one h14 (g 1 (one h15 (one h17 (one h20 (one h21 (one h22 (one h23 done)))))))))))))))))))))
end A.Pivot.R5
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part5 : FrontPlan.Safe ct 11 (rk.getD 5 blank) := R5.h1
end A.Pivot
namespace A.Pivot.R6
open FrontPlan
def s1 := mv rb 3392
def s2 := mv s1 2096
def s3 := mv s2 2336
theorem h3 : Safe ct 9 s3 := branch (g 7 (g 8 (g 5 done)))
def s4 := mv s2 2352
theorem h4 : Safe ct 9 s4 := branch (g 4 (g 5 (g 5 (g 3 done))))
def s5 := mv s2 2128
theorem h5 : Safe ct 9 s5 := branch (g 2 (g 8 (g 9 done)))
def s6 := mv s2 2384
theorem h6 : Safe ct 9 s6 := branch (g 4 (g 7 (g 6 done)))
def s7 := mv s2 3410
theorem h7 : Safe ct 9 s7 := branch (g 3 (g 7 (g 7 done)))
def s8 := mv s2 512
theorem h8 : Safe ct 9 s8 := branch (g 6 (g 6 (g 9 (g 7 done))))
theorem h2 : Safe ct 10 s2 := branch (g 2 (one h3 (g 1 (g 2 (one h4 (g 1 (g 1 (g 1 (one h5 (g 1 (one h6 (g 1 (g 2 (g 1 (g 1 (one h7 (g 1 (g 1 (g 1 (g 1 (one h8 (g 1 done))))))))))))))))))))))
def s9 := mv s1 3120
def s10 := mv s9 2400
theorem h10 : Safe ct 9 s10 := branch (g 4 (g 8 (g 7 done)))
def s11 := mv s9 2145
theorem h11 : Safe ct 9 s11 := branch (g 3 (g 6 (g 6 (g 6 (g 5 done)))))
def s12 := mv s9 512
theorem h12 : Safe ct 9 s12 := branch (g 1 (g 3 (g 5 (g 5 (g 6 (g 6 done))))))
theorem h9 : Safe ct 10 s9 := branch (g 3 (g 2 (g 2 (g 2 (g 3 (one h10 (g 3 (g 2 (one h11 (g 1 (g 4 (g 3 (g 3 (one h12 (g 1 done)))))))))))))))
def s13 := mv s1 2352
def s14 := mv s13 2112
theorem h14 : Safe ct 9 s14 := branch (g 8 (g 8 done))
theorem h13 : Safe ct 10 s13 := branch (one h14 (g 2 done))
def s15 := mv s1 3376
def s16 := mv s15 2128
theorem h16 : Safe ct 9 s16 := branch (g 1 (g 7 (g 6 done)))
theorem h15 : Safe ct 10 s15 := branch (one h16 (g 1 (g 3 done)))
def s17 := mv s1 2112
def s18 := mv s17 2336
theorem h18 : Safe ct 9 s18 := branch (g 3 (g 10 (g 7 done)))
def s19 := mv s17 2352
theorem h19 : Safe ct 9 s19 := branch (g 1 (g 9 (g 7 done)))
def s20 := mv s17 512
theorem h20 : Safe ct 9 s20 := branch (g 1 (g 8 (g 8 (g 11 (g 7 done)))))
def s21 := mv s17 1536
theorem h21 : Safe ct 9 s21 := branch (g 5 (g 7 (g 8 done)))
theorem h17 : Safe ct 10 s17 := branch (g 2 (one h18 (g 3 (one h19 (g 1 (g 1 (g 3 (g 1 (g 1 (g 1 (g 1 (g 2 (g 2 (g 2 (one h20 (one h21 done))))))))))))))))
def s22 := mv s1 3136
def s23 := mv s22 2400
theorem h23 : Safe ct 9 s23 := branch (g 4 (g 8 (g 7 done)))
def s24 := mv s22 2145
theorem h24 : Safe ct 9 s24 := branch (g 2 (g 6 (g 6 (g 6 done))))
def s25 := mv s22 512
theorem h25 : Safe ct 9 s25 := branch (g 1 (g 3 (g 4 (g 4 (g 5 (g 5 done))))))
theorem h22 : Safe ct 10 s22 := branch (g 3 (g 3 (g 4 (g 4 (one h23 (g 3 (one h24 (g 3 (g 5 (one h25 (g 1 done)))))))))))
def s26 := mv s1 2128
def s27 := mv s26 2352
theorem h27 : Safe ct 9 s27 := branch (g 7 (g 7 (g 6 done)))
def s28 := mv s26 512
theorem h28 : Safe ct 9 s28 := branch (g 2 (g 5 (g 4 (g 5 (g 9 (g 6 done))))))
theorem h26 : Safe ct 10 s26 := branch (g 1 (g 2 (g 3 (one h27 (g 1 (g 1 (g 2 (g 2 (g 4 (g 2 (g 1 (g 1 (g 1 (g 2 (one h28 (g 1 done))))))))))))))))
def s29 := mv s1 3152
def s30 := mv s29 512
theorem h30 : Safe ct 9 s30 := branch (g 1 (g 4 (g 4 (g 4 (g 3 (g 5 (g 6 (g 5 done))))))))
theorem h29 : Safe ct 10 s29 := branch (g 1 (g 1 (g 2 (g 3 (g 2 (g 2 (g 2 (g 4 (g 2 (g 5 (g 4 (g 3 (one h30 (g 1 done))))))))))))))
def s31 := mv s1 2384
def s32 := mv s31 2112
theorem h32 : Safe ct 9 s32 := branch (g 2 (g 8 (g 9 (g 6 done))))
def s33 := mv s31 2128
theorem h33 : Safe ct 9 s33 := branch (g 5 (g 9 (g 10 done)))
def s34 := mv s31 512
theorem h34 : Safe ct 9 s34 := branch (g 4 (g 5 (g 5 (g 5 (g 8 (g 8 (g 4 (g 4 done))))))))
def s35 := mv s31 1536
theorem h35 : Safe ct 9 s35 := branch (g 3 (g 6 (g 7 (g 5 done))))
theorem h31 : Safe ct 10 s31 := branch (one h32 (g 1 (g 2 (one h33 (g 1 (one h34 (one h35 done)))))))
def s36 := mv s1 3408
def s37 := mv s36 2128
theorem h37 : Safe ct 9 s37 := branch (g 4 (g 6 (g 7 (g 5 done))))
def s38 := mv s36 2144
theorem h38 : Safe ct 9 s38 := branch (g 4 (g 5 (g 5 (g 6 done))))
def s39 := mv s36 512
theorem h39 : Safe ct 9 s39 := branch (g 3 (g 3 (g 3 (g 3 (g 3 (g 4 (g 4 (g 4 (g 2 (g 2 done))))))))))
theorem h36 : Safe ct 10 s36 := branch (one h37 (g 3 (one h38 (g 1 (one h39 (g 1 done))))))
def s40 := mv s1 3378
def s41 := mv s40 48
theorem h41 : Safe ct 9 s41 := branch (g 6 (g 7 done))
def s42 := mv s40 2144
theorem h42 : Safe ct 9 s42 := branch (g 3 (g 6 (g 6 (g 7 done))))
theorem h40 : Safe ct 10 s40 := branch (one h41 (g 1 (g 1 (g 1 (g 1 (one h42 (g 1 (g 3 done))))))))
def s43 := mv s1 3410
def s44 := mv s43 48
theorem h44 : Safe ct 9 s44 := branch (g 3 (g 6 (g 7 (g 4 done))))
def s45 := mv s43 2128
theorem h45 : Safe ct 9 s45 := branch (g 2 (g 4 (g 4 (g 5 (g 7 (g 4 done))))))
def s46 := mv s43 2144
theorem h46 : Safe ct 9 s46 := branch (g 3 (g 6 (g 6 (g 6 done))))
def s47 := mv s43 512
theorem h47 : Safe ct 9 s47 := branch (g 2 (g 3 (g 3 (g 4 (g 4 (g 4 (g 4 (g 4 (g 4 (g 2 (g 3 done)))))))))))
theorem h43 : Safe ct 10 s43 := branch (one h44 (g 1 (g 1 (g 2 (g 2 (g 2 (g 1 (g 1 (g 3 (one h45 (g 1 (g 2 (one h46 (g 3 (one h47 (g 1 done))))))))))))))))
def s48 := mv s1 512
def s49 := mv s48 1296
theorem h49 : Safe ct 9 s49 := branch (g 6 (g 6 (g 8 (g 7 done))))
def s50 := mv s48 2320
theorem h50 : Safe ct 9 s50 := branch (g 5 (g 5 (g 7 (g 5 (g 6 done)))))
def s51 := mv s48 3344
theorem h51 : Safe ct 9 s51 := branch (g 1 (g 3 (g 3 (g 3 (g 4 (g 4 done))))))
def s52 := mv s48 1312
theorem h52 : Safe ct 9 s52 := branch (g 1 (g 7 (g 5 done)))
def s53 := mv s48 2336
theorem h53 : Safe ct 9 s53 := branch (g 5 (g 4 (g 4 (g 6 (g 2 done)))))
def s54 := mv s48 3360
theorem h54 : Safe ct 9 s54 := branch (g 3 (g 3 (g 4 (g 5 done))))
def s55 := mv s48 2096
theorem h55 : Safe ct 9 s55 := branch (g 3 (g 5 (g 4 (g 6 (g 7 (g 5 (g 4 (g 3 done))))))))
def s56 := mv s48 3120
theorem h56 : Safe ct 9 s56 := branch (g 1 (g 2 (g 3 (g 3 (g 2 (g 3 (g 4 (g 3 (g 3 (g 3 (g 3 done)))))))))))
def s57 := mv s48 2112
theorem h57 : Safe ct 9 s57 := branch (g 1 (g 4 (g 5 (g 3 (g 4 (g 8 (g 6 (g 4 (g 3 done)))))))))
def s58 := mv s48 3136
theorem h58 : Safe ct 9 s58 := branch (g 1 (g 2 (g 3 (g 3 (g 4 (g 4 (g 4 (g 4 (g 3 done)))))))))
def s59 := mv s48 2128
theorem h59 : Safe ct 9 s59 := branch (g 6 (g 5 (g 6 (g 10 (g 6 (g 4 (g 4 done)))))))
def s60 := mv s48 3152
theorem h60 : Safe ct 9 s60 := branch (g 2 (g 3 (g 3 (g 4 (g 4 (g 5 (g 4 (g 4 done))))))))
def s61 := mv s48 2384
theorem h61 : Safe ct 9 s61 := branch (g 1 (g 5 (g 4 (g 5 (g 7 (g 3 done))))))
def s62 := mv s48 3408
theorem h62 : Safe ct 9 s62 := branch (g 4 (g 4 (g 4 (g 4 done))))
def s63 := mv s48 2081
theorem h63 : Safe ct 9 s63 := branch (g 3 (g 8 (g 11 done)))
def s64 := mv s48 3105
theorem h64 : Safe ct 9 s64 := branch (g 1 (g 5 (g 10 done)))
def s65 := mv s48 2129
theorem h65 : Safe ct 9 s65 := branch (g 6 (g 7 (g 6 (g 7 done))))
def s66 := mv s48 3409
theorem h66 : Safe ct 9 s66 := branch (g 3 (g 5 (g 5 (g 4 done))))
def s67 := mv s48 3122
theorem h67 : Safe ct 9 s67 := branch (g 2 (g 6 (g 8 done)))
def s68 := mv s48 3138
theorem h68 : Safe ct 9 s68 := branch (g 3 (g 6 (g 7 done)))
def s69 := mv s48 3154
theorem h69 : Safe ct 9 s69 := branch (g 1 (g 5 (g 6 (g 8 done))))
def s70 := mv s48 3410
theorem h70 : Safe ct 9 s70 := branch (g 1 (g 3 (g 5 (g 5 done))))
def s71 := mv s48 3139
theorem h71 : Safe ct 9 s71 := branch (g 2 (g 3 (g 5 (g 4 (g 5 (g 3 done))))))
def s72 := mv s48 3155
theorem h72 : Safe ct 9 s72 := branch (g 4 (g 5 (g 5 (g 5 done))))
def s73 := mv s48 3411
theorem h73 : Safe ct 9 s73 := branch (g 1 (g 4 (g 6 done)))
def s74 := mv s48 3156
theorem h74 : Safe ct 9 s74 := branch (g 1 (g 3 (g 5 (g 5 (g 5 done)))))
def s75 := mv s48 512
theorem h75 : Safe ct 9 s75 := branch (g 5 (g 6 (g 3 done)))
def s76 := mv s48 529
theorem h76 : Safe ct 9 s76 := branch (g 4 (g 4 (g 5 (g 6 (g 6 done)))))
def s77 := mv s48 546
theorem h77 : Safe ct 9 s77 := branch (g 1 (g 5 (g 5 (g 5 (g 6 (g 6 (g 5 (g 4 done))))))))
def s78 := mv s48 1570
theorem h78 : Safe ct 9 s78 := branch (g 1 (g 3 (g 3 (g 3 (g 5 (g 4 (g 3 (g 3 (g 4 done)))))))))
def s79 := mv s48 563
theorem h79 : Safe ct 9 s79 := branch (g 3 (g 5 (g 4 (g 6 (g 6 (g 6 done))))))
def s80 := mv s48 1587
theorem h80 : Safe ct 9 s80 := branch (g 5 (g 6 (g 7 done)))
def s81 := mv s48 580
theorem h81 : Safe ct 9 s81 := branch (g 5 (g 7 (g 7 (g 7 (g 5 done)))))
def s82 := mv s48 597
theorem h82 : Safe ct 9 s82 := branch (g 1 (g 3 (g 4 (g 5 (g 4 (g 7 (g 7 (g 5 (g 4 done)))))))))
def s83 := mv s48 1621
theorem h83 : Safe ct 9 s83 := branch (g 2 (g 2 (g 2 (g 2 (g 2 (g 2 (g 2 (g 2 (g 3 (g 3 (g 3 (g 3 (g 3 (g 3 (g 2 (g 2 done))))))))))))))))
theorem h48 : Safe ct 10 s48 := branch (one h49 (one h50 (one h51 (one h52 (one h53 (one h54 (one h55 (one h56 (g 1 (g 1 (one h57 (one h58 (one h59 (one h60 (one h61 (one h62 (g 1 (one h63 (one h64 (g 1 (g 1 (g 1 (g 1 (one h65 (g 1 (one h66 (one h67 (g 1 (one h68 (one h69 (one h70 (one h71 (one h72 (one h73 (one h74 (one h75 (g 1 (one h76 (g 1 (one h77 (one h78 (one h79 (one h80 (one h81 (one h82 (one h83 done))))))))))))))))))))))))))))))))))))))))))))))
def s84 := mv s1 1536
def s85 := mv s84 288
theorem h85 : Safe ct 9 s85 := branch (g 2 (g 5 (g 6 (g 9 (g 7 done)))))
def s86 := mv s84 1312
theorem h86 : Safe ct 9 s86 := branch (g 1 (g 3 (g 3 (g 5 (g 5 done)))))
def s87 := mv s84 2336
theorem h87 : Safe ct 9 s87 := branch (g 1 (g 4 (g 3 (g 4 (g 4 done)))))
def s88 := mv s84 304
theorem h88 : Safe ct 9 s88 := branch (g 5 (g 6 (g 6 done)))
def s89 := mv s84 2352
theorem h89 : Safe ct 9 s89 := branch (g 2 (g 4 (g 4 (g 5 done))))
def s90 := mv s84 2112
theorem h90 : Safe ct 9 s90 := branch (g 1 (g 3 (g 3 (g 3 (g 3 (g 3 (g 4 (g 4 (g 3 (g 3 done))))))))))
def s91 := mv s84 2128
theorem h91 : Safe ct 9 s91 := branch (g 1 (g 3 (g 3 (g 3 (g 3 (g 3 (g 3 (g 4 (g 4 (g 3 done))))))))))
def s92 := mv s84 2144
theorem h92 : Safe ct 9 s92 := branch (g 2 (g 3 (g 3 (g 3 (g 3 (g 4 (g 4 (g 4 (g 3 (g 2 done))))))))))
def s93 := mv s84 2400
theorem h93 : Safe ct 9 s93 := branch (g 1 (g 3 (g 5 (g 5 (g 6 done)))))
def s94 := mv s84 2113
theorem h94 : Safe ct 9 s94 := branch (g 1 (g 4 (g 4 (g 5 (g 4 done)))))
def s95 := mv s84 2129
theorem h95 : Safe ct 9 s95 := branch (g 2 (g 5 (g 4 (g 5 done))))
def s96 := mv s84 2145
theorem h96 : Safe ct 9 s96 := branch (g 1 (g 3 (g 4 (g 4 (g 6 (g 4 done))))))
def s97 := mv s84 2401
theorem h97 : Safe ct 9 s97 := branch (g 1 (g 2 (g 4 done)))
def s98 := mv s84 2146
theorem h98 : Safe ct 9 s98 := branch (g 2 (g 4 (g 4 (g 3 (g 4 done)))))
def s99 := mv s84 546
theorem h99 : Safe ct 9 s99 := branch (g 2 (g 4 (g 5 (g 5 done))))
def s100 := mv s84 563
theorem h100 : Safe ct 9 s100 := branch (g 1 (g 3 (g 4 (g 4 (g 4 (g 5 done))))))
def s101 := mv s84 580
theorem h101 : Safe ct 9 s101 := branch (g 1 (g 5 (g 5 (g 6 done))))
def s102 := mv s84 597
theorem h102 : Safe ct 9 s102 := branch (g 5 (g 6 (g 6 done)))
def s103 := mv s84 614
theorem h103 : Safe ct 9 s103 := branch (g 2 (g 4 (g 5 (g 5 (g 5 done)))))
def s104 := mv s84 1638
theorem h104 : Safe ct 9 s104 := branch (g 1 (g 2 (g 2 (g 3 (g 3 done)))))
theorem h84 : Safe ct 10 s84 := branch (one h85 (one h86 (one h87 (g 1 (one h88 (g 1 (one h89 (g 1 (one h90 (g 1 (g 2 (one h91 (g 1 (one h92 (g 1 (one h93 (g 1 (one h94 (g 1 (g 2 (one h95 (g 1 (one h96 (g 1 (one h97 (g 2 (g 1 (g 1 (g 3 (one h98 (g 2 (g 3 (g 2 (g 1 (g 2 (g 1 (one h99 (g 1 (one h100 (g 1 (one h101 (g 1 (one h102 (one h103 (one h104 done)))))))))))))))))))))))))))))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h9 (one h13 (one h15 (one h17 (one h22 (one h26 (one h29 (one h31 (one h36 (one h40 (one h43 (one h48 (one h84 done))))))))))))))
end A.Pivot.R6
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part6 : FrontPlan.Safe ct 11 (rk.getD 6 blank) := R6.h1
end A.Pivot
namespace A.Pivot.R7
open FrontPlan
def s1 := mv rb 3105
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 5 (g 6 done))
def s3 := mv s1 3120
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 3 (g 6 done)))
def s4 := mv s1 2352
def s5 := mv s4 1056
theorem h5 : Safe ct 9 s5 := branch (g 3 (g 6 (g 7 done)))
def s6 := mv s4 3136
theorem h6 : Safe ct 9 s6 := branch (g 5 (g 5 (g 5 done)))
def s7 := mv s4 2384
theorem h7 : Safe ct 9 s7 := branch (g 7 (g 4 done))
def s8 := mv s4 3409
theorem h8 : Safe ct 9 s8 := branch (g 2 (g 6 (g 5 done)))
def s9 := mv s4 512
theorem h9 : Safe ct 9 s9 := branch (g 2 (g 5 (g 4 (g 4 (g 6 (g 6 (g 4 done)))))))
def s10 := mv s4 1536
theorem h10 : Safe ct 9 s10 := branch (g 1 (g 3 (g 4 (g 3 (g 3 (g 4 (g 4 done)))))))
theorem h4 : Safe ct 10 s4 := branch (g 1 (one h5 (g 2 (g 1 (one h6 (g 1 (g 1 (g 1 (g 1 (one h7 (g 1 (g 1 (one h8 (g 1 (g 1 (one h9 (one h10 done)))))))))))))))))
def s11 := mv s1 3376
def s12 := mv s11 2128
theorem h12 : Safe ct 9 s12 := branch (g 4 (g 6 (g 6 (g 6 done))))
def s13 := mv s11 2144
theorem h13 : Safe ct 9 s13 := branch (g 4 (g 7 (g 8 done)))
def s14 := mv s11 2385
theorem h14 : Safe ct 9 s14 := branch (g 3 (g 8 (g 7 done)))
def s15 := mv s11 2401
theorem h15 : Safe ct 9 s15 := branch (g 6 (g 6 (g 3 done)))
def s16 := mv s11 2132
theorem h16 : Safe ct 9 s16 := branch (g 5 (g 8 (g 5 done)))
def s17 := mv s11 512
theorem h17 : Safe ct 9 s17 := branch (g 2 (g 4 (g 3 (g 4 (g 5 (g 4 (g 4 (g 4 done))))))))
theorem h11 : Safe ct 10 s11 := branch (g 1 (g 1 (one h12 (g 3 (one h13 (g 3 (one h14 (g 1 (one h15 (g 2 (g 2 (one h16 (g 2 (one h17 (g 1 done)))))))))))))))
def s18 := mv s1 2112
theorem h18 : Safe ct 10 s18 := branch (g 2 (g 3 (g 2 (g 3 (g 3 done)))))
def s19 := mv s1 3136
theorem h19 : Safe ct 10 s19 := branch (g 2 (g 1 (g 3 (g 5 done))))
def s20 := mv s1 2368
def s21 := mv s20 32
theorem h21 : Safe ct 9 s21 := branch (g 3 (g 6 done))
def s22 := mv s20 1056
theorem h22 : Safe ct 9 s22 := branch (g 3 (g 3 (g 3 (g 6 done))))
def s23 := mv s20 48
theorem h23 : Safe ct 9 s23 := branch (g 5 (g 4 (g 3 (g 2 done))))
def s24 := mv s20 1072
theorem h24 : Safe ct 9 s24 := branch (g 2 (g 3 (g 5 (g 4 done))))
def s25 := mv s20 3136
theorem h25 : Safe ct 9 s25 := branch (g 1 (g 7 (g 5 (g 7 done))))
def s26 := mv s20 2386
theorem h26 : Safe ct 9 s26 := branch (g 2 (g 5 done))
def s27 := mv s20 3412
theorem h27 : Safe ct 9 s27 := branch (g 1 (g 6 (g 5 (g 4 done))))
def s28 := mv s20 512
theorem h28 : Safe ct 9 s28 := branch (g 8 (g 8 (g 7 (g 4 done))))
theorem h20 : Safe ct 10 s20 := branch (one h21 (one h22 (g 2 (one h23 (one h24 (g 1 (one h25 (g 1 (g 2 (g 1 (g 1 (g 2 (one h26 (one h27 (one h28 (g 1 done))))))))))))))))
def s29 := mv s1 3392
def s30 := mv s29 64
theorem h30 : Safe ct 9 s30 := branch (g 3 (g 5 (g 5 done)))
def s31 := mv s29 2128
theorem h31 : Safe ct 9 s31 := branch (g 5 (g 8 (g 8 done)))
def s32 := mv s29 2401
theorem h32 : Safe ct 9 s32 := branch (g 1 (g 8 (g 6 done)))
theorem h29 : Safe ct 10 s29 := branch (g 1 (g 1 (one h30 (g 1 (one h31 (g 2 (g 1 (g 2 (one h32 (g 2 (g 2 done)))))))))))
def s33 := mv s1 2128
theorem h33 : Safe ct 10 s33 := branch (g 2 (g 3 (g 6 done)))
def s34 := mv s1 3152
def s35 := mv s34 2148
theorem h35 : Safe ct 9 s35 := branch (g 4 (g 5 done))
theorem h34 : Safe ct 10 s34 := branch (g 1 (g 1 (g 1 (g 2 (g 3 (one h35 done))))))
def s36 := mv s1 2384
def s37 := mv s36 2368
theorem h37 : Safe ct 9 s37 := branch (g 6 (g 5 done))
def s38 := mv s36 2128
theorem h38 : Safe ct 9 s38 := branch (g 5 (g 8 (g 8 done)))
def s39 := mv s36 3152
theorem h39 : Safe ct 9 s39 := branch (g 4 (g 7 (g 6 done)))
def s40 := mv s36 512
theorem h40 : Safe ct 9 s40 := branch (g 1 (g 5 (g 4 (g 7 (g 7 (g 5 (g 4 done)))))))
def s41 := mv s36 1536
theorem h41 : Safe ct 9 s41 := branch (g 1 (g 3 (g 3 (g 4 (g 4 (g 4 done))))))
theorem h36 : Safe ct 10 s36 := branch (g 1 (g 2 (g 1 (one h37 (g 1 (one h38 (one h39 (g 1 (g 1 (g 1 (g 1 (one h40 (one h41 done)))))))))))))
def s42 := mv s1 3408
def s43 := mv s42 2128
theorem h43 : Safe ct 9 s43 := branch (g 2 (g 6 (g 7 (g 7 done))))
def s44 := mv s42 2144
theorem h44 : Safe ct 9 s44 := branch (g 5 (g 8 (g 7 done)))
def s45 := mv s42 512
theorem h45 : Safe ct 9 s45 := branch (g 2 (g 4 (g 2 (g 3 (g 2 (g 5 (g 5 (g 5 (g 4 done)))))))))
theorem h42 : Safe ct 10 s42 := branch (g 2 (one h43 (g 1 (g 2 (one h44 (g 2 (g 4 (one h45 (g 1 done)))))))))
def s46 := mv s1 2113
def s47 := mv s46 1073
theorem h47 : Safe ct 9 s47 := branch (g 1 (g 8 (g 7 done)))
theorem h46 : Safe ct 10 s46 := branch (g 1 (g 2 (g 2 (g 1 (g 1 (g 1 (g 2 (one h47 (g 2 (g 2 (g 1 (g 1 (g 1 done)))))))))))))
def s48 := mv s1 3137
theorem h48 : Safe ct 10 s48 := branch (g 3 (g 2 (g 2 (g 4 (g 2 done)))))
def s49 := mv s1 3153
theorem h49 : Safe ct 10 s49 := branch (g 3 (g 2 (g 4 (g 3 done))))
def s50 := mv s1 2385
def s51 := mv s50 2112
theorem h51 : Safe ct 9 s51 := branch (g 1 (g 4 (g 6 (g 6 (g 3 done)))))
def s52 := mv s50 2128
theorem h52 : Safe ct 9 s52 := branch (g 2 (g 5 (g 4 (g 4 (g 6 (g 1 (g 1 done)))))))
theorem h50 : Safe ct 10 s50 := branch (one h51 (one h52 (g 1 done)))
def s53 := mv s1 2114
def s54 := mv s53 288
theorem h54 : Safe ct 9 s54 := branch (g 6 (g 5 (g 3 done)))
def s55 := mv s53 2336
theorem h55 : Safe ct 9 s55 := branch (g 3 (g 5 (g 5 done)))
def s56 := mv s53 2368
theorem h56 : Safe ct 9 s56 := branch (g 2 (g 5 (g 8 (g 5 (g 3 done)))))
def s57 := mv s53 2384
theorem h57 : Safe ct 9 s57 := branch (g 5 (g 7 (g 2 done)))
def s58 := mv s53 3153
theorem h58 : Safe ct 9 s58 := branch (g 3 (g 7 (g 9 done)))
def s59 := mv s53 3410
theorem h59 : Safe ct 9 s59 := branch (g 5 (g 5 (g 5 done)))
def s60 := mv s53 2387
def s61 := mv s60 48
theorem h61 : Safe ct 8 s61 := branch (g 6 (g 8 (g 7 done)))
theorem h60 : Safe ct 9 s60 := branch (one h61 (g 1 (g 1 (g 5 done))))
def s62 := mv s53 3412
theorem h62 : Safe ct 9 s62 := branch (g 5 (g 6 (g 4 (g 4 done))))
def s63 := mv s53 512
theorem h63 : Safe ct 9 s63 := branch (g 8 (g 10 (g 8 done)))
theorem h53 : Safe ct 10 s53 := branch (g 1 (one h54 (g 1 (one h55 (g 1 (g 3 (one h56 (g 1 (g 1 (one h57 (g 1 (g 1 (g 1 (g 2 (one h58 (g 1 (one h59 (one h60 (one h62 (one h63 (g 1 done)))))))))))))))))))))
def s64 := mv s1 3395
def s65 := mv s64 80
theorem h65 : Safe ct 9 s65 := branch (g 7 (g 8 done))
theorem h64 : Safe ct 10 s64 := branch (g 2 (g 3 (g 2 (g 3 (one h65 (g 2 (g 2 (g 2 (g 2 (g 2 done))))))))))
def s66 := mv s1 3411
def s67 := mv s66 304
theorem h67 : Safe ct 9 s67 := branch (g 7 (g 4 done))
def s68 := mv s66 64
theorem h68 : Safe ct 9 s68 := branch (g 7 (g 8 (g 6 done)))
def s69 := mv s66 2144
theorem h69 : Safe ct 9 s69 := branch (g 6 (g 5 (g 5 (g 5 done))))
def s70 := mv s66 1330
theorem h70 : Safe ct 9 s70 := branch (g 3 (g 8 (g 5 done)))
def s71 := mv s66 512
theorem h71 : Safe ct 9 s71 := branch (g 1 (g 3 (g 3 (g 2 (g 3 (g 2 (g 2 (g 4 (g 3 (g 4 (g 3 (g 3 (g 3 done)))))))))))))
def s72 := mv s66 1536
theorem h72 : Safe ct 9 s72 := branch (g 1 (g 3 (g 2 (g 3 done))))
theorem h66 : Safe ct 10 s66 := branch (g 1 (g 1 (g 2 (one h67 (g 1 (g 2 (one h68 (g 1 (g 2 (one h69 (g 1 (g 1 (g 1 (one h70 (g 1 (g 1 (g 1 (one h71 (one h72 done)))))))))))))))))))
def s73 := mv s1 3156
def s74 := mv s73 304
theorem h74 : Safe ct 9 s74 := branch (g 7 (g 7 (g 6 done)))
def s75 := mv s73 2400
theorem h75 : Safe ct 9 s75 := branch (g 3 (g 7 (g 6 done)))
def s76 := mv s73 512
theorem h76 : Safe ct 9 s76 := branch (g 2 (g 5 (g 9 done)))
theorem h73 : Safe ct 10 s73 := branch (g 2 (one h74 (g 2 (g 3 (g 2 (one h75 (g 4 (g 1 (g 2 (g 4 (one h76 done)))))))))))
def s77 := mv s1 3412
def s78 := mv s77 64
theorem h78 : Safe ct 9 s78 := branch (g 4 (g 8 (g 7 done)))
def s79 := mv s77 80
theorem h79 : Safe ct 9 s79 := branch (g 2 (g 6 (g 6 (g 4 done))))
def s80 := mv s77 2144
theorem h80 : Safe ct 9 s80 := branch (g 6 (g 7 (g 8 done)))
theorem h77 : Safe ct 10 s77 := branch (g 3 (g 3 (one h78 (g 1 (g 2 (one h79 (g 1 (one h80 (g 2 (g 1 done))))))))))
def s81 := mv s1 512
def s82 := mv s81 2114
theorem h82 : Safe ct 9 s82 := branch (g 7 (g 5 done))
def s83 := mv s81 3139
theorem h83 : Safe ct 9 s83 := branch (g 3 (g 8 (g 7 done)))
def s84 := mv s81 563
theorem h84 : Safe ct 9 s84 := branch (g 4 (g 8 (g 7 done)))
def s85 := mv s81 1587
theorem h85 : Safe ct 9 s85 := branch (g 5 (g 5 (g 7 (g 7 done))))
theorem h81 : Safe ct 10 s81 := branch (g 1 (g 2 (g 2 (g 2 (g 2 (g 1 (g 2 (g 3 (one h82 (one h83 (g 2 (g 1 (g 1 (g 2 (one h84 (one h85 done))))))))))))))))
def s86 := mv s1 1536
theorem h86 : Safe ct 10 s86 := branch (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 2 (g 2 (g 4 (g 2 done))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h11 (one h18 (one h19 (one h20 (one h29 (one h33 (one h34 (one h36 (one h42 (one h46 (one h48 (one h49 (one h50 (one h53 (one h64 (one h66 (one h73 (one h77 (one h81 (one h86 done)))))))))))))))))))))))
end A.Pivot.R7
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part7 : FrontPlan.Safe ct 11 (rk.getD 7 blank) := R7.h1
end A.Pivot
namespace A.Pivot.R8
open FrontPlan
def s1 := mv rb 3121
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 3 (g 2 (g 2 (g 3 (g 2 (g 5 done))))))
def s3 := mv s1 2352
def s4 := mv s3 512
theorem h4 : Safe ct 9 s4 := branch (g 3 (g 7 (g 11 done)))
theorem h3 : Safe ct 10 s3 := branch (g 4 (g 5 (g 2 (g 4 (g 3 (one h4 (g 1 done)))))))
def s5 := mv s1 3376
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 5 (g 6 done)))
def s6 := mv s1 2112
theorem h6 : Safe ct 10 s6 := branch (g 5 (g 3 (g 5 done)))
def s7 := mv s1 2128
theorem h7 : Safe ct 10 s7 := branch (g 5 (g 8 done))
def s8 := mv s1 2384
def s9 := mv s8 2112
theorem h9 : Safe ct 9 s9 := branch (g 2 (g 9 (g 8 done)))
def s10 := mv s8 3136
theorem h10 : Safe ct 9 s10 := branch (g 2 (g 7 (g 6 (g 6 done))))
def s11 := mv s8 512
theorem h11 : Safe ct 9 s11 := branch (g 4 (g 4 (g 3 (g 4 (g 6 (g 6 (g 5 (g 5 (g 3 (g 3 done))))))))))
def s12 := mv s8 1536
theorem h12 : Safe ct 9 s12 := branch (g 3 (g 3 (g 3 (g 4 (g 4 (g 4 (g 4 done)))))))
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 2 (g 1 (g 1 (g 1 (one h9 (one h10 (g 1 (g 1 (g 1 (g 1 (g 1 (one h11 (one h12 done))))))))))))))
def s13 := mv s1 3408
def s14 := mv s13 512
theorem h14 : Safe ct 9 s14 := branch (g 1 (g 5 (g 5 (g 5 (g 6 (g 5 done))))))
theorem h13 : Safe ct 10 s13 := branch (g 5 (g 6 (one h14 (g 1 done))))
def s15 := mv s1 3153
theorem h15 : Safe ct 10 s15 := branch (g 4 (g 3 (g 5 done)))
def s16 := mv s1 3378
theorem h16 : Safe ct 10 s16 := branch (g 6 (g 5 done))
def s17 := mv s1 3138
theorem h17 : Safe ct 10 s17 := branch (g 1 (g 7 (g 6 (g 5 done))))
def s18 := mv s1 3154
theorem h18 : Safe ct 10 s18 := branch (g 1 (g 3 (g 5 (g 7 (g 3 (g 3 (g 4 done)))))))
def s19 := mv s1 3410
def s20 := mv s19 512
theorem h20 : Safe ct 9 s20 := branch (g 6 (g 7 (g 6 (g 6 done))))
theorem h19 : Safe ct 10 s19 := branch (g 3 (g 5 (one h20 (g 1 done))))
def s21 := mv s1 3411
def s22 := mv s21 306
theorem h22 : Safe ct 9 s22 := branch (g 3 (g 8 (g 5 done)))
def s23 := mv s21 1330
theorem h23 : Safe ct 9 s23 := branch (g 1 (g 6 (g 5 (g 5 done))))
def s24 := mv s21 512
theorem h24 : Safe ct 9 s24 := branch (g 1 (g 3 (g 3 (g 3 (g 4 (g 4 (g 4 (g 4 (g 3 (g 4 done))))))))))
theorem h21 : Safe ct 10 s21 := branch (g 1 (g 2 (g 2 (g 1 (g 4 (g 3 (g 3 (one h22 (one h23 (g 3 (one h24 (g 1 done))))))))))))
def s25 := mv s1 3156
theorem h25 : Safe ct 10 s25 := branch (g 3 (g 4 (g 3 (g 3 (g 6 done)))))
def s26 := mv s1 512
theorem h26 : Safe ct 10 s26 := branch (g 2 (g 3 (g 4 (g 1 (g 1 (g 3 (g 5 (g 3 (g 4 done)))))))))
def s27 := mv s1 1536
theorem h27 : Safe ct 10 s27 := branch (g 5 (g 6 done))
theorem h1 : Safe ct 11 s1 := branch (one h2 (g 1 (one h3 (one h5 (one h6 (g 1 (one h7 (g 1 (one h8 (one h13 (group [(.cut 3472487243568955584)] (one h15 (one h16 (one h17 (one h18 (one h19 (one h21 (one h25 (one h26 (one h27 done))))))))))))))))))))
end A.Pivot.R8
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part8 : FrontPlan.Safe ct 11 (rk.getD 8 blank) := R8.h1
end A.Pivot
namespace A.Pivot.R9
open FrontPlan
def s1 := mv rb 3377
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 4 (g 3 (g 5 (g 4 done))))
def s3 := mv s1 64
def s4 := mv s3 3360
theorem h4 : Safe ct 9 s4 := branch (g 2 (g 4 (g 6 done)))
def s5 := mv s3 3376
theorem h5 : Safe ct 9 s5 := branch (g 2 (g 3 (g 5 (g 3 (g 6 (g 2 done))))))
def s6 := mv s3 3392
theorem h6 : Safe ct 9 s6 := branch (g 2 (g 7 (g 2 done)))
def s7 := mv s3 3138
theorem h7 : Safe ct 9 s7 := branch (g 5 (g 8 (g 6 done)))
def s8 := mv s3 3395
theorem h8 : Safe ct 9 s8 := branch (g 3 (g 2 (g 3 (g 5 (g 2 (g 1 done))))))
def s9 := mv s3 512
theorem h9 : Safe ct 9 s9 := branch (g 3 (g 5 (g 5 (g 5 done))))
def s10 := mv s3 1536
theorem h10 : Safe ct 9 s10 := branch (g 6 (g 6 (g 7 (g 5 done))))
theorem h3 : Safe ct 10 s3 := branch (g 1 (one h4 (g 1 (one h5 (g 1 (one h6 (g 1 (one h7 (g 1 (one h8 (one h9 (one h10 done))))))))))))
def s11 := mv s1 2112
def s12 := mv s11 2368
theorem h12 : Safe ct 9 s12 := branch (g 4 (g 6 (g 6 (g 4 done))))
def s13 := mv s11 3392
theorem h13 : Safe ct 9 s13 := branch (g 1 (g 6 (g 5 done)))
def s14 := mv s11 2384
theorem h14 : Safe ct 9 s14 := branch (g 2 (g 7 (g 4 done)))
def s15 := mv s11 2129
theorem h15 : Safe ct 9 s15 := branch (g 2 (g 7 (g 8 done)))
def s16 := mv s11 3412
theorem h16 : Safe ct 9 s16 := branch (g 4 (g 4 (g 5 (g 4 done))))
theorem h11 : Safe ct 10 s11 := branch (g 2 (g 1 (g 3 (one h12 (one h13 (g 2 (one h14 (g 1 (one h15 (g 1 (g 2 (one h16 (g 1 (g 1 done))))))))))))))
def s17 := mv s1 2128
def s18 := mv s17 2368
theorem h18 : Safe ct 9 s18 := branch (g 6 (g 8 done))
def s19 := mv s17 512
theorem h19 : Safe ct 9 s19 := branch (g 7 (g 10 (g 7 done)))
theorem h17 : Safe ct 10 s17 := branch (g 2 (g 4 (one h18 (g 4 (g 3 (one h19 (g 1 done)))))))
def s20 := mv s1 3410
def s21 := mv s20 64
theorem h21 : Safe ct 9 s21 := branch (g 4 (g 8 (g 4 done)))
theorem h20 : Safe ct 10 s20 := branch (g 2 (one h21 (g 3 (g 3 done))))
def s22 := mv s1 3411
def s23 := mv s22 48
theorem h23 : Safe ct 9 s23 := branch (g 8 (g 8 done))
def s24 := mv s22 64
theorem h24 : Safe ct 9 s24 := branch (g 8 (g 7 (g 4 done)))
def s25 := mv s22 512
theorem h25 : Safe ct 9 s25 := branch (g 2 (g 4 (g 5 (g 4 (g 4 (g 3 (g 4 done)))))))
theorem h22 : Safe ct 10 s22 := branch (one h23 (g 1 (one h24 (g 1 (g 2 (g 2 (g 3 (g 2 (one h25 (g 1 done))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h11 (one h17 (one h20 (one h22 done))))))
end A.Pivot.R9
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part9 : FrontPlan.Safe ct 11 (rk.getD 9 blank) := R9.h1
end A.Pivot
namespace A.Pivot.R10
open FrontPlan
def s1 := mv rb 3137
def s2 := mv s1 2352
def s3 := mv s2 2128
theorem h3 : Safe ct 9 s3 := branch (g 8 (g 10 (g 7 done)))
def s4 := mv s2 3152
theorem h4 : Safe ct 9 s4 := branch (g 2 (g 6 (g 6 (g 5 done))))
def s5 := mv s2 512
theorem h5 : Safe ct 9 s5 := branch (g 1 (g 5 (g 5 (g 4 (g 8 (g 8 (g 5 done)))))))
def s6 := mv s2 1536
theorem h6 : Safe ct 9 s6 := branch (g 2 (g 3 (g 3 (g 4 (g 4 (g 4 done))))))
theorem h2 : Safe ct 10 s2 := branch (g 4 (g 1 (g 1 (g 2 (one h3 (one h4 (g 1 (g 2 (g 1 (g 2 (g 1 (g 1 (one h5 (one h6 done))))))))))))))
def s7 := mv s1 3376
def s8 := mv s7 512
theorem h8 : Safe ct 9 s8 := branch (g 2 (g 4 (g 5 (g 5 (g 5 done)))))
theorem h7 : Safe ct 10 s7 := branch (g 3 (g 2 (g 2 (g 2 (g 6 (one h8 (g 1 done)))))))
def s9 := mv s1 2112
theorem h9 : Safe ct 10 s9 := branch (g 1 (g 2 (g 3 (g 5 done))))
def s10 := mv s1 2128
theorem h10 : Safe ct 10 s10 := branch (g 4 (g 7 done))
def s11 := mv s1 2384
def s12 := mv s11 512
theorem h12 : Safe ct 9 s12 := branch (g 5 (g 5 (g 6 (g 10 (g 8 (g 5 done))))))
def s13 := mv s11 1536
theorem h13 : Safe ct 9 s13 := branch (g 3 (g 5 (g 7 (g 7 done))))
theorem h11 : Safe ct 10 s11 := branch (g 2 (g 3 (g 2 (g 1 (g 1 (g 2 (g 2 (g 2 (one h12 (one h13 done))))))))))
def s14 := mv s1 3408
def s15 := mv s14 512
theorem h15 : Safe ct 9 s15 := branch (g 4 (g 5 (g 7 (g 6 done))))
theorem h14 : Safe ct 10 s14 := branch (g 3 (g 8 (one h15 (g 1 done))))
def s16 := mv s1 3378
def s17 := mv s16 512
theorem h17 : Safe ct 9 s17 := branch (g 2 (g 3 (g 4 (g 4 (g 6 (g 5 (g 5 done)))))))
theorem h16 : Safe ct 10 s16 := branch (g 3 (g 2 (g 6 (one h17 (g 1 done)))))
def s18 := mv s1 3154
theorem h18 : Safe ct 10 s18 := branch (g 4 (g 6 done))
def s19 := mv s1 3410
def s20 := mv s19 512
theorem h20 : Safe ct 9 s20 := branch (g 2 (g 5 (g 6 (g 6 (g 6 done)))))
theorem h19 : Safe ct 10 s19 := branch (g 1 (g 2 (g 5 (one h20 (g 1 done)))))
def s21 := mv s1 3411
def s22 := mv s21 512
theorem h22 : Safe ct 9 s22 := branch (g 3 (g 4 (g 5 (g 6 (g 5 (g 5 done))))))
theorem h21 : Safe ct 10 s21 := branch (g 3 (g 3 (g 6 (g 5 (g 4 (one h22 (g 1 done)))))))
def s23 := mv s1 3156
theorem h23 : Safe ct 10 s23 := branch (g 3 (g 4 (g 3 (g 7 done))))
def s24 := mv s1 512
def s25 := mv s24 2128
theorem h25 : Safe ct 9 s25 := branch (g 4 (g 9 (g 6 done)))
theorem h24 : Safe ct 10 s24 := branch (g 3 (g 2 (g 3 (one h25 (g 4 (g 3 (g 2 (g 2 (g 1 done)))))))))
def s26 := mv s1 1536
theorem h26 : Safe ct 10 s26 := branch (g 2 (g 3 (g 5 done)))
theorem h1 : Safe ct 11 s1 := branch (g 1 (g 1 (one h2 (one h7 (one h9 (g 1 (one h10 (g 1 (one h11 (one h14 (g 1 (one h16 (g 1 (one h18 (one h19 (one h21 (one h23 (one h24 (one h26 done)))))))))))))))))))
end A.Pivot.R10
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part10 : FrontPlan.Safe ct 11 (rk.getD 10 blank) := R10.h1
end A.Pivot
namespace A.Pivot.R11
open FrontPlan
def s1 := mv rb 3393
def s2 := mv s1 2096
def s3 := mv s2 2352
theorem h3 : Safe ct 9 s3 := branch (g 7 (g 6 done))
def s4 := mv s2 2114
theorem h4 : Safe ct 9 s4 := branch (g 2 (g 6 (g 4 (g 8 done))))
theorem h2 : Safe ct 10 s2 := branch (g 1 (one h3 (g 2 (g 1 (g 1 (g 2 (g 2 (one h4 (g 1 (g 2 (g 1 (g 1 done))))))))))))
def s5 := mv s1 2112
def s6 := mv s5 2368
theorem h6 : Safe ct 9 s6 := branch (g 8 (g 8 done))
def s7 := mv s5 2384
theorem h7 : Safe ct 9 s7 := branch (g 7 (g 9 done))
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 1 (g 3 (one h6 (g 1 (g 2 (one h7 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 done))))))))))))))
def s8 := mv s1 2128
def s9 := mv s8 2352
theorem h9 : Safe ct 9 s9 := branch (g 7 (g 6 done))
def s10 := mv s8 3395
theorem h10 : Safe ct 9 s10 := branch (g 4 (g 8 (g 6 done)))
def s11 := mv s8 512
theorem h11 : Safe ct 9 s11 := branch (g 2 (g 4 (g 7 (g 8 (g 4 (g 7 done))))))
def s12 := mv s8 1536
theorem h12 : Safe ct 9 s12 := branch (g 3 (g 4 (g 6 (g 8 done))))
theorem h8 : Safe ct 10 s8 := branch (g 2 (one h9 (g 1 (g 1 (g 1 (g 1 (g 2 (g 2 (g 3 (one h10 (one h11 (one h12 done))))))))))))
def s13 := mv s1 3410
def s14 := mv s13 48
theorem h14 : Safe ct 9 s14 := branch (g 6 (g 7 done))
def s15 := mv s13 512
theorem h15 : Safe ct 9 s15 := branch (g 5 (g 5 (g 6 (g 7 done))))
theorem h13 : Safe ct 10 s13 := branch (one h14 (g 1 (g 1 (g 2 (g 3 (g 1 (g 1 (one h15 (g 1 done)))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h8 (one h13 done))))
end A.Pivot.R11
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part11 : FrontPlan.Safe ct 11 (rk.getD 11 blank) := R11.h1
end A.Pivot
namespace A.Pivot.R12
open FrontPlan
def s1 := mv rb 3122
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 3 (g 5 (g 8 done)))
def s3 := mv s1 2352
def s4 := mv s3 2384
theorem h4 : Safe ct 9 s4 := branch (g 8 (g 5 done))
def s5 := mv s3 512
theorem h5 : Safe ct 9 s5 := branch (g 7 (g 9 (g 8 done)))
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 1 (g 1 (g 2 (g 4 (g 3 (one h4 (g 1 (g 2 (g 2 (g 2 (one h5 (g 1 done)))))))))))))
def s6 := mv s1 3376
theorem h6 : Safe ct 10 s6 := branch (g 3 (g 6 (g 4 (g 6 done))))
def s7 := mv s1 2112
theorem h7 : Safe ct 10 s7 := branch (g 5 (g 3 (g 5 done)))
def s8 := mv s1 3136
theorem h8 : Safe ct 10 s8 := branch (g 4 (g 4 (g 8 done)))
def s9 := mv s1 2368
def s10 := mv s9 32
theorem h10 : Safe ct 9 s10 := branch (g 6 (g 6 done))
theorem h9 : Safe ct 10 s9 := branch (one h10 (g 5 (g 2 done)))
def s11 := mv s1 3392
theorem h11 : Safe ct 10 s11 := branch (g 4 (g 6 done))
def s12 := mv s1 2384
def s13 := mv s12 2368
theorem h13 : Safe ct 9 s13 := branch (g 8 (g 5 done))
def s14 := mv s12 2128
theorem h14 : Safe ct 9 s14 := branch (g 7 (g 10 done))
def s15 := mv s12 512
theorem h15 : Safe ct 9 s15 := branch (g 5 (g 5 (g 5 (g 7 (g 5 (g 6 (g 4 (g 4 done))))))))
def s16 := mv s12 1536
theorem h16 : Safe ct 9 s16 := branch (g 1 (g 3 (g 3 (g 3 (g 4 (g 5 (g 4 done)))))))
theorem h12 : Safe ct 10 s12 := branch (g 1 (g 2 (g 2 (g 1 (one h13 (g 1 (one h14 (g 1 (g 1 (g 2 (one h15 (one h16 done))))))))))))
def s17 := mv s1 3408
def s18 := mv s17 512
theorem h18 : Safe ct 9 s18 := branch (g 3 (g 5 (g 4 (g 4 (g 3 (g 4 (g 4 (g 3 done))))))))
theorem h17 : Safe ct 10 s17 := branch (g 7 (g 6 (one h18 (g 1 done))))
def s19 := mv s1 3378
theorem h19 : Safe ct 10 s19 := branch (g 3 (g 6 done))
def s20 := mv s1 3394
theorem h20 : Safe ct 10 s20 := branch (g 1 (g 2 (g 3 done)))
def s21 := mv s1 3154
theorem h21 : Safe ct 10 s21 := branch (g 2 (g 4 (g 3 (g 3 (g 6 (g 5 done))))))
def s22 := mv s1 3410
def s23 := mv s22 2144
theorem h23 : Safe ct 9 s23 := branch (g 1 (g 8 (g 9 done)))
theorem h22 : Safe ct 10 s22 := branch (g 3 (one h23 (g 3 done)))
def s24 := mv s1 3411
def s25 := mv s24 304
theorem h25 : Safe ct 9 s25 := branch (g 9 (g 4 done))
def s26 := mv s24 2144
theorem h26 : Safe ct 9 s26 := branch (g 4 (g 8 (g 8 done)))
def s27 := mv s24 512
theorem h27 : Safe ct 9 s27 := branch (g 2 (g 3 (g 3 (g 3 (g 4 (g 4 (g 3 (g 3 (g 3 (g 3 (g 3 done)))))))))))
def s28 := mv s24 1536
theorem h28 : Safe ct 9 s28 := branch (g 3 (g 3 (g 3 done)))
theorem h24 : Safe ct 10 s24 := branch (g 4 (one h25 (g 1 (g 3 (g 1 (g 4 (one h26 (g 1 (g 2 (g 1 (g 1 (g 2 (one h27 (one h28 done))))))))))))))
def s29 := mv s1 3412
def s30 := mv s29 64
theorem h30 : Safe ct 9 s30 := branch (g 9 (g 9 done))
def s31 := mv s29 80
theorem h31 : Safe ct 9 s31 := branch (g 5 (g 6 (g 6 done)))
def s32 := mv s29 2144
theorem h32 : Safe ct 9 s32 := branch (g 5 (g 8 (g 2 (g 5 done))))
theorem h29 : Safe ct 10 s29 := branch (g 2 (one h30 (one h31 (g 1 (one h32 (g 1 (g 1 (g 3 done))))))))
def s33 := mv s1 512
theorem h33 : Safe ct 10 s33 := branch (g 2 (g 3 (g 2 (g 2 (g 2 (g 2 (g 1 (g 3 (g 2 (g 7 (g 2 (g 3 (g 3 (g 2 done))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [(.cut 45124988006584560)] (one h3 (one h6 (one h7 (one h8 (one h9 (one h11 (g 1 (group [(.cut 45124988006584560)] (one h12 (one h17 (one h19 (one h20 (one h21 (one h22 (one h24 (one h29 (one h33 (group [(.cut 45124988006584560)] done))))))))))))))))))))
end A.Pivot.R12
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part12 : FrontPlan.Safe ct 11 (rk.getD 12 blank) := R12.h1
end A.Pivot
namespace A.Pivot.R13
open FrontPlan
def s1 := mv rb 3138
def s2 := mv s1 2352
def s3 := mv s2 2352
theorem h3 : Safe ct 9 s3 := branch (g 6 (g 6 done))
def s4 := mv s2 2128
theorem h4 : Safe ct 9 s4 := branch (g 3 (g 10 (g 10 done)))
def s5 := mv s2 512
theorem h5 : Safe ct 9 s5 := branch (g 4 (g 5 (g 5 (g 7 (g 8 (g 6 done))))))
def s6 := mv s2 1536
theorem h6 : Safe ct 9 s6 := branch (g 3 (g 3 (g 4 (g 5 (g 4 done)))))
theorem h2 : Safe ct 10 s2 := branch (g 2 (one h3 (g 1 (g 1 (g 1 (g 2 (one h4 (g 1 (g 2 (g 2 (g 2 (g 2 (one h5 (one h6 done))))))))))))))
def s7 := mv s1 3376
def s8 := mv s7 512
theorem h8 : Safe ct 9 s8 := branch (g 1 (g 4 (g 4 (g 5 (g 6 (g 4 done))))))
theorem h7 : Safe ct 10 s7 := branch (g 4 (g 3 (g 3 (g 3 (g 6 (one h8 (g 1 done)))))))
def s9 := mv s1 2112
theorem h9 : Safe ct 10 s9 := branch (g 4 (g 7 done))
def s10 := mv s1 2368
theorem h10 : Safe ct 10 s10 := branch (g 3 (g 4 done))
def s11 := mv s1 2128
theorem h11 : Safe ct 10 s11 := branch (g 2 (g 5 (g 7 done)))
def s12 := mv s1 2384
def s13 := mv s12 3395
theorem h13 : Safe ct 9 s13 := branch (g 1 (g 8 (g 6 done)))
def s14 := mv s12 512
theorem h14 : Safe ct 9 s14 := branch (g 3 (g 7 (g 10 (g 7 done))))
theorem h12 : Safe ct 10 s12 := branch (g 3 (g 2 (g 1 (g 1 (g 2 (g 4 (one h13 (g 1 (one h14 (g 1 done))))))))))
def s15 := mv s1 3408
theorem h15 : Safe ct 10 s15 := branch (g 2 (g 3 (g 5 done)))
def s16 := mv s1 3378
def s17 := mv s16 512
theorem h17 : Safe ct 9 s17 := branch (g 2 (g 3 (g 3 (g 3 (g 4 (g 5 (g 5 (g 4 done))))))))
theorem h16 : Safe ct 10 s16 := branch (g 1 (g 1 (g 3 (g 6 (one h17 (g 1 done))))))
def s18 := mv s1 3394
theorem h18 : Safe ct 10 s18 := branch (g 1 (g 2 done))
def s19 := mv s1 3154
theorem h19 : Safe ct 10 s19 := branch (g 2 (g 3 (g 6 done)))
def s20 := mv s1 3410
theorem h20 : Safe ct 10 s20 := branch (g 1 (g 3 (g 3 done)))
def s21 := mv s1 3411
theorem h21 : Safe ct 10 s21 := branch (g 5 (g 7 (g 4 done)))
def s22 := mv s1 3412
theorem h22 : Safe ct 10 s22 := branch (g 2 (g 1 (g 4 done)))
def s23 := mv s1 512
def s24 := mv s23 1587
theorem h24 : Safe ct 9 s24 := branch (g 1 (g 5 (g 7 (g 8 done))))
theorem h23 : Safe ct 10 s23 := branch (g 3 (g 2 (g 2 (g 3 (g 3 (g 4 (g 5 (g 1 (one h24 (g 2 done))))))))))
def s25 := mv s1 1536
theorem h25 : Safe ct 10 s25 := branch (g 3 (g 4 (g 6 done)))
theorem h1 : Safe ct 11 s1 := branch (g 1 (g 1 (one h2 (one h7 (one h9 (g 1 (one h10 (g 1 (one h11 (group [(.cut 67553998452879360)] (one h12 (one h15 (one h16 (one h18 (one h19 (one h20 (one h21 (one h22 (one h23 (one h25 done))))))))))))))))))))
end A.Pivot.R13
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part13 : FrontPlan.Safe ct 11 (rk.getD 13 blank) := R13.h1
end A.Pivot
namespace A.Pivot.R14
open FrontPlan
def s1 := mv rb 3139
def s2 := mv s1 2096
theorem h2 : Safe ct 10 s2 := branch (g 3 (g 7 (g 4 (g 5 done))))
def s3 := mv s1 2352
def s4 := mv s3 2352
theorem h4 : Safe ct 9 s4 := branch (g 2 (g 8 (g 4 done)))
def s5 := mv s3 512
theorem h5 : Safe ct 9 s5 := branch (g 5 (g 6 (g 9 (g 8 done))))
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 5 (one h4 (g 2 (g 5 (g 3 (g 2 (one h5 (g 1 done)))))))))
def s6 := mv s1 3376
theorem h6 : Safe ct 10 s6 := branch (g 3 (g 6 (g 4 (g 8 done))))
def s7 := mv s1 320
def s8 := mv s7 3136
theorem h8 : Safe ct 9 s8 := branch (g 9 (g 7 done))
def s9 := mv s7 3378
theorem h9 : Safe ct 9 s9 := branch (g 8 (g 4 done))
theorem h7 : Safe ct 10 s7 := branch (g 1 (g 2 (one h8 (g 1 (one h9 (g 1 done))))))
def s10 := mv s1 1344
def s11 := mv s10 512
theorem h11 : Safe ct 9 s11 := branch (g 2 (g 12 (g 8 done)))
theorem h10 : Safe ct 10 s10 := branch (g 4 (g 5 (one h11 done)))
def s12 := mv s1 2368
def s13 := mv s12 2128
theorem h13 : Safe ct 9 s13 := branch (g 5 (g 10 done))
theorem h12 : Safe ct 10 s12 := branch (g 1 (g 2 (one h13 (g 1 (g 1 done)))))
def s14 := mv s1 2128
theorem h14 : Safe ct 10 s14 := branch (g 5 (g 9 done))
def s15 := mv s1 336
theorem h15 : Safe ct 10 s15 := branch (g 1 (g 1 (g 1 done)))
def s16 := mv s1 1313
def s17 := mv s16 512
theorem h17 : Safe ct 9 s17 := branch (g 10 (g 11 (g 6 done)))
theorem h16 : Safe ct 10 s16 := branch (g 5 (one h17 (g 1 done)))
def s18 := mv s1 2337
def s19 := mv s18 512
theorem h19 : Safe ct 9 s19 := branch (g 4 (g 8 (g 13 (g 6 done))))
theorem h18 : Safe ct 10 s18 := branch (g 1 (g 4 (one h19 (g 1 done))))
def s20 := mv s1 3361
def s21 := mv s20 2128
theorem h21 : Safe ct 9 s21 := branch (g 7 (g 5 (g 5 (g 7 (g 7 done)))))
def s22 := mv s20 512
theorem h22 : Safe ct 9 s22 := branch (g 1 (g 5 (g 5 (g 7 (g 7 (g 7 (g 5 done)))))))
theorem h20 : Safe ct 10 s20 := branch (g 4 (one h21 (g 2 (g 3 (one h22 (g 1 done))))))
def s23 := mv s1 3377
theorem h23 : Safe ct 10 s23 := branch (g 5 (g 8 (g 7 done)))
def s24 := mv s1 3393
def s25 := mv s24 96
theorem h25 : Safe ct 9 s25 := branch (g 7 (g 9 (g 5 done)))
theorem h24 : Safe ct 10 s24 := branch (g 2 (one h25 (g 1 (g 2 (g 4 done)))))
def s26 := mv s1 3378
def s27 := mv s26 2128
theorem h27 : Safe ct 9 s27 := branch (g 4 (g 5 (g 7 (g 7 done))))
def s28 := mv s26 512
theorem h28 : Safe ct 9 s28 := branch (g 3 (g 2 (g 4 (g 4 (g 5 (g 4 (g 4 (g 5 (g 4 done)))))))))
theorem h26 : Safe ct 10 s26 := branch (g 4 (one h27 (g 1 (g 4 (g 4 (one h28 (g 1 done)))))))
def s29 := mv s1 3394
theorem h29 : Safe ct 10 s29 := branch (g 2 (g 4 done))
def s30 := mv s1 512
def s31 := mv s30 64
theorem h31 : Safe ct 9 s31 := branch (g 2 (g 4 (g 7 (g 6 done))))
def s32 := mv s30 2112
theorem h32 : Safe ct 9 s32 := branch (g 2 (g 7 (g 7 (g 7 (g 7 (g 5 done))))))
def s33 := mv s30 80
theorem h33 : Safe ct 9 s33 := branch (g 3 (g 9 (g 7 done)))
def s34 := mv s30 580
theorem h34 : Safe ct 9 s34 := branch (g 3 (g 8 (g 8 done)))
theorem h30 : Safe ct 10 s30 := branch (g 1 (g 1 (g 2 (g 1 (g 1 (g 2 (one h31 (g 1 (one h32 (g 2 (one h33 (g 2 (g 1 (g 1 (g 1 (g 3 (g 1 (g 2 (g 3 (g 3 (g 2 (one h34 (g 2 done)))))))))))))))))))))))
def s35 := mv s1 1536
theorem h35 : Safe ct 10 s35 := branch (g 4 (g 2 (g 3 (g 4 (g 4 done)))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (g 1 (one h3 (one h6 (g 2 (one h7 (one h10 (one h12 (g 1 (one h14 (g 1 (one h15 (g 1 (one h16 (one h18 (one h20 (one h23 (one h24 (one h26 (one h29 (one h30 (one h35 done))))))))))))))))))))))
end A.Pivot.R14
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part14 : FrontPlan.Safe ct 11 (rk.getD 14 blank) := R14.h1
end A.Pivot
namespace A.Pivot.R15
open FrontPlan
def s1 := mv rb 3395
def s2 := mv s1 2096
def s3 := mv s2 2352
theorem h3 : Safe ct 9 s3 := branch (g 1 (g 10 (g 7 done)))
theorem h2 : Safe ct 10 s2 := branch (g 4 (one h3 (g 1 (g 2 (g 5 (g 3 (g 3 (g 2 (g 2 (g 1 (g 1 done)))))))))))
def s4 := mv s1 3120
def s5 := mv s4 2129
theorem h5 : Safe ct 9 s5 := branch (g 3 (g 7 (g 7 (g 6 done))))
theorem h4 : Safe ct 10 s4 := branch (g 1 (g 4 (g 3 (g 6 (one h5 (g 2 (g 2 (g 4 (g 5 (g 6 (g 2 done)))))))))))
def s6 := mv s1 2352
def s7 := mv s6 2112
theorem h7 : Safe ct 9 s7 := branch (g 5 (g 11 (g 9 done)))
def s8 := mv s6 512
theorem h8 : Safe ct 9 s8 := branch (g 7 (g 9 (g 9 (g 6 done))))
theorem h6 : Safe ct 10 s6 := branch (one h7 (g 2 (g 3 (one h8 (g 1 done)))))
def s9 := mv s1 3376
theorem h9 : Safe ct 10 s9 := branch (g 2 (g 4 done))
def s10 := mv s1 2112
def s11 := mv s10 2352
theorem h11 : Safe ct 9 s11 := branch (g 3 (g 6 (g 6 done)))
def s12 := mv s10 2368
theorem h12 : Safe ct 9 s12 := branch (g 5 (g 9 (g 6 done)))
def s13 := mv s10 3122
theorem h13 : Safe ct 9 s13 := branch (g 3 (g 6 (g 10 (g 8 done))))
def s14 := mv s10 3395
theorem h14 : Safe ct 9 s14 := branch (g 4 (g 8 (g 6 done)))
def s15 := mv s10 512
theorem h15 : Safe ct 9 s15 := branch (g 1 (g 5 (g 7 (g 8 (g 7 done)))))
theorem h10 : Safe ct 10 s10 := branch (g 1 (g 2 (g 1 (g 2 (one h11 (g 1 (g 1 (g 1 (one h12 (g 1 (g 1 (g 2 (g 2 (one h13 (g 2 (g 1 (one h14 (g 1 (one h15 (g 1 done))))))))))))))))))))
def s16 := mv s1 3136
def s17 := mv s16 512
theorem h17 : Safe ct 9 s17 := branch (g 4 (g 6 (g 7 (g 8 done))))
theorem h16 : Safe ct 10 s16 := branch (g 3 (g 4 (g 3 (g 1 (g 6 (g 4 (g 5 (g 4 (one h17 (g 1 done))))))))))
def s18 := mv s1 2368
def s19 := mv s18 80
theorem h19 : Safe ct 9 s19 := branch (g 6 (g 6 done))
theorem h18 : Safe ct 10 s18 := branch (g 1 (one h19 (g 1 done)))
def s20 := mv s1 2128
def s21 := mv s20 2352
theorem h21 : Safe ct 9 s21 := branch (g 8 (g 7 done))
def s22 := mv s20 2368
theorem h22 : Safe ct 9 s22 := branch (g 7 (g 9 (g 6 done)))
def s23 := mv s20 512
theorem h23 : Safe ct 9 s23 := branch (g 8 (g 11 (g 8 done)))
theorem h20 : Safe ct 10 s20 := branch (g 2 (g 4 (one h21 (g 3 (one h22 (g 1 (g 1 (g 3 (g 4 (g 1 (g 1 (one h23 (g 1 done)))))))))))))
def s24 := mv s1 3152
theorem h24 : Safe ct 10 s24 := branch (g 5 (g 2 (g 7 (g 5 done))))
def s25 := mv s1 512
def s26 := mv s25 2320
theorem h26 : Safe ct 9 s26 := branch (g 1 (g 6 (g 9 done)))
def s27 := mv s25 3344
theorem h27 : Safe ct 9 s27 := branch (g 7 done)
def s28 := mv s25 2336
theorem h28 : Safe ct 9 s28 := branch (g 4 (g 8 (g 7 done)))
def s29 := mv s25 2096
theorem h29 : Safe ct 9 s29 := branch (g 3 (g 10 (g 10 (g 5 done))))
def s30 := mv s25 2352
theorem h30 : Safe ct 9 s30 := branch (g 4 (g 5 (g 8 (g 7 (g 6 done)))))
def s31 := mv s25 2112
theorem h31 : Safe ct 9 s31 := branch (g 1 (g 8 (g 9 (g 6 done))))
def s32 := mv s25 2128
theorem h32 : Safe ct 9 s32 := branch (g 5 (g 8 (g 9 (g 6 done))))
def s33 := mv s25 3105
theorem h33 : Safe ct 9 s33 := branch (g 4 (g 8 (g 10 done)))
def s34 := mv s25 3121
theorem h34 : Safe ct 9 s34 := branch (g 3 (g 7 (g 7 (g 6 done))))
def s35 := mv s25 3378
theorem h35 : Safe ct 9 s35 := branch (g 1 (g 4 (g 6 (g 5 done))))
def s36 := mv s25 3139
theorem h36 : Safe ct 9 s36 := branch (g 3 (g 7 (g 7 (g 7 done))))
def s37 := mv s25 529
theorem h37 : Safe ct 9 s37 := branch (g 9 (g 9 (g 7 done)))
def s38 := mv s25 546
theorem h38 : Safe ct 9 s38 := branch (g 1 (g 8 (g 6 (g 9 (g 7 (g 5 done))))))
def s39 := mv s25 1570
theorem h39 : Safe ct 9 s39 := branch (g 4 (g 4 (g 5 (g 5 (g 5 (g 5 done))))))
def s40 := mv s25 563
theorem h40 : Safe ct 9 s40 := branch (g 3 (g 8 (g 6 (g 9 (g 8 done)))))
def s41 := mv s25 1587
theorem h41 : Safe ct 9 s41 := branch (g 2 (g 5 (g 4 (g 4 (g 5 (g 5 (g 5 done)))))))
def s42 := mv s25 580
theorem h42 : Safe ct 9 s42 := branch (g 4 (g 6 (g 5 (g 8 (g 6 done)))))
def s43 := mv s25 597
theorem h43 : Safe ct 9 s43 := branch (g 2 (g 8 (g 9 (g 6 done))))
theorem h25 : Safe ct 10 s25 := branch (g 1 (one h26 (one h27 (g 1 (one h28 (g 1 (one h29 (g 1 (one h30 (g 1 (one h31 (g 1 (g 2 (one h32 (g 1 (g 1 (g 1 (one h33 (g 1 (one h34 (g 1 (g 1 (g 1 (g 2 (one h35 (g 1 (g 2 (one h36 (g 1 (g 2 (g 2 (one h37 (g 1 (one h38 (one h39 (one h40 (one h41 (one h42 (g 1 (one h43 done))))))))))))))))))))))))))))))))))))))))
def s44 := mv s1 1536
def s45 := mv s44 2368
theorem h45 : Safe ct 9 s45 := branch (g 5 (g 6 (g 6 done)))
def s46 := mv s44 563
theorem h46 : Safe ct 9 s46 := branch (g 1 (g 5 (g 7 (g 7 done))))
theorem h44 : Safe ct 10 s44 := branch (g 1 (g 2 (g 1 (g 2 (g 2 (one h45 (g 2 (g 1 (g 2 (g 1 (g 2 (g 1 (g 2 (g 3 (g 2 (g 3 (g 3 (g 2 (one h46 (g 1 (g 1 (g 1 (g 1 (g 2 done))))))))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h6 (one h9 (one h10 (one h16 (one h18 (g 1 (one h20 (one h24 (one h25 (one h44 done))))))))))))
end A.Pivot.R15
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part15 : FrontPlan.Safe ct 11 (rk.getD 15 blank) := R15.h1
end A.Pivot
namespace A.Pivot.R16
open FrontPlan
def s1 := mv rb 512
def s2 := mv s1 3088
theorem h2 : Safe ct 10 s2 := branch (g 1 (g 2 (g 3 (g 4 (g 5 (g 2 (g 3 done)))))))
def s3 := mv s1 3344
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 3 (g 4 done)))
def s4 := mv s1 3104
def s5 := mv s4 2112
theorem h5 : Safe ct 9 s5 := branch (g 1 (g 9 (g 8 done)))
def s6 := mv s4 2098
theorem h6 : Safe ct 9 s6 := branch (g 3 (g 9 (g 8 done)))
theorem h4 : Safe ct 10 s4 := branch (g 1 (g 2 (one h5 (g 1 (g 3 (g 3 (one h6 (g 2 (g 3 (g 2 (g 2 done)))))))))))
def s7 := mv s1 3120
def s8 := mv s7 2112
theorem h8 : Safe ct 9 s8 := branch (g 1 (g 9 (g 8 done)))
def s9 := mv s7 2384
theorem h9 : Safe ct 9 s9 := branch (g 4 (g 7 (g 5 done)))
def s10 := mv s7 3139
theorem h10 : Safe ct 9 s10 := branch (g 5 (g 6 (g 6 (g 6 done))))
def s11 := mv s7 512
theorem h11 : Safe ct 9 s11 := branch (g 1 (g 6 (g 7 (g 9 done))))
theorem h7 : Safe ct 10 s7 := branch (g 1 (g 2 (g 1 (g 2 (one h8 (g 1 (g 2 (one h9 (g 1 (g 2 (g 3 (g 3 (one h10 (g 1 (g 1 (g 1 (one h11 (g 1 (g 1 done)))))))))))))))))))
def s12 := mv s1 3376
theorem h12 : Safe ct 10 s12 := branch (g 2 (g 2 done))
def s13 := mv s1 3136
def s14 := mv s13 2384
theorem h14 : Safe ct 9 s14 := branch (g 5 (g 7 (g 5 done)))
def s15 := mv s13 3139
theorem h15 : Safe ct 9 s15 := branch (g 3 (g 7 (g 7 done)))
def s16 := mv s13 512
theorem h16 : Safe ct 9 s16 := branch (g 3 (g 7 (g 10 done)))
theorem h13 : Safe ct 10 s13 := branch (g 3 (g 2 (g 3 (one h14 (g 3 (g 4 (one h15 (g 1 (g 2 (one h16 (g 2 done)))))))))))
def s17 := mv s1 3392
theorem h17 : Safe ct 10 s17 := branch (g 3 (g 2 done))
def s18 := mv s1 3105
def s19 := mv s18 2368
theorem h19 : Safe ct 9 s19 := branch (g 3 (g 4 (g 7 (g 5 done))))
def s20 := mv s18 2384
theorem h20 : Safe ct 9 s20 := branch (g 3 (g 7 (g 4 done)))
def s21 := mv s18 2113
theorem h21 : Safe ct 9 s21 := branch (g 8 (g 10 done))
def s22 := mv s18 2114
theorem h22 : Safe ct 9 s22 := branch (g 5 (g 7 (g 8 (g 5 done))))
def s23 := mv s18 3412
theorem h23 : Safe ct 9 s23 := branch (g 1 (g 7 (g 6 done)))
def s24 := mv s18 512
theorem h24 : Safe ct 9 s24 := branch (g 4 (g 6 (g 8 (g 8 done))))
theorem h18 : Safe ct 10 s18 := branch (g 1 (g 3 (g 2 (one h19 (g 1 (g 2 (one h20 (g 1 (g 1 (one h21 (g 3 (one h22 (g 2 (g 1 (one h23 (one h24 (g 1 done)))))))))))))))))
def s25 := mv s1 3121
def s26 := mv s25 2384
theorem h26 : Safe ct 9 s26 := branch (g 1 (g 9 (g 5 done)))
theorem h25 : Safe ct 10 s25 := branch (g 3 (g 5 (one h26 (g 2 (g 4 (g 3 (g 2 done)))))))
def s27 := mv s1 3377
def s28 := mv s27 64
theorem h28 : Safe ct 9 s28 := branch (g 5 (g 4 done))
theorem h27 : Safe ct 10 s27 := branch (g 1 (one h28 (g 1 (g 2 done))))
def s29 := mv s1 3137
def s30 := mv s29 2384
theorem h30 : Safe ct 9 s30 := branch (g 9 (g 8 done))
def s31 := mv s29 512
theorem h31 : Safe ct 9 s31 := branch (g 4 (g 7 (g 10 done)))
theorem h29 : Safe ct 10 s29 := branch (g 4 (g 4 (one h30 (g 1 (g 5 (g 1 (g 1 (one h31 (g 1 done)))))))))
def s32 := mv s1 3393
theorem h32 : Safe ct 10 s32 := branch (g 1 (g 1 (g 1 (g 1 done))))
def s33 := mv s1 3122
def s34 := mv s33 2384
theorem h34 : Safe ct 9 s34 := branch (g 1 (g 8 (g 6 done)))
theorem h33 : Safe ct 10 s33 := branch (g 1 (g 1 (g 4 (g 4 (one h34 (g 5 (g 3 (g 1 (g 1 done)))))))))
def s35 := mv s1 3138
def s36 := mv s35 512
theorem h36 : Safe ct 9 s36 := branch (g 1 (g 6 (g 10 (g 10 done))))
theorem h35 : Safe ct 10 s35 := branch (g 1 (g 4 (g 5 (g 1 (g 3 (g 4 (one h36 (g 1 done))))))))
def s37 := mv s1 3139
def s38 := mv s37 512
theorem h38 : Safe ct 9 s38 := branch (g 4 (g 6 (g 8 (g 9 done))))
theorem h37 : Safe ct 10 s37 := branch (g 5 (g 3 (g 5 (g 3 (g 1 (g 4 (one h38 (g 1 done))))))))
def s39 := mv s1 3395
def s40 := mv s39 2096
theorem h40 : Safe ct 9 s40 := branch (g 1 (g 6 (g 6 (g 10 (g 5 done)))))
def s41 := mv s39 2112
theorem h41 : Safe ct 9 s41 := branch (g 2 (g 7 (g 8 (g 7 done))))
def s42 := mv s39 2128
theorem h42 : Safe ct 9 s42 := branch (g 7 (g 9 (g 8 done)))
def s43 := mv s39 512
theorem h43 : Safe ct 9 s43 := branch (g 2 (g 5 (g 5 (g 6 (g 8 (g 9 (g 5 (g 5 done))))))))
def s44 := mv s39 1536
theorem h44 : Safe ct 9 s44 := branch (g 5 (g 6 (g 6 (g 6 done))))
theorem h39 : Safe ct 10 s39 := branch (one h40 (g 1 (g 2 (one h41 (g 1 (g 2 (one h42 (g 1 (one h43 (one h44 done))))))))))
def s45 := mv s1 512
def s46 := mv s45 3105
theorem h46 : Safe ct 9 s46 := branch (g 1 (g 7 (g 7 (g 6 done))))
theorem h45 : Safe ct 10 s45 := branch (g 2 (g 1 (one h46 (g 2 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 done))))))))))
def s47 := mv s1 1536
def s48 := mv s47 2384
theorem h48 : Safe ct 9 s48 := branch (g 7 (g 5 done))
theorem h47 : Safe ct 10 s47 := branch (g 2 (one h48 (g 1 (g 2 (g 2 (g 2 done))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h7 (one h12 (one h13 (one h17 (one h18 (one h25 (one h27 (one h29 (one h32 (one h33 (one h35 (one h37 (one h39 (one h45 (one h47 done))))))))))))))))))
end A.Pivot.R16
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part16 : FrontPlan.Safe ct 11 (rk.getD 16 blank) := R16.h1
end A.Pivot
namespace A.Pivot.R17
open FrontPlan
def s1 := mv rb 1536
def s2 := mv s1 2080
theorem h2 : Safe ct 10 s2 := branch (g 2 (g 1 (g 4 (g 1 (g 4 (g 4 (g 2 (g 1 (g 2 done)))))))))
def s3 := mv s1 3104
theorem h3 : Safe ct 10 s3 := branch (g 2 (g 2 (g 4 (g 5 done))))
def s4 := mv s1 2336
theorem h4 : Safe ct 10 s4 := branch (g 1 (g 3 (g 4 done)))
def s5 := mv s1 2096
def s6 := mv s5 2112
theorem h6 : Safe ct 9 s6 := branch (g 4 (g 9 (g 8 done)))
def s7 := mv s5 2097
theorem h7 : Safe ct 9 s7 := branch (g 2 (g 7 (g 8 (g 7 done))))
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 1 (g 2 (one h6 (g 1 (g 2 (g 2 (one h7 (g 1 (g 2 (g 2 (g 2 (g 2 (g 1 (g 2 done)))))))))))))))
def s8 := mv s1 3120
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 1 (g 1 (g 2 (g 3 (g 3 (g 4 done)))))))
def s9 := mv s1 2112
def s10 := mv s9 2112
theorem h10 : Safe ct 9 s10 := branch (g 7 (g 6 (g 8 done)))
def s11 := mv s9 2384
theorem h11 : Safe ct 9 s11 := branch (g 7 (g 6 (g 5 done)))
def s12 := mv s9 2386
theorem h12 : Safe ct 9 s12 := branch (g 3 (g 9 (g 3 done)))
def s13 := mv s9 3139
theorem h13 : Safe ct 9 s13 := branch (g 2 (g 4 (g 5 (g 5 (g 5 (g 4 done))))))
def s14 := mv s9 3155
theorem h14 : Safe ct 9 s14 := branch (g 4 (g 5 (g 6 (g 6 done))))
def s15 := mv s9 3156
theorem h15 : Safe ct 9 s15 := branch (g 1 (g 6 (g 5 (g 7 done))))
def s16 := mv s9 512
theorem h16 : Safe ct 9 s16 := branch (g 5 (g 5 (g 7 (g 6 done))))
theorem h9 : Safe ct 10 s9 := branch (g 2 (g 3 (g 1 (g 1 (g 1 (g 1 (one h10 (g 1 (g 1 (g 1 (one h11 (g 2 (g 3 (g 2 (g 2 (one h12 (g 1 (one h13 (one h14 (g 1 (one h15 (one h16 (g 1 (g 1 done))))))))))))))))))))))))
def s17 := mv s1 3136
def s18 := mv s17 2145
theorem h18 : Safe ct 9 s18 := branch (g 4 (g 3 (g 3 (g 6 (g 6 done)))))
theorem h17 : Safe ct 10 s17 := branch (g 1 (g 3 (g 3 (g 1 (g 1 (one h18 (g 2 (g 2 (g 2 (g 2 done))))))))))
def s19 := mv s1 2368
theorem h19 : Safe ct 10 s19 := branch (g 2 (g 2 done))
def s20 := mv s1 2128
def s21 := mv s20 2384
theorem h21 : Safe ct 9 s21 := branch (g 7 (g 8 (g 5 done)))
def s22 := mv s20 3139
theorem h22 : Safe ct 9 s22 := branch (g 4 (g 5 (g 5 (g 5 done))))
def s23 := mv s20 512
theorem h23 : Safe ct 9 s23 := branch (g 3 (g 7 (g 10 done)))
theorem h20 : Safe ct 10 s20 := branch (g 1 (g 1 (g 2 (g 3 (g 2 (g 2 (one h21 (g 1 (g 1 (g 3 (g 3 (g 2 (one h22 (g 1 (g 1 (g 1 (one h23 (g 2 done))))))))))))))))))
def s24 := mv s1 3152
theorem h24 : Safe ct 10 s24 := branch (g 1 (g 3 (g 4 (g 1 (g 1 (g 4 (g 3 (g 3 (g 2 done)))))))))
def s25 := mv s1 2384
theorem h25 : Safe ct 10 s25 := branch (g 3 (g 2 done))
def s26 := mv s1 2081
theorem h26 : Safe ct 10 s26 := branch (g 1 (g 1 (g 1 (g 4 (g 4 done)))))
def s27 := mv s1 2337
theorem h27 : Safe ct 10 s27 := branch (g 1 (g 1 (g 1 (g 2 (g 3 done)))))
def s28 := mv s1 3361
theorem h28 : Safe ct 10 s28 := branch (g 1 (g 1 (g 2 (g 2 (g 4 done)))))
def s29 := mv s1 2097
theorem h29 : Safe ct 10 s29 := branch (g 2 (g 5 done))
def s30 := mv s1 2113
theorem h30 : Safe ct 10 s30 := branch (g 1 (g 2 (g 4 (g 2 (g 2 done)))))
def s31 := mv s1 2369
def s32 := mv s31 512
theorem h32 : Safe ct 9 s32 := branch (g 7 (g 10 (g 9 done)))
theorem h31 : Safe ct 10 s31 := branch (g 3 (g 4 (g 4 (g 1 (g 1 (g 3 (one h32 (g 1 done))))))))
def s33 := mv s1 3393
theorem h33 : Safe ct 10 s33 := branch (g 1 (g 5 (g 2 (g 2 done))))
def s34 := mv s1 2385
def s35 := mv s34 2096
theorem h35 : Safe ct 9 s35 := branch (g 7 (g 7 (g 6 done)))
def s36 := mv s34 2112
theorem h36 : Safe ct 9 s36 := branch (g 4 (g 9 (g 7 done)))
def s37 := mv s34 2384
theorem h37 : Safe ct 9 s37 := branch (g 5 (g 6 done))
def s38 := mv s34 3409
theorem h38 : Safe ct 9 s38 := branch (g 4 (g 5 (g 5 done)))
def s39 := mv s34 512
theorem h39 : Safe ct 9 s39 := branch (g 3 (g 4 (g 3 (g 3 (g 6 (g 4 (g 4 (g 4 (g 4 (g 3 done))))))))))
def s40 := mv s34 1536
theorem h40 : Safe ct 9 s40 := branch (g 3 (g 3 (g 3 (g 4 (g 4 (g 3 (g 3 done)))))))
theorem h34 : Safe ct 10 s34 := branch (g 1 (g 1 (g 1 (one h35 (g 1 (g 2 (one h36 (g 1 (g 1 (g 1 (one h37 (g 1 (g 1 (one h38 (one h39 (one h40 done))))))))))))))))
def s41 := mv s1 3409
def s42 := mv s41 48
theorem h42 : Safe ct 9 s42 := branch (g 4 (g 8 (g 7 done)))
def s43 := mv s41 512
theorem h43 : Safe ct 9 s43 := branch (g 1 (g 5 (g 5 (g 4 (g 5 done)))))
theorem h41 : Safe ct 10 s41 := branch (one h42 (g 1 (g 1 (g 2 (g 3 (g 3 (one h43 (g 1 done))))))))
def s44 := mv s1 3122
def s45 := mv s44 320
theorem h45 : Safe ct 9 s45 := branch (g 1 (g 7 (g 6 (g 5 done))))
def s46 := mv s44 2384
theorem h46 : Safe ct 9 s46 := branch (g 2 (g 4 (g 5 (g 5 (g 5 done)))))
def s47 := mv s44 2400
theorem h47 : Safe ct 9 s47 := branch (g 4 (g 7 (g 4 done)))
def s48 := mv s44 2130
theorem h48 : Safe ct 9 s48 := branch (g 2 (g 6 (g 7 (g 8 done))))
def s49 := mv s44 2388
theorem h49 : Safe ct 9 s49 := branch (g 5 (g 7 (g 7 done)))
def s50 := mv s44 2404
theorem h50 : Safe ct 9 s50 := branch (g 2 (g 5 (g 5 (g 4 done))))
def s51 := mv s44 512
theorem h51 : Safe ct 9 s51 := branch (g 4 (g 5 (g 5 (g 6 (g 5 (g 6 done))))))
theorem h44 : Safe ct 10 s44 := branch (g 1 (g 1 (g 2 (g 4 (one h45 (g 1 (g 2 (g 2 (one h46 (g 1 (g 2 (one h47 (g 2 (g 1 (g 3 (one h48 (g 2 (one h49 (g 1 (one h50 (g 2 (g 1 (one h51 (g 1 done))))))))))))))))))))))))
def s52 := mv s1 3138
def s53 := mv s52 2400
theorem h53 : Safe ct 9 s53 := branch (g 2 (g 7 (g 5 done)))
theorem h52 : Safe ct 10 s52 := branch (g 1 (g 4 (g 3 (g 4 (one h53 (g 1 (g 6 (g 1 (g 1 (g 2 done))))))))))
def s54 := mv s1 3394
def s55 := mv s54 80
theorem h55 : Safe ct 9 s55 := branch (g 1 (g 6 (g 5 done)))
theorem h54 : Safe ct 10 s54 := branch (g 2 (one h55 (g 1 (g 1 (g 2 done)))))
def s56 := mv s1 3154
def s57 := mv s56 320
theorem h57 : Safe ct 9 s57 := branch (g 8 (g 7 (g 6 done)))
def s58 := mv s56 2400
theorem h58 : Safe ct 9 s58 := branch (g 5 (g 7 (g 6 done)))
def s59 := mv s56 512
theorem h59 : Safe ct 9 s59 := branch (g 5 (g 6 (g 7 (g 7 done))))
theorem h56 : Safe ct 10 s56 := branch (g 1 (g 2 (g 5 (one h57 (g 2 (g 2 (g 3 (one h58 (g 5 (g 4 (g 1 (g 2 (one h59 (g 1 done))))))))))))))
def s60 := mv s1 3410
theorem h60 : Safe ct 10 s60 := branch (g 2 (g 1 (g 2 done)))
def s61 := mv s1 3139
def s62 := mv s61 48
theorem h62 : Safe ct 9 s62 := branch (g 6 (g 7 (g 8 done)))
def s63 := mv s61 2400
theorem h63 : Safe ct 9 s63 := branch (g 2 (g 7 (g 5 done)))
theorem h61 : Safe ct 10 s61 := branch (one h62 (g 1 (g 4 (g 3 (g 5 (one h63 (g 6 (g 2 (g 3 done)))))))))
def s64 := mv s1 3155
def s65 := mv s64 320
theorem h65 : Safe ct 9 s65 := branch (g 6 (g 8 (g 7 done)))
def s66 := mv s64 2400
theorem h66 : Safe ct 9 s66 := branch (g 5 (g 7 (g 5 done)))
def s67 := mv s64 512
theorem h67 : Safe ct 9 s67 := branch (g 4 (g 7 (g 5 (g 6 (g 7 done)))))
theorem h64 : Safe ct 10 s64 := branch (g 1 (g 2 (g 5 (one h65 (g 1 (g 1 (g 2 (g 2 (g 3 (one h66 (g 3 (g 4 (g 2 (g 2 (one h67 (g 1 done))))))))))))))))
def s68 := mv s1 3156
theorem h68 : Safe ct 10 s68 := branch (g 1 (g 5 (g 3 (g 4 (g 5 (g 6 (g 4 (g 1 done))))))))
def s69 := mv s1 3412
def s70 := mv s69 48
theorem h70 : Safe ct 9 s70 := branch (g 3 (g 5 (g 6 (g 6 (g 8 (g 6 done))))))
def s71 := mv s69 2128
theorem h71 : Safe ct 9 s71 := branch (g 2 (g 5 (g 5 (g 7 (g 5 done)))))
def s72 := mv s69 2144
theorem h72 : Safe ct 9 s72 := branch (g 1 (g 4 (g 6 (g 4 (g 6 done)))))
def s73 := mv s69 512
theorem h73 : Safe ct 9 s73 := branch (g 1 (g 4 (g 4 (g 3 (g 4 (g 4 (g 5 (g 4 (g 5 (g 4 done))))))))))
theorem h69 : Safe ct 10 s69 := branch (one h70 (g 1 (g 1 (g 5 (g 1 (g 3 (one h71 (g 3 (one h72 (g 1 (one h73 (g 1 done))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h5 (one h8 (one h9 (one h17 (one h19 (one h20 (one h24 (one h25 (one h26 (one h27 (one h28 (one h29 (one h30 (one h31 (one h33 (group [(.cut 4629771063792812224)] (one h34 (one h41 (one h44 (one h52 (one h54 (one h56 (one h60 (one h61 (one h64 (one h68 (one h69 done))))))))))))))))))))))))))))))
end A.Pivot.R17
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part17 : FrontPlan.Safe ct 11 (rk.getD 17 blank) := R17.h1
end A.Pivot
namespace A.Pivot.R18
open FrontPlan
def s1 := mv rb 529
def s2 := mv s1 3344
theorem h2 : Safe ct 10 s2 := branch (g 3 (g 4 (g 5 done)))
def s3 := mv s1 3376
def s4 := mv s3 2128
theorem h4 : Safe ct 9 s4 := branch (g 3 (g 9 (g 9 done)))
def s5 := mv s3 512
theorem h5 : Safe ct 9 s5 := branch (g 2 (g 11 done))
theorem h3 : Safe ct 10 s3 := branch (g 4 (one h4 (g 4 (g 2 (one h5 done)))))
def s6 := mv s1 3392
def s7 := mv s6 2128
theorem h7 : Safe ct 9 s7 := branch (g 4 (g 7 (g 8 done)))
theorem h6 : Safe ct 10 s6 := branch (g 4 (one h7 (g 3 (g 1 (g 1 done)))))
def s8 := mv s1 3105
theorem h8 : Safe ct 10 s8 := branch (g 3 (g 3 (g 4 (g 5 done))))
def s9 := mv s1 3121
def s10 := mv s9 2384
theorem h10 : Safe ct 9 s10 := branch (g 7 (g 7 done))
theorem h9 : Safe ct 10 s9 := branch (g 5 (one h10 (g 1 (g 3 (g 2 (g 2 (g 1 (g 1 (g 1 (g 2 (g 1 (g 1 done))))))))))))
def s11 := mv s1 3377
def s12 := mv s11 2128
theorem h12 : Safe ct 9 s12 := branch (g 3 (g 8 (g 9 done)))
def s13 := mv s11 512
theorem h13 : Safe ct 9 s13 := branch (g 5 (g 6 (g 8 (g 10 (g 7 done)))))
theorem h11 : Safe ct 10 s11 := branch (g 2 (g 1 (g 1 (one h12 (g 2 (g 2 (g 2 (one h13 (g 1 done)))))))))
def s14 := mv s1 3137
theorem h14 : Safe ct 10 s14 := branch (g 1 (g 3 (g 3 (g 3 (g 4 (g 3 done))))))
def s15 := mv s1 3393
def s16 := mv s15 2112
theorem h16 : Safe ct 9 s16 := branch (g 3 (g 10 (g 9 done)))
def s17 := mv s15 2128
theorem h17 : Safe ct 9 s17 := branch (g 1 (g 7 (g 9 (g 6 done))))
def s18 := mv s15 512
theorem h18 : Safe ct 9 s18 := branch (g 1 (g 4 (g 4 (g 3 (g 5 (g 7 (g 6 (g 4 (g 3 (g 2 done))))))))))
def s19 := mv s15 1536
theorem h19 : Safe ct 9 s19 := branch (g 1 (g 4 (g 3 (g 2 (g 4 (g 4 (g 4 done)))))))
theorem h15 : Safe ct 10 s15 := branch (g 1 (g 1 (one h16 (g 1 (one h17 (g 1 (g 2 (g 1 (one h18 (one h19 done))))))))))
def s20 := mv s1 3122
def s21 := mv s20 2368
theorem h21 : Safe ct 9 s21 := branch (g 2 (g 9 (g 9 done)))
def s22 := mv s20 512
theorem h22 : Safe ct 9 s22 := branch (g 4 (g 8 (g 10 done)))
theorem h20 : Safe ct 10 s20 := branch (g 4 (one h21 (g 3 (g 1 (g 3 (g 3 (g 1 (one h22 (g 1 done)))))))))
def s23 := mv s1 3138
def s24 := mv s23 2368
theorem h24 : Safe ct 9 s24 := branch (g 2 (g 9 (g 7 done)))
theorem h23 : Safe ct 10 s23 := branch (g 4 (one h24 (g 2 (g 2 (g 3 (g 4 (g 1 (g 1 done))))))))
def s25 := mv s1 3139
def s26 := mv s25 304
theorem h26 : Safe ct 9 s26 := branch (g 8 (g 4 done))
def s27 := mv s25 2368
theorem h27 : Safe ct 9 s27 := branch (g 1 (g 9 (g 8 done)))
def s28 := mv s25 512
theorem h28 : Safe ct 9 s28 := branch (g 3 (g 6 (g 6 (g 8 (g 7 done)))))
theorem h25 : Safe ct 10 s25 := branch (one h26 (g 1 (g 1 (g 1 (g 2 (one h27 (g 1 (g 3 (g 3 (g 2 (g 3 (one h28 (g 1 done)))))))))))))
def s29 := mv s1 3395
def s30 := mv s29 2128
theorem h30 : Safe ct 9 s30 := branch (g 3 (g 10 (g 9 done)))
def s31 := mv s29 512
theorem h31 : Safe ct 9 s31 := branch (g 1 (g 5 (g 4 (g 3 (g 7 (g 8 (g 6 (g 4 done))))))))
def s32 := mv s29 1536
theorem h32 : Safe ct 9 s32 := branch (g 3 (g 6 (g 7 (g 5 done))))
theorem h29 : Safe ct 10 s29 := branch (g 2 (g 1 (g 1 (g 2 (one h30 (g 1 (one h31 (one h32 done))))))))
def s33 := mv s1 512
theorem h33 : Safe ct 10 s33 := branch (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 done))))))
def s34 := mv s1 529
def s35 := mv s34 3120
theorem h35 : Safe ct 9 s35 := branch (g 3 (g 5 (g 8 (g 7 done))))
def s36 := mv s34 3136
theorem h36 : Safe ct 9 s36 := branch (g 4 (g 8 (g 7 done)))
def s37 := mv s34 3139
theorem h37 : Safe ct 9 s37 := branch (g 5 (g 9 (g 7 done)))
def s38 := mv s34 3395
theorem h38 : Safe ct 9 s38 := branch (g 6 (g 4 done))
theorem h34 : Safe ct 10 s34 := branch (g 1 (g 1 (one h35 (g 1 (one h36 (g 2 (g 1 (g 1 (g 1 (one h37 (one h38 (g 1 (g 2 done)))))))))))))
def s39 := mv s1 1553
def s40 := mv s39 2112
theorem h40 : Safe ct 9 s40 := branch (g 4 (g 5 (g 5 (g 8 (g 5 done)))))
def s41 := mv s39 2128
theorem h41 : Safe ct 9 s41 := branch (g 4 (g 6 (g 8 (g 6 done))))
def s42 := mv s39 2369
theorem h42 : Safe ct 9 s42 := branch (g 8 (g 7 done))
def s43 := mv s39 2385
theorem h43 : Safe ct 9 s43 := branch (g 2 (g 7 (g 5 done)))
def s44 := mv s39 3156
theorem h44 : Safe ct 9 s44 := branch (g 7 (g 6 (g 10 done)))
theorem h39 : Safe ct 10 s39 := branch (g 1 (g 1 (g 1 (one h40 (g 2 (one h41 (g 1 (g 4 (one h42 (g 2 (one h43 (g 1 (g 2 (g 1 (g 1 (one h44 (g 1 (g 1 done))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h6 (one h8 (one h9 (one h11 (one h14 (one h15 (one h20 (one h23 (one h25 (one h29 (one h33 (one h34 (one h39 done)))))))))))))))
end A.Pivot.R18
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part18 : FrontPlan.Safe ct 11 (rk.getD 18 blank) := R18.h1
end A.Pivot
namespace A.Pivot.R19
open FrontPlan
def s1 := mv rb 1553
def s2 := mv s1 2336
theorem h2 : Safe ct 10 s2 := branch (g 5 (g 4 (g 4 done)))
def s3 := mv s1 2368
def s4 := mv s3 2128
theorem h4 : Safe ct 9 s4 := branch (g 9 (g 9 done))
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 4 (one h4 (g 4 (g 1 (g 1 done))))))
def s5 := mv s1 2384
def s6 := mv s5 2128
theorem h6 : Safe ct 9 s6 := branch (g 2 (g 8 (g 6 done)))
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 3 (one h6 (g 3 (g 1 (g 1 done))))))
def s7 := mv s1 2081
theorem h7 : Safe ct 10 s7 := branch (g 2 (g 4 (g 1 (g 1 (g 6 (g 3 done))))))
def s8 := mv s1 2097
def s9 := mv s8 2352
theorem h9 : Safe ct 9 s9 := branch (g 7 (g 7 done))
def s10 := mv s8 2368
theorem h10 : Safe ct 9 s10 := branch (g 7 (g 8 done))
def s11 := mv s8 2113
theorem h11 : Safe ct 9 s11 := branch (g 2 (g 7 (g 10 done)))
theorem h8 : Safe ct 10 s8 := branch (g 2 (one h9 (g 2 (one h10 (g 2 (g 1 (g 1 (one h11 (g 2 (g 1 (g 1 (g 1 (g 1 done)))))))))))))
def s12 := mv s1 2113
theorem h12 : Safe ct 10 s12 := branch (g 1 (g 2 (g 3 (g 1 (g 3 (g 2 (g 2 (g 2 done))))))))
def s13 := mv s1 2129
def s14 := mv s13 2352
theorem h14 : Safe ct 9 s14 := branch (g 2 (g 8 (g 8 done)))
theorem h13 : Safe ct 10 s13 := branch (g 2 (one h14 (g 3 (g 2 (g 5 (g 3 done))))))
def s15 := mv s1 3138
theorem h15 : Safe ct 10 s15 := branch (g 2 (g 2 (g 3 (g 3 (g 3 (g 1 (g 2 done)))))))
def s16 := mv s1 3394
def s17 := mv s16 512
theorem h17 : Safe ct 9 s17 := branch (g 3 (g 6 (g 7 (g 7 done))))
theorem h16 : Safe ct 10 s16 := branch (g 1 (g 2 (g 2 (g 2 (g 3 (g 3 (one h17 (g 1 done))))))))
def s18 := mv s1 3410
def s19 := mv s18 512
theorem h19 : Safe ct 9 s19 := branch (g 4 (g 3 (g 4 (g 5 (g 4 (g 5 done))))))
theorem h18 : Safe ct 10 s18 := branch (g 2 (g 1 (g 1 (g 2 (g 1 (g 1 (g 3 (one h19 (g 1 done)))))))))
def s20 := mv s1 3139
theorem h20 : Safe ct 10 s20 := branch (g 1 (g 3 (g 4 (g 5 (g 4 done)))))
def s21 := mv s1 3155
theorem h21 : Safe ct 10 s21 := branch (g 2 (g 4 (g 4 (g 7 done))))
def s22 := mv s1 3156
def s23 := mv s22 512
theorem h23 : Safe ct 9 s23 := branch (g 2 (g 6 (g 7 (g 8 done))))
theorem h22 : Safe ct 10 s22 := branch (g 1 (g 1 (g 3 (g 2 (g 4 (g 5 (g 3 (one h23 (g 1 done)))))))))
def s24 := mv s1 3412
def s25 := mv s24 64
theorem h25 : Safe ct 9 s25 := branch (g 1 (g 9 (g 10 done)))
def s26 := mv s24 512
theorem h26 : Safe ct 9 s26 := branch (g 2 (g 5 (g 6 (g 6 (g 6 done)))))
theorem h24 : Safe ct 10 s24 := branch (g 2 (one h25 (g 2 (g 2 (g 3 (one h26 (g 1 done)))))))
def s27 := mv s1 546
theorem h27 : Safe ct 10 s27 := branch (g 1 (g 2 (g 1 (g 1 (g 2 (g 1 (g 1 (g 2 (g 2 (g 1 (g 1 done)))))))))))
def s28 := mv s1 1570
def s29 := mv s28 2128
theorem h29 : Safe ct 9 s29 := branch (g 3 (g 7 (g 6 done)))
theorem h28 : Safe ct 10 s28 := branch (g 1 (g 2 (one h29 (g 1 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 1 (g 2 (g 3 done)))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h5 (one h7 (one h8 (one h12 (one h13 (group [(.cut 4665800408420073664)] (one h15 (one h16 (group [(.cut 4629771063792812224)] (one h18 (one h20 (one h21 (one h22 (one h24 (one h27 (one h28 done))))))))))))))))))
end A.Pivot.R19
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part19 : FrontPlan.Safe ct 11 (rk.getD 19 blank) := R19.h1
end A.Pivot
namespace A.Pivot.R20
open FrontPlan
def s1 := mv rb 546
def s2 := mv s1 3105
theorem h2 : Safe ct 10 s2 := branch (g 3 (g 2 (g 5 (g 3 done))))
def s3 := mv s1 3361
theorem h3 : Safe ct 10 s3 := branch (g 1 (g 2 (g 3 done)))
def s4 := mv s1 3121
theorem h4 : Safe ct 10 s4 := branch (g 1 (g 4 (g 2 (g 3 (g 3 (g 2 (g 3 (g 3 done))))))))
def s5 := mv s1 3377
def s6 := mv s5 512
theorem h6 : Safe ct 9 s6 := branch (g 1 (g 8 (g 11 (g 8 done))))
theorem h5 : Safe ct 10 s5 := branch (g 2 (g 4 (g 3 (g 3 (one h6 (g 1 done))))))
def s7 := mv s1 3137
theorem h7 : Safe ct 10 s7 := branch (g 5 (g 4 (g 7 done)))
def s8 := mv s1 3393
def s9 := mv s8 2128
theorem h9 : Safe ct 9 s9 := branch (g 7 (g 7 (g 10 done)))
def s10 := mv s8 512
theorem h10 : Safe ct 9 s10 := branch (g 1 (g 4 (g 5 (g 3 (g 7 (g 6 (g 6 (g 4 (g 3 done)))))))))
def s11 := mv s8 1536
theorem h11 : Safe ct 9 s11 := branch (g 1 (g 3 (g 3 (g 3 (g 4 (g 4 (g 3 done)))))))
theorem h8 : Safe ct 10 s8 := branch (g 1 (g 3 (one h9 (g 1 (g 1 (g 2 (g 1 (one h10 (one h11 done)))))))))
def s12 := mv s1 3122
theorem h12 : Safe ct 10 s12 := branch (g 1 (g 3 (g 1 (g 4 (g 2 (g 1 done))))))
def s13 := mv s1 3378
theorem h13 : Safe ct 10 s13 := branch (g 2 (g 2 done))
def s14 := mv s1 3138
theorem h14 : Safe ct 10 s14 := branch (g 1 (g 2 (g 4 (g 4 done))))
def s15 := mv s1 3394
theorem h15 : Safe ct 10 s15 := branch (g 1 (g 1 (g 1 done)))
def s16 := mv s1 3139
theorem h16 : Safe ct 10 s16 := branch (g 2 (g 2 (g 3 (g 5 (g 4 (g 2 done))))))
def s17 := mv s1 3395
def s18 := mv s17 512
theorem h18 : Safe ct 9 s18 := branch (g 2 (g 7 (g 9 (g 7 (g 5 done)))))
theorem h17 : Safe ct 10 s17 := branch (g 1 (g 2 (g 2 (g 3 (one h18 (g 1 done))))))
def s19 := mv s1 529
def s20 := mv s19 3120
theorem h20 : Safe ct 9 s20 := branch (g 5 (g 9 (g 8 done)))
theorem h19 : Safe ct 10 s19 := branch (g 2 (one h20 (g 3 (g 3 (g 2 (g 1 (g 1 (g 1 done))))))))
def s21 := mv s1 1553
def s22 := mv s21 2112
theorem h22 : Safe ct 9 s22 := branch (g 6 (g 6 (g 9 (g 6 done))))
def s23 := mv s21 2385
theorem h23 : Safe ct 9 s23 := branch (g 3 (g 7 (g 5 done)))
theorem h21 : Safe ct 10 s21 := branch (g 3 (one h22 (g 1 (g 2 (g 3 (g 3 (g 1 (g 2 (one h23 (g 1 (g 2 (g 2 (g 1 (g 1 done))))))))))))))
def s24 := mv s1 546
def s25 := mv s24 1570
theorem h25 : Safe ct 9 s25 := branch (g 2 (g 8 (g 9 done)))
theorem h24 : Safe ct 10 s24 := branch (g 2 (g 2 (g 2 (g 1 (g 1 (g 2 (g 1 (one h25 done))))))))
def s26 := mv s1 1570
theorem h26 : Safe ct 10 s26 := branch (g 2 (g 4 (g 3 (g 3 (g 2 done)))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h5 (one h7 (one h8 (one h12 (one h13 (one h14 (one h15 (one h16 (one h17 (one h19 (one h21 (one h24 (one h26 done))))))))))))))))
end A.Pivot.R20
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part20 : FrontPlan.Safe ct 11 (rk.getD 20 blank) := R20.h1
end A.Pivot
namespace A.Pivot.R21
open FrontPlan
def s1 := mv rb 563
def s2 := mv s1 3088
def s3 := mv s2 2384
theorem h3 : Safe ct 9 s3 := branch (g 4 (g 8 (g 5 done)))
theorem h2 : Safe ct 10 s2 := branch (g 1 (g 4 (one h3 (g 3 (g 2 (g 2 (g 2 (g 4 (g 1 (g 2 (g 4 (g 1 (g 1 (g 1 done))))))))))))))
def s4 := mv s1 3344
def s5 := mv s4 48
theorem h5 : Safe ct 9 s5 := branch (g 1 (g 5 (g 7 (g 4 done))))
def s6 := mv s4 1072
theorem h6 : Safe ct 9 s6 := branch (g 3 (g 6 (g 6 done)))
def s7 := mv s4 2096
theorem h7 : Safe ct 9 s7 := branch (g 1 (g 7 (g 5 (g 6 (g 7 (g 5 done))))))
def s8 := mv s4 3120
theorem h8 : Safe ct 9 s8 := branch (g 5 (g 6 (g 5 done)))
def s9 := mv s4 2128
theorem h9 : Safe ct 9 s9 := branch (g 1 (g 6 (g 3 (g 6 (g 10 (g 6 done))))))
def s10 := mv s4 2386
theorem h10 : Safe ct 9 s10 := branch (g 1 (g 5 (g 7 (g 3 done))))
def s11 := mv s4 3410
theorem h11 : Safe ct 9 s11 := branch (g 3 (g 5 (g 5 done)))
def s12 := mv s4 3139
theorem h12 : Safe ct 9 s12 := branch (g 2 (g 7 (g 8 done)))
def s13 := mv s4 3155
theorem h13 : Safe ct 9 s13 := branch (g 1 (g 6 (g 5 (g 6 done))))
def s14 := mv s4 512
theorem h14 : Safe ct 9 s14 := branch (g 7 (g 8 (g 8 done)))
theorem h4 : Safe ct 10 s4 := branch (one h5 (one h6 (one h7 (one h8 (g 1 (g 3 (one h9 (g 1 (g 1 (g 3 (g 1 (one h10 (one h11 (one h12 (one h13 (g 1 (g 1 (one h14 (g 1 (g 2 done))))))))))))))))))))
def s15 := mv s1 3104
def s16 := mv s15 2352
theorem h16 : Safe ct 9 s16 := branch (g 6 (g 6 (g 7 (g 6 done))))
def s17 := mv s15 2112
theorem h17 : Safe ct 9 s17 := branch (g 6 (g 9 (g 5 done)))
def s18 := mv s15 2128
theorem h18 : Safe ct 9 s18 := branch (g 1 (g 8 (g 8 done)))
def s19 := mv s15 2384
theorem h19 : Safe ct 9 s19 := branch (g 3 (g 8 (g 5 done)))
def s20 := mv s15 3411
theorem h20 : Safe ct 9 s20 := branch (g 4 (g 5 (g 5 done)))
def s21 := mv s15 563
theorem h21 : Safe ct 9 s21 := branch (g 9 (g 8 (g 8 done)))
def s22 := mv s15 1587
theorem h22 : Safe ct 9 s22 := branch (g 1 (g 7 (g 5 (g 6 (g 6 done)))))
theorem h15 : Safe ct 10 s15 := branch (g 2 (one h16 (g 1 (one h17 (g 1 (one h18 (g 1 (one h19 (g 2 (g 2 (g 1 (g 1 (g 2 (g 3 (g 2 (one h20 (g 1 (g 2 (g 2 (g 1 (one h21 (one h22 (g 1 done)))))))))))))))))))))))
def s23 := mv s1 3360
theorem h23 : Safe ct 10 s23 := branch (g 1 (g 2 (g 5 done)))
def s24 := mv s1 3120
def s25 := mv s24 2352
theorem h25 : Safe ct 9 s25 := branch (g 4 (g 5 (g 6 (g 5 done))))
def s26 := mv s24 2112
theorem h26 : Safe ct 9 s26 := branch (g 5 (g 9 (g 6 done)))
def s27 := mv s24 2128
theorem h27 : Safe ct 9 s27 := branch (g 4 (g 10 (g 7 done)))
def s28 := mv s24 3411
theorem h28 : Safe ct 9 s28 := branch (g 1 (g 5 (g 5 (g 5 done))))
def s29 := mv s24 563
theorem h29 : Safe ct 9 s29 := branch (g 8 (g 10 (g 8 done)))
def s30 := mv s24 1587
theorem h30 : Safe ct 9 s30 := branch (g 5 (g 6 (g 4 (g 5 (g 6 done)))))
def s31 := mv s24 580
theorem h31 : Safe ct 9 s31 := branch (g 5 (g 8 (g 7 done)))
theorem h24 : Safe ct 10 s24 := branch (g 2 (one h25 (g 1 (one h26 (g 3 (one h27 (g 1 (g 1 (g 4 (g 2 (g 1 (g 1 (one h28 (g 1 (g 2 (g 3 (one h29 (one h30 (one h31 (g 1 done))))))))))))))))))))
def s32 := mv s1 3136
def s33 := mv s32 304
theorem h33 : Safe ct 9 s33 := branch (g 2 (g 5 (g 7 (g 3 done))))
def s34 := mv s32 2352
theorem h34 : Safe ct 9 s34 := branch (g 6 (g 5 (g 7 (g 8 (g 4 done)))))
def s35 := mv s32 2128
theorem h35 : Safe ct 9 s35 := branch (g 4 (g 10 (g 7 done)))
def s36 := mv s32 3139
theorem h36 : Safe ct 9 s36 := branch (g 6 (g 8 (g 7 done)))
def s37 := mv s32 512
theorem h37 : Safe ct 9 s37 := branch (g 2 (g 7 (g 10 done)))
def s38 := mv s32 563
theorem h38 : Safe ct 9 s38 := branch (g 2 (g 9 (g 11 (g 7 done))))
def s39 := mv s32 1587
theorem h39 : Safe ct 9 s39 := branch (g 3 (g 6 (g 4 (g 6 (g 6 done)))))
def s40 := mv s32 580
theorem h40 : Safe ct 9 s40 := branch (g 1 (g 5 (g 6 (g 7 (g 5 done)))))
def s41 := mv s32 1604
theorem h41 : Safe ct 9 s41 := branch (g 3 (g 6 (g 7 done)))
def s42 := mv s32 597
theorem h42 : Safe ct 9 s42 := branch (g 3 (g 11 (g 7 done)))
theorem h32 : Safe ct 10 s32 := branch (g 2 (one h33 (g 1 (one h34 (g 1 (g 1 (g 3 (one h35 (g 1 (g 3 (g 1 (g 3 (g 3 (one h36 (g 1 (g 2 (one h37 (g 3 (one h38 (one h39 (one h40 (one h41 (one h42 done)))))))))))))))))))))))
def s43 := mv s1 3392
def s44 := mv s43 2112
theorem h44 : Safe ct 9 s44 := branch (g 7 (g 9 (g 7 done)))
def s45 := mv s43 512
theorem h45 : Safe ct 9 s45 := branch (g 7 (g 7 (g 9 (g 6 done))))
theorem h43 : Safe ct 10 s43 := branch (g 1 (g 3 (one h44 (g 1 (g 3 (g 2 (g 1 (one h45 (g 1 done)))))))))
def s46 := mv s1 3105
def s47 := mv s46 2352
theorem h47 : Safe ct 9 s47 := branch (g 1 (g 7 (g 9 done)))
def s48 := mv s46 2384
theorem h48 : Safe ct 9 s48 := branch (g 3 (g 6 (g 4 done)))
theorem h46 : Safe ct 10 s46 := branch (g 1 (one h47 (g 3 (one h48 (g 3 (g 2 (g 2 (g 2 (g 3 done)))))))))
def s49 := mv s1 3361
def s50 := mv s49 2096
theorem h50 : Safe ct 9 s50 := branch (g 3 (g 5 (g 7 (g 8 (g 6 done)))))
def s51 := mv s49 2112
theorem h51 : Safe ct 9 s51 := branch (g 1 (g 8 (g 9 done)))
def s52 := mv s49 2128
theorem h52 : Safe ct 9 s52 := branch (g 3 (g 7 (g 8 done)))
theorem h49 : Safe ct 10 s49 := branch (one h50 (one h51 (one h52 (g 2 (g 3 done)))))
def s53 := mv s1 3121
theorem h53 : Safe ct 10 s53 := branch (g 1 (g 5 (g 3 (g 5 (g 5 done)))))
def s54 := mv s1 3137
def s55 := mv s54 2352
theorem h55 : Safe ct 9 s55 := branch (g 8 (g 10 done))
theorem h54 : Safe ct 10 s54 := branch (g 1 (one h55 (g 2 (g 4 (g 2 (g 5 (g 3 (g 3 done))))))))
def s56 := mv s1 3393
def s57 := mv s56 2096
theorem h57 : Safe ct 9 s57 := branch (g 4 (g 4 (g 5 (g 5 (g 9 (g 6 (g 5 (g 3 done))))))))
def s58 := mv s56 3120
theorem h58 : Safe ct 9 s58 := branch (g 1 (g 3 (g 4 (g 4 (g 4 (g 4 (g 4 (g 3 done))))))))
def s59 := mv s56 2112
theorem h59 : Safe ct 9 s59 := branch (g 1 (g 6 (g 4 (g 7 (g 5 done)))))
def s60 := mv s56 2128
theorem h60 : Safe ct 9 s60 := branch (g 8 (g 7 (g 8 done)))
def s61 := mv s56 512
theorem h61 : Safe ct 9 s61 := branch (g 1 (g 3 (g 3 (g 3 (g 2 (g 3 (g 4 (g 4 (g 6 (g 5 (g 5 (g 3 (g 4 done)))))))))))))
def s62 := mv s56 1536
theorem h62 : Safe ct 9 s62 := branch (g 2 (g 3 (g 3 (g 3 (g 3 (g 4 (g 3 (g 3 done))))))))
theorem h56 : Safe ct 10 s56 := branch (one h57 (one h58 (g 1 (g 1 (one h59 (g 1 (g 2 (one h60 (g 1 (g 1 (one h61 (one h62 done))))))))))))
def s63 := mv s1 3122
def s64 := mv s63 2096
theorem h64 : Safe ct 9 s64 := branch (g 4 (g 10 (g 6 done)))
def s65 := mv s63 2368
theorem h65 : Safe ct 9 s65 := branch (g 6 (g 7 (g 5 done)))
def s66 := mv s63 3412
theorem h66 : Safe ct 9 s66 := branch (g 3 (g 6 (g 5 done)))
def s67 := mv s63 512
theorem h67 : Safe ct 9 s67 := branch (g 5 (g 9 (g 8 done)))
theorem h63 : Safe ct 10 s63 := branch (one h64 (g 1 (g 4 (one h65 (g 1 (g 2 (g 1 (g 1 (g 4 (one h66 (one h67 (g 2 (g 1 done)))))))))))))
def s68 := mv s1 3138
def s69 := mv s68 2096
theorem h69 : Safe ct 9 s69 := branch (g 3 (g 9 (g 7 done)))
def s70 := mv s68 2368
theorem h70 : Safe ct 9 s70 := branch (g 1 (g 6 (g 8 (g 4 done))))
def s71 := mv s68 512
theorem h71 : Safe ct 9 s71 := branch (g 5 (g 9 (g 7 done)))
theorem h68 : Safe ct 10 s68 := branch (one h69 (g 1 (g 1 (g 3 (one h70 (g 1 (g 3 (g 3 (one h71 (g 1 (g 1 (g 1 done))))))))))))
def s72 := mv s1 3394
def s73 := mv s72 2096
theorem h73 : Safe ct 9 s73 := branch (g 5 (g 6 (g 8 (g 6 done))))
def s74 := mv s72 2112
theorem h74 : Safe ct 9 s74 := branch (g 6 (g 10 done))
def s75 := mv s72 2128
theorem h75 : Safe ct 9 s75 := branch (g 2 (g 9 (g 7 done)))
theorem h72 : Safe ct 10 s72 := branch (one h73 (one h74 (one h75 done)))
def s76 := mv s1 3139
def s77 := mv s76 2096
theorem h77 : Safe ct 9 s77 := branch (g 3 (g 11 (g 7 done)))
def s78 := mv s76 2368
theorem h78 : Safe ct 9 s78 := branch (g 6 (g 8 (g 5 done)))
def s79 := mv s76 512
theorem h79 : Safe ct 9 s79 := branch (g 4 (g 9 (g 11 done)))
theorem h76 : Safe ct 10 s76 := branch (one h77 (g 1 (g 4 (one h78 (g 1 (g 3 (g 4 (one h79 (g 3 done)))))))))
def s80 := mv s1 512
def s81 := mv s80 3393
theorem h81 : Safe ct 9 s81 := branch (g 1 (g 9 (g 4 done)))
def s82 := mv s80 512
theorem h82 : Safe ct 9 s82 := branch (g 7 (g 9 (g 7 done)))
theorem h80 : Safe ct 10 s80 := branch (g 1 (g 2 (g 2 (g 2 (one h81 (g 1 (one h82 (g 1 done))))))))
def s83 := mv s1 1536
def s84 := mv s83 3410
theorem h84 : Safe ct 9 s84 := branch (g 6 (g 5 (g 4 done)))
theorem h83 : Safe ct 10 s83 := branch (g 1 (g 4 (g 3 (g 3 (g 2 (g 3 (one h84 (g 1 done))))))))
def s85 := mv s1 529
def s86 := mv s85 3088
theorem h86 : Safe ct 9 s86 := branch (g 4 (g 11 (g 10 done)))
def s87 := mv s85 3136
theorem h87 : Safe ct 9 s87 := branch (g 5 (g 10 (g 7 done)))
def s88 := mv s85 3122
theorem h88 : Safe ct 9 s88 := branch (g 5 (g 9 (g 8 done)))
def s89 := mv s85 3138
theorem h89 : Safe ct 9 s89 := branch (g 1 (g 8 (g 9 done)))
def s90 := mv s85 3139
theorem h90 : Safe ct 9 s90 := branch (g 1 (g 9 (g 9 done)))
def s91 := mv s85 512
theorem h91 : Safe ct 9 s91 := branch (g 4 (g 8 done))
theorem h85 : Safe ct 10 s85 := branch (one h86 (g 1 (g 2 (g 1 (one h87 (g 1 (g 2 (one h88 (one h89 (g 1 (one h90 (one h91 (g 1 (g 1 (g 1 done)))))))))))))))
def s92 := mv s1 1553
def s93 := mv s92 2080
theorem h93 : Safe ct 9 s93 := branch (g 3 (g 6 (g 9 (g 8 done))))
def s94 := mv s92 2096
theorem h94 : Safe ct 9 s94 := branch (g 3 (g 7 (g 10 done)))
def s95 := mv s92 2112
theorem h95 : Safe ct 9 s95 := branch (g 6 (g 8 (g 10 done)))
def s96 := mv s92 2128
theorem h96 : Safe ct 9 s96 := branch (g 5 (g 7 (g 9 (g 7 done))))
def s97 := mv s92 2337
theorem h97 : Safe ct 9 s97 := branch (g 4 (g 6 (g 9 done)))
def s98 := mv s92 2385
theorem h98 : Safe ct 9 s98 := branch (g 5 (g 7 (g 4 done)))
def s99 := mv s92 3139
theorem h99 : Safe ct 9 s99 := branch (g 3 (g 6 (g 5 (g 7 done))))
def s100 := mv s92 3156
theorem h100 : Safe ct 9 s100 := branch (g 4 (g 7 (g 7 done)))
theorem h92 : Safe ct 10 s92 := branch (one h93 (g 1 (g 1 (one h94 (g 2 (one h95 (g 1 (one h96 (g 2 (one h97 (g 1 (g 2 (g 3 (one h98 (g 1 (g 2 (one h99 (g 1 (g 1 (one h100 (g 2 done)))))))))))))))))))))
def s101 := mv s1 546
def s102 := mv s101 3361
theorem h102 : Safe ct 9 s102 := branch (g 1 (g 6 (g 8 (g 6 done))))
def s103 := mv s101 3394
theorem h103 : Safe ct 9 s103 := branch (g 1 (g 5 (g 4 done)))
def s104 := mv s101 529
theorem h104 : Safe ct 9 s104 := branch (g 5 (g 5 done))
def s105 := mv s101 1553
theorem h105 : Safe ct 9 s105 := branch (g 1 (g 8 (g 7 done)))
def s106 := mv s101 546
theorem h106 : Safe ct 9 s106 := branch (g 7 (g 7 done))
def s107 := mv s101 1570
theorem h107 : Safe ct 9 s107 := branch (g 1 (g 6 (g 8 (g 7 done))))
theorem h101 : Safe ct 10 s101 := branch (g 1 (g 1 (g 1 (one h102 (g 1 (g 1 (g 1 (one h103 (g 1 (g 1 (one h104 (one h105 (one h106 (one h107 done))))))))))))))
def s108 := mv s1 1570
theorem h108 : Safe ct 10 s108 := branch (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 3 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 done))))))))))))))
def s109 := mv s1 563
def s110 := mv s109 3361
theorem h110 : Safe ct 9 s110 := branch (g 1 (g 7 (g 7 done)))
def s111 := mv s109 3394
theorem h111 : Safe ct 9 s111 := branch (g 5 (g 6 done))
def s112 := mv s109 546
theorem h112 : Safe ct 9 s112 := branch (g 6 (g 8 done))
def s113 := mv s109 1570
theorem h113 : Safe ct 9 s113 := branch (g 5 (g 9 (g 9 done)))
def s114 := mv s109 563
theorem h114 : Safe ct 9 s114 := branch (g 6 (g 6 done))
theorem h109 : Safe ct 10 s109 := branch (one h110 (g 2 (g 1 (g 2 (one h111 (g 1 (g 2 (g 1 (one h112 (one h113 (one h114 (g 1 done))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h15 (one h23 (one h24 (one h32 (one h43 (one h46 (one h49 (one h53 (one h54 (one h56 (one h63 (one h68 (one h72 (one h76 (one h80 (one h83 (one h85 (one h92 (one h101 (one h108 (one h109 done)))))))))))))))))))))))
end A.Pivot.R21
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part21 : FrontPlan.Safe ct 11 (rk.getD 21 blank) := R21.h1
end A.Pivot
namespace A.Pivot.R22
open FrontPlan
def s1 := mv rb 1587
def s2 := mv s1 2080
def s3 := mv s2 2384
theorem h3 : Safe ct 9 s3 := branch (g 3 (g 9 (g 6 done)))
theorem h2 : Safe ct 10 s2 := branch (g 4 (g 4 (one h3 (g 2 (g 6 (g 5 (g 1 (g 3 (g 2 (g 2 (g 2 done)))))))))))
def s4 := mv s1 3104
theorem h4 : Safe ct 10 s4 := branch (g 6 (g 3 (g 2 (g 3 (g 3 (g 5 (g 6 (g 4 (g 1 (g 2 done))))))))))
def s5 := mv s1 2336
def s6 := mv s5 48
theorem h6 : Safe ct 9 s6 := branch (g 1 (g 4 (g 2 (g 6 (g 5 done)))))
def s7 := mv s5 1072
theorem h7 : Safe ct 9 s7 := branch (g 7 (g 7 (g 5 done)))
def s8 := mv s5 2096
theorem h8 : Safe ct 9 s8 := branch (g 4 (g 6 (g 4 (g 5 (g 5 (g 6 (g 4 done)))))))
def s9 := mv s5 3120
theorem h9 : Safe ct 9 s9 := branch (g 3 (g 4 (g 3 (g 5 (g 5 done)))))
def s10 := mv s5 2128
theorem h10 : Safe ct 9 s10 := branch (g 3 (g 5 (g 6 (g 7 (g 8 (g 4 done))))))
def s11 := mv s5 3152
theorem h11 : Safe ct 9 s11 := branch (g 5 (g 6 (g 4 done)))
def s12 := mv s5 2385
theorem h12 : Safe ct 9 s12 := branch (g 1 (g 5 (g 8 (g 3 done))))
def s13 := mv s5 3409
theorem h13 : Safe ct 9 s13 := branch (g 2 (g 7 (g 4 done)))
def s14 := mv s5 3139
theorem h14 : Safe ct 9 s14 := branch (g 3 (g 7 (g 7 done)))
def s15 := mv s5 3155
theorem h15 : Safe ct 9 s15 := branch (g 4 (g 4 (g 4 (g 6 done))))
def s16 := mv s5 512
theorem h16 : Safe ct 9 s16 := branch (g 2 (g 7 (g 8 (g 7 done))))
theorem h5 : Safe ct 10 s5 := branch (g 1 (g 1 (g 1 (one h6 (one h7 (one h8 (one h9 (g 1 (g 2 (g 1 (one h10 (one h11 (g 2 (g 3 (one h12 (one h13 (g 1 (g 2 (g 2 (one h14 (one h15 (g 1 (g 1 (one h16 (g 1 done)))))))))))))))))))))))))
def s17 := mv s1 3360
def s18 := mv s17 64
theorem h18 : Safe ct 9 s18 := branch (g 3 (g 6 (g 8 (g 5 done))))
def s19 := mv s17 2112
theorem h19 : Safe ct 9 s19 := branch (g 5 (g 5 (g 4 (g 6 (g 6 (g 5 done))))))
def s20 := mv s17 2144
theorem h20 : Safe ct 9 s20 := branch (g 2 (g 5 (g 5 (g 6 (g 7 (g 5 done))))))
def s21 := mv s17 2402
theorem h21 : Safe ct 9 s21 := branch (g 3 (g 5 (g 5 done)))
theorem h17 : Safe ct 10 s17 := branch (g 1 (g 2 (one h18 (g 1 (one h19 (g 3 (one h20 (g 4 (g 4 (one h21 (g 1 (g 2 (g 3 (g 1 (g 3 (g 3 done))))))))))))))))
def s22 := mv s1 2096
def s23 := mv s22 2352
theorem h23 : Safe ct 9 s23 := branch (g 4 (g 7 (g 6 (g 6 (g 4 done)))))
def s24 := mv s22 2112
theorem h24 : Safe ct 9 s24 := branch (g 5 (g 6 (g 8 (g 4 done))))
def s25 := mv s22 2128
theorem h25 : Safe ct 9 s25 := branch (g 5 (g 8 (g 6 done)))
def s26 := mv s22 2384
theorem h26 : Safe ct 9 s26 := branch (g 4 (g 8 (g 5 done)))
def s27 := mv s22 3122
theorem h27 : Safe ct 9 s27 := branch (g 1 (g 5 (g 7 (g 7 done))))
def s28 := mv s22 3411
theorem h28 : Safe ct 9 s28 := branch (g 1 (g 5 (g 4 (g 4 done))))
def s29 := mv s22 529
theorem h29 : Safe ct 9 s29 := branch (g 6 (g 7 (g 8 done)))
def s30 := mv s22 546
theorem h30 : Safe ct 9 s30 := branch (g 4 (g 8 (g 7 done)))
def s31 := mv s22 563
theorem h31 : Safe ct 9 s31 := branch (g 3 (g 7 (g 5 (g 8 (g 6 done)))))
def s32 := mv s22 1587
theorem h32 : Safe ct 9 s32 := branch (g 3 (g 6 (g 4 (g 5 (g 4 (g 5 done))))))
def s33 := mv s22 580
theorem h33 : Safe ct 9 s33 := branch (g 3 (g 8 (g 6 done)))
theorem h22 : Safe ct 10 s22 := branch (g 1 (g 1 (g 3 (one h23 (g 1 (one h24 (g 1 (one h25 (g 1 (one h26 (g 2 (g 2 (g 3 (g 1 (one h27 (g 2 (g 1 (g 2 (g 1 (one h28 (g 1 (g 2 (one h29 (one h30 (g 1 (one h31 (one h32 (one h33 done))))))))))))))))))))))))))))
def s34 := mv s1 3120
def s35 := mv s34 304
theorem h35 : Safe ct 9 s35 := branch (g 1 (g 7 (g 7 done)))
def s36 := mv s34 2368
theorem h36 : Safe ct 9 s36 := branch (g 2 (g 4 (g 6 (g 6 (g 5 done)))))
def s37 := mv s34 2400
theorem h37 : Safe ct 9 s37 := branch (g 1 (g 5 (g 6 (g 5 done))))
def s38 := mv s34 2115
theorem h38 : Safe ct 9 s38 := branch (g 1 (g 6 (g 6 (g 7 done))))
def s39 := mv s34 546
theorem h39 : Safe ct 9 s39 := branch (g 1 (g 6 (g 5 (g 6 done))))
theorem h34 : Safe ct 10 s34 := branch (one h35 (g 3 (one h36 (g 1 (g 1 (g 1 (one h37 (g 2 (g 2 (g 2 (g 1 (g 3 (g 4 (g 3 (one h38 (g 3 (g 2 (g 2 (g 1 (g 1 (one h39 (g 1 (g 1 (g 1 done))))))))))))))))))))))))
def s40 := mv s1 2352
theorem h40 : Safe ct 10 s40 := branch (g 2 (g 2 (g 6 done)))
def s41 := mv s1 3376
theorem h41 : Safe ct 10 s41 := branch (g 3 (g 2 (g 8 done)))
def s42 := mv s1 2112
def s43 := mv s42 2352
theorem h43 : Safe ct 9 s43 := branch (g 5 (g 4 (g 7 (g 6 done))))
def s44 := mv s42 2112
theorem h44 : Safe ct 9 s44 := branch (g 5 (g 7 (g 7 (g 4 done))))
def s45 := mv s42 2128
theorem h45 : Safe ct 9 s45 := branch (g 8 (g 9 (g 5 done)))
def s46 := mv s42 3411
theorem h46 : Safe ct 9 s46 := branch (g 1 (g 4 (g 6 (g 5 done))))
def s47 := mv s42 563
theorem h47 : Safe ct 9 s47 := branch (g 6 (g 8 (g 9 (g 7 done))))
def s48 := mv s42 1587
theorem h48 : Safe ct 9 s48 := branch (g 5 (g 6 (g 4 (g 4 (g 5 (g 5 done))))))
def s49 := mv s42 580
theorem h49 : Safe ct 9 s49 := branch (g 8 (g 6 (g 7 (g 4 done))))
theorem h42 : Safe ct 10 s42 := branch (g 1 (g 1 (g 3 (one h43 (g 1 (one h44 (g 3 (one h45 (g 1 (g 1 (g 2 (g 2 (g 4 (g 2 (g 1 (g 1 (one h46 (g 1 (g 1 (g 2 (g 1 (g 1 (one h47 (one h48 (one h49 (g 1 done))))))))))))))))))))))))))
def s50 := mv s1 3136
def s51 := mv s50 304
theorem h51 : Safe ct 9 s51 := branch (g 1 (g 7 (g 8 done)))
def s52 := mv s50 597
theorem h52 : Safe ct 9 s52 := branch (g 4 (g 7 (g 8 done)))
theorem h50 : Safe ct 10 s50 := branch (one h51 (g 2 (g 2 (g 1 (g 1 (g 2 (g 3 (g 2 (g 4 (g 3 (g 2 (g 2 (g 3 (g 1 (g 1 (one h52 (g 1 done)))))))))))))))))
def s53 := mv s1 2128
def s54 := mv s53 304
theorem h54 : Safe ct 9 s54 := branch (g 1 (g 6 (g 9 (g 2 done))))
def s55 := mv s53 2352
theorem h55 : Safe ct 9 s55 := branch (g 8 (g 4 (g 7 (g 8 (g 4 done)))))
def s56 := mv s53 2112
theorem h56 : Safe ct 9 s56 := branch (g 6 (g 7 (g 6 done)))
def s57 := mv s53 2128
theorem h57 : Safe ct 9 s57 := branch (g 7 (g 10 (g 5 done)))
def s58 := mv s53 3122
theorem h58 : Safe ct 9 s58 := branch (g 3 (g 6 (g 7 (g 6 done))))
def s59 := mv s53 3139
theorem h59 : Safe ct 9 s59 := branch (g 3 (g 7 (g 6 (g 7 done))))
def s60 := mv s53 546
theorem h60 : Safe ct 9 s60 := branch (g 8 (g 11 (g 5 done)))
def s61 := mv s53 563
theorem h61 : Safe ct 9 s61 := branch (g 3 (g 8 (g 8 (g 9 (g 5 done)))))
def s62 := mv s53 1587
theorem h62 : Safe ct 9 s62 := branch (g 4 (g 4 (g 4 (g 4 (g 6 (g 5 done))))))
def s63 := mv s53 580
theorem h63 : Safe ct 9 s63 := branch (g 7 (g 4 (g 6 (g 7 (g 4 done)))))
def s64 := mv s53 1604
theorem h64 : Safe ct 9 s64 := branch (g 1 (g 6 (g 5 (g 6 done))))
def s65 := mv s53 597
theorem h65 : Safe ct 9 s65 := branch (g 6 (g 10 (g 5 done)))
theorem h53 : Safe ct 10 s53 := branch (g 2 (g 3 (one h54 (g 1 (one h55 (g 1 (one h56 (g 1 (g 2 (one h57 (g 4 (g 3 (g 3 (one h58 (g 1 (g 3 (one h59 (g 1 (g 2 (g 2 (one h60 (g 1 (one h61 (one h62 (one h63 (one h64 (one h65 done)))))))))))))))))))))))))))
def s66 := mv s1 3152
def s67 := mv s66 320
theorem h67 : Safe ct 9 s67 := branch (g 4 (g 5 (g 7 (g 7 (g 2 done)))))
def s68 := mv s66 2368
theorem h68 : Safe ct 9 s68 := branch (g 1 (g 5 (g 6 (g 5 (g 6 (g 4 done))))))
def s69 := mv s66 2115
theorem h69 : Safe ct 9 s69 := branch (g 2 (g 6 (g 6 (g 8 done))))
def s70 := mv s66 597
theorem h70 : Safe ct 9 s70 := branch (g 5 (g 5 (g 7 (g 6 done))))
theorem h66 : Safe ct 10 s66 := branch (g 1 (g 3 (one h67 (g 1 (one h68 (g 2 (g 1 (g 2 (g 3 (g 2 (g 2 (g 7 (g 3 (one h69 (g 3 (g 4 (g 2 (g 1 (g 1 (one h70 (g 1 (g 1 done))))))))))))))))))))))
def s71 := mv s1 2384
def s72 := mv s71 2112
theorem h72 : Safe ct 9 s72 := branch (g 8 (g 8 (g 7 done)))
def s73 := mv s71 512
theorem h73 : Safe ct 9 s73 := branch (g 4 (g 9 (g 8 (g 6 done))))
theorem h71 : Safe ct 10 s71 := branch (g 3 (g 1 (g 1 (g 2 (one h72 (g 1 (g 3 (g 3 (g 1 (g 1 (one h73 (g 1 done))))))))))))
def s74 := mv s1 3408
def s75 := mv s74 2128
theorem h75 : Safe ct 9 s75 := branch (g 2 (g 7 (g 6 (g 7 done))))
theorem h74 : Safe ct 10 s74 := branch (g 1 (g 4 (one h75 (g 2 (g 3 (g 4 (g 1 done)))))))
def s76 := mv s1 2081
def s77 := mv s76 2336
theorem h77 : Safe ct 9 s77 := branch (g 3 (g 7 (g 8 done)))
def s78 := mv s76 2384
theorem h78 : Safe ct 9 s78 := branch (g 6 (g 6 (g 5 done)))
def s79 := mv s76 3155
theorem h79 : Safe ct 9 s79 := branch (g 5 (g 6 (g 7 done)))
theorem h76 : Safe ct 10 s76 := branch (g 1 (one h77 (g 2 (g 3 (g 3 (one h78 (g 2 (g 2 (g 1 (g 3 (g 1 (one h79 (g 2 (g 1 (g 2 done)))))))))))))))
def s80 := mv s1 3105
def s81 := mv s80 304
theorem h81 : Safe ct 9 s81 := branch (g 4 (g 5 (g 7 (g 6 done))))
def s82 := mv s80 2400
theorem h82 : Safe ct 9 s82 := branch (g 2 (g 5 (g 5 (g 5 done))))
theorem h80 : Safe ct 10 s80 := branch (one h81 (g 2 (g 2 (g 5 (one h82 (g 5 (g 2 (g 3 (g 3 (g 1 (g 1 (g 3 (g 1 (g 3 done))))))))))))))
def s83 := mv s1 2337
theorem h83 : Safe ct 10 s83 := branch (g 1 (g 2 (g 3 (g 4 (g 3 (g 1 (g 2 (g 2 done))))))))
def s84 := mv s1 3361
theorem h84 : Safe ct 10 s84 := branch (g 2 (g 5 (g 7 done)))
def s85 := mv s1 2097
def s86 := mv s85 2384
theorem h86 : Safe ct 9 s86 := branch (g 1 (g 9 (g 4 done)))
theorem h85 : Safe ct 10 s85 := branch (g 1 (g 3 (g 2 (g 5 (one h86 (g 3 (g 2 (g 4 done))))))))
def s87 := mv s1 3121
theorem h87 : Safe ct 10 s87 := branch (g 1 (g 4 (g 3 (g 3 (g 6 (g 4 done))))))
def s88 := mv s1 2353
def s89 := mv s88 64
theorem h89 : Safe ct 9 s89 := branch (g 7 (g 5 done))
theorem h88 : Safe ct 10 s88 := branch (g 1 (g 1 (one h89 (g 1 (g 1 (g 1 (g 1 done)))))))
def s90 := mv s1 3377
def s91 := mv s90 80
theorem h91 : Safe ct 9 s91 := branch (g 6 (g 8 done))
theorem h90 : Safe ct 10 s90 := branch (g 1 (g 2 (one h91 (g 1 (g 2 (g 3 done))))))
def s92 := mv s1 2113
def s93 := mv s92 2384
theorem h93 : Safe ct 9 s93 := branch (g 1 (g 8 (g 5 done)))
theorem h92 : Safe ct 10 s92 := branch (g 4 (g 2 (g 3 (g 4 (one h93 (g 2 (g 1 (g 1 (g 1 (g 3 done))))))))))
def s94 := mv s1 3137
theorem h94 : Safe ct 10 s94 := branch (g 1 (g 6 (g 3 (g 4 (g 5 done)))))
def s95 := mv s1 2129
def s96 := mv s95 512
theorem h96 : Safe ct 9 s96 := branch (g 5 (g 8 (g 10 done)))
theorem h95 : Safe ct 10 s95 := branch (g 1 (g 3 (g 3 (g 3 (g 2 (g 5 (g 4 (one h96 (g 3 done)))))))))
def s97 := mv s1 3153
theorem h97 : Safe ct 10 s97 := branch (g 1 (g 5 (g 2 (g 4 (g 4 (g 4 (g 4 done)))))))
def s98 := mv s1 2385
def s99 := mv s98 2080
theorem h99 : Safe ct 9 s99 := branch (g 3 (g 8 (g 10 (g 6 done))))
def s100 := mv s98 2112
theorem h100 : Safe ct 9 s100 := branch (g 2 (g 7 (g 7 (g 7 done))))
def s101 := mv s98 512
theorem h101 : Safe ct 9 s101 := branch (g 2 (g 6 (g 9 (g 8 (g 5 done)))))
theorem h98 : Safe ct 10 s98 := branch (g 1 (one h99 (g 1 (g 1 (g 1 (g 2 (one h100 (g 3 (g 1 (g 1 (one h101 (g 1 done))))))))))))
def s102 := mv s1 3409
def s103 := mv s102 48
theorem h103 : Safe ct 9 s103 := branch (g 6 (g 10 (g 8 (g 5 done))))
def s104 := mv s102 2128
theorem h104 : Safe ct 9 s104 := branch (g 5 (g 5 (g 7 (g 6 done))))
def s105 := mv s102 512
theorem h105 : Safe ct 9 s105 := branch (g 1 (g 7 (g 7 done)))
theorem h102 : Safe ct 10 s102 := branch (one h103 (g 1 (g 1 (g 3 (one h104 (g 3 (one h105 done)))))))
def s106 := mv s1 3122
def s107 := mv s106 304
theorem h107 : Safe ct 9 s107 := branch (g 6 (g 8 (g 7 done)))
def s108 := mv s106 2400
theorem h108 : Safe ct 9 s108 := branch (g 1 (g 4 (g 7 (g 5 done))))
theorem h106 : Safe ct 10 s106 := branch (g 2 (one h107 (g 2 (g 1 (g 2 (g 4 (one h108 (g 2 (g 4 (g 2 (g 1 (g 3 (g 3 (g 3 done))))))))))))))
def s109 := mv s1 3378
def s110 := mv s109 48
theorem h110 : Safe ct 9 s110 := branch (g 3 (g 5 (g 5 (g 7 (g 7 (g 6 done))))))
def s111 := mv s109 2128
theorem h111 : Safe ct 9 s111 := branch (g 2 (g 7 (g 7 (g 7 done))))
def s112 := mv s109 2144
theorem h112 : Safe ct 9 s112 := branch (g 1 (g 4 (g 6 (g 5 (g 6 done)))))
theorem h109 : Safe ct 10 s109 := branch (one h110 (g 1 (g 2 (one h111 (one h112 (g 3 (g 3 (g 4 (g 2 done)))))))))
def s113 := mv s1 3138
theorem h113 : Safe ct 10 s113 := branch (g 3 (g 7 (g 5 (g 7 (g 7 done)))))
def s114 := mv s1 3154
def s115 := mv s114 304
theorem h115 : Safe ct 9 s115 := branch (g 4 (g 8 (g 10 done)))
theorem h114 : Safe ct 10 s114 := branch (g 2 (one h115 (g 3 (g 3 (g 3 (g 4 (g 6 (g 4 (g 6 (g 2 done))))))))))
def s116 := mv s1 3410
def s117 := mv s116 48
theorem h117 : Safe ct 9 s117 := branch (g 2 (g 3 (g 3 (g 6 (g 5 (g 5 (g 6 (g 6 (g 6 (g 4 (g 3 done)))))))))))
def s118 := mv s116 1072
theorem h118 : Safe ct 9 s118 := branch (g 2 (g 3 (g 4 (g 3 (g 4 (g 4 (g 4 (g 3 (g 3 done)))))))))
def s119 := mv s116 2096
theorem h119 : Safe ct 9 s119 := branch (g 3 (g 6 (g 7 (g 7 (g 6 done)))))
def s120 := mv s116 304
theorem h120 : Safe ct 9 s120 := branch (g 3 (g 9 done))
def s121 := mv s116 320
theorem h121 : Safe ct 9 s121 := branch (g 1 (g 4 (g 6 done)))
def s122 := mv s116 2128
theorem h122 : Safe ct 9 s122 := branch (g 3 (g 3 (g 4 (g 4 (g 4 (g 5 (g 4 done)))))))
def s123 := mv s116 2144
theorem h123 : Safe ct 9 s123 := branch (g 2 (g 6 (g 8 (g 8 done))))
def s124 := mv s116 1346
theorem h124 : Safe ct 9 s124 := branch (g 4 (g 7 (g 5 done)))
def s125 := mv s116 512
theorem h125 : Safe ct 9 s125 := branch (g 1 (g 3 (g 1 (g 2 (g 1 (g 1 (g 2 (g 2 (g 2 (g 2 (g 2 (g 2 (g 2 (g 1 (g 2 (g 2 (g 2 (g 2 (g 2 (g 3 (g 3 (g 2 (g 2 done)))))))))))))))))))))))
def s126 := mv s116 1536
theorem h126 : Safe ct 9 s126 := branch (g 1 (g 2 (g 1 (g 2 (g 2 (g 2 (g 2 done)))))))
theorem h116 : Safe ct 10 s116 := branch (one h117 (one h118 (one h119 (g 1 (one h120 (g 3 (g 1 (g 1 (g 2 (one h121 (g 1 (g 2 (one h122 (g 1 (g 1 (g 1 (one h123 (g 1 (one h124 (g 1 (g 1 (one h125 (one h126 done)))))))))))))))))))))))
def s127 := mv s1 3139
def s128 := mv s127 48
theorem h128 : Safe ct 9 s128 := branch (g 2 (g 7 (g 9 (g 5 done))))
def s129 := mv s127 320
theorem h129 : Safe ct 9 s129 := branch (g 3 (g 7 (g 8 done)))
def s130 := mv s127 2384
theorem h130 : Safe ct 9 s130 := branch (g 4 (g 5 (g 6 (g 5 done))))
def s131 := mv s127 2400
theorem h131 : Safe ct 9 s131 := branch (g 5 (g 6 (g 5 done)))
theorem h127 : Safe ct 10 s127 := branch (one h128 (g 2 (g 2 (g 4 (one h129 (g 1 (g 2 (one h130 (g 2 (one h131 (g 3 (g 3 (g 3 (g 1 (g 1 (g 2 (g 2 (g 2 (g 1 (g 1 done))))))))))))))))))))
def s132 := mv s1 3155
def s133 := mv s132 48
theorem h133 : Safe ct 9 s133 := branch (g 2 (g 7 (g 9 (g 5 done))))
def s134 := mv s132 2096
theorem h134 : Safe ct 9 s134 := branch (g 6 (g 7 (g 7 done)))
def s135 := mv s132 304
theorem h135 : Safe ct 9 s135 := branch (g 7 (g 8 (g 9 done)))
def s136 := mv s132 320
theorem h136 : Safe ct 9 s136 := branch (g 7 (g 6 (g 7 done)))
def s137 := mv s132 2384
theorem h137 : Safe ct 9 s137 := branch (g 1 (g 3 (g 4 (g 5 (g 5 (g 4 done))))))
def s138 := mv s132 512
theorem h138 : Safe ct 9 s138 := branch (g 5 (g 4 (g 5 (g 6 (g 6 done)))))
theorem h132 : Safe ct 10 s132 := branch (one h133 (g 1 (one h134 (g 1 (one h135 (g 1 (g 1 (g 2 (g 3 (one h136 (g 1 (g 1 (g 3 (one h137 (g 1 (g 1 (g 3 (g 3 (g 3 (g 2 (g 3 (one h138 (g 1 done)))))))))))))))))))))))
def s139 := mv s1 3411
def s140 := mv s139 48
theorem h140 : Safe ct 9 s140 := branch (g 1 (g 7 (g 4 (g 6 (g 9 (g 5 done))))))
def s141 := mv s139 2096
theorem h141 : Safe ct 9 s141 := branch (g 5 (g 6 (g 7 done)))
def s142 := mv s139 64
theorem h142 : Safe ct 9 s142 := branch (g 3 (g 9 (g 8 done)))
def s143 := mv s139 2128
theorem h143 : Safe ct 9 s143 := branch (g 6 (g 8 (g 8 done)))
def s144 := mv s139 2144
theorem h144 : Safe ct 9 s144 := branch (g 5 (g 8 (g 8 done)))
theorem h139 : Safe ct 10 s139 := branch (one h140 (one h141 (one h142 (g 1 (one h143 (one h144 (g 2 done)))))))
def s145 := mv s1 3156
def s146 := mv s145 48
theorem h146 : Safe ct 9 s146 := branch (g 4 (g 11 (g 7 done)))
def s147 := mv s145 2384
theorem h147 : Safe ct 9 s147 := branch (g 6 (g 7 (g 7 done)))
theorem h145 : Safe ct 10 s145 := branch (one h146 (g 2 (g 4 (g 3 (g 3 (one h147 (g 2 (g 4 (g 6 (g 2 done))))))))))
def s148 := mv s1 546
def s149 := mv s148 1040
theorem h149 : Safe ct 9 s149 := branch (g 2 (g 7 (g 9 (g 8 done))))
def s150 := mv s148 1056
theorem h150 : Safe ct 9 s150 := branch (g 4 (g 8 (g 8 done)))
def s151 := mv s148 3136
theorem h151 : Safe ct 9 s151 := branch (g 5 (g 9 (g 9 done)))
def s152 := mv s148 3152
theorem h152 : Safe ct 9 s152 := branch (g 4 (g 6 (g 6 (g 7 done))))
def s153 := mv s148 2386
theorem h153 : Safe ct 9 s153 := branch (g 3 (g 6 (g 6 done)))
def s154 := mv s148 3139
theorem h154 : Safe ct 9 s154 := branch (g 3 (g 4 (g 5 (g 5 (g 7 (g 6 done))))))
def s155 := mv s148 3155
theorem h155 : Safe ct 9 s155 := branch (g 5 (g 6 (g 5 (g 6 done))))
def s156 := mv s148 3156
theorem h156 : Safe ct 9 s156 := branch (g 5 (g 8 (g 9 done)))
def s157 := mv s148 512
theorem h157 : Safe ct 9 s157 := branch (g 4 (g 8 (g 6 done)))
theorem h148 : Safe ct 10 s148 := branch (one h149 (g 1 (g 2 (one h150 (g 3 (g 1 (g 1 (one h151 (one h152 (g 2 (g 2 (g 2 (g 2 (g 1 (g 1 (g 2 (g 1 (one h153 (g 1 (one h154 (one h155 (g 1 (one h156 (one h157 (g 1 done)))))))))))))))))))))))))
def s158 := mv s1 1570
def s159 := mv s158 32
theorem h159 : Safe ct 9 s159 := branch (g 5 (g 5 (g 9 (g 8 done))))
def s160 := mv s158 48
theorem h160 : Safe ct 9 s160 := branch (g 2 (g 8 (g 6 (g 7 done))))
def s161 := mv s158 2112
theorem h161 : Safe ct 9 s161 := branch (g 7 (g 7 (g 8 done)))
def s162 := mv s158 2128
theorem h162 : Safe ct 9 s162 := branch (g 8 (g 8 (g 10 done)))
def s163 := mv s158 2144
theorem h163 : Safe ct 9 s163 := branch (g 5 (g 5 (g 5 (g 6 (g 6 done)))))
def s164 := mv s158 289
theorem h164 : Safe ct 9 s164 := branch (g 2 (g 5 (g 8 (g 8 done))))
def s165 := mv s158 2401
theorem h165 : Safe ct 9 s165 := branch (g 3 (g 6 (g 5 (g 3 done))))
def s166 := mv s158 2403
theorem h166 : Safe ct 9 s166 := branch (g 4 (g 7 (g 5 done)))
theorem h158 : Safe ct 10 s158 := branch (one h159 (g 2 (g 1 (g 1 (one h160 (g 1 (g 3 (one h161 (g 2 (one h162 (g 1 (one h163 (g 2 (one h164 (g 1 (g 2 (g 2 (g 3 (g 1 (g 3 (one h165 (g 1 (g 2 (g 2 (g 3 (one h166 (g 1 (g 1 (g 1 (g 2 done))))))))))))))))))))))))))))))
def s167 := mv s1 563
def s168 := mv s167 2353
theorem h168 : Safe ct 9 s168 := branch (g 5 (g 5 (g 7 (g 5 (g 5 done)))))
def s169 := mv s167 3377
theorem h169 : Safe ct 9 s169 := branch (g 2 (g 6 (g 6 (g 6 done))))
def s170 := mv s167 2385
theorem h170 : Safe ct 9 s170 := branch (g 2 (g 8 (g 7 done)))
def s171 := mv s167 2098
theorem h171 : Safe ct 9 s171 := branch (g 6 (g 7 (g 8 done)))
def s172 := mv s167 3122
theorem h172 : Safe ct 9 s172 := branch (g 6 (g 8 (g 7 done)))
def s173 := mv s167 2354
theorem h173 : Safe ct 9 s173 := branch (g 1 (g 7 (g 8 done)))
def s174 := mv s167 2130
theorem h174 : Safe ct 9 s174 := branch (g 2 (g 6 (g 9 (g 6 done))))
def s175 := mv s167 2386
theorem h175 : Safe ct 9 s175 := branch (g 3 (g 5 (g 5 done)))
def s176 := mv s167 3155
theorem h176 : Safe ct 9 s176 := branch (g 4 (g 9 (g 10 done)))
def s177 := mv s167 3411
theorem h177 : Safe ct 9 s177 := branch (g 2 (g 5 (g 5 (g 4 done))))
def s178 := mv s167 563
theorem h178 : Safe ct 9 s178 := branch (g 4 (g 6 (g 5 (g 6 (g 6 done)))))
def s179 := mv s167 1587
theorem h179 : Safe ct 9 s179 := branch (g 2 (g 5 (g 6 (g 6 (g 7 (g 6 done))))))
theorem h167 : Safe ct 10 s167 := branch (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (one h168 (one h169 (one h170 (g 1 (one h171 (one h172 (one h173 (g 1 (g 1 (g 1 (one h174 (g 1 (one h175 (g 1 (g 1 (one h176 (one h177 (g 1 (g 1 (one h178 (one h179 done)))))))))))))))))))))))))))
def s180 := mv s1 1587
def s181 := mv s180 288
theorem h181 : Safe ct 9 s181 := branch (g 4 (g 9 (g 11 done)))
def s182 := mv s180 2400
theorem h182 : Safe ct 9 s182 := branch (g 2 (g 7 (g 7 done)))
def s183 := mv s180 2129
theorem h183 : Safe ct 9 s183 := branch (g 8 (g 7 (g 8 done)))
def s184 := mv s180 2145
theorem h184 : Safe ct 9 s184 := branch (g 2 (g 6 (g 5 (g 8 done))))
def s185 := mv s180 2370
theorem h185 : Safe ct 9 s185 := branch (g 3 (g 4 (g 6 (g 5 done))))
def s186 := mv s180 580
theorem h186 : Safe ct 9 s186 := branch (g 5 (g 5 (g 6 done)))
theorem h180 : Safe ct 10 s180 := branch (one h181 (g 1 (g 1 (g 1 (g 1 (one h182 (g 1 (g 1 (g 1 (one h183 (one h184 (one h185 (g 1 (g 1 (g 2 (g 1 (g 1 (g 2 (g 2 (g 1 (g 1 (g 3 (g 2 (one h186 (g 1 done)))))))))))))))))))))))))
def s187 := mv s1 580
def s188 := mv s187 2353
theorem h188 : Safe ct 9 s188 := branch (g 5 (g 8 (g 7 done)))
def s189 := mv s187 3411
theorem h189 : Safe ct 9 s189 := branch (g 1 (g 5 (g 6 (g 4 done))))
def s190 := mv s187 563
theorem h190 : Safe ct 9 s190 := branch (g 5 (g 8 (g 8 (g 7 done))))
def s191 := mv s187 1587
theorem h191 : Safe ct 9 s191 := branch (g 5 (g 7 (g 5 (g 8 (g 7 done)))))
def s192 := mv s187 580
theorem h192 : Safe ct 9 s192 := branch (g 4 (g 7 (g 8 (g 4 done))))
theorem h187 : Safe ct 10 s187 := branch (one h188 (g 3 (g 2 (g 1 (g 2 (g 2 (g 2 (g 2 (g 3 (g 1 (g 1 (g 1 (one h189 (g 1 (g 1 (one h190 (one h191 (one h192 (g 1 done)))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h5 (one h17 (one h22 (one h34 (one h40 (one h41 (one h42 (one h50 (one h53 (one h66 (one h71 (one h74 (one h76 (one h80 (one h83 (one h84 (one h85 (one h87 (one h88 (one h90 (one h92 (one h94 (one h95 (one h97 (one h98 (one h102 (one h106 (one h109 (one h113 (one h114 (one h116 (one h127 (one h132 (one h139 (one h145 (one h148 (one h158 (one h167 (one h180 (one h187 done))))))))))))))))))))))))))))))))))))))))))
end A.Pivot.R22
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part22 : FrontPlan.Safe ct 11 (rk.getD 22 blank) := R22.h1
end A.Pivot
namespace A.Pivot.R23
open FrontPlan
def s1 := mv rb 580
def s2 := mv s1 3088
def s3 := mv s2 2384
theorem h3 : Safe ct 9 s3 := branch (g 5 (g 9 (g 7 done)))
def s4 := mv s2 3121
theorem h4 : Safe ct 9 s4 := branch (g 3 (g 6 (g 6 (g 6 (g 6 done)))))
def s5 := mv s2 3153
theorem h5 : Safe ct 9 s5 := branch (g 1 (g 7 (g 10 (g 9 done))))
def s6 := mv s2 3139
theorem h6 : Safe ct 9 s6 := branch (g 3 (g 6 (g 6 done)))
def s7 := mv s2 597
theorem h7 : Safe ct 9 s7 := branch (g 1 (g 4 (g 7 (g 10 (g 7 done)))))
def s8 := mv s2 1621
theorem h8 : Safe ct 9 s8 := branch (g 2 (g 3 (g 5 (g 4 (g 6 (g 7 (g 6 done)))))))
theorem h2 : Safe ct 10 s2 := branch (g 1 (g 1 (g 2 (g 3 (one h3 (g 4 (one h4 (g 2 (one h5 (g 4 (one h6 (g 1 (g 2 (g 1 (g 1 (g 2 (g 1 (g 1 (g 1 (one h7 (one h8 done)))))))))))))))))))))
def s9 := mv s1 3344
def s10 := mv s9 2096
theorem h10 : Safe ct 9 s10 := branch (g 1 (g 8 (g 8 (g 7 done))))
def s11 := mv s9 2128
theorem h11 : Safe ct 9 s11 := branch (g 7 (g 9 (g 8 done)))
theorem h9 : Safe ct 10 s9 := branch (one h10 (g 3 (one h11 (g 3 (g 1 (g 1 (g 2 (g 3 done))))))))
def s12 := mv s1 3104
def s13 := mv s12 2096
theorem h13 : Safe ct 9 s13 := branch (g 5 (g 10 (g 7 done)))
def s14 := mv s12 2352
theorem h14 : Safe ct 9 s14 := branch (g 1 (g 7 (g 7 (g 7 done))))
def s15 := mv s12 2112
theorem h15 : Safe ct 9 s15 := branch (g 1 (g 8 (g 7 done)))
def s16 := mv s12 2128
theorem h16 : Safe ct 9 s16 := branch (g 2 (g 8 (g 7 (g 6 done))))
def s17 := mv s12 2384
theorem h17 : Safe ct 9 s17 := branch (g 5 (g 8 (g 5 done)))
def s18 := mv s12 3153
theorem h18 : Safe ct 9 s18 := branch (g 2 (g 3 (g 5 (g 6 (g 6 (g 5 done))))))
def s19 := mv s12 3155
theorem h19 : Safe ct 9 s19 := branch (g 3 (g 5 (g 7 (g 6 (g 5 done)))))
def s20 := mv s12 512
theorem h20 : Safe ct 9 s20 := branch (g 1 (g 5 (g 7 done)))
def s21 := mv s12 563
theorem h21 : Safe ct 9 s21 := branch (g 5 (g 6 (g 7 (g 7 done))))
def s22 := mv s12 1587
theorem h22 : Safe ct 9 s22 := branch (g 2 (g 4 (g 5 (g 4 (g 5 (g 5 done))))))
def s23 := mv s12 597
theorem h23 : Safe ct 9 s23 := branch (g 1 (g 4 (g 5 (g 6 (g 7 (g 6 done))))))
def s24 := mv s12 1621
theorem h24 : Safe ct 9 s24 := branch (g 1 (g 3 (g 2 (g 3 (g 3 (g 3 (g 5 (g 4 (g 4 (g 4 done))))))))))
theorem h12 : Safe ct 10 s12 := branch (one h13 (g 1 (one h14 (g 1 (one h15 (g 1 (one h16 (g 1 (one h17 (g 1 (g 3 (one h18 (g 2 (g 1 (g 2 (g 1 (g 1 (one h19 (g 1 (g 1 (one h20 (g 1 (g 2 (g 1 (one h21 (one h22 (g 1 (one h23 (one h24 done)))))))))))))))))))))))))))))
def s25 := mv s1 3360
theorem h25 : Safe ct 10 s25 := branch (g 2 (g 2 (g 3 done)))
def s26 := mv s1 3120
def s27 := mv s26 2128
theorem h27 : Safe ct 9 s27 := branch (g 9 (g 9 (g 7 done)))
def s28 := mv s26 563
theorem h28 : Safe ct 9 s28 := branch (g 1 (g 7 (g 9 done)))
def s29 := mv s26 1587
theorem h29 : Safe ct 9 s29 := branch (g 1 (g 5 (g 6 (g 8 done))))
def s30 := mv s26 597
theorem h30 : Safe ct 9 s30 := branch (g 5 (g 8 (g 9 done)))
def s31 := mv s26 1621
theorem h31 : Safe ct 9 s31 := branch (g 3 (g 6 (g 8 (g 8 done))))
theorem h26 : Safe ct 10 s26 := branch (g 1 (g 2 (g 1 (g 2 (one h27 (g 3 (g 1 (g 2 (g 2 (g 4 (one h28 (one h29 (g 2 (one h30 (one h31 done)))))))))))))))
def s32 := mv s1 3136
def s33 := mv s32 2096
theorem h33 : Safe ct 9 s33 := branch (g 2 (g 10 (g 8 (g 7 done))))
def s34 := mv s32 2352
theorem h34 : Safe ct 9 s34 := branch (g 3 (g 7 (g 10 (g 7 done))))
def s35 := mv s32 2112
theorem h35 : Safe ct 9 s35 := branch (g 4 (g 10 (g 9 (g 7 done))))
def s36 := mv s32 2368
theorem h36 : Safe ct 9 s36 := branch (g 3 (g 7 done))
def s37 := mv s32 2128
theorem h37 : Safe ct 9 s37 := branch (g 1 (g 8 (g 9 (g 7 done))))
def s38 := mv s32 3122
theorem h38 : Safe ct 9 s38 := branch (g 3 (g 8 (g 9 (g 7 done))))
def s39 := mv s32 3156
theorem h39 : Safe ct 9 s39 := branch (g 4 (g 6 (g 7 done)))
def s40 := mv s32 512
theorem h40 : Safe ct 9 s40 := branch (g 1 (g 4 (g 6 (g 7 done))))
def s41 := mv s32 546
theorem h41 : Safe ct 9 s41 := branch (g 2 (g 7 (g 7 (g 10 (g 7 done)))))
def s42 := mv s32 1570
theorem h42 : Safe ct 9 s42 := branch (g 1 (g 5 (g 6 (g 8 (g 7 done)))))
def s43 := mv s32 563
theorem h43 : Safe ct 9 s43 := branch (g 1 (g 9 (g 9 (g 8 done))))
def s44 := mv s32 1587
theorem h44 : Safe ct 9 s44 := branch (g 1 (g 5 (g 6 (g 6 (g 8 done)))))
def s45 := mv s32 580
theorem h45 : Safe ct 9 s45 := branch (g 7 (g 9 (g 6 done)))
theorem h32 : Safe ct 10 s32 := branch (one h33 (g 1 (one h34 (g 1 (one h35 (g 1 (one h36 (g 1 (one h37 (g 3 (g 3 (one h38 (g 1 (g 1 (g 2 (g 1 (g 2 (one h39 (one h40 (g 1 (g 1 (g 1 (one h41 (one h42 (one h43 (one h44 (one h45 (g 1 (g 1 done)))))))))))))))))))))))))))))
def s46 := mv s1 3392
def s47 := mv s46 2112
theorem h47 : Safe ct 9 s47 := branch (g 1 (g 8 (g 9 done)))
theorem h46 : Safe ct 10 s46 := branch (g 1 (g 1 (g 1 (g 2 (one h47 (g 2 (g 2 (g 1 (g 1 (g 1 done))))))))))
def s48 := mv s1 3105
theorem h48 : Safe ct 10 s48 := branch (g 1 (g 1 (g 3 (g 1 (g 1 (g 3 (g 1 (g 2 (g 2 (g 2 (g 2 done)))))))))))
def s49 := mv s1 3361
def s50 := mv s49 2096
theorem h50 : Safe ct 9 s50 := branch (g 1 (g 7 (g 8 (g 7 (g 5 done)))))
def s51 := mv s49 2112
theorem h51 : Safe ct 9 s51 := branch (g 3 (g 8 (g 8 done)))
def s52 := mv s49 2128
theorem h52 : Safe ct 9 s52 := branch (g 9 (g 10 done))
theorem h49 : Safe ct 10 s49 := branch (one h50 (one h51 (one h52 (g 2 (g 3 done)))))
def s53 := mv s1 3121
theorem h53 : Safe ct 10 s53 := branch (g 1 (g 5 (g 3 (g 6 (g 4 done)))))
def s54 := mv s1 3137
def s55 := mv s54 3156
theorem h55 : Safe ct 9 s55 := branch (g 3 (g 5 (g 6 (g 6 done))))
theorem h54 : Safe ct 10 s54 := branch (g 1 (g 1 (g 2 (g 2 (g 4 (g 2 (g 3 (g 1 (g 1 (g 1 (g 1 (g 1 (one h55 (g 1 (g 1 (g 1 done))))))))))))))))
def s56 := mv s1 3393
def s57 := mv s56 2096
theorem h57 : Safe ct 9 s57 := branch (g 3 (g 6 (g 8 (g 11 (g 7 (g 5 done))))))
def s58 := mv s56 2112
theorem h58 : Safe ct 9 s58 := branch (g 5 (g 9 (g 9 done)))
def s59 := mv s56 2128
theorem h59 : Safe ct 9 s59 := branch (g 1 (g 10 (g 12 done)))
def s60 := mv s56 512
theorem h60 : Safe ct 9 s60 := branch (g 4 (g 5 (g 7 (g 10 (g 9 (g 6 done))))))
def s61 := mv s56 1536
theorem h61 : Safe ct 9 s61 := branch (g 4 (g 8 (g 10 done)))
theorem h56 : Safe ct 10 s56 := branch (one h57 (g 1 (g 2 (one h58 (g 1 (g 2 (one h59 (g 2 (one h60 (one h61 (g 1 (g 1 done))))))))))))
def s62 := mv s1 3122
def s63 := mv s62 2368
theorem h63 : Safe ct 9 s63 := branch (g 5 (g 7 (g 6 done)))
def s64 := mv s62 2384
theorem h64 : Safe ct 9 s64 := branch (g 1 (g 5 (g 6 (g 6 done))))
def s65 := mv s62 2129
theorem h65 : Safe ct 9 s65 := branch (g 7 (g 10 done))
def s66 := mv s62 2130
theorem h66 : Safe ct 9 s66 := branch (g 2 (g 6 (g 6 (g 8 done))))
def s67 := mv s62 512
theorem h67 : Safe ct 9 s67 := branch (g 1 (g 6 (g 9 (g 8 done))))
theorem h62 : Safe ct 10 s62 := branch (g 1 (g 1 (g 2 (g 2 (one h63 (g 1 (g 2 (one h64 (g 1 (one h65 (g 1 (one h66 (g 1 (g 1 (one h67 (g 1 (g 1 (g 1 done))))))))))))))))))
def s68 := mv s1 3138
def s69 := mv s68 2096
theorem h69 : Safe ct 9 s69 := branch (g 2 (g 12 (g 9 done)))
def s70 := mv s68 2368
theorem h70 : Safe ct 9 s70 := branch (g 3 (g 8 (g 8 done)))
def s71 := mv s68 512
theorem h71 : Safe ct 9 s71 := branch (g 2 (g 5 (g 8 (g 10 done))))
theorem h68 : Safe ct 10 s68 := branch (one h69 (g 1 (g 2 (g 1 (g 1 (one h70 (g 3 (g 2 (g 2 (one h71 (g 1 (g 1 (g 1 done)))))))))))))
def s72 := mv s1 3394
def s73 := mv s72 2096
theorem h73 : Safe ct 9 s73 := branch (g 5 (g 8 (g 9 (g 5 done))))
def s74 := mv s72 80
theorem h74 : Safe ct 9 s74 := branch (g 3 (g 3 (g 3 (g 3 done))))
def s75 := mv s72 2128
theorem h75 : Safe ct 9 s75 := branch (g 2 (g 9 (g 7 done)))
theorem h72 : Safe ct 10 s72 := branch (one h73 (g 1 (one h74 (one h75 (g 2 done)))))
def s76 := mv s1 3139
def s77 := mv s76 2096
theorem h77 : Safe ct 9 s77 := branch (g 7 (g 10 (g 8 done)))
def s78 := mv s76 2368
theorem h78 : Safe ct 9 s78 := branch (g 4 (g 9 (g 8 done)))
def s79 := mv s76 512
theorem h79 : Safe ct 9 s79 := branch (g 3 (g 6 (g 7 (g 10 (g 9 done)))))
theorem h76 : Safe ct 10 s76 := branch (one h77 (g 1 (g 2 (g 2 (one h78 (g 2 (g 2 (g 4 (one h79 (g 1 (g 2 done)))))))))))
def s80 := mv s1 512
def s81 := mv s80 3344
theorem h81 : Safe ct 9 s81 := branch (g 2 (g 7 (g 5 done)))
def s82 := mv s80 3392
theorem h82 : Safe ct 9 s82 := branch (g 1 (g 6 (g 5 done)))
def s83 := mv s80 512
theorem h83 : Safe ct 9 s83 := branch (g 3 (g 5 (g 6 (g 4 (g 2 done)))))
def s84 := mv s80 1536
theorem h84 : Safe ct 9 s84 := branch (g 3 (g 8 (g 7 done)))
theorem h80 : Safe ct 10 s80 := branch (g 1 (one h81 (g 2 (g 2 (one h82 (one h83 (one h84 done)))))))
def s85 := mv s1 1536
def s86 := mv s85 2336
theorem h86 : Safe ct 9 s86 := branch (g 3 (g 7 (g 5 done)))
def s87 := mv s85 2384
theorem h87 : Safe ct 9 s87 := branch (g 3 (g 7 (g 5 done)))
theorem h85 : Safe ct 10 s85 := branch (g 1 (one h86 (g 1 (g 2 (g 3 (one h87 (g 1 done)))))))
def s88 := mv s1 529
def s89 := mv s88 3088
theorem h89 : Safe ct 9 s89 := branch (g 2 (g 5 (g 5 (g 5 (g 7 (g 6 (g 4 done)))))))
def s90 := mv s88 3120
theorem h90 : Safe ct 9 s90 := branch (g 2 (g 8 (g 9 done)))
def s91 := mv s88 3136
theorem h91 : Safe ct 9 s91 := branch (g 1 (g 4 (g 6 (g 8 (g 5 done)))))
def s92 := mv s88 3393
theorem h92 : Safe ct 9 s92 := branch (g 4 (g 9 done))
def s93 := mv s88 3122
theorem h93 : Safe ct 9 s93 := branch (g 5 (g 6 (g 5 (g 6 done))))
def s94 := mv s88 3138
theorem h94 : Safe ct 9 s94 := branch (g 1 (g 8 (g 9 done)))
def s95 := mv s88 3139
theorem h95 : Safe ct 9 s95 := branch (g 1 (g 8 (g 11 done)))
def s96 := mv s88 512
theorem h96 : Safe ct 9 s96 := branch (g 6 (g 6 done))
theorem h88 : Safe ct 10 s88 := branch (one h89 (g 1 (g 1 (g 1 (one h90 (one h91 (g 2 (one h92 (one h93 (one h94 (g 1 (one h95 (one h96 (g 1 (g 1 (g 1 done))))))))))))))))
def s97 := mv s1 1553
def s98 := mv s97 2080
theorem h98 : Safe ct 9 s98 := branch (g 4 (g 5 (g 4 (g 8 (g 6 (g 6 (g 4 done)))))))
def s99 := mv s97 3104
theorem h99 : Safe ct 9 s99 := branch (g 1 (g 5 (g 5 (g 6 done))))
def s100 := mv s97 2096
theorem h100 : Safe ct 9 s100 := branch (g 3 (g 7 (g 10 done)))
def s101 := mv s97 2112
theorem h101 : Safe ct 9 s101 := branch (g 1 (g 6 (g 6 (g 10 done))))
def s102 := mv s97 2128
theorem h102 : Safe ct 9 s102 := branch (g 1 (g 5 (g 5 (g 6 (g 8 (g 5 done))))))
def s103 := mv s97 2337
theorem h103 : Safe ct 9 s103 := branch (g 6 (g 10 done))
def s104 := mv s97 2385
theorem h104 : Safe ct 9 s104 := branch (g 4 (g 7 (g 7 done)))
def s105 := mv s97 3410
theorem h105 : Safe ct 9 s105 := branch (g 1 (g 6 (g 8 done)))
def s106 := mv s97 3139
theorem h106 : Safe ct 9 s106 := branch (g 4 (g 6 (g 5 (g 6 done))))
def s107 := mv s97 3156
theorem h107 : Safe ct 9 s107 := branch (g 1 (g 8 (g 10 done)))
theorem h97 : Safe ct 10 s97 := branch (one h98 (one h99 (g 1 (one h100 (g 2 (one h101 (g 1 (one h102 (g 2 (one h103 (g 1 (g 1 (g 2 (g 2 (one h104 (g 2 (one h105 (one h106 (g 1 (g 1 (one h107 (g 1 (g 1 done)))))))))))))))))))))))
def s108 := mv s1 546
def s109 := mv s108 3394
theorem h109 : Safe ct 9 s109 := branch (g 6 (g 6 done))
def s110 := mv s108 546
theorem h110 : Safe ct 9 s110 := branch (g 2 (g 5 (g 7 done)))
def s111 := mv s108 1570
theorem h111 : Safe ct 9 s111 := branch (g 2 (g 5 (g 8 (g 7 done))))
theorem h108 : Safe ct 10 s108 := branch (g 2 (g 1 (g 1 (g 1 (g 1 (g 1 (one h109 (g 1 (g 1 (g 1 (g 1 (one h110 (one h111 done)))))))))))))
def s112 := mv s1 1570
def s113 := mv s112 563
theorem h113 : Safe ct 9 s113 := branch (g 5 (g 8 done))
theorem h112 : Safe ct 10 s112 := branch (g 2 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 2 (g 2 (g 2 (one h113 (g 1 done))))))))))))
def s114 := mv s1 563
def s115 := mv s114 546
theorem h115 : Safe ct 9 s115 := branch (g 5 (g 9 done))
def s116 := mv s114 1570
theorem h116 : Safe ct 9 s116 := branch (g 5 (g 8 (g 10 done)))
theorem h114 : Safe ct 10 s114 := branch (g 3 (g 2 (g 1 (g 1 (g 1 (g 3 (one h115 (one h116 (g 1 (g 1 done))))))))))
def s117 := mv s1 580
def s118 := mv s117 3088
theorem h118 : Safe ct 9 s118 := branch (g 1 (g 6 (g 8 (g 8 (g 8 (g 7 done))))))
def s119 := mv s117 3344
theorem h119 : Safe ct 9 s119 := branch (g 2 (g 5 (g 9 (g 10 done))))
def s120 := mv s117 3104
theorem h120 : Safe ct 9 s120 := branch (g 8 (g 10 (g 10 done)))
def s121 := mv s117 3360
theorem h121 : Safe ct 9 s121 := branch (g 3 (g 4 (g 9 (g 6 done))))
def s122 := mv s117 3120
theorem h122 : Safe ct 9 s122 := branch (g 3 (g 5 (g 7 (g 8 (g 6 done)))))
def s123 := mv s117 3136
theorem h123 : Safe ct 9 s123 := branch (g 1 (g 6 (g 6 (g 10 (g 6 done)))))
def s124 := mv s117 3361
theorem h124 : Safe ct 9 s124 := branch (g 1 (g 5 (g 9 done)))
def s125 := mv s117 3122
theorem h125 : Safe ct 9 s125 := branch (g 7 (g 10 done))
def s126 := mv s117 3139
theorem h126 : Safe ct 9 s126 := branch (g 4 (g 7 (g 8 done)))
def s127 := mv s117 512
theorem h127 : Safe ct 9 s127 := branch (g 3 (g 5 (g 3 done)))
def s128 := mv s117 1536
theorem h128 : Safe ct 9 s128 := branch (g 1 (g 7 (g 8 done)))
def s129 := mv s117 529
theorem h129 : Safe ct 9 s129 := branch (g 4 (g 5 done))
def s130 := mv s117 546
theorem h130 : Safe ct 9 s130 := branch (g 1 (g 5 (g 5 (g 5 done))))
def s131 := mv s117 1570
theorem h131 : Safe ct 9 s131 := branch (g 3 (g 4 (g 5 (g 6 (g 8 done)))))
def s132 := mv s117 563
theorem h132 : Safe ct 9 s132 := branch (g 4 (g 5 (g 4 done)))
def s133 := mv s117 1587
theorem h133 : Safe ct 9 s133 := branch (g 5 (g 9 done))
def s134 := mv s117 580
theorem h134 : Safe ct 9 s134 := branch (g 1 (g 8 (g 5 done)))
theorem h117 : Safe ct 10 s117 := branch (one h118 (one h119 (one h120 (one h121 (one h122 (g 1 (one h123 (one h124 (g 1 (one h125 (g 1 (g 1 (one h126 (one h127 (one h128 (one h129 (g 1 (one h130 (one h131 (one h132 (one h133 (one h134 done))))))))))))))))))))))
def s135 := mv s1 1604
def s136 := mv s135 2080
theorem h136 : Safe ct 9 s136 := branch (g 4 (g 4 (g 6 (g 8 (g 8 (g 7 (g 5 done)))))))
def s137 := mv s135 3104
theorem h137 : Safe ct 9 s137 := branch (g 3 (g 5 (g 5 (g 5 (g 6 (g 6 done))))))
def s138 := mv s135 2336
theorem h138 : Safe ct 9 s138 := branch (g 5 (g 4 (g 5 (g 10 (g 7 done)))))
def s139 := mv s135 3360
theorem h139 : Safe ct 9 s139 := branch (g 4 (g 5 (g 8 (g 9 done))))
def s140 := mv s135 2096
theorem h140 : Safe ct 9 s140 := branch (g 5 (g 9 (g 10 (g 7 done))))
def s141 := mv s135 3120
theorem h141 : Safe ct 9 s141 := branch (g 1 (g 8 (g 9 (g 9 done))))
def s142 := mv s135 2352
theorem h142 : Safe ct 9 s142 := branch (g 1 (g 4 (g 4 (g 5 (g 9 (g 5 done))))))
def s143 := mv s135 3376
theorem h143 : Safe ct 9 s143 := branch (g 1 (g 5 (g 6 (g 8 done))))
def s144 := mv s135 2112
theorem h144 : Safe ct 9 s144 := branch (g 1 (g 5 (g 4 (g 4 (g 8 (g 7 (g 5 done)))))))
def s145 := mv s135 3136
theorem h145 : Safe ct 9 s145 := branch (g 1 (g 6 (g 6 (g 6 (g 7 done)))))
def s146 := mv s135 2128
theorem h146 : Safe ct 9 s146 := branch (g 2 (g 7 (g 5 (g 9 (g 8 (g 5 done))))))
def s147 := mv s135 3152
theorem h147 : Safe ct 9 s147 := branch (g 7 (g 8 (g 8 done)))
def s148 := mv s135 2097
theorem h148 : Safe ct 9 s148 := branch (g 2 (g 5 (g 9 (g 8 done))))
def s149 := mv s135 3121
theorem h149 : Safe ct 9 s149 := branch (g 5 (g 8 (g 8 done)))
def s150 := mv s135 2353
theorem h150 : Safe ct 9 s150 := branch (g 3 (g 7 (g 7 done)))
def s151 := mv s135 2113
theorem h151 : Safe ct 9 s151 := branch (g 3 (g 7 (g 9 done)))
def s152 := mv s135 2129
theorem h152 : Safe ct 9 s152 := branch (g 4 (g 8 (g 9 done)))
def s153 := mv s135 3378
theorem h153 : Safe ct 9 s153 := branch (g 1 (g 7 (g 6 (g 7 done))))
def s154 := mv s135 3139
theorem h154 : Safe ct 9 s154 := branch (g 3 (g 5 (g 8 (g 8 done))))
def s155 := mv s135 3156
theorem h155 : Safe ct 9 s155 := branch (g 1 (g 6 (g 6 (g 6 (g 8 done)))))
def s156 := mv s135 546
theorem h156 : Safe ct 9 s156 := branch (g 3 (g 7 (g 5 done)))
def s157 := mv s135 1570
theorem h157 : Safe ct 9 s157 := branch (g 2 (g 6 (g 7 done)))
def s158 := mv s135 563
theorem h158 : Safe ct 9 s158 := branch (g 4 (g 5 (g 7 (g 7 (g 6 done)))))
def s159 := mv s135 1587
theorem h159 : Safe ct 9 s159 := branch (g 2 (g 4 (g 5 (g 4 (g 5 (g 6 (g 7 done)))))))
def s160 := mv s135 580
theorem h160 : Safe ct 9 s160 := branch (g 2 (g 5 (g 5 (g 6 (g 5 done)))))
def s161 := mv s135 1604
theorem h161 : Safe ct 9 s161 := branch (g 1 (g 4 (g 5 (g 7 done))))
def s162 := mv s135 597
theorem h162 : Safe ct 9 s162 := branch (g 4 (g 7 (g 8 (g 5 done))))
theorem h135 : Safe ct 10 s135 := branch (one h136 (one h137 (one h138 (one h139 (one h140 (one h141 (one h142 (one h143 (one h144 (one h145 (g 1 (g 1 (one h146 (one h147 (g 1 (g 1 (one h148 (one h149 (one h150 (g 1 (one h151 (g 1 (g 1 (g 1 (one h152 (g 1 (one h153 (g 1 (one h154 (g 1 (g 1 (one h155 (one h156 (one h157 (one h158 (one h159 (one h160 (one h161 (one h162 done)))))))))))))))))))))))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h9 (one h12 (one h25 (one h26 (one h32 (one h46 (one h48 (one h49 (one h53 (one h54 (one h56 (one h62 (one h68 (one h72 (one h76 (one h80 (one h85 (one h88 (one h97 (one h108 (one h112 (one h114 (one h117 (one h135 done)))))))))))))))))))))))))
end A.Pivot.R23
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part23 : FrontPlan.Safe ct 11 (rk.getD 23 blank) := R23.h1
end A.Pivot
namespace A.Pivot.R24
open FrontPlan
def s1 := mv rb 1604
def s2 := mv s1 2080
def s3 := mv s2 2336
theorem h3 : Safe ct 9 s3 := branch (g 1 (g 7 (g 6 done)))
def s4 := mv s2 2096
theorem h4 : Safe ct 9 s4 := branch (g 1 (g 9 (g 8 done)))
def s5 := mv s2 2384
theorem h5 : Safe ct 9 s5 := branch (g 7 (g 9 (g 6 done)))
def s6 := mv s2 3139
theorem h6 : Safe ct 9 s6 := branch (g 2 (g 5 (g 5 (g 6 done))))
def s7 := mv s2 546
theorem h7 : Safe ct 9 s7 := branch (g 1 (g 9 (g 9 (g 5 done))))
def s8 := mv s2 580
theorem h8 : Safe ct 9 s8 := branch (g 3 (g 10 (g 9 done)))
def s9 := mv s2 597
theorem h9 : Safe ct 9 s9 := branch (g 2 (g 7 (g 8 (g 9 (g 6 done)))))
def s10 := mv s2 1621
theorem h10 : Safe ct 9 s10 := branch (g 3 (g 4 (g 5 (g 5 (g 6 (g 6 (g 6 done)))))))
theorem h2 : Safe ct 10 s2 := branch (g 1 (one h3 (g 1 (one h4 (g 1 (g 3 (g 2 (one h5 (g 4 (g 2 (g 2 (g 3 (g 1 (one h6 (g 1 (g 1 (g 1 (g 2 (one h7 (g 1 (g 1 (g 1 (one h8 (one h9 (one h10 done)))))))))))))))))))))))))
def s11 := mv s1 3104
def s12 := mv s11 304
theorem h12 : Safe ct 9 s12 := branch (g 2 (g 8 (g 5 done)))
def s13 := mv s11 2400
theorem h13 : Safe ct 9 s13 := branch (g 1 (g 5 (g 6 (g 6 (g 5 done)))))
def s14 := mv s11 2113
theorem h14 : Safe ct 9 s14 := branch (g 2 (g 4 (g 5 (g 4 (g 6 (g 5 (g 5 done)))))))
def s15 := mv s11 2145
theorem h15 : Safe ct 9 s15 := branch (g 3 (g 7 (g 7 (g 8 (g 6 done)))))
def s16 := mv s11 614
theorem h16 : Safe ct 9 s16 := branch (g 2 (g 4 (g 6 (g 8 (g 6 done)))))
def s17 := mv s11 1638
theorem h17 : Safe ct 9 s17 := branch (g 2 (g 3 (g 3 (g 4 (g 4 done)))))
theorem h11 : Safe ct 10 s11 := branch (one h12 (g 2 (g 2 (g 1 (g 2 (g 3 (one h13 (g 3 (one h14 (g 1 (g 2 (one h15 (g 1 (g 5 (g 3 (g 4 (g 1 (g 2 (g 2 (g 2 (g 1 (g 1 (g 2 (one h16 (one h17 done)))))))))))))))))))))))))
def s18 := mv s1 2336
def s19 := mv s18 2096
theorem h19 : Safe ct 9 s19 := branch (g 3 (g 7 (g 8 (g 7 done))))
def s20 := mv s18 2128
theorem h20 : Safe ct 9 s20 := branch (g 2 (g 8 (g 10 (g 7 done))))
theorem h18 : Safe ct 10 s18 := branch (g 2 (one h19 (g 3 (one h20 (g 1 (g 3 (g 2 (g 3 (g 1 (g 1 (g 2 done)))))))))))
def s21 := mv s1 3360
theorem h21 : Safe ct 10 s21 := branch (g 2 (g 1 (g 1 (g 3 (g 4 done)))))
def s22 := mv s1 2096
def s23 := mv s22 2336
theorem h23 : Safe ct 9 s23 := branch (g 1 (g 7 (g 5 done)))
def s24 := mv s22 2096
theorem h24 : Safe ct 9 s24 := branch (g 1 (g 9 (g 10 (g 5 done))))
def s25 := mv s22 2352
theorem h25 : Safe ct 9 s25 := branch (g 3 (g 7 (g 8 (g 6 done))))
def s26 := mv s22 2112
theorem h26 : Safe ct 9 s26 := branch (g 7 (g 7 (g 6 done)))
def s27 := mv s22 2128
theorem h27 : Safe ct 9 s27 := branch (g 1 (g 6 (g 7 (g 7 (g 6 done)))))
def s28 := mv s22 2384
theorem h28 : Safe ct 9 s28 := branch (g 7 (g 6 (g 5 done)))
def s29 := mv s22 2113
theorem h29 : Safe ct 9 s29 := branch (g 2 (g 7 (g 9 done)))
def s30 := mv s22 2385
theorem h30 : Safe ct 9 s30 := branch (g 3 (g 7 done))
def s31 := mv s22 3378
theorem h31 : Safe ct 9 s31 := branch (g 1 (g 5 (g 5 (g 4 done))))
def s32 := mv s22 3410
theorem h32 : Safe ct 9 s32 := branch (g 1 (g 6 (g 6 done)))
def s33 := mv s22 3155
theorem h33 : Safe ct 9 s33 := branch (g 1 (g 4 (g 5 (g 7 (g 6 (g 5 done))))))
def s34 := mv s22 529
theorem h34 : Safe ct 9 s34 := branch (g 4 (g 8 (g 9 done)))
def s35 := mv s22 546
theorem h35 : Safe ct 9 s35 := branch (g 5 (g 8 (g 7 (g 4 done))))
def s36 := mv s22 563
theorem h36 : Safe ct 9 s36 := branch (g 1 (g 8 (g 6 (g 8 (g 6 done)))))
def s37 := mv s22 1587
theorem h37 : Safe ct 9 s37 := branch (g 2 (g 6 (g 4 (g 5 (g 5 (g 5 done))))))
def s38 := mv s22 597
theorem h38 : Safe ct 9 s38 := branch (g 4 (g 5 (g 6 (g 7 (g 6 (g 5 done))))))
def s39 := mv s22 1621
theorem h39 : Safe ct 9 s39 := branch (g 3 (g 2 (g 3 (g 4 (g 3 (g 4 (g 4 (g 4 (g 3 (g 4 done))))))))))
theorem h22 : Safe ct 10 s22 := branch (g 1 (one h23 (g 1 (one h24 (g 1 (one h25 (g 1 (one h26 (g 1 (one h27 (g 1 (one h28 (g 1 (g 3 (one h29 (g 2 (one h30 (g 1 (one h31 (g 2 (one h32 (g 1 (one h33 (g 1 (g 1 (g 2 (one h34 (one h35 (g 1 (one h36 (one h37 (g 1 (one h38 (one h39 done))))))))))))))))))))))))))))))))))
def s40 := mv s1 3120
def s41 := mv s40 304
theorem h41 : Safe ct 9 s41 := branch (g 4 (g 7 (g 4 done)))
def s42 := mv s40 2112
theorem h42 : Safe ct 9 s42 := branch (g 1 (g 7 (g 7 (g 8 done))))
def s43 := mv s40 2368
theorem h43 : Safe ct 9 s43 := branch (g 1 (g 6 (g 6 (g 5 (g 6 done)))))
def s44 := mv s40 2144
theorem h44 : Safe ct 9 s44 := branch (g 1 (g 6 (g 8 (g 7 done))))
def s45 := mv s40 2400
theorem h45 : Safe ct 9 s45 := branch (g 1 (g 5 (g 6 (g 4 (g 4 done)))))
def s46 := mv s40 2145
theorem h46 : Safe ct 9 s46 := branch (g 3 (g 3 (g 5 (g 4 (g 6 (g 5 (g 5 done)))))))
def s47 := mv s40 2402
theorem h47 : Safe ct 9 s47 := branch (g 2 (g 7 done))
def s48 := mv s40 2371
theorem h48 : Safe ct 9 s48 := branch (g 5 (g 5 (g 5 done)))
def s49 := mv s40 2403
theorem h49 : Safe ct 9 s49 := branch (g 4 (g 6 (g 5 done)))
def s50 := mv s40 512
theorem h50 : Safe ct 9 s50 := branch (g 1 (g 5 (g 7 done)))
def s51 := mv s40 580
theorem h51 : Safe ct 9 s51 := branch (g 3 (g 6 (g 6 (g 6 done))))
def s52 := mv s40 614
theorem h52 : Safe ct 9 s52 := branch (g 2 (g 4 (g 5 (g 7 (g 6 done)))))
def s53 := mv s40 1638
theorem h53 : Safe ct 9 s53 := branch (g 1 (g 3 (g 3 (g 4 (g 4 done)))))
theorem h40 : Safe ct 10 s40 := branch (one h41 (g 1 (g 2 (one h42 (g 1 (one h43 (g 1 (g 2 (one h44 (g 1 (one h45 (g 2 (g 2 (one h46 (g 1 (g 4 (g 3 (one h47 (g 1 (one h48 (g 1 (g 2 (one h49 (g 2 (g 1 (g 2 (one h50 (g 1 (g 1 (one h51 (g 1 (g 1 (one h52 (one h53 done))))))))))))))))))))))))))))))))))
def s54 := mv s1 2352
theorem h54 : Safe ct 10 s54 := branch (g 1 (g 3 (g 2 (g 3 done))))
def s55 := mv s1 3376
theorem h55 : Safe ct 10 s55 := branch (g 1 (g 3 (g 3 done)))
def s56 := mv s1 2112
def s57 := mv s56 2112
theorem h57 : Safe ct 9 s57 := branch (g 5 (g 8 (g 7 done)))
def s58 := mv s56 2128
theorem h58 : Safe ct 9 s58 := branch (g 2 (g 6 (g 9 (g 7 (g 6 done)))))
def s59 := mv s56 2113
theorem h59 : Safe ct 9 s59 := branch (g 5 (g 7 (g 9 done)))
def s60 := mv s56 563
theorem h60 : Safe ct 9 s60 := branch (g 3 (g 10 (g 8 done)))
def s61 := mv s56 1587
theorem h61 : Safe ct 9 s61 := branch (g 1 (g 7 (g 7 (g 8 done))))
def s62 := mv s56 597
theorem h62 : Safe ct 9 s62 := branch (g 3 (g 7 (g 9 (g 7 done))))
def s63 := mv s56 1621
theorem h63 : Safe ct 9 s63 := branch (g 2 (g 5 (g 6 (g 8 (g 7 done)))))
theorem h56 : Safe ct 10 s56 := branch (g 2 (g 1 (g 2 (one h57 (g 2 (one h58 (g 3 (one h59 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 2 (g 2 (one h60 (one h61 (g 1 (g 1 (one h62 (one h63 done))))))))))))))))))))))
def s64 := mv s1 3136
theorem h64 : Safe ct 10 s64 := branch (g 2 (g 1 (g 1 (g 1 (g 2 (g 2 (g 4 (g 4 (g 2 (g 3 done))))))))))
def s65 := mv s1 2128
def s66 := mv s65 2336
theorem h66 : Safe ct 9 s66 := branch (g 6 (g 6 done))
def s67 := mv s65 2096
theorem h67 : Safe ct 9 s67 := branch (g 4 (g 11 (g 9 (g 6 done))))
def s68 := mv s65 3120
theorem h68 : Safe ct 9 s68 := branch (g 3 (g 7 (g 8 (g 7 done))))
def s69 := mv s65 2352
theorem h69 : Safe ct 9 s69 := branch (g 3 (g 9 (g 9 (g 8 done))))
def s70 := mv s65 2112
theorem h70 : Safe ct 9 s70 := branch (g 4 (g 7 (g 9 (g 8 (g 6 done)))))
def s71 := mv s65 2128
theorem h71 : Safe ct 9 s71 := branch (g 7 (g 9 (g 8 (g 6 done))))
def s72 := mv s65 3121
theorem h72 : Safe ct 9 s72 := branch (g 6 (g 7 (g 9 (g 7 done))))
def s73 := mv s65 3137
theorem h73 : Safe ct 9 s73 := branch (g 4 (g 9 (g 9 done)))
def s74 := mv s65 3378
theorem h74 : Safe ct 9 s74 := branch (g 4 (g 7 (g 6 done)))
def s75 := mv s65 3156
theorem h75 : Safe ct 9 s75 := branch (g 4 (g 4 (g 5 (g 6 done))))
def s76 := mv s65 512
theorem h76 : Safe ct 9 s76 := branch (g 3 (g 8 (g 8 done)))
def s77 := mv s65 529
theorem h77 : Safe ct 9 s77 := branch (g 1 (g 5 (g 8 (g 7 (g 9 (g 7 done))))))
def s78 := mv s65 1553
theorem h78 : Safe ct 9 s78 := branch (g 2 (g 6 (g 6 (g 8 (g 7 done)))))
def s79 := mv s65 546
theorem h79 : Safe ct 9 s79 := branch (g 6 (g 8 (g 6 (g 6 done))))
def s80 := mv s65 563
theorem h80 : Safe ct 9 s80 := branch (g 5 (g 8 (g 10 (g 8 done))))
def s81 := mv s65 1587
theorem h81 : Safe ct 9 s81 := branch (g 1 (g 6 (g 6 (g 7 (g 8 done)))))
def s82 := mv s65 580
theorem h82 : Safe ct 9 s82 := branch (g 3 (g 8 (g 9 (g 6 done))))
def s83 := mv s65 597
theorem h83 : Safe ct 9 s83 := branch (g 6 (g 10 (g 7 done)))
theorem h65 : Safe ct 10 s65 := branch (g 1 (one h66 (g 1 (one h67 (one h68 (one h69 (g 1 (one h70 (g 1 (g 1 (g 1 (one h71 (g 2 (g 3 (one h72 (g 1 (one h73 (g 1 (g 2 (one h74 (g 1 (g 2 (g 1 (g 1 (g 1 (one h75 (one h76 (g 1 (one h77 (one h78 (one h79 (g 1 (one h80 (one h81 (one h82 (g 1 (one h83 done)))))))))))))))))))))))))))))))))))))
def s84 := mv s1 3152
def s85 := mv s84 304
theorem h85 : Safe ct 9 s85 := branch (g 2 (g 7 (g 6 done)))
def s86 := mv s84 2112
theorem h86 : Safe ct 9 s86 := branch (g 3 (g 8 (g 7 (g 7 done))))
def s87 := mv s84 2368
theorem h87 : Safe ct 9 s87 := branch (g 2 (g 7 (g 6 (g 6 (g 6 done)))))
def s88 := mv s84 2128
theorem h88 : Safe ct 9 s88 := branch (g 2 (g 7 (g 8 (g 7 done))))
def s89 := mv s84 2371
theorem h89 : Safe ct 9 s89 := branch (g 4 (g 6 (g 6 done)))
def s90 := mv s84 512
theorem h90 : Safe ct 9 s90 := branch (g 2 (g 6 (g 6 done)))
def s91 := mv s84 546
theorem h91 : Safe ct 9 s91 := branch (g 2 (g 5 (g 5 (g 6 (g 7 done)))))
def s92 := mv s84 580
theorem h92 : Safe ct 9 s92 := branch (g 6 (g 7 (g 8 done)))
theorem h84 : Safe ct 10 s84 := branch (one h85 (g 3 (one h86 (g 1 (one h87 (g 1 (one h88 (g 1 (g 1 (g 2 (g 4 (g 4 (g 2 (g 2 (g 3 (one h89 (g 1 (g 2 (g 2 (g 2 (g 2 (one h90 (g 1 (one h91 (g 1 (one h92 (g 1 (g 1 (g 2 done)))))))))))))))))))))))))))))
def s93 := mv s1 2384
def s94 := mv s93 2096
theorem h94 : Safe ct 9 s94 := branch (g 4 (g 12 (g 8 done)))
def s95 := mv s93 2112
theorem h95 : Safe ct 9 s95 := branch (g 3 (g 8 (g 8 done)))
def s96 := mv s93 512
theorem h96 : Safe ct 9 s96 := branch (g 8 (g 8 done))
theorem h93 : Safe ct 10 s93 := branch (g 2 (g 1 (g 1 (one h94 (g 2 (one h95 (g 1 (g 4 (g 2 (g 2 (one h96 done)))))))))))
def s97 := mv s1 3408
theorem h97 : Safe ct 10 s97 := branch (g 2 (g 1 (g 1 (g 3 (g 3 done)))))
def s98 := mv s1 3105
theorem h98 : Safe ct 10 s98 := branch (g 2 (g 2 (g 7 done)))
def s99 := mv s1 2337
def s100 := mv s99 1056
theorem h100 : Safe ct 9 s100 := branch (g 5 (g 11 (g 8 (g 6 done))))
def s101 := mv s99 2080
theorem h101 : Safe ct 9 s101 := branch (g 6 (g 7 (g 7 (g 6 (g 5 (g 4 done))))))
def s102 := mv s99 3104
theorem h102 : Safe ct 9 s102 := branch (g 2 (g 5 (g 4 (g 5 (g 5 (g 5 done))))))
def s103 := mv s99 2096
theorem h103 : Safe ct 9 s103 := branch (g 7 (g 8 (g 8 done)))
def s104 := mv s99 2112
theorem h104 : Safe ct 9 s104 := branch (g 2 (g 9 (g 8 done)))
def s105 := mv s99 2128
theorem h105 : Safe ct 9 s105 := branch (g 7 (g 11 (g 7 done)))
def s106 := mv s99 3152
theorem h106 : Safe ct 9 s106 := branch (g 6 (g 7 (g 6 done)))
def s107 := mv s99 2384
theorem h107 : Safe ct 9 s107 := branch (g 5 (g 6 done))
def s108 := mv s99 512
theorem h108 : Safe ct 9 s108 := branch (g 2 (g 4 (g 4 (g 5 (g 7 (g 5 (g 6 (g 6 (g 4 done)))))))))
def s109 := mv s99 1536
theorem h109 : Safe ct 9 s109 := branch (g 1 (g 3 (g 3 (g 2 (g 3 (g 4 (g 4 (g 4 done))))))))
theorem h99 : Safe ct 10 s99 := branch (one h100 (one h101 (one h102 (one h103 (g 1 (g 2 (one h104 (g 1 (one h105 (one h106 (one h107 (g 1 (one h108 (one h109 done))))))))))))))
def s110 := mv s1 3361
def s111 := mv s110 48
theorem h111 : Safe ct 9 s111 := branch (g 7 (g 6 (g 7 (g 6 (g 5 (g 5 (g 3 done)))))))
def s112 := mv s110 1072
theorem h112 : Safe ct 9 s112 := branch (g 2 (g 5 (g 4 (g 5 (g 5 (g 5 done))))))
def s113 := mv s110 2112
theorem h113 : Safe ct 9 s113 := branch (g 6 (g 6 (g 7 (g 6 done))))
def s114 := mv s110 2144
theorem h114 : Safe ct 9 s114 := branch (g 6 (g 6 (g 7 (g 7 done))))
def s115 := mv s110 2401
theorem h115 : Safe ct 9 s115 := branch (g 4 (g 7 (g 6 done)))
def s116 := mv s110 512
theorem h116 : Safe ct 9 s116 := branch (g 3 (g 4 (g 4 (g 5 (g 4 (g 4 (g 4 (g 4 done))))))))
theorem h110 : Safe ct 10 s110 := branch (one h111 (one h112 (g 1 (g 1 (one h113 (g 3 (g 2 (one h114 (g 1 (g 1 (g 3 (one h115 (g 1 (one h116 (g 1 done)))))))))))))))
def s117 := mv s1 2097
theorem h117 : Safe ct 10 s117 := branch (g 3 (g 1 (g 2 (g 3 (g 4 done)))))
def s118 := mv s1 3121
theorem h118 : Safe ct 10 s118 := branch (g 2 (g 1 (g 4 done)))
def s119 := mv s1 2353
def s120 := mv s119 2080
theorem h120 : Safe ct 9 s120 := branch (g 1 (g 8 (g 8 (g 7 done))))
def s121 := mv s119 2128
theorem h121 : Safe ct 9 s121 := branch (g 9 (g 8 done))
theorem h119 : Safe ct 10 s119 := branch (one h120 (g 1 (g 1 (one h121 done))))
def s122 := mv s1 3377
def s123 := mv s122 48
theorem h123 : Safe ct 9 s123 := branch (g 8 (g 7 (g 8 (g 5 done))))
def s124 := mv s122 2144
theorem h124 : Safe ct 9 s124 := branch (g 5 (g 7 (g 8 done)))
theorem h122 : Safe ct 10 s122 := branch (one h123 (g 1 (g 1 (g 1 (one h124 (g 2 done))))))
def s125 := mv s1 2113
def s126 := mv s125 2352
theorem h126 : Safe ct 9 s126 := branch (g 7 (g 8 done))
theorem h125 : Safe ct 10 s125 := branch (g 3 (one h126 (g 3 (g 3 (g 2 (g 3 done))))))
def s127 := mv s1 3137
theorem h127 : Safe ct 10 s127 := branch (g 1 (g 1 (g 2 (g 5 done))))
def s128 := mv s1 2129
theorem h128 : Safe ct 10 s128 := branch (g 2 (g 2 (g 2 (g 3 (g 7 (g 2 done))))))
def s129 := mv s1 3153
theorem h129 : Safe ct 10 s129 := branch (g 2 (g 2 (g 3 (g 4 done))))
def s130 := mv s1 2385
def s131 := mv s130 2080
theorem h131 : Safe ct 9 s131 := branch (g 1 (g 7 (g 9 (g 7 (g 6 done)))))
def s132 := mv s130 2112
theorem h132 : Safe ct 9 s132 := branch (g 7 (g 8 (g 8 done)))
def s133 := mv s130 2128
theorem h133 : Safe ct 9 s133 := branch (g 1 (g 8 (g 10 done)))
def s134 := mv s130 512
theorem h134 : Safe ct 9 s134 := branch (g 1 (g 5 (g 6 (g 8 (g 8 (g 8 (g 6 done)))))))
def s135 := mv s130 1536
theorem h135 : Safe ct 9 s135 := branch (g 4 (g 5 (g 6 (g 8 done))))
theorem h130 : Safe ct 10 s130 := branch (g 1 (one h131 (g 1 (g 1 (g 1 (g 1 (g 1 (one h132 (g 1 (g 2 (one h133 (g 1 (one h134 (one h135 done))))))))))))))
def s136 := mv s1 3409
def s137 := mv s136 48
theorem h137 : Safe ct 9 s137 := branch (g 4 (g 4 (g 8 (g 8 (g 6 (g 6 done))))))
def s138 := mv s136 1072
theorem h138 : Safe ct 9 s138 := branch (g 4 (g 6 (g 7 (g 6 done))))
def s139 := mv s136 2112
theorem h139 : Safe ct 9 s139 := branch (g 1 (g 7 (g 9 (g 9 done))))
def s140 := mv s136 2128
theorem h140 : Safe ct 9 s140 := branch (g 5 (g 6 (g 7 (g 7 done))))
def s141 := mv s136 512
theorem h141 : Safe ct 9 s141 := branch (g 3 (g 5 (g 6 (g 6 (g 5 (g 6 done))))))
theorem h136 : Safe ct 10 s136 := branch (one h137 (one h138 (g 2 (one h139 (g 1 (g 2 (one h140 (g 1 (g 2 (g 2 (one h141 (g 1 done))))))))))))
def s142 := mv s1 3122
def s143 := mv s142 320
theorem h143 : Safe ct 9 s143 := branch (g 5 (g 5 (g 5 done)))
def s144 := mv s142 2400
theorem h144 : Safe ct 9 s144 := branch (g 3 (g 8 (g 7 done)))
theorem h142 : Safe ct 10 s142 := branch (g 1 (g 1 (g 1 (g 5 (one h143 (g 1 (g 1 (g 3 (one h144 (g 3 (g 5 (g 2 (g 1 (g 2 (g 2 (g 3 (g 2 (g 2 (g 1 done)))))))))))))))))))
def s145 := mv s1 3378
def s146 := mv s145 48
theorem h146 : Safe ct 9 s146 := branch (g 6 (g 6 (g 7 (g 8 (g 5 done)))))
def s147 := mv s145 2096
theorem h147 : Safe ct 9 s147 := branch (g 2 (g 6 (g 6 (g 7 done))))
def s148 := mv s145 2128
theorem h148 : Safe ct 9 s148 := branch (g 7 (g 7 (g 6 done)))
def s149 := mv s145 2144
theorem h149 : Safe ct 9 s149 := branch (g 1 (g 5 (g 6 (g 7 (g 6 done)))))
theorem h145 : Safe ct 10 s145 := branch (one h146 (one h147 (g 2 (one h148 (one h149 (g 2 (g 2 (g 5 (g 3 done)))))))))
def s150 := mv s1 3138
theorem h150 : Safe ct 10 s150 := branch (g 4 (g 2 (g 3 (g 4 (g 2 (g 7 (g 6 (g 3 done))))))))
def s151 := mv s1 3154
def s152 := mv s151 304
theorem h152 : Safe ct 9 s152 := branch (g 5 (g 9 (g 11 done)))
def s153 := mv s151 320
theorem h153 : Safe ct 9 s153 := branch (g 6 (g 5 (g 6 done)))
def s154 := mv s151 321
theorem h154 : Safe ct 9 s154 := branch (g 5 (g 6 done))
def s155 := mv s151 512
theorem h155 : Safe ct 9 s155 := branch (g 3 (g 6 (g 8 done)))
theorem h151 : Safe ct 10 s151 := branch (g 1 (g 1 (one h152 (g 1 (g 4 (one h153 (g 1 (g 1 (g 2 (g 1 (g 2 (g 2 (g 2 (g 3 (one h154 (g 1 (g 1 (g 2 (g 2 (g 2 (g 2 (g 1 (g 1 (g 1 (g 1 (g 1 (g 2 (g 3 (g 2 (g 1 (one h155 done)))))))))))))))))))))))))))))))
def s156 := mv s1 3410
def s157 := mv s156 48
theorem h157 : Safe ct 9 s157 := branch (g 3 (g 7 (g 6 (g 10 (g 10 (g 6 (g 5 done)))))))
def s158 := mv s156 2096
theorem h158 : Safe ct 9 s158 := branch (g 2 (g 5 (g 6 (g 7 (g 6 done)))))
def s159 := mv s156 320
theorem h159 : Safe ct 9 s159 := branch (g 3 (g 8 done))
def s160 := mv s156 2128
theorem h160 : Safe ct 9 s160 := branch (g 5 (g 7 (g 7 (g 7 done))))
def s161 := mv s156 2144
theorem h161 : Safe ct 9 s161 := branch (g 6 (g 8 (g 8 done)))
def s162 := mv s156 512
theorem h162 : Safe ct 9 s162 := branch (g 2 (g 3 (g 4 (g 4 (g 4 (g 4 (g 5 (g 5 (g 5 done)))))))))
theorem h156 : Safe ct 10 s156 := branch (one h157 (g 1 (one h158 (g 1 (g 4 (g 4 (one h159 (g 1 (g 2 (one h160 (g 1 (g 2 (one h161 (g 1 (g 1 (g 1 (g 2 (g 3 (one h162 (g 1 done))))))))))))))))))))
def s163 := mv s1 3139
def s164 := mv s163 48
theorem h164 : Safe ct 9 s164 := branch (g 4 (g 8 (g 8 done)))
def s165 := mv s163 320
theorem h165 : Safe ct 9 s165 := branch (g 2 (g 7 (g 6 done)))
def s166 := mv s163 2384
theorem h166 : Safe ct 9 s166 := branch (g 2 (g 5 (g 7 (g 6 done))))
def s167 := mv s163 2400
theorem h167 : Safe ct 9 s167 := branch (g 3 (g 3 (g 5 (g 6 (g 5 done)))))
def s168 := mv s163 2145
theorem h168 : Safe ct 9 s168 := branch (g 4 (g 7 (g 8 done)))
def s169 := mv s163 2146
theorem h169 : Safe ct 9 s169 := branch (g 1 (g 4 (g 5 (g 7 (g 6 done)))))
def s170 := mv s163 2388
theorem h170 : Safe ct 9 s170 := branch (g 2 (g 7 (g 5 done)))
def s171 := mv s163 512
theorem h171 : Safe ct 9 s171 := branch (g 4 (g 8 (g 8 (g 8 done))))
theorem h163 : Safe ct 10 s163 := branch (one h164 (g 2 (g 2 (g 3 (one h165 (g 1 (g 1 (g 3 (one h166 (g 1 (g 2 (one h167 (g 1 (g 2 (g 1 (one h168 (g 1 (one h169 (g 1 (one h170 (g 2 (g 1 (g 1 (g 1 (one h171 (g 1 done))))))))))))))))))))))))))
def s172 := mv s1 3155
def s173 := mv s172 48
theorem h173 : Safe ct 9 s173 := branch (g 1 (g 8 (g 11 (g 7 done))))
def s174 := mv s172 320
theorem h174 : Safe ct 9 s174 := branch (g 7 (g 5 (g 5 done)))
def s175 := mv s172 2128
theorem h175 : Safe ct 9 s175 := branch (g 6 (g 8 (g 8 done)))
def s176 := mv s172 2384
theorem h176 : Safe ct 9 s176 := branch (g 4 (g 5 (g 7 (g 6 done))))
def s177 := mv s172 512
theorem h177 : Safe ct 9 s177 := branch (g 5 (g 4 (g 6 (g 6 (g 7 done)))))
theorem h172 : Safe ct 10 s172 := branch (one h173 (g 1 (g 1 (g 2 (g 2 (g 5 (one h174 (g 1 (g 1 (g 1 (one h175 (g 1 (one h176 (g 2 (g 2 (g 3 (g 2 (g 2 (g 3 (g 1 (g 3 (one h177 (g 1 done)))))))))))))))))))))))
def s178 := mv s1 3411
def s179 := mv s178 48
theorem h179 : Safe ct 9 s179 := branch (g 5 (g 7 (g 8 (g 7 (g 6 done)))))
def s180 := mv s178 2096
theorem h180 : Safe ct 9 s180 := branch (g 6 (g 6 (g 7 done)))
def s181 := mv s178 2128
theorem h181 : Safe ct 9 s181 := branch (g 7 (g 8 (g 8 done)))
def s182 := mv s178 96
theorem h182 : Safe ct 9 s182 := branch (g 2 (g 4 (g 6 (g 4 (g 4 (g 3 done))))))
def s183 := mv s178 2144
theorem h183 : Safe ct 9 s183 := branch (g 7 (g 7 (g 7 done)))
theorem h178 : Safe ct 10 s178 := branch (one h179 (one h180 (g 2 (one h181 (one h182 (one h183 (g 2 (g 1 (g 1 done)))))))))
def s184 := mv s1 3156
def s185 := mv s184 48
theorem h185 : Safe ct 9 s185 := branch (g 4 (g 8 (g 11 (g 7 done))))
def s186 := mv s184 320
theorem h186 : Safe ct 9 s186 := branch (g 5 (g 6 (g 6 done)))
def s187 := mv s184 2384
theorem h187 : Safe ct 9 s187 := branch (g 3 (g 5 (g 7 (g 7 done))))
def s188 := mv s184 512
theorem h188 : Safe ct 9 s188 := branch (g 4 (g 6 (g 6 (g 8 (g 7 done)))))
theorem h184 : Safe ct 10 s184 := branch (one h185 (g 1 (g 1 (g 5 (one h186 (g 2 (g 3 (one h187 (g 2 (g 2 (g 2 (g 5 (g 1 (g 1 (g 2 (one h188 (g 1 done)))))))))))))))))
def s189 := mv s1 546
def s190 := mv s189 1040
theorem h190 : Safe ct 9 s190 := branch (g 2 (g 5 (g 4 (g 6 (g 6 (g 6 (g 5 (g 4 done))))))))
def s191 := mv s189 3088
theorem h191 : Safe ct 9 s191 := branch (g 2 (g 5 (g 5 (g 4 (g 6 (g 5 done))))))
def s192 := mv s189 3120
theorem h192 : Safe ct 9 s192 := branch (g 1 (g 6 (g 7 (g 7 done))))
def s193 := mv s189 3136
theorem h193 : Safe ct 9 s193 := branch (g 1 (g 8 (g 7 (g 8 done))))
def s194 := mv s189 3152
theorem h194 : Safe ct 9 s194 := branch (g 2 (g 4 (g 4 (g 4 (g 5 (g 6 (g 5 done)))))))
def s195 := mv s189 2385
theorem h195 : Safe ct 9 s195 := branch (g 1 (g 7 (g 10 done)))
def s196 := mv s189 2386
theorem h196 : Safe ct 9 s196 := branch (g 5 (g 5 (g 5 done)))
def s197 := mv s189 3139
theorem h197 : Safe ct 9 s197 := branch (g 6 (g 7 (g 6 (g 6 done))))
def s198 := mv s189 3155
theorem h198 : Safe ct 9 s198 := branch (g 3 (g 6 (g 7 (g 7 done))))
def s199 := mv s189 3156
theorem h199 : Safe ct 9 s199 := branch (g 5 (g 8 (g 8 done)))
def s200 := mv s189 512
theorem h200 : Safe ct 9 s200 := branch (g 1 (g 8 (g 9 (g 7 done))))
theorem h189 : Safe ct 10 s189 := branch (one h190 (one h191 (g 3 (g 2 (g 1 (one h192 (g 1 (one h193 (one h194 (g 1 (g 2 (one h195 (g 1 (g 2 (g 2 (g 2 (g 2 (one h196 (g 1 (one h197 (one h198 (g 1 (one h199 (one h200 (g 1 done)))))))))))))))))))))))))
def s201 := mv s1 1570
def s202 := mv s201 32
theorem h202 : Safe ct 9 s202 := branch (g 1 (g 4 (g 4 (g 4 (g 4 (g 8 (g 6 (g 5 (g 4 done)))))))))
def s203 := mv s201 1056
theorem h203 : Safe ct 9 s203 := branch (g 3 (g 6 (g 5 (g 6 done))))
def s204 := mv s201 2080
theorem h204 : Safe ct 9 s204 := branch (g 2 (g 4 (g 4 (g 5 (g 5 (g 5 (g 5 done)))))))
def s205 := mv s201 2112
theorem h205 : Safe ct 9 s205 := branch (g 4 (g 7 (g 6 (g 7 done))))
def s206 := mv s201 2128
theorem h206 : Safe ct 9 s206 := branch (g 1 (g 5 (g 7 (g 6 (g 8 done)))))
def s207 := mv s201 2144
theorem h207 : Safe ct 9 s207 := branch (g 2 (g 3 (g 3 (g 4 (g 4 (g 5 (g 4 (g 4 (g 4 done)))))))))
def s208 := mv s201 289
theorem h208 : Safe ct 9 s208 := branch (g 3 (g 7 (g 10 done)))
def s209 := mv s201 305
theorem h209 : Safe ct 9 s209 := branch (g 4 (g 3 (g 7 (g 4 done))))
def s210 := mv s201 2353
theorem h210 : Safe ct 9 s210 := branch (g 3 (g 4 (g 6 done)))
def s211 := mv s201 2401
theorem h211 : Safe ct 9 s211 := branch (g 2 (g 5 (g 7 (g 6 done))))
def s212 := mv s201 2403
theorem h212 : Safe ct 9 s212 := branch (g 3 (g 8 (g 5 done)))
theorem h201 : Safe ct 10 s201 := branch (one h202 (one h203 (one h204 (g 3 (g 1 (g 3 (g 2 (one h205 (g 1 (g 1 (one h206 (g 1 (one h207 (g 1 (g 1 (one h208 (g 1 (g 4 (one h209 (g 1 (one h210 (g 2 (g 1 (g 1 (g 2 (one h211 (g 3 (g 1 (g 2 (g 2 (g 2 (g 1 (g 2 (one h212 (g 1 (g 1 (g 1 (g 1 (g 1 done)))))))))))))))))))))))))))))))))))))))
def s213 := mv s1 563
def s214 := mv s213 2354
theorem h214 : Safe ct 9 s214 := branch (g 3 (g 5 (g 5 done)))
def s215 := mv s213 2386
theorem h215 : Safe ct 9 s215 := branch (g 1 (g 6 (g 6 done)))
def s216 := mv s213 3155
theorem h216 : Safe ct 9 s216 := branch (g 4 (g 5 (g 7 (g 6 (g 6 done)))))
def s217 := mv s213 3411
theorem h217 : Safe ct 9 s217 := branch (g 4 (g 8 (g 6 done)))
def s218 := mv s213 563
theorem h218 : Safe ct 9 s218 := branch (g 1 (g 6 (g 7 (g 6 (g 7 done)))))
def s219 := mv s213 1587
theorem h219 : Safe ct 9 s219 := branch (g 4 (g 6 (g 5 (g 6 (g 5 (g 6 done))))))
theorem h213 : Safe ct 10 s213 := branch (g 1 (g 2 (g 1 (g 1 (g 1 (g 2 (g 1 (g 3 (one h214 (g 1 (g 2 (g 1 (g 1 (one h215 (g 1 (g 1 (one h216 (one h217 (g 1 (g 1 (one h218 (one h219 done))))))))))))))))))))))
def s220 := mv s1 1587
def s221 := mv s220 2129
theorem h221 : Safe ct 9 s221 := branch (g 5 (g 8 (g 8 done)))
def s222 := mv s220 2145
theorem h222 : Safe ct 9 s222 := branch (g 6 (g 7 (g 8 done)))
theorem h220 : Safe ct 10 s220 := branch (g 1 (g 2 (g 1 (g 1 (g 1 (g 2 (g 1 (one h221 (one h222 (g 1 (g 2 (g 3 (g 2 (g 3 (g 2 (g 3 (g 2 (g 1 (g 1 done)))))))))))))))))))
def s223 := mv s1 580
def s224 := mv s223 2354
theorem h224 : Safe ct 9 s224 := branch (g 1 (g 7 (g 5 done)))
def s225 := mv s223 3155
theorem h225 : Safe ct 9 s225 := branch (g 1 (g 7 (g 8 (g 9 done))))
def s226 := mv s223 563
theorem h226 : Safe ct 9 s226 := branch (g 2 (g 10 (g 10 done)))
def s227 := mv s223 1587
theorem h227 : Safe ct 9 s227 := branch (g 1 (g 6 (g 7 (g 7 (g 7 done)))))
def s228 := mv s223 580
theorem h228 : Safe ct 9 s228 := branch (g 11 (g 7 done))
theorem h223 : Safe ct 10 s223 := branch (g 1 (g 3 (one h224 (g 1 (g 4 (g 1 (g 1 (g 1 (g 1 (one h225 (g 1 (g 1 (g 1 (one h226 (one h227 (one h228 (g 1 done)))))))))))))))))
def s229 := mv s1 597
def s230 := mv s229 1040
theorem h230 : Safe ct 9 s230 := branch (g 4 (g 6 (g 9 (g 9 (g 8 (g 6 done))))))
def s231 := mv s229 3088
theorem h231 : Safe ct 9 s231 := branch (g 5 (g 6 (g 5 (g 6 (g 6 done)))))
def s232 := mv s229 1296
theorem h232 : Safe ct 9 s232 := branch (g 6 (g 6 (g 11 (g 8 done))))
def s233 := mv s229 1056
theorem h233 : Safe ct 9 s233 := branch (g 4 (g 7 (g 9 (g 7 done))))
def s234 := mv s229 1312
theorem h234 : Safe ct 9 s234 := branch (g 1 (g 6 (g 8 done)))
def s235 := mv s229 3120
theorem h235 : Safe ct 9 s235 := branch (g 2 (g 5 (g 5 (g 6 (g 6 (g 6 done))))))
def s236 := mv s229 3376
theorem h236 : Safe ct 9 s236 := branch (g 2 (g 4 (g 4 (g 4 (g 4 (g 4 (g 5 done)))))))
def s237 := mv s229 3136
theorem h237 : Safe ct 9 s237 := branch (g 3 (g 3 (g 5 (g 4 (g 6 (g 5 (g 6 done)))))))
def s238 := mv s229 3152
theorem h238 : Safe ct 9 s238 := branch (g 4 (g 6 (g 5 (g 6 (g 6 done)))))
def s239 := mv s229 2353
theorem h239 : Safe ct 9 s239 := branch (g 2 (g 8 (g 10 done)))
def s240 := mv s229 2354
theorem h240 : Safe ct 9 s240 := branch (g 1 (g 4 (g 5 (g 5 done))))
def s241 := mv s229 3378
theorem h241 : Safe ct 9 s241 := branch (g 4 (g 6 done))
def s242 := mv s229 3139
theorem h242 : Safe ct 9 s242 := branch (g 1 (g 5 (g 8 (g 8 done))))
def s243 := mv s229 3156
theorem h243 : Safe ct 9 s243 := branch (g 1 (g 6 (g 7 (g 8 done))))
def s244 := mv s229 512
theorem h244 : Safe ct 9 s244 := branch (g 1 (g 6 (g 7 (g 5 done))))
def s245 := mv s229 1536
theorem h245 : Safe ct 9 s245 := branch (g 1 (g 4 (g 6 (g 5 (g 6 done)))))
def s246 := mv s229 563
theorem h246 : Safe ct 9 s246 := branch (g 2 (g 5 (g 7 (g 9 (g 6 done)))))
def s247 := mv s229 1587
theorem h247 : Safe ct 9 s247 := branch (g 1 (g 3 (g 4 (g 5 (g 4 (g 5 (g 5 (g 6 done))))))))
def s248 := mv s229 580
theorem h248 : Safe ct 9 s248 := branch (g 5 (g 6 (g 7 (g 5 done))))
def s249 := mv s229 1604
theorem h249 : Safe ct 9 s249 := branch (g 2 (g 7 (g 8 done)))
def s250 := mv s229 597
theorem h250 : Safe ct 9 s250 := branch (g 4 (g 9 (g 7 done)))
theorem h229 : Safe ct 10 s229 := branch (one h230 (one h231 (one h232 (g 1 (one h233 (g 1 (one h234 (g 1 (one h235 (one h236 (one h237 (g 1 (one h238 (one h239 (g 2 (g 3 (one h240 (one h241 (g 1 (g 2 (g 1 (g 2 (one h242 (g 1 (g 1 (one h243 (one h244 (one h245 (one h246 (one h247 (one h248 (one h249 (one h250 done)))))))))))))))))))))))))))))))))
def s251 := mv s1 1621
def s252 := mv s251 32
theorem h252 : Safe ct 9 s252 := branch (g 3 (g 5 (g 6 (g 7 (g 9 (g 7 (g 4 (g 4 done))))))))
def s253 := mv s251 1056
theorem h253 : Safe ct 9 s253 := branch (g 2 (g 5 (g 5 (g 5 (g 5 (g 6 (g 5 done)))))))
def s254 := mv s251 2080
theorem h254 : Safe ct 9 s254 := branch (g 1 (g 5 (g 4 (g 5 (g 5 (g 6 (g 5 done)))))))
def s255 := mv s251 288
theorem h255 : Safe ct 9 s255 := branch (g 4 (g 5 (g 4 (g 6 (g 10 (g 7 done))))))
def s256 := mv s251 1312
theorem h256 : Safe ct 9 s256 := branch (g 2 (g 6 (g 6 (g 7 (g 8 done)))))
def s257 := mv s251 48
theorem h257 : Safe ct 9 s257 := branch (g 5 (g 5 (g 8 (g 8 (g 6 done)))))
def s258 := mv s251 1072
theorem h258 : Safe ct 9 s258 := branch (g 5 (g 6 (g 7 (g 8 done))))
def s259 := mv s251 304
theorem h259 : Safe ct 9 s259 := branch (g 5 (g 5 (g 8 done)))
def s260 := mv s251 2352
theorem h260 : Safe ct 9 s260 := branch (g 3 (g 4 (g 7 done)))
def s261 := mv s251 2112
theorem h261 : Safe ct 9 s261 := branch (g 2 (g 4 (g 6 (g 7 (g 6 (g 7 done))))))
def s262 := mv s251 2368
theorem h262 : Safe ct 9 s262 := branch (g 2 (g 2 (g 4 (g 4 (g 4 (g 3 (g 4 (g 4 (g 4 done)))))))))
def s263 := mv s251 3392
theorem h263 : Safe ct 9 s263 := branch (g 1 (g 3 (g 4 (g 4 done))))
def s264 := mv s251 2128
theorem h264 : Safe ct 9 s264 := branch (g 3 (g 3 (g 4 (g 5 (g 4 (g 5 (g 5 (g 5 done))))))))
def s265 := mv s251 3152
theorem h265 : Safe ct 9 s265 := branch (g 3 (g 3 (g 4 (g 4 done))))
def s266 := mv s251 2144
theorem h266 : Safe ct 9 s266 := branch (g 2 (g 4 (g 5 (g 4 (g 6 (g 5 (g 5 done)))))))
def s267 := mv s251 289
theorem h267 : Safe ct 9 s267 := branch (g 5 (g 6 (g 9 done)))
def s268 := mv s251 1313
theorem h268 : Safe ct 9 s268 := branch (g 3 (g 7 (g 9 done)))
def s269 := mv s251 305
theorem h269 : Safe ct 9 s269 := branch (g 2 (g 3 (g 6 (g 7 done))))
def s270 := mv s251 2353
theorem h270 : Safe ct 9 s270 := branch (g 1 (g 4 (g 6 done)))
def s271 := mv s251 2113
theorem h271 : Safe ct 9 s271 := branch (g 3 (g 5 (g 5 (g 6 (g 5 (g 5 done))))))
def s272 := mv s251 2369
theorem h272 : Safe ct 9 s272 := branch (g 3 (g 5 (g 7 (g 6 done))))
def s273 := mv s251 2129
theorem h273 : Safe ct 9 s273 := branch (g 4 (g 6 (g 6 (g 7 done))))
def s274 := mv s251 2385
theorem h274 : Safe ct 9 s274 := branch (g 3 (g 7 done))
def s275 := mv s251 2145
theorem h275 : Safe ct 9 s275 := branch (g 7 (g 7 (g 7 done)))
def s276 := mv s251 2370
theorem h276 : Safe ct 9 s276 := branch (g 1 (g 6 (g 6 (g 5 (g 7 done)))))
def s277 := mv s251 2371
theorem h277 : Safe ct 9 s277 := branch (g 1 (g 4 (g 5 (g 4 (g 4 done)))))
def s278 := mv s251 3156
theorem h278 : Safe ct 9 s278 := branch (g 4 (g 4 (g 5 done)))
def s279 := mv s251 3173
theorem h279 : Safe ct 9 s279 := branch (g 1 (g 4 (g 5 (g 6 done))))
def s280 := mv s251 580
theorem h280 : Safe ct 9 s280 := branch (g 2 (g 4 (g 5 (g 4 (g 4 (g 5 (g 5 done)))))))
def s281 := mv s251 1604
theorem h281 : Safe ct 9 s281 := branch (g 1 (g 2 (g 3 (g 3 (g 3 (g 3 (g 3 done)))))))
def s282 := mv s251 597
theorem h282 : Safe ct 9 s282 := branch (g 2 (g 5 (g 4 (g 5 (g 5 (g 5 done))))))
def s283 := mv s251 614
theorem h283 : Safe ct 9 s283 := branch (g 5 (g 7 (g 6 (g 6 done))))
theorem h251 : Safe ct 10 s251 := branch (one h252 (one h253 (one h254 (g 1 (one h255 (one h256 (g 1 (g 1 (one h257 (one h258 (g 1 (g 1 (one h259 (g 1 (one h260 (g 1 (one h261 (g 1 (one h262 (one h263 (one h264 (one h265 (g 1 (g 1 (one h266 (g 1 (one h267 (one h268 (g 2 (g 1 (g 1 (g 2 (one h269 (g 1 (one h270 (g 1 (one h271 (g 1 (one h272 (g 1 (one h273 (g 1 (one h274 (g 1 (one h275 (g 1 (one h276 (g 1 (g 1 (g 1 (g 2 (one h277 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (one h278 (g 1 (g 1 (one h279 (one h280 (one h281 (one h282 (g 1 (one h283 done))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h11 (one h18 (one h21 (one h22 (one h40 (one h54 (one h55 (one h56 (one h64 (one h65 (one h84 (one h93 (one h97 (group [(.cut 5764695487991050240)] (one h98 (one h99 (one h110 (one h117 (one h118 (one h119 (one h122 (one h125 (one h127 (one h128 (one h129 (one h130 (one h136 (one h142 (one h145 (one h150 (one h151 (one h156 (one h163 (one h172 (one h178 (one h184 (one h189 (one h201 (one h213 (one h220 (one h223 (one h229 (one h251 done))))))))))))))))))))))))))))))))))))))))))))
end A.Pivot.R24
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part24 : FrontPlan.Safe ct 11 (rk.getD 24 blank) := R24.h1
end A.Pivot
namespace A.Pivot
open A
open FrontPlan
theorem after24 : SafeList ct 11 (rk.drop 24) := one part24 (done)
theorem after23 : SafeList ct 11 (rk.drop 23) := one part23 (after24)
theorem after22 : SafeList ct 11 (rk.drop 22) := one part22 (after23)
theorem after21 : SafeList ct 11 (rk.drop 21) := one part21 (after22)
theorem after20 : SafeList ct 11 (rk.drop 20) := one part20 (after21)
theorem after19 : SafeList ct 11 (rk.drop 19) := one part19 (after20)
theorem after18 : SafeList ct 11 (rk.drop 18) := one part18 (after19)
theorem after17 : SafeList ct 11 (rk.drop 17) := one part17 (after18)
theorem after16 : SafeList ct 11 (rk.drop 16) := one part16 (after17)
theorem after15 : SafeList ct 11 (rk.drop 15) := one part15 (after16)
theorem after14 : SafeList ct 11 (rk.drop 14) := one part14 (after15)
theorem after13 : SafeList ct 11 (rk.drop 13) := one part13 (after14)
theorem after12 : SafeList ct 11 (rk.drop 12) := one part12 (after13)
theorem after11 : SafeList ct 11 (rk.drop 11) := one part11 (after12)
theorem after10 : SafeList ct 11 (rk.drop 10) := one part10 (after11)
theorem after9 : SafeList ct 11 (rk.drop 9) := one part9 (after10)
theorem after8 : SafeList ct 11 (rk.drop 8) := one part8 (after9)
theorem after7 : SafeList ct 11 (rk.drop 7) := one part7 (after8)
theorem after6 : SafeList ct 11 (rk.drop 6) := one part6 (after7)
theorem after5 : SafeList ct 11 (rk.drop 5) := one part5 (after6)
theorem after4 : SafeList ct 11 (rk.drop 4) := one part4 (after5)
theorem after3 : SafeList ct 11 (rk.drop 3) := one part3 (after4)
theorem after2 : SafeList ct 11 (rk.drop 2) := one part2 (after3)
theorem after1 : SafeList ct 11 (rk.drop 1) := one part1 (after2)
theorem after0 : SafeList ct 11 (rk.drop 0) := one part0 (after1)
set_option maxRecDepth 100000 in
theorem node : Bank.SubRefute [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] 17361641481138401520 12 := by
  apply @rootsBound ct 12 [rb]
  · intro s hs; have eq : s = rb := List.mem_singleton.mp hs; subst s
    exact childSafe after0 (by decide +kernel)
  · exact (ball_cons F930 (ball_cons F931 (ball_cons F932 (ball_cons F933 (ball_cons F934 (ball_cons F935 (ball_cons F936 (ball_cons F937 (ball_cons F938 (ball_cons F939 (ball_cons F940 (ball_cons F941 (ball_cons F942 (ball_cons F943 (ball_cons F944 (ball_cons F945 (ball_cons F946 (ball_cons F947 (ball_cons F948 (ball_cons F949 (ball_cons F950 (ball_cons F951 (ball_cons F952 ball_nil)))))))))))))))))))))))
  all_goals decide +kernel
end A.Pivot
namespace A
def lastCut : List Supports.Claim := [⟨17361641481138401520,[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320],12⟩]
set_option maxRecDepth 100000 in
def lastTree : Tree.Plan := (.branch (.bad 0 1) (.branch (.bad 8 10) (.branch (.bad 23 19) (.branch (.bad 2 10) (.branch (.bad 8 24) (.branch (.bad 0 32) (.cut 0)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full13 : SubRefute CELL_FULL 13 := Tree.close (p:=lastTree) (cuts:=lastCut) (ball_cons Pivot.node ball_nil) (by decide +kernel) (by decide +kernel)
theorem cost14 {k : ℕ} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) k) : 14 ≤ k := by
  obtain ⟨C,hf,hs,hr⟩ := h
  exact (lower full13 C hf hr).trans hs
end A
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [2, 4]⟩,
  ⟨.not, [6]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.and, [3, 8]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.or, [0, 10]⟩,
  ⟨.not, [11]⟩,
  ⟨.or, [0, 7]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.and, [5, 9]⟩,
  ⟨.or, [6, 15]⟩,
  ⟨.and, [14, 16]⟩,
  ⟨.and, [13, 17]⟩,
  ⟨.or, [12, 18]⟩], 19⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (tableIndex x)) 14 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127874__k14_aux

theorem PEqualNP.Outside.V_meta_127874__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_127874__k14_aux.upper, fun _ h => PEqualNP.Outside.V_meta_127874__k14_aux.A.cost14 h⟩
