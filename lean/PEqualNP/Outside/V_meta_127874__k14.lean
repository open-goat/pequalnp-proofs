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
-- Gate masks need not be forced until a surviving branch inspects them.
def st (n : ℕ) (f : ℕ → Bool) : Bool := f n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α := f n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := rfl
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
def flatCount874 (m : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => if isFlatOn m w then (flatCount874 m ws).succ else flatCount874 m ws
theorem flatCount874_spec (m : Nat) (ws : List Nat) (nd : ws.Nodup) :
    flatCount874 m ws = (ws.toFinset.filter (isFlatOn m · = true)).card := by
  induction ws with
  | nil => simp [flatCount874]
  | cons w ws ih =>
    obtain ⟨hm,ht⟩ := List.nodup_cons.mp nd
    cases hw : isFlatOn m w <;> simp [flatCount874,hw,ih ht,Finset.filter_insert,hm]
def fits874 (M T K : Nat) (ws : List Nat) (c : Claim) : Bool :=
  let m := c.mask
  let t := T &&& m
  let stock := c.stock.map (· &&& m)
  (m &&& M == m) && (t == TARGET_FULL &&& m) && (t != 0) && (t != m) &&
    ws.all (fun w => let x := w &&& m; (x == 0) || (x == m) || stock.contains x) &&
    decide (K ≤ c.budget + flatCount874 m ws)
theorem fits874_eq (M T K : Nat) (ws : List Nat) (c : Claim) (nd : ws.Nodup) :
    fits874 M T K ws c = fits M T K ws c := by
  apply Bool.eq_iff_iff.mpr
  simp [fits874,fits,flatCount874_spec _ _ nd,compatible,inAvailM,Bank.avM]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
    refine ⟨a,b,c,d,?_,f⟩
    intro w hw
    specialize e w hw
    tauto
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,?_⟩,f⟩
    intro w hw
    specialize e w hw
    tauto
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
  | k, .known p _, s => Supports.fits874 c.m (tgt c) k (s.ws.map W.tt) p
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
      rw [Supports.fits874_eq _ _ _ _ _ nd] at h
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
def z930 : Chart := ⟨INP_ALL,17294086455919964160,(2^60-1),packedGuard 0,packedBInit 9 [],[]⟩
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
theorem F930 : Bank.SubRefute INP_ALL 17294086455919964160 9 := by
  apply @rootsBound z930 9 r930
  · exact w930x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z931 : Chart := ⟨INP_ALL,13889313184910721216,(2^64-1),packedGuard 0,packedBInit 8 [],[]⟩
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
theorem F931 : Bank.SubRefute INP_ALL 13889313184910721216 8 := by
  apply @rootsBound z931 8 r931
  · exact w931x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z932 : Chart := ⟨INP_ALL,13848780169779658800,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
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
theorem F932 : Bank.SubRefute INP_ALL 13848780169779658800 9 := by
  apply @rootsBound z932 9 r932
  · exact w932x5y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z933 : Chart := ⟨INP_ALL,17294086451909099760,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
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
theorem F933 : Bank.SubRefute INP_ALL 17294086451909099760 9 := by
  apply @rootsBound z933 9 r933
  · exact w933x7y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z934 : Chart := ⟨INP_ALL,5787213827046133840,(2^60-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r934 := rootStock957 z934 7
theorem w934x1y0 : SafeList z934 7 (r934.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F934 : Bank.SubRefute INP_ALL 5787213827046133840 7 := by
  apply @rootsBound z934 7 r934
  · exact w934x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z935 : Chart := ⟨INP_ALL,13889313182485327920,(2^63-1),packedGuard 0,packedBInit 9 [],[]⟩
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
theorem F935 : Bank.SubRefute INP_ALL 13889313182485327920 9 := by
  apply @rootsBound z935 9 r935
  · exact w935x3y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z936 : Chart := ⟨INP_ALL,11574339349564641360,(2^60-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r936 := rootStock957 z936 7
theorem w936x1y0 : SafeList z936 7 (r936.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F936 : Bank.SubRefute INP_ALL 11574339349564641360 7 := by
  apply @rootsBound z936 7 r936
  · exact w936x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z937 : Chart := ⟨INP_ALL,4629771061636907072,(2^15-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r937 := rootStock957 z937 5
theorem w937x1y0 : SafeList z937 5 (r937.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F937 : Bank.SubRefute INP_ALL 4629771061636907072 5 := by
  apply @rootsBound z937 5 r937
  · exact w937x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z938 : Chart := ⟨INP_ALL,4026593280,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r938 := rootStock957 z938 5
theorem w938x1y0 : SafeList z938 5 (r938.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F938 : Bank.SubRefute INP_ALL 4026593280 5 := by
  apply @rootsBound z938 5 r938
  · exact w938x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z939 : Chart := ⟨INP_ALL,4042322160,(2^63-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r939 := rootStock957 z939 6
theorem w939x1y0 : SafeList z939 6 (r939.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F939 : Bank.SubRefute INP_ALL 4042322160 6 := by
  apply @rootsBound z939 6 r939
  · exact w939x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z940 : Chart := ⟨INP_ALL,3472328296227680304,(2^55-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r940 := rootStock957 z940 6
theorem w940x1y0 : SafeList z940 6 (r940.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F940 : Bank.SubRefute INP_ALL 3472328296227680304 6 := by
  apply @rootsBound z940 6 r940
  · exact w940x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z941 : Chart := ⟨INP_ALL,5764695485306654720,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r941 := rootStock957 z941 5
theorem w941x1y0 : SafeList z941 5 (r941.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F941 : Bank.SubRefute INP_ALL 5764695485306654720 5 := by
  apply @rootsBound z941 5 r941
  · exact w941x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z942 : Chart := ⟨INP_ALL,11529303009683066880,(2^15-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r942 := rootStock957 z942 6
theorem w942x1y0 : SafeList z942 6 (r942.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F942 : Bank.SubRefute INP_ALL 11529303009683066880 6 := by
  apply @rootsBound z942 6 r942
  · exact w942x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z943 : Chart := ⟨INP_ALL,3458817291183992832,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r943 := rootStock957 z943 5
theorem w943x1y0 : SafeList z943 5 (r943.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F943 : Bank.SubRefute INP_ALL 3458817291183992832 5 := by
  apply @rootsBound z943 5 r943
  · exact w943x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z944 : Chart := ⟨INP_ALL,4616260056593219600,(2^15-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r944 := rootStock957 z944 5
theorem w944x1y0 : SafeList z944 5 (r944.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F944 : Bank.SubRefute INP_ALL 4616260056593219600 5 := by
  apply @rootsBound z944 5 r944
  · exact w944x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z945 : Chart := ⟨INP_ALL,11551909312352788560,(2^64-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r945 := rootStock957 z945 7
theorem w945x1y0 : SafeList z945 7 (r945.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F945 : Bank.SubRefute INP_ALL 11551909312352788560 7 := by
  apply @rootsBound z945 7 r945
  · exact w945x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z946 : Chart := ⟨INP_ALL,10416984888683040912,(2^64-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r946 := rootStock957 z946 7
theorem w946x1y0 : SafeList z946 7 (r946.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F946 : Bank.SubRefute INP_ALL 10416984888683040912 7 := by
  apply @rootsBound z946 7 r946
  · exact w946x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z947 : Chart := ⟨INP_ALL,264913582878960,(2^55-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r947 := rootStock957 z947 5
theorem w947x1y0 : SafeList z947 5 (r947.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F947 : Bank.SubRefute INP_ALL 264913582878960 5 := by
  apply @rootsBound z947 5 r947
  · exact w947x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z948 : Chart := ⟨INP_ALL,88304527626320,(2^16-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r948 := rootStock957 z948 4
theorem w948x1y0 : SafeList z948 4 (r948.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F948 : Bank.SubRefute INP_ALL 88304527626320 4 := by
  apply @rootsBound z948 4 r948
  · exact w948x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z949 : Chart := ⟨INP_ALL,67553994426286080,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r949 := rootStock957 z949 4
theorem w949x1y0 : SafeList z949 4 (r949.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F949 : Bank.SubRefute INP_ALL 67553994426286080 4 := by
  apply @rootsBound z949 4 r949
  · exact w949x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z950 : Chart := ⟨INP_ALL,263882790727680,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r950 := rootStock957 z950 4
theorem w950x1y0 : SafeList z950 4 (r950.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F950 : Bank.SubRefute INP_ALL 263882790727680 4 := by
  apply @rootsBound z950 4 r950
  · exact w950x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z951 : Chart := ⟨INP_ALL,13511005043687472,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r951 := rootStock957 z951 4
theorem w951x1y0 : SafeList z951 4 (r951.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F951 : Bank.SubRefute INP_ALL 13511005043687472 4 := by
  apply @rootsBound z951 4 r951
  · exact w951x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A
open FrontPlan
def z952 : Chart := ⟨INP_ALL,13835269161527279808,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r952 := rootStock957 z952 5
theorem w952x1y0 : SafeList z952 5 (r952.drop 0) := group (List.replicate 1 Plan.endp) (done)
theorem F952 : Bank.SubRefute INP_ALL 13835269161527279808 5 := by
  apply @rootsBound z952 5 r952
  · exact w952x1y0
  · exact ball_nil
  all_goals decide +kernel
end A
namespace A.Pivot
open A
open FrontPlan
def ct : Chart := ⟨INP_ALL,17361641481138401520,(2^247-1),packedGuard 23,packedBInit 12 [(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)],[(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)]⟩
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
namespace A.Pivot
open FrontPlan
abbrev e := Plan.endp
def layer (n : Nat) (xs : List (Nat × Plan)) : Plan := .split ((List.range n).map fun i => (xs.findSome? fun (m,p) => if m.testBit i then some p else none).getD .endp)
def u (n b : Nat) (p : Plan) : Plan := layer n [(b,p)]
theorem viaPlan {n : Nat} {s : St} (p : Plan) (ok : eval ct n p s = true := by decide +kernel) : Safe ct n s := fun good => sound good n p s ok
def q0 : Plan := .known ⟨17294086451909099760,INP_ALL,9⟩ F933
def q1 : Plan := fact 88993080299760 7 [1357905920,687205253280,71194464239808,87962272419840,88991722373120]
def q2 : Plan := fact 5787213827046133840 7 [4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120,5787213827046113280]
set_option maxHeartbeats 1200000 in
def q3 : Plan := fact 8138181139755958272 8 [176609055211520,2351055617237450752,4665870504433811456,8070626458134904832,8138004530700746752,8138181135713697792]
def q4 : Plan := fact 12731817436784918656 7 [9259542123273814144,11574392332281217152,12682277291116494848,12731676149540716544,12731817433820561408]
set_option maxHeartbeats 1200000 in
def q5 : Plan := fact 3472398939849781360 8 [70643622101056,2314885530818453536,3458887659928186880,3472275313511104512,3472398939041300480]
set_option maxHeartbeats 1200000 in
def q6 : Plan := fact 12731817436784918656 8 [9259542123273814144,11574392332281217152,12682277291116494848,12731676149540716544,12731817433820561408]
set_option maxHeartbeats 1200000 in
def q7 : Plan := fact 88308569886800 8 [2694840320,4042260480,70646855909440,87964956774400,88304527605760]
def q8 : Plan := .known ⟨67553994426286080,INP_ALL,4⟩ F949
def q9 : Plan := fact 17361553176610734080 7 [11574427654092226560,13889242541288587264,17293998494989680640,17361376567555522560,17361553172568473600]
def qA : Plan := .known ⟨13889313184910721216,INP_ALL,8⟩ F931
def qB : Plan := fact 8070573679429316608 7 [1879076864,2305878194122661888,4611756388245323776,8070450534126977024,8070573677550239744]
def qC : Plan := fact 3472275313511104512 4 [2314850209007403008,3458764514625847296,3472275312702652416]
def qD : Plan := fact 3458887659928186880 7 [70368744194048,123145302339584,2305878194122661888,3458764514625847296,3458887659122851840]
def qE : Plan := .known ⟨4026593280,INP_ALL,5⟩ F938
def qF : Plan := fact 16204198714651222176 7 [11574427654092267680,13889313183832768640,16141147357784875008,16203951461973884928,16204198711956340736]
def qG : Plan := fact 16204198714651222176 6 [11574427654092267680,13889313183832768640,16141147357784875008,16203951461973884928,16204198711956340736]
set_option maxHeartbeats 1200000 in
def qH : Plan := fact 17361641477096099920 8 [11574427651397386240,13889313181676879936,17294086451893391360,17361376563513262080,17361641477096079360]
set_option maxHeartbeats 1200000 in
def qI : Plan := fact 17348130473401929792 8 [1346392128,11565420314703691776,13889313182754816064,17294086453235568640,17347865765977522176,17348130472055537664]
def qJ : Plan := fact 5787213827046133840 7 [4629771061636907072,5764695483964456960,5764695485306654720,5787125522518507520,5787213825698693120]
def qK : Plan := .known ⟨13889313182485327920,INP_ALL,9⟩ F935
def qL : Plan := fact 5787213827046133840 7 [4629771061636907072,5764695485306654720,5787125522518507520,5787213483448729600,5787213825698693120]
set_option maxHeartbeats 1200000 in
def qM : Plan := fact 13889313181676912832 8 [9259542121117941888,13835269161514745856,13889101250810609664,13889313181676863488]
def qN : Plan := .known ⟨5787213827046133840,INP_ALL,7⟩ F934
def qO : Plan := .known ⟨3458817291183992832,INP_ALL,5⟩ F943
def qP : Plan := fact 31525680314347632 7 [1879076864,9007337232670752,18014674465341504,31525199277981696,31525678427930624]
def qQ : Plan := fact 3472540227093921792 7 [211930866253824,2315026818062614528,3459028397416513536,3472275313511104512,3472540226285469696]
def qR : Plan := fact 5782710226345021520 7 [4629771060563165248,5764695484232892416,5764695484232912896,5782621921817395200,5782710226071322624]
def qS : Plan := fact 13889313181676912832 7 [49344,9259542121117941888,13835269161514745856,13889101250810609664,13889313181676863488]
def qT : Plan := fact 3458817291183992832 5 [805318656,2305878194122661888,3458764514625847296]
def qU : Plan := fact 13889313184910721216 7 [1077952576,9259542123273814144,13835269164735971328,13889101254044418048,13889313181676863488]
def qV : Plan := fact 13889313181676912832 6 [49344,9259542121117941888,13835269161514745856,13889101250810609664,13889313181676863488]
def qW : Plan := fact 17361376567555543120 7 [11574251045037015040,13889101254044434496,17293822573129256960,17361376563513262080,17361376567555522560]
def qX : Plan := fact 17361641477904531456 7 [538968064,808452096,11574427651936354304,13889313181676863488,17294086452698677248,17361376564321714176]
def qY : Plan := fact 5787213758326657088 7 [1347440704,88235808149568,4629771061636907072,5764695485306654720,5787213756979216384]
def qZ : Plan := fact 9259542124621254864 7 [9223512777832845312,9259400837377032192,9259542121117908992,9259542123273814144,9259542124351766720]
def qa : Plan := fact 17361641477096099920 7 [11574427651397386240,13889313181676879936,17294086451893391360,17361376563513262080,17361641477096079360]
set_option maxHeartbeats 1200000 in
def qb : Plan := fact 12731852758595969184 8 [2964365472,9259542123273814144,11574427654092267680,12682312475488591872,12731676149540716544,12731852755631603712]
def qc : Plan := fact 5787213827046133840 7 [4629771060558954496,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def qd : Plan := .known ⟨4629771061636907072,INP_ALL,5⟩ F937
def qe : Plan := .known ⟨13511005043687472,INP_ALL,4⟩ F951
def qf : Plan := .known ⟨88304527626320,INP_ALL,4⟩ F948
def qg : Plan := fact 5787213827046133840 6 [1347440720,22518341739479120,4629771061636907072,5787125522518507520,5787213825698693120]
def qh : Plan := fact 5787213827046133840 6 [1347440720,88304527626320,4629771061636907072,5764695485306654720,5787213825698693120]
set_option maxHeartbeats 1200000 in
def qi : Plan := fact 13835269988295950528 8 [9223513326246461568,13835058057429647360,13835269163662229504,13835269986148417536]
def qj : Plan := fact 3472487244377358336 7 [2314991496251572224,3458975620858380288,3472275313511104512,3472487243568906240]
def qk : Plan := fact 13889313182754816064 7 [9259542121117908992,13835269162588454912,13889101251888545792,13889313181676863488]
def ql : Plan := fact 45124988006584560 7 [10506480,87960930242560,36099990405267648,45035996284190720,45036683478958240,45124987996078080]
def qm : Plan := fact 5787213827046133840 7 [20560,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def qn : Plan := fact 12682330067674640384 7 [9223512776490647552,11529390970613309440,12682136553628106752,12682330064721805312]
def qo : Plan := fact 3459028397416574976 7 [211106232582144,2306018931611049984,3458764514625847296,3459028396611207168]
def qp : Plan := fact 4665800408420073664 7 [1086341312,36029346783166592,4611756388245323776,4665729215042158592,4665800407333732352]
def qq : Plan := .known ⟨17294086455919964160,INP_ALL,9⟩ F930
def qr : Plan := fact 13835269989369692352 7 [9223513326246461568,13835058058503389184,13835269164735971328,13835269986148417536]
def qs : Plan := fact 16186184042337591456 7 [11574427654092267680,13871298511519137920,16141147358858633216,16185937064538144768,16186184038568951808]
def qt : Plan := fact 16186184042337591456 6 [11574427654092267680,13871298511519137920,16141147358858633216,16185937064538144768,16186184038568951808]
set_option maxHeartbeats 1200000 in
def qu : Plan := fact 11574427654361755824 8 [9259542123273814144,11529390970881748992,11574251045306499072,11574427651397386240,11574427654092267680]
def qv : Plan := fact 194272925102256 7 [2964324352,141289400074368,176611750092960,193516999323648,194269960732672]
def qw : Plan := fact 12731870419501449216 7 [9259542123273781248,11574427654092226560,12682330067674595328,12731676149540716544,12731870416537124864]
def qx : Plan := fact 17361587673788104704 7 [11574391782525403136,13889312360277000192,16186148170770726912,17294033679361818624,17361376567555522560,17361587669745795072]
def qy : Plan := fact 67730603481538720 7 [175921860485120,45212605339443360,54184482785230976,67553994426286080,67730603465768960]
set_option maxHeartbeats 1200000 in
def qz : Plan := fact 45300909867069680 8 [263882790727680,36240727893655744,45035996284190720,45212605339443360,45300909856522240]
set_option maxHeartbeats 1200000 in
def q10 : Plan := fact 13511006398468336 8 [1086341312,1342197760,4503669694287952,9007336704180384,13510800240017408,13511005040541696]
def q11 : Plan := fact 1220494122279768304 7 [45036683478958240,54044020174749888,1152939097061330944,1220475499301568512,1220494121995599872]
set_option maxHeartbeats 1200000 in
def q12 : Plan := fact 13902753477612830880 8 [9268549459969605792,13835198795991777280,13889242541288620160,13902612052929675264,13902753474375843840]
def q13 : Plan := .known ⟨11529303009683066880,INP_ALL,6⟩ F942
def q14 : Plan := fact 1157690018086580464 7 [176609055252640,211930866303168,1153185387666010112,1157425104503701504,1157690017817034752]
def q15 : Plan := fact 263886817259520 7 [4026531840,175924544839680,211109453807616,263882790666240]
set_option maxHeartbeats 1200000 in
def q16 : Plan := fact 3472540226554974288 8 [211930866270272,2315026817523646464,3459028396879663104,3472275312972136448,3472540226285469696]
def q17 : Plan := fact 13889313181676912832 7 [211930866303168,9259542121117941888,13835269161514745856,13889313181676863488]
def q18 : Plan := fact 11529390971955507200 7 [9223512777564405760,11529215050095001600,11529390967928913920,11529390970613309440]
def q19 : Plan := fact 11574427655439646720 7 [9259542124351717376,11529390971955445760,11574251046384435200,11574427651397386240,11574427654092226560]
def q1A : Plan := fact 5787213827046133840 6 [1157442766487179344,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def q1B : Plan := fact 16204128072107073696 7 [11574427654092267680,13889242541288620160,16141076990114439168,16203951463051821056,16204128068334256128]
def q1C : Plan := fact 5787213827046133840 7 [4629771061636890624,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def q1D : Plan := fact 247256450130144 7 [3772776448,176611750092960,211934100111552,246294362775552,247252677296128]
def q1E : Plan := fact 88235808149568 5 [17592186048512,87960930242560,88235808129024]
set_option maxHeartbeats 1200000 in
def q1F : Plan := fact 1166450103191359728 8 [1086341312,9007336704180384,1152939098135089152,1166432304846864384,1166450101833433088]
def q1G : Plan := fact 67818908009103360 7 [263882790666240,45212605339402240,54255126407282688,67553994426286080,67818907993374720]
set_option maxHeartbeats 1200000 in
def q1H : Plan := fact 17294086451893432320 8 [11529390967928954880,13835269161514745856,17293822569102704640,17294086451893370880]
def q1I : Plan := fact 211930866303168 4 [141287244202112,211106232582144,211930866253824]
def q1J : Plan := fact 17294086451893432320 7 [11529390967928954880,13835269161514745856,17293822569102704640,17294086451893370880]
def q1K : Plan := fact 4629771063792812224 7 [4611756390392840192,4629700420170678272,4629771060558954496,4629771062714859648]
def q1L : Plan := fact 4629788654091391040 7 [1346392128,18014673391583296,4629700418283241472,4629771061636907072,4629788652744998912]
def q1M : Plan := fact 17361641477096079600 7 [11574427651397386400,13889313181676863680,17294086451893370880,17361376563513262080,17361641477096079360]
set_option maxHeartbeats 1200000 in
def q1N : Plan := fact 17361641481138401520 8 [1347440720,11574251045037015040,13889313184910721216,17294086455919964160,17361376567555522560,17361641477096079360]
def q1O : Plan := fact 1157654696275529936 7 [269537488,141287244202112,211930866303168,1153150203293913088,1157425104503701504]
def q1P : Plan := fact 17361464868849324048 7 [11574251042881142784,13889171894432694272,17293910530838237184,17361376564321714176,17361464868040867840]
def q1Q : Plan := fact 5787213827046133840 7 [88304527626320,4629771061636907072,5764695485306654720,5787213825698693120]
def q1R : Plan := fact 5787213829740953600 7 [2694840320,4629771063792762880,5764695487990988800,5787125525213347840,5787213825698693120]
def q1S : Plan := fact 88235808149568 5 [274877907008,70643622101056,88235808129024]
def q1T : Plan := fact 4629788722811916368 7 [4611773980699807744,4629700418014806016,4629700418284290048,4629771061636907072,4629788721464475648]
def q1U : Plan := fact 11574427654092288240 7 [20560,9259542123273830592,11529390970613329920,11574251045037015040,11574427651397386240]
def q1V : Plan := fact 4026593280 5 [1342197760,3221274624,4026531840]
def q1W : Plan := fact 11574427654092288240 7 [9259542123273830592,11529390970613329920,11574251045037015040,11574427651397386240,11574427654092267680]
def q1X : Plan := fact 5787213825968197696 7 [4629771060558970944,5764695484232912896,5787125521440571392,5787213825698693120]
def q1Y : Plan := .known ⟨4616260056593219600,INP_ALL,5⟩ F944
def q1Z : Plan := .known ⟨5764695485306654720,INP_ALL,5⟩ F941
def q1a : Plan := fact 67554342050222160 7 [4026552320,45035998968545280,54043473640177728,67553998452817920,67554338007941120]
def q1b : Plan := .known ⟨263882790727680,INP_ALL,4⟩ F950
def q1c : Plan := fact 5787213827046133840 7 [4629771061636907072,5764695485306654720,5787125522518507520,5787196166140592128,5787213825698693120]
def q1d : Plan := fact 5787213827046133840 6 [22518343081676880,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def q1e : Plan := fact 67555026560635120 7 [1342197760,22518343081676880,45036683478958240,54044021248508096,67553995768463360,67555025202708480]
def q1f : Plan := fact 17361464872083128320 7 [5787213827046113280,13889171897666502656,17293910534059458560,17361376567555522560,17361464868040867840]
set_option maxHeartbeats 1200000 in
def q1g : Plan := fact 45300909867069680 8 [263882790727680,264913582878960,36240727893655744,45212605339443360,45300909856522240]
def q1h : Plan := fact 3472451922566357152 7 [141287244202112,2315026818062655648,3458940436486332416,3472275313511104512,3472451921757863936]
def q1i : Plan := fact 17361376567555522560 6 [3472275313511104512,11574251045037015040,17293822573129236480,17361376563513262080]
def q1j : Plan := fact 13889313184910721216 7 [9259542123273814144,13835269164735971328,13871228142774943872,13889101254044418048,13889313181676863488]
def q1k : Plan := fact 67642986148679920 7 [70368744194048,45036683478958240,54114388918943936,67553994426286080,67642986132930560]
set_option maxHeartbeats 1200000 in
def q1l : Plan := fact 11529390971971236080 8 [1347440720,9223512777576988864,11529215050110730240,11529390967928913920,11529390970623795360,11529390971955507200]
def q1m : Plan := fact 11529390971971236080 7 [1347440720,9223512777576988864,11529215050110730240,11529390967928913920,11529390970623795360,11529390971955507200]
def q1n : Plan := fact 17361553176610775200 7 [1347420160,11574427654092267680,13889242541288620160,17293998494989721600,17361376567555522560,17361553172568473600]
def q1o : Plan := fact 17361553173376933920 7 [11574427651936362528,13889242538054778880,17293998491768463360,17361376564321714176,17361553172568473600]
set_option maxHeartbeats 1200000 in
def q1p : Plan := fact 12731852758595969184 8 [1157425104503701504,9259542123273814144,12682312475488591872,12731676149540716544,12731852755631603712]
def q1q : Plan := fact 4629771063792812224 7 [2155905152,4611756390392840192,4629700420170678272,4629771060558954496]
def q1r : Plan := fact 17361641477096099920 7 [20560,11574427651397386240,13889313181676879936,17294086451893391360,17361376563513262080]
def q1s : Plan := fact 17361641477365567504 7 [11574427651397386240,13889313181676863488,17294086452161810432,17361376563782746112,17361641477096079360]
set_option maxHeartbeats 1200000 in
def q1t : Plan := fact 3472275316744974576 8 [61680,3233857728,2314850211163316384,3458764517847134208,3472275312702652416,3472275316744912896]
def q1u : Plan := fact 22606302680248560 7 [10526880,87960930283520,18085042144198848,22517998152581120,22606302664458240]
def q1v : Plan := fact 3458817291183992832 5 [1152939097061330944,3458764514625847296,3458817290378674176]
def q1w : Plan := fact 17361588498421809280 7 [11574392332281217152,13889313184910704768,17294033679361802240,17361376567555522560,17361588494379515904,17361588497074389120]
def q1x : Plan := fact 16204198714651222176 6 [2314885530818453536,11574427654092267680,16141147357784875008,16203951461973884928,16204198711956340736]
def q1y : Plan := fact 17339123138056724640 6 [11574427654092267680,13871298510445379712,17294086454577766400,17338858568071249920,17339123135361843200]
def q1z : Plan := fact 9183808320499952 7 [141287252607168,175921860505600,9007199265226752,9183808309952512,9183808320479392]
def q20 : Plan := fact 11574392333628653760 7 [9259542124351766720,11529355787583406080,11574251046384435200,11574392329586343936,11574392332281217152]
def q21 : Plan := fact 17361640450346188800 7 [11574426966897459200,13889312360276951040,17294086455919902720,17361376567555522560,17361640446303928320]
def q22 : Plan := fact 67555026560635120 7 [1342197760,45036683478958240,54044021248508096,67553994421043200,67553995768463360,67555025202708480]
def q23 : Plan := fact 45036684826398960 7 [1342197760,36029347861119168,45035997631610880,45036683468472320,45036683478958240]
def q24 : Plan := fact 67555026560635120 7 [1342197760,13511005312127024,45036683478958240,67553995768463360,67555025202708480]
def q25 : Plan := fact 17361641479790960800 6 [67555025213194400,11574427654092267680,13889313183832768640,17361376566208102400,17361641477096079360]
def q26 : Plan := fact 13889313181676912832 6 [211930866303168,9259542121117941888,13835269161514745856,13889313181676863488]
def q27 : Plan := fact 45300909867069680 7 [10547440,263882790727680,264913582878960,36240727893655744,45212605339443360,45300909856522240]
def q28 : Plan := fact 17339123138056724640 6 [264569985474720,11574427654092267680,13871298510445379712,17294086454577766400,17339123135361843200]
def q29 : Plan := fact 17339123138056724640 7 [264569985474720,11574427654092267680,13871298510445379712,17294086454577766400,17339123135361843200]
def q2A : Plan := fact 17294086451893391360 7 [11529390967928913920,13835269161514713088,17293822569102704640,17294086451893370880]
def q2B : Plan := fact 16204198715729117184 7 [11574427654092226560,13889313184910671872,16141147358858575872,16203951463051821056,16204198711956340736]
def q2C : Plan := fact 4026593280 5 [61440,2684395520,3221274624]
def q2D : Plan := fact 8133765841161289728 7 [547356672,2351055615089967104,4665941144830476288,8070714415575465984,8133500927578472448]
def q2E : Plan := fact 4042322112 7 [61632,2694881408,3233857728,4026593280]
def q2F : Plan := fact 17361641481138339840 7 [1347420160,11574427654092226560,13889313184910671872,17294086455919902720,17361376567555522560,17361641477096079360]
def q2G : Plan := fact 211934908575984 7 [1347440720,4042260480,141289939050656,211110259126272,211930866253824,211934100111552]
def q2H : Plan := fact 17348130473401929792 7 [1346392128,11565420314703691776,13889313182754816064,17294086453235568640,17347865765977522176,17348130472055537664]
def q2I : Plan := fact 17361641479790960800 7 [11574427651397386240,13889313183832768640,17294086454577766400,17361376566208102400,17361641477096079360]
def q2J : Plan := fact 3472540227093983472 7 [269504592,211930866303168,2315026818062655648,3459028397416574976,3472275313511104512,3472540226285469696]
def q2K : Plan := fact 67818908009165040 7 [5263440,263882790727680,45212605339443360,54255126407332032,67553994426286080,67818907993374720]
def q2L : Plan := fact 3472540226554974288 6 [269504592,211930866270272,2315026817523646464,3459028396879663104,3472275312972136448]
def q2M : Plan := fact 16204198714651222176 7 [4629771060558954496,13889313183832768640,16141147357784875008,16203951461973884928,16204198711956340736]
def q2N : Plan := fact 17361376567555522560 6 [4042260480,11574251045037015040,13889101254044418048,17293822573129236480]
def q2O : Plan := fact 3472540226554974288 7 [269504592,211930866270272,2315026817523646464,3459028396879663104,3472275312972136448]
set_option maxHeartbeats 1200000 in
def q2P : Plan := fact 2315026821565968496 8 [1347440720,4042322032,141290478026816,2306018935100731392,2314850212510695424]
def q2Q : Plan := fact 4629788654091391040 7 [1346392128,17592454483968,4611773980699807744,4629700418283241472]
def q2R : Plan := fact 4042322160 6 [808464432,1347440720,4026593280,4042260480]
def q2S : Plan := fact 4026593280 5 [805318656,2684395520,4026531840]
def q2T : Plan := fact 16204198714651222176 7 [2314885530818453536,11574427654092267680,16141147357784875008,16203951461973884928,16204198711956340736]
def q2U : Plan := fact 5787213827046133840 6 [1347440720,1157442765409226768,5764695485306654720,5787125522518507520]
def q2V : Plan := fact 4042322112 7 [808464384,2694881408,4026593280,4042260480]
def q2W : Plan := fact 4042281152 7 [808456192,1347440704,4026552320,4042260480]
def q2X : Plan := fact 13889313184910721216 7 [211930866303168,54044020174749888,9259542123273814144,13889101254044418048,13889313181676863488]
set_option maxHeartbeats 1200000 in
def q2Y : Plan := fact 17361641481138339840 8 [67555025218437120,11574427654092226560,13889313184910671872,17361376567555522560,17361641477096079360]
def q2Z : Plan := fact 17361553176610734080 7 [176609055211520,11574427654092226560,13889242541288587264,17293998494989680640,17361553172568473600]
def q2a : Plan := fact 4042322160 6 [61680,1347440720,3233857728,4026593280]
def q2b : Plan := fact 17361376567555543120 7 [20560,11574251045037015040,13889101254044434496,17293822573129256960,17361376563513262080]
def q2c : Plan := fact 11574427655439708400 7 [176609055273200,9259542124351766720,11529390971955507200,11574251046384435200,11574427651397386240,11574427654092267680]
set_option maxHeartbeats 1200000 in
def q2d : Plan := fact 11574427655439708400 8 [176609055273200,9259542124351766720,11529390971955507200,11574251046384435200,11574427651397386240,11574427654092267680]
def q2e : Plan := fact 3526318509052145904 7 [54043195541029056,2350879006034763936,3458764514625859584,3526318508231098368,3526318509052133376]
def q2f : Plan := fact 12682330067674640384 7 [3458817291183992832,11529390970613309440,12682136553628106752,12682330064721805312]
def q2g : Plan := fact 13853283838127554624 7 [9223512776490647552,13835269164735971328,13853072457017065472,13853283834902085632]
def q2h : Plan := fact 13835269165541289984 7 [9223512777027526656,13835058059308695552,13835269161514696704,13835269164735971328]
set_option maxHeartbeats 1200000 in
def q2i : Plan := fact 67765925292589248 8 [211106232582144,22588641764196416,45177283528392832,54255126407332032,67553994426286080,67765925276811264]
def q2j : Plan := .known ⟨13848780169779658800,INP_ALL,9⟩ F932
def q2k : Plan := fact 17361587673788104704 7 [11574391782525403136,13889312360277000192,17294033679361818624,17361376567555522560,17361587669745795072]
def q2l : Plan := fact 13511005043687472 5 [206158430256,9007336695791648,13511005040541696]
def q2m : Plan := fact 3472328090069250048 7 [52776558145536,2314885393379500032,3458817291183992832,3472328089260785664]
def q2n : Plan := fact 3472540227093934128 7 [808464432,211930866253824,2315026818062622752,3459028397416525824,3472275313511104512,3472540226285469696]
def q2o : Plan := fact 11574427654361755824 7 [9259542123273814144,11529390970881748992,11574251045306499072,11574427651397386240,11574427654092267680]
set_option maxHeartbeats 1200000 in
def q2p : Plan := fact 17361641477904531456 8 [808452096,11574427651936354304,13889313181676863488,17294086452698677248,17361376564321714176]
def q2q : Plan := fact 13902824186733134064 7 [9268549457822089376,13835269161514696704,13889313181689446592,13902612049708449792,13902824186717405184]
def q2r : Plan := fact 17294086452698689536 7 [11529390968465793024,13835269161514696704,17293822569908011008,17294086451893370880]
def q2s : Plan := fact 17293910534059479040 7 [11529215048752824320,13835128427247583232,17293822573129236480,17293910530032926720]
def q2t : Plan := fact 3459028397416574976 7 [2306018931611049984,3458764514625847296,3458817291183992832,3459028396611207168]
def q2u : Plan := fact 67642986148679920 7 [45036683478958240,54114388918943936,67553994426286080,67572617404485872,67642986132930560]
def q2v : Plan := .known ⟨11551909312352788560,INP_ALL,7⟩ F945
set_option maxHeartbeats 1200000 in
def q2w : Plan := fact 45300909867069680 8 [88304527626320,263882790727680,36240727893655744,45035996284190720,45300909856522240]
set_option maxHeartbeats 1200000 in
def q2x : Plan := fact 3472540227093983472 8 [808513776,211930866303168,264913582878960,2315026818062655648,3459028397416574976,3472275313511104512,3472540226285469696]
def q2y : Plan := fact 1157654696275529936 7 [269537488,141287244202112,211930866303168,1153150203293913088,1157425104503701504,1157654696005992448]
def q2z : Plan := fact 13511830482776304 7 [805367808,824633770176,9007886988517536,13510799690563584,13511829674262528]
def q30 : Plan := fact 229595005616320 7 [3233808384,141289400074368,211934100095168,228701639835648,229591771774976]
def q31 : Plan := fact 5787213827046133840 6 [4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120,5787213826776629248]
def q32 : Plan := fact 3459028397416574976 7 [211106232582144,1153009465805524992,3458764514625847296,3459028396611207168]
def q33 : Plan := fact 17294033679377547456 7 [11529355786251698304,13835269164748554432,17293822573144965120,17294033675335237632,17294033679361818624]
def q34 : Plan := fact 13889313184910721216 7 [3233857728,9259542123273814144,13835269164735971328,13889101254044418048,13889313183832768640]
def q35 : Plan := fact 17361517854799724672 7 [4042293376,11574392332281217152,13889242541288620160,17293963310617624576,17361376567555522560,17361517850757431296]
def q36 : Plan := fact 13889313184910721216 7 [3233857728,211930866303168,9259542123273814144,13835269164735971328,13889101254044418048,13889313181676863488]
def q37 : Plan := fact 13563781614465264 7 [12632256,52776558194688,9042521076310176,13510798897840128,13563781598674944]
def q38 : Plan := fact 17361588498421776384 7 [5787196166140592128,13889313184910671872,17294033679361769472,17361376567555522560,17361588494379515904]
def q39 : Plan := fact 3472275316744974576 7 [3233857728,2314850211163316384,2314850211163336944,3458764517847134208,3472275312702652416,3472275316744912896]
def q3A : Plan := fact 13889313184910721216 7 [211930866303168,4629771061636907072,13835269164735971328,13889101254044418048,13889313181676863488]
def q3B : Plan := fact 11574462975903318208 7 [9259612766895915200,11529426154985406464,11574251045037015040,11574392332281217152,11574462973208428544]
def q3C : Plan := fact 45300909867069680 7 [10547440,88304527626320,263882790727680,36240727893655744,45035996284190720,45300909856522240]
def q3D : Plan := fact 67765925292589248 7 [211106232582144,22588641764196416,45177283528392832,54255126407332032,67553994426286080,67765925276811264]
def q3E : Plan := fact 67818908006006976 7 [263882790715392,45212605337337984,54255126407332032,67553994423140352,67818907993374720]
def q3F : Plan := fact 45300909867069680 7 [10547440,263882790727680,9060181973413936,45035996284190720,45212605339443360,45300909856522240]
def q3G : Plan := fact 211934908563648 7 [4042260480,141289939042432,211110259113984,211930866253824,211934100111552]
def q3H : Plan := fact 5787213827046133840 6 [4629771061636907072,5764695485306654720,5787125522518507520,5787213483448729600,5787213825698693120]
def q3I : Plan := fact 263886817259520 7 [4026531840,4026593280,175924544839680,211109453807616]
def q3J : Plan := fact 263886817259520 7 [4026531840,87962272419840,211109453807616,263882790666240]
def q3K : Plan := fact 229595814035456 7 [4042260480,141289939009536,211934100062208,228702445109248]
def q3L : Plan := fact 264917625077760 7 [176611750051840,211934100062208,263886817198080,264913582817280]
def q3M : Plan := fact 5787213827046133840 6 [20560,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def q3N : Plan := fact 67553994426347760 7 [61440,45035996284231840,54043195541078208,67553994410557440,67553994426286080]
def q3O : Plan := fact 5787213827046133840 6 [4629771061636907072,5764695485306634240,5764695485306654720,5787125522518507520,5787213825698693120]
def q3P : Plan := fact 17361641481138339840 7 [67555025218437120,5787213827046113280,11574427654092226560,13889313184910671872,17361376567555522560,17361641477096079360]
set_option maxHeartbeats 1200000 in
def q3Q : Plan := fact 17361641481138339840 8 [5787213827046113280,13889313184910671872,17294086455919902720,17361376567555522560,17361641477096079360]
set_option maxHeartbeats 1200000 in
def q3R : Plan := fact 17361641481138339840 8 [3472328296227667968,11574427654092226560,17294086455919902720,17361376567555522560,17361641477096079360]
def q3S : Plan := fact 4665800408420073664 7 [4611756388245323776,4629771061636907072,4665729215042158592,4665800407333732352]
set_option maxHeartbeats 1200000 in
def q3T : Plan := fact 13835269989369692352 8 [4611756663123230784,13835058058503389184,13835269164735971328,13835269986148417536]
def q3U : Plan := fact 11596945512647884800 7 [22517998142095360,9277556519639973888,11529390968465784832,11596769041031626752,11596945512095285248]
def q3V : Plan := fact 13835269989369692352 7 [4611756663123230784,13835058058503389184,13835269164735971328,13835269986148417536]
def q3W : Plan := fact 12731852758595969184 7 [1157425104503701504,9259542123273814144,12682312475488591872,12731676149540716544,12731852755631603712]
def q3X : Plan := fact 13511009082863856 7 [3233857728,4026593280,4503600974790656,4503669694287952,13510802924371968,13511005040541696]
def q3Y : Plan := fact 4629771063792812224 7 [4611756390392840192,4629700420170678272,4629771060558954496,4629771061636907072]
def q3Z : Plan := fact 17361641481138339840 7 [5787213827046113280,13835269164735922176,13889313184910671872,17294086455919902720,17361376567555522560,17361641477096079360]
def q3a : Plan := fact 5787213827046133840 6 [4629771061636890624,4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
def q3b : Plan := fact 17361553176610775200 7 [5787125522518507520,13835198795991777280,13889242541288620160,17293998494989721600,17361376567555522560,17361553172568473600]
def q3c : Plan := fact 264916277719280 7 [2694840320,176611750092960,211933022175424,263885475082240,264913582817280]
def q3d : Plan := fact 3472275316744974576 7 [3233857728,1157425105581637632,2314850211163316384,3458764517847134208,3472275312702652416,3472275316744912896]
def q3e : Plan := fact 11574445314997792944 6 [9259542123273814144,11529408562799357952,11574251045037015040,11574427654092267680,11574445312302907392]
def q3f : Plan := fact 17361641481138339840 7 [5787213827046113280,11574427654092226560,13889313184910671872,17294086455919902720,17361376567555522560,17361641477096079360]
def q3g : Plan := fact 5787213827046133840 7 [1157442765409226768,5764695485306654720,5787125522518507520,5787213825698693120]
def q3h : Plan := fact 4616277922851868752 7 [4521260802379792,4611773979357609984,4611773979626065920,4616189618324242432,4616277922582364160]
def q3i : Plan := fact 17361641481138339840 7 [3472328296227667968,5787213827046113280,17294086455919902720,17361376567555522560,17361641477096079360]
def q3j : Plan := fact 3505451200 7 [15728832,2158010496,3233857728,3505389568]
def q3k : Plan := fact 13511005849006128 7 [9007337232670752,13510799690563584,13511005040541696,13511005043687472]
def q3l : Plan := fact 12731852758595969184 7 [2964365472,49540283107377312,9259542123273814144,11574427654092267680,12731676149540716544,12731852755631603712]
def q3m : Plan := fact 4042322160 7 [15728880,808464432,2694881440,4042260480]
def q3n : Plan := fact 5787213758326657088 7 [88235808149568,22518273020002368,4629771061636907072,5787213756979216384]
def q3o : Plan := fact 5787213827046133840 6 [70643622101056,88304527626320,4629771061636907072,5764695485306654720,5787213825698693120]
def q3p : Plan := fact 9268619966152753344 7 [211930866303168,9223583145234841600,9259612766895915200,9268549322530652288,9268619963994734592]
def q3q : Plan := fact 45300909867069680 7 [263882790727680,264913582878960,36240727893655744,45300909856522240,45300909867049120]
set_option maxHeartbeats 1200000 in
def q3r : Plan := fact 12731852758595969184 8 [176609055252640,9259542123273814144,11574427654092267680,12682312475488591872,12731852755631603712]
def q3s : Plan := fact 45037029760758000 6 [2684416000,1030792212720,36029623808606400,45036686163353760,45037027065856000]
def q3t : Plan := fact 3472328227508203520 7 [52913997099008,1157442696689750016,3458817291183992832,3472328226699739136]
def q3u : Plan := fact 3472328296227680304 6 [52982716575792,1157442765409226768,3458817291183992832,3472328295419215872]
def q3v : Plan := fact 17361553176610734080 7 [176609055211520,5787125522518507520,13889242541288587264,17293998494989680640,17361553172568473600]
def q3w : Plan := fact 45300909867069680 7 [88304527626320,263882790727680,264913582878960,36240727893655744,45300909856522240]
def q3x : Plan := fact 3505443008 7 [53440,1347440704,3233857728,3489714176]
def q3y : Plan := fact 3472275316744974576 7 [61680,3233857728,1157425105581658192,2314850211163316384,3458764517847134208,3472275312702652416]
def q3z : Plan := fact 4042322112 7 [61632,808464384,2694881408,4026593280]
def q40 : Plan := fact 17361587673788104704 7 [211106232582144,11574391782525403136,13889312360277000192,17294033679361818624,17361587669745795072]
def q41 : Plan := fact 17361553176610734080 7 [176609055211520,11574427654092226560,13889242541288587264,17293998494989680640,17361553172568473600,17361553175263313920]
def q42 : Plan := fact 5787213827046133840 6 [88304527626320,4629771061636907072,5764695483964456960,5764695485306654720,5787213825698693120]
def q43 : Plan := fact 4042322160 6 [61680,808464432,2694881440,4026593280]
def q44 : Plan := fact 3472487244377358336 7 [211930866253824,2314991496251572224,3458975620858380288,3472487243568906240]
def q45 : Plan := fact 13889313184910721216 7 [211930866303168,9259542123273814144,13835269164735971328,13889101250810609664,13889313181676863488]
def q46 : Plan := fact 17294086455919964160 6 [263882790727680,5764695485306654720,13835269164735971328,17293822573129236480,17294086451893370880]
def q47 : Plan := fact 67765925292589248 7 [211106232582144,22588641764196416,54255126407332032,67553994426286080,67765925276811264]
def q48 : Plan := fact 263886817259520 7 [175924544839680,211109453807616,263882790666240,263882790727680]
def q49 : Plan := fact 17361517854799724672 7 [4042293376,141287244202112,11574392332281217152,13889242541288620160,17293963310617624576,17361517850757431296]
def q4A : Plan := fact 4629771063792812224 6 [2155905152,70643622133952,4611756390392840192,4629771060558954496]
def q4B : Plan := fact 11596945995831705600 6 [22518341739479040,9277556796665364480,11529390970613268480,11596769043179110400,11596945993131622400]
def q4C : Plan := fact 13511009082863856 7 [3233857728,4026593280,206158491888,4503669694287952,13510802924371968,13511005040541696]
def q4D : Plan := fact 5764695487991050240 7 [2684395520,4026593280,4611756390392840192,5764607527060766720]
def q4E : Plan := fact 11574427655170220256 7 [3772834016,9259542124351766720,11529390971687067648,11574251046114951168,11574427654092267680]
def q4F : Plan := fact 1220494122279768304 7 [284168432,45036683478958240,54044020174749888,1152939097061330944,1220475499301568512]
def q4G : Plan := fact 12731852758595969184 7 [2964365472,9259542123273814144,11574427654092267680,12682312475488591872,12731676149540716544,12731852755631603712]
set_option maxHeartbeats 1200000 in
def q4H : Plan := fact 13511009082863856 8 [3233857728,4026593280,4042322160,9007201949581312,9007339388575904,13510802924371968]
def q4I : Plan := fact 3472328296227680304 6 [808464432,1157442765409226768,3458817291183992832,3472275313511104512]
def q4J : Plan := fact 13511005312135184 7 [268447744,271593488,4503668616335376,13510799153692672]
def q4K : Plan := fact 3472540227093934128 7 [808464432,211930866253824,1157513409031311376,2315026818062622752,3459028397416525824,3472275313511104512]
def q4L : Plan := fact 13889313184910721216 7 [3233857728,4629771061636907072,9259542123273814144,13835269164735971328,13889101254044418048]
def q4M : Plan := fact 3472328296227680304 6 [808464432,52982716575792,2314885530818453536,3458817291183992832]
def q4N : Plan := fact 67766131451019504 7 [15778032,211106232582144,45177420967346336,54255126407332032,67553994426286080]
def q4O : Plan := fact 16204128072107073696 7 [3772817568,11574427654092267680,13889242541288620160,16141076990114439168,16203951463051821056]
def q4P : Plan := fact 4665941148055945408 7 [3233857728,36170086419038336,4611686021648613376,4611897127881195520,4665729217189642240]
def q4Q : Plan := fact 13902824186733134064 7 [15728880,9268549457822089376,13835269161514696704,13889313181689446592,13902612049708449792]
def q4R : Plan := fact 11529390971955507200 7 [4026593280,9223512777564405760,11529215050095001600,11529390970613309440]
def q4S : Plan := fact 16204198711971021024 7 [14680288,4629771060563148864,13889313181689446592,16141147355100479488,16203951459293724672]
def q4T : Plan := fact 11574427655439687840 7 [4042301600,9259542124351750272,11529390971955486720,11574251046384435200,11574427654092267680]
set_option maxHeartbeats 1200000 in
def q4U : Plan := fact 45300909867069680 8 [10547440,263882790727680,36240727893655744,45035996284190720,45212605339443360]
set_option maxHeartbeats 1200000 in
def q4V : Plan := fact 88308569927920 8 [2694881440,3233808384,4042260480,4042322160,70646855942336,87964956815360]
def q4W : Plan := fact 17294086451893432560 7 [61680,263882790727920,11529390967928955040,13835269161514746048,17293822569102704640,17294086451893432320]
def q4X : Plan := fact 88308569927920 7 [2694881440,4042260480,4042322160,70646855942336,87964956815360,88304527667440]
def q4Y : Plan := fact 13889313181676925168 7 [61680,4629771060558975056,13835269161514758144,13889101250810609664,13889313181676912832]
set_option maxHeartbeats 1200000 in
def q4Z : Plan := fact 17361553176610734080 8 [4042260480,5787125522518507520,13889242541288587264,17293998494989680640,17361376567555522560]
def q4a : Plan := fact 13889313184910721216 7 [3233857728,4629771061636907072,13835269164735971328,13889101254044418048]
def q4b : Plan := fact 45300909867069680 7 [10547440,88304527626320,263882790727680,36240727893655744,45035996284190720,45212605339443360]
def q4c : Plan := fact 17361553176610734080 7 [4042260480,5787125522518507520,13889242541288587264,17293998494989680640,17361376567555522560]
def q4d : Plan := fact 12731852758595969184 7 [2964365472,9223512776490647552,9259542123273814144,11574427654092267680,12682312475488591872,12731676149540716544]
def q4e : Plan := fact 3472275316744974576 7 [3233857728,4042322160,1157425105581658192,2314850211163316384,3458764517847134208,3472275316744912896]
def q4f : Plan := fact 17361553176610775200 7 [4042301600,3472310635322155040,11574427654092267680,17293998494989721600,17361376567555522560,17361553172568473600]
def q4g : Plan := fact 3472540227093934128 7 [808464432,211930866253824,2315026818062622752,3459028397416525824,3472275313511104512,3472540226824445984]
def q4h : Plan := fact 12731852758595969184 7 [2964365472,1157425104503701504,9259542123273814144,12682312475488591872,12731676149540716544,12731852755631603712]
def q4i : Plan := fact 13889313184910721216 7 [3233857728,4629771061636907072,13835269164735971328,13889101254044418048,13889313181676863488]
def q4j : Plan := fact 13889313184910721216 7 [9259542123273814144,13835269164735971328,13889101254044418048,13889101254044467392,13889313181676863488]
def q4k : Plan := fact 67555026560635120 7 [1342197760,1357926640,45036683478958240,54044021248508096,67553995768463360]
def q4l : Plan := fact 67555025218498800 7 [61440,15790320,45036683478999200,54044020174799040,67553994426286080]
def q4m : Plan := .known ⟨13835269161527279808,INP_ALL,5⟩ F952
def q4n : Plan := fact 3472540227093934128 7 [808464432,2315026818062622752,3459028397416525824,3472275313511104512,3472328296227680304,3472540226285469696]
def q4o : Plan := fact 5832250510525071360 7 [1357905920,45036683478958080,67555025218437120,4665800408420057088,5832161518802698240]
end A.Pivot
namespace A.Pivot.R0
open FrontPlan
def t3 : Plan := .split [q3,q4,q5,q5,e,q6,q7,q7,q3,q4,q4,(layer 10 [(640,q8),(4,q9)]),e,q6,q4]
def t5 : Plan := .split [qA,q4,qB,e,q2,qC,e,q4,qC,qD]
def t8 : Plan := .split [qH,qN,qH,qN,e,qO,qK,e,qP,qB,e,qH,qH,qH,qH,qH,qH,qH,e,e,e,e]
def t9 : Plan := .split [qN,qS,qN,q2,qC,qC,qO,qC,qR,qQ,qC,qQ,qC]
def t10 : Plan := .split [qT,qO,qB,qE,e,qO,qU,q0,qB,qV,e,qW,e,qI,qT,qU,qB,qB,e,qX,e,e,qB,qU,qU,qU,qB,qN,qB,qB,qB,e,qU,qB,qY,e]
def t11 : Plan := .split [qO,qB,qO,qZ,qO,qB,qa,e,qI,e,qB,e,e,e,qB,e,qB,e,qB,e,e,qB,qY]
def t6 : Plan := .split [(layer 11 [(544,qF),(4,q0),(1024,qG)]),(layer 7 [(4,qH),(64,qI),(2,qJ)]),qK,qK,q0,(layer 12 [(2049,qB),(8,qJ),(32,qL)]),qM,t8,q3,(layer 4 [(8,qQ),(4,qR)]),(layer 7 [(4,qH),(64,qI),(2,qJ)]),t9,(layer 11 [(1,qN),(256,qR),(1024,qQ)]),t10,t11]
def t12 : Plan := .split [qB,qB,qM,e,q2,q2,q2,q2,qB,qB]
def t14 : Plan := .split [qO,qA,q4,e,e,q2,qC,q4,qC,e,qb]
def t16 : Plan := .split [e,e,qd,qZ,e,qO,qe,qf,qC,qI,e,e,qU,qd,e,qU,qg,qh]
def t15 : Plan := .split [qO,qc,qJ,qJ,qM,e,q2,q2,q2,t16,e]
def t22 : Plan := .split [qi,qi,e,e,e,e,q4,q4,qM,qM,(layer 14 [(4096,qU),(20,qS),(1536,qj)]),e,e,e,e]
def t23 : Plan := .split [qS,e,qS,e,qj,qk,e,qj,qj,qk,qU,e]
def t21 : Plan := .split [t22,e,qM,t23,e,e]
def t24 : Plan := .split [qN,qK,e,qc,qM,qK,qK,qc,qM,qC,(layer 7 [(1,q4),(80,qC)]),qC]
def t25 : Plan := .split [qN,ql,e,e,qB,e,qA,qi,qP,qM,e,e,qi,e,(layer 14 [(1548,qH),(8192,qB)]),qB,e,qD]
def t27 : Plan := .split [qN,qE,e,e,e,e,qO,qA,qM,qP,qB,e,qM,qM,qM,q7,qM,e,e,e,(layer 12 [(26,qO),(32,qP),(1,qC)])]
def t28 : Plan := .split [qN,q2,q3,q9,q2,qC,q2,qC,qO,qC,qR,e,qm,qC]
def t30 : Plan := .split [qn,qB,(layer 10 [(33,qj),(384,qo),(512,qD)]),(layer 14 [(14829,qE),(528,q2)]),qB,e,qB,qB,e,q2]
def s1 := mv rb 3088
def s3 := mv s1 2368
def s5 := mv s1 3392
def s6 := mv s1 2384
def s12 := mv s1 3408
def s14 := mv s1 3393
def s15 := mv s1 3409
def s21 := mv s1 2370
def s24 := mv s1 3154
def s25 := mv s1 3139
def s27 := mv s1 3156
def s28 := mv s1 3412
def s30 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h27 : Safe ct 10 s27 := viaPlan t27
set_option maxHeartbeats 1200000 in
theorem h28 : Safe ct 10 s28 := viaPlan t28
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(layer 4 [(2,q0),(4,q1),(8,q2)]),(.cut 8070573679429316608)] (one h3 (one h5 (group [(layer 5 [(6,qE),(8,q2),(16,qB)])] (one h6 (one h12 (group [(layer 5 [(4,qJ),(16,q2),(8,qM)])] (one h14 (one h15 (group [(.cut 8070573679429316608),(.cut 8070573679429316608),q5] (one h21 (one h24 (one h25 (group [(.cut 8070573679429316608)] (one h27 (one h28 (one h30 done)))))))))))))))))
end A.Pivot.R0
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part0 : FrontPlan.Safe ct 11 (rk.getD 0 blank) := R0.h1
end A.Pivot
namespace A.Pivot.R1
open FrontPlan
def t3 : Plan := .split [qq,qn,qr,qs,q9,q4,qE,qs,qF,qt,q4,qu,qv,qw,qs,qt]
def t2 : Plan := .split [qN,qp,t3,(layer 10 [(64,qx),(4,qr),(256,qy)]),qz,qi,qi,qi,q10,q11,q0,e,qi,q12,(layer 12 [(2216,qF),(64,qn),(512,q8)]),qM,qM,(layer 21 [(130,qE),(139264,q8),(16,q13)]),q11]
def t5 : Plan := .split [qN,q14,e,e,qz,q14,q15,q14,qM,qM,e,e,qz,qz,qM,qM,qM,(layer 12 [(2102,qF),(512,q16)]),e,(layer 17 [(64,qE),(16,qz),(2048,q17)]),q14]
def t7 : Plan := .split [qE,qE,qN,qG,q18,q18,qS,qF,q9,qG,qG,q4,qE,qE,q19,q18,qF,qG]
def t6 : Plan := .split [qN,qE,t7,(layer 9 [(16,qS),(256,qF),(64,q19)]),q10,qE,q15,qE,q3,qM,(u 5 10 qF),(layer 5 [(2,qS),(16,qF)]),qE,qE,qM,(layer 12 [(65,qE),(8,q9),(1024,q8)]),qi,(layer 19 [(105787,qE),(270336,q1A),(4,qd)]),qE]
def t8 : Plan := .split [e,q1B,e,q1B,e,q1B,e,q1B,qF,q4,(u 5 24 q4),(u 5 24 q1C),q1B,q4]
def t10 : Plan := .split [qE,qE,qN,qG,q18,q18,qS,qF,q9,qG,qG,q4,qE,qE,q19,q18,qF,qG]
def t9 : Plan := .split [t10,qF,(layer 15 [(2048,qn),(16402,qO),(8192,qU)]),qF,e,qF,qS,qF,qF,qG,(layer 5 [(24,q1C),(5,qd)]),qF,qG]
def t13 : Plan := .split [q10,qE,qd,qJ,e,e,q1D,e,e,e,e,e,e,e,e,e]
def s1 := mv rb 3344
def s2 := mv s1 2096
def s5 := mv s1 2112
def s6 := mv s1 2128
def s8 := mv s1 3393
def s9 := mv s1 3409
def s13 := mv s1 3155
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h6 (one h8 (one h9 (group [qi] (one h13 (group [qM,qM] done))))))))
end A.Pivot.R1
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part1 : FrontPlan.Safe ct 11 (rk.getD 1 blank) := R1.h1
end A.Pivot
namespace A.Pivot.R2
open FrontPlan
def t2 : Plan := .split [q3,e,q5,e,qA,qp,q7,q7,q3,e,e,qp,e,e,qp,(layer 16 [(16384,q1E),(33280,qC),(32,qE)]),e]
def t4 : Plan := .split [ql,qd,ql,qE,e,qO,qp,qd,qp,q13,e,qW,e,qI,qp,qp,e,e,qp,e,qp,qp,q0,qp,qp,qp,e,qp,qp,qY,e]
def t5 : Plan := .split [qd,ql,qd,qE,qp,qd,qa,e,qI,qp,qp,e,e,qp,e,qp,qY]
def t3 : Plan := .split [(layer 9 [(136,qF),(1,qO),(256,qG)]),e,qK,q1F,qA,qp,qM,(layer 12 [(2056,q1),(1056,qH)]),q3,(layer 4 [(8,q1G),(2,q1C)]),e,qp,(layer 9 [(1,q0),(64,q1C),(256,q1G)]),t4,t5]
def t6 : Plan := .split [qc,qc,q1H,e,q2,q2,q2,e,e]
def t7 : Plan := .split [qN,e,qo,qp,e,qo,q1H,qo,qp,e,e,q16,qp,e,qo]
def t9 : Plan := .split [qN,e,q15,q1,e,qo,qp,q15,qd,q15,q1H,q1H,q1H,q7,e,e,q1,e,e,q15]
def t10 : Plan := .split [qN,q2,q3,q9,q2,q2,q1C,e,qd,qm]
def s1 := mv rb 3104
def s2 := mv s1 2368
def s3 := mv s1 2384
def s6 := mv s1 3409
def s7 := mv s1 3139
def s9 := mv s1 3156
def s10 := mv s1 3412
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(layer 4 [(2,q0),(4,q1)]),qA,qp,(layer 6 [(2,q0),(36,qp),(8,q1)])] (one h2 (group [(layer 5 [(1,qp),(2,q1),(4,q2)]),(layer 4 [(1,qA),(4,q2),(8,qp)])] (one h3 (group [(layer 9 [(387,qp),(12,q1),(112,q2)]),qp,e] (one h6 (one h7 (group [qp,q1F,qp] (one h9 (one h10 (group [(layer 7 [(25,qp),(4,q18),(64,q2)])] done)))))))))))
end A.Pivot.R2
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part2 : FrontPlan.Safe ct 11 (rk.getD 2 blank) := R2.h1
end A.Pivot
namespace A.Pivot.R3
open FrontPlan
def t5 : Plan := .split [q14,(layer 14 [(3,qr),(512,q1I),(1024,qS)]),qc,qr,qS,e,e,e,q1I,q1I,q2,qJ]
def t7 : Plan := .split [q1H,e,e,(layer 7 [(49,q1J),(4,qd)]),q2]
def t8 : Plan := .split [qA,qA,q0,q1K,qE,q2,qE,qE,q14,q15,q15]
def t13 : Plan := .split [qV,qd,qV,qE,e,q13,qV,qE,e,qO,qS,qd,qV,q0,e,qI,qS,qS,qS,qS,qV,qV,e,e,qV,qS,qV,e,qS,qN,qS,qS,qS,e,qY,e,qS,qV,q1L]
def t14 : Plan := .split [qd,qV,qd,q19,qV,e,qS,qd,q1M,qI,qS,qS,qS,qV,e,qS,qV,qS,e,qY,qS,q1L]
def t9 : Plan := .split [(layer 11 [(514,qF),(16,qO),(64,q0)]),(layer 6 [(4,qk),(32,qI)]),qM,qM,q3,qM,qK,qM,qA,qS,q0,q1H,(layer 6 [(4,qk),(32,qI)]),qM,qS,qS,t13,t14]
def t16 : Plan := .split [qE,e,q1O,qd,qf,qW,q1P,e,qS,qV,e,e,e,e,e,qd,q1O,qh,e,qg]
def t15 : Plan := .split [(layer 8 [(64,q1N),(34,q2)]),e,e,e,q2,q2,qc,qc,qJ,qJ,e,q2,t16,e]
def t17 : Plan := .split [e,e,e,q7,(u 2 2 q1R),e,e,e,e,e,(layer 17 [(16384,q1E),(20,q13),(65536,q1S)]),e]
def t18 : Plan := .split [e,e,q7,q2,q2,e,q2,q2,(layer 12 [(640,q8),(256,qC)]),(layer 12 [(1,q13),(8,qW)])]
def t19 : Plan := .split [q14,(layer 15 [(12,qr),(1024,q1I),(8192,qS)]),qc,e,(u 6 3 qc),qr,qS,e,q1I,q1I,q2,qJ]
def t21 : Plan := .split [e,qd,e,e,e,e,q1U,qW,e,e,e,e,q1V,e,e,e,e,e,e,e,e,e,e,e,e,e,qN,e,e,e,e,qY,e,e,e,q1L]
def t22 : Plan := .split [qd,e,qd,e,e,e,q1W,e,e,qd,e,e,e,e,e,e,e,e,e,e,e,qY,e,q1L]
def t20 : Plan := .split [e,(layer 5 [(8,q1R),(18,q8)]),e,e,e,e,(layer 9 [(256,qm),(32,qd),(16,q1C)]),(layer 6 [(2,qN),(4,q1T)]),t21,t22]
def t24 : Plan := .split [q1U,e,qd,e,e,qf,qW,q1P,e,e,e,e,qI,qU,e,e,qd,e,qh,e,qg]
def t23 : Plan := .split [e,e,q2,q2,qc,qc,qJ,qJ,q2,t24,e]
def t25 : Plan := .split [qN,qO,qA,qA,q14,e,q14,e,q14,q14,q1X,q14,e,e,e,e,e,e,qA,q14,(layer 8 [(1,qf),(8,qS)]),qo,q14,qM,q14,(u 11 194 q1X),e,e,q14]
def t27 : Plan := .split [e,q1I,(u 4 1 q1Y),qr,qr,e,e,e,e,e,q1I,e,qS,e,e,e]
def t28 : Plan := .split [q1Z,e,e,qr,qr,e,e,q1a,e,e,e,e,qS,e,e]
def t26 : Plan := .split [t27,t28,(layer 13 [(268,qS),(1,qf)]),e,qS,e]
def t29 : Plan := .split [qq,qq,e,qz,qz,e,qz,ql,qz,ql,qz,e,e,e,(layer 4 [(4,q1Z),(1,qf)]),qz,ql]
def t30 : Plan := .split [qN,ql,qq,qq,e,(u 11 548 q1I),qz,e,q14,qd,q1I,qz,(layer 14 [(96,qS),(4104,qd)]),qz,qz,qz,e,q1I,e,e,e,q1H,e,e,e,q1I,qz]
def t31 : Plan := .split [qN,qE,qM,qM,e,(layer 9 [(3,qN),(160,q1I)]),q7,e,q14,(layer 11 [(1223,qd),(48,qS)]),q7,qd,q1I,qz,(u 6 2 q1J),q7,e,e,e,q7,q7,e,q1I,qM,qM,e,e,e,e,q1I,q7]
def t32 : Plan := .split [(u 2 2 q1R),q1R,q2,q2,q1C,e,qd,q1R,qR,e,qm,q1R]
def t37 : Plan := .split [q1Z,q1Z,e,e,e,e,e,e,e,e,e,q1I,e,e,e]
def t38 : Plan := .split [q1Z,(u 3 2 q1Y),q1Z,qd,e,e,e,e,e,q1R,e,e,e,e]
def t39 : Plan := .split [q1I,e,e,q1I,e,qq,qq,e,q1I,e,e,e,q1I,e,e,(u 2 1 q1Z),e,e,e,e,q1I]
def t40 : Plan := .split [qd,q1I,qd,q1I,qq,qq,q1I,e,q1I,e,e,q1I,e,e,q1I,e,e,q1I,q1H,e,q1I]
def t42 : Plan := .split [e,q13,e,qd,e,qO,e,qd,e,e,qf,e,e,e,q1P,qO,e,e,e,e,e,e,e,e,qd,e,e]
def t35 : Plan := .split [qN,qO,qi,qi,t37,e,e,e,e,e,q14,(layer 7 [(17,qr),(64,q1I)]),t38,(layer 5 [(1,q1Z),(2,qd)]),e,e,e,e,(layer 14 [(3,q1Z),(768,qi)]),(layer 9 [(32,q1I),(2,qA),(64,qr)]),e,(layer 2 [(1,q1Z),(2,q1b)]),t39,t40,qM,e,e,e,e,e,e,e,e,t42,e]
def t43 : Plan := .split [qN,qE,qM,qM,qc,qc,e,e,qc,qc,q14,(u 6 17 qS),q1c,e,e,e,e,qM,qc,e,qc,(layer 9 [(6,qd),(1,qf)]),e,e,qi,qc,qc,e,qc,(layer 10 [(12,qE),(1,qf)]),e,(layer 26 [(8388888,qd),(50332160,q1A),(2048,qf)]),(u 6 14 qd)]
def t45 : Plan := .split [qN,q1T,(layer 13 [(24,qr),(512,qS),(128,qf)]),e]
def t46 : Plan := .split [qN,qE,q1H,q1H,qJ,qJ,e,e,qJ,qJ,qz,q1a,qL,e,e,q1a,qd,e,q1H,qJ,e,qJ,e,e,e,qJ,e,qJ,e,(layer 23 [(8328,qd),(3145728,q1d),(4,q13)]),q1a]
def t48 : Plan := .split [qz,(layer 8 [(139,qO),(4,qE)]),(layer 8 [(74,qp),(4,q1e),(32,q2)]),(layer 8 [(16,qp),(2,qO),(32,q1e)]),(u 20 1011687 qE),(layer 6 [(28,q1f),(3,q13)]),e,q14,q1g,(u 5 1 q13),e,q2,e,qc,qJ]
def s1 := mv rb 3120
def s5 := mv s1 3376
def s7 := mv s1 1344
def s8 := mv s1 2128
def s9 := mv s1 2384
def s15 := mv s1 3408
def s17 := mv s1 2337
def s18 := mv s1 3361
def s19 := mv s1 3377
def s20 := mv s1 2385
def s23 := mv s1 3409
def s25 := mv s1 3122
def s26 := mv s1 3378
def s29 := mv s1 2114
def s30 := mv s1 3138
def s31 := mv s1 3154
def s32 := mv s1 3410
def s35 := mv s1 3139
def s43 := mv s1 3155
def s45 := mv s1 3411
def s46 := mv s1 3156
def s48 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h32 : Safe ct 10 s32 := viaPlan t32
set_option maxHeartbeats 1200000 in
theorem h35 : Safe ct 10 s35 := viaPlan t35
set_option maxHeartbeats 1200000 in
theorem h43 : Safe ct 10 s43 := viaPlan t43
set_option maxHeartbeats 1200000 in
theorem h45 : Safe ct 10 s45 := viaPlan t45
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(.cut 8070573679429316608),qA] (one h5 (group [(layer 6 [(2,q0),(36,qp),(8,q1)]),qq] (one h7 (one h8 (one h9 (one h15 (group [(layer 7 [(32,q1Q),(16,q2)])] (one h17 (one h18 (one h19 (one h20 (one h23 (one h25 (one h26 (one h29 (one h30 (one h31 (one h32 (one h35 (one h43 (one h45 (one h46 (one h48 done))))))))))))))))))))))))
end A.Pivot.R3
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part3 : FrontPlan.Safe ct 11 (rk.getD 3 blank) := R3.h1
end A.Pivot
namespace A.Pivot.R4
open FrontPlan
def t2 : Plan := .split [qA,qO,(layer 11 [(32,qF),(1024,q1B)]),q5,qA,qO,q6,q5,q5,qO,q10,qO,qK,q5,e,q6,qO,q3,(layer 10 [(33,qO),(4,qF),(256,q16)]),e,e,q3,e,q5,qO]
def t3 : Plan := .split [qN,q1B,q1h,q4,q12,q7,e,e,q3,q9,e,e,q3,qC,q1B,q4,qC,e,qC,e,(layer 7 [(96,qC),(2,q8),(16,q1i)])]
def t7 : Plan := .split [qN,ql,(layer 15 [(5,qq),(10304,q1j),(256,qF)]),e,qq,ql,(u 9 137 qd),e,q5,ql,qA,(layer 4 [(1,q1k),(2,qe)]),q10,ql,q0,e,q3,(layer 12 [(4,qF),(256,qe),(512,q1B)]),q6,e,q3,(layer 7 [(4,q12),(40,qf),(1,ql)]),(layer 21 [(266,qE),(524288,q1E),(32,qO)]),ql]
def t8 : Plan := .split [qN,e,qz,e,q12,q12,q12,q7,e,e,q3,e,q3,e,e,e]
def t9 : Plan := .split [qN,qE,(layer 14 [(18,qN),(8192,q1l),(8,qS)]),q7,q15,qE,q3,q3,q10,qE,qA,q7,q10,qE,(u 7 96 q1l),e,q3,q3,(u 4 3 qf),q3,q6,q7,qE]
def t11 : Plan := .split [qN,e,q7,q9,q7,e,q7,q7,q3,q9,q3,q9,q3,q9,e,e,q9,q9,e,q4,qb]
def t12 : Plan := .split [qK,q3,qA,q9,q0,q3,q3,q9]
def t18 : Plan := .split [e,q1W,e,qd,q13,qG,qf,qE,q1m,q8,qf,q9,q1n,q8,qC,qd,q8,e,e,q1l,q1l,q1n,qG,e,qG,e,qN,e,e,q1n,e,e,q1L]
def t19 : Plan := .split [q1W,qd,qG,qE,q19,q1l,qG,e,q1l]
def t16 : Plan := .split [(layer 14 [(18,qN),(8192,q1l),(8,qS)]),(layer 10 [(512,q1l),(4,qF)]),e,e,q3,qF,q9,q19,(layer 10 [(512,q1g),(128,qV),(16,qF)]),e,(layer 8 [(128,qV),(3,qN)]),e,q9,q19,qb,(layer 8 [(66,qG),(8,qu)]),q1B,(u 3 3 q1T),(layer 17 [(101378,q8),(8,ql),(64,q9)]),e,qF,q19,q19,(layer 5 [(3,qN),(12,q1T)]),t18,t19]
def t22 : Plan := .split [e,(layer 10 [(517,qf),(2,q1X)]),qN,e,(layer 8 [(165,qf),(2,q1h)]),q12,(layer 6 [(5,qK),(34,qQ)]),q1o,e]
def t28 : Plan := .split [qE,qE,q8,e,qC,qf,qf,q4,qf,q8,q8,q1o,e,qC,qd,qC,qC]
def t29 : Plan := .split [qO,q1E,q1E,q1E,qC,q1E,q1E,q1E,q1E,qd,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,e,q9,q1E,q1E,q1E,q1E]
def t30 : Plan := .split [q1S,q13,q1S,q1S,q13,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,e,e,q1S,q1S,q1S,e,e]
def t23 : Plan := .split [q3,qz,q3,q1Q,qN,q3,qn,q9,qA,q3,q3,q9,q18,q9,qH,q3,q1Q,(u 13 3 q13),(u 7 1 q13),q9,qb,q1B,e,e,(layer 12 [(3,qE),(1156,q8),(2048,q1n)]),q1h,q4,qy,e,q9,q12,t28,(layer 6 [(1,q9),(34,q8),(20,qf)]),(u 5 1 qE),q3,q9,q1p,e,q3,q3,t29,(layer 17 [(16788,qC),(1,qO),(36864,qd)]),t30]
def s1 := mv rb 3376
def s2 := mv s1 2096
def s3 := mv s1 3120
def s7 := mv s1 2112
def s8 := mv s1 3136
def s9 := mv s1 2128
def s11 := mv s1 3152
def s12 := mv s1 2384
def s16 := mv s1 3409
def s22 := mv s1 3411
def s23 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (group [qA,q3] (one h7 (one h8 (one h9 (one h11 (one h12 (group [q3] (one h16 (group [q6,q3] (one h22 (one h23 (group [q3] done))))))))))))))
end A.Pivot.R4
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part4 : FrontPlan.Safe ct 11 (rk.getD 4 blank) := R4.h1
end A.Pivot
namespace A.Pivot.R5
open FrontPlan
def t4 : Plan := .split [qA,qA,q0,q2,q14,q15,q1K,q15]
def t5 : Plan := .split [q3,q9,q7,q3,q3,q9,q5,q3,qA,q9,e,q3,q9,q9,q1q,e,q1q,q3,q9]
def t7 : Plan := .split [qc,qJ,e,q2,e,e]
def t12 : Plan := .split [q1V,q1r,qd,e,e,q1s,e,qf,q1R,qI,e,e,e,q1l,e,e,qU,e,qE,qI,e,qg,qh]
def t11 : Plan := .split [qc,qc,qJ,qJ,q7,e,q2,q2,q2,q2,t12,e]
def t13 : Plan := .split [qN,qA,q1K,qc,q1c,q1K,qc,qA,q1t,qc]
def t14 : Plan := .split [qN,q0,e,qJ,qd,qL,qJ,(layer 7 [(116,q8),(1,q9)]),qJ,e]
def t15 : Plan := .split [q2,q19,q1C,q1R,qd,q19,qR,q1R,q1R,q19]
def t20 : Plan := .split [qN,qO,(layer 14 [(32,qK),(3072,q16),(256,q1q)]),q16,q1q,e,qE,q1X,q16,q1u,q1q,q1q,e,e,q16,q16,q16,e,q16]
def t23 : Plan := .split [q18,q1q,(layer 4 [(4,qp),(1,qO)]),e,q1K,q2,q1q,q1q,q1u]
def s1 := mv rb 3136
def s4 := mv s1 2128
def s5 := mv s1 2384
def s7 := mv s1 1313
def s11 := mv s1 3361
def s13 := mv s1 3122
def s14 := mv s1 3138
def s15 := mv s1 3410
def s20 := mv s1 3155
def s23 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(layer 5 [(6,qO),(8,q2)]),qA,q1q,(layer 4 [(4,q2),(1,qA),(8,qp)])] (one h4 (one h5 (group [(layer 7 [(4,q1q),(32,q1K),(1,q2)])] (one h7 (group [(.cut 4629771063792812224)] (one h11 (group [q1q,e] (one h13 (group [q1q] (one h14 (group [q7] (one h15 (group [(.cut 5764695487991050240)] (one h20 (group [q1q,(.cut 5764695487991050240)] (one h23 done)))))))))))))))))
end A.Pivot.R5
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part5 : FrontPlan.Safe ct 11 (rk.getD 5 blank) := R5.h1
end A.Pivot
namespace A.Pivot.R6
open FrontPlan
def t3 : Plan := .split [qO,qO,qE,qE,qN,qG,q18,q18,qS,qF,q9,qG,qG,q4,qE,qE,q19,q18,qF,qG]
def t8 : Plan := .split [qO,qO,qd,qO,qE,qE,qO,qO,qO,qV,qO,qO,qU,qU,qO,qU,q1A,e,qO,q1A,qC,qO,e,qC,qO,qO,q1v,q1A]
def t2 : Plan := .split [qA,qO,t3,(layer 13 [(4105,qF),(2304,q4),(4,qK)]),qA,qO,qK,qK,q1F,qO,qo,qO,q6,q6,(u 9 1 qn),qK,q6,(layer 7 [(65,qF),(4,qe)]),qb,(layer 17 [(18,qK),(65796,qe),(512,qC)]),(layer 20 [(84,qK),(524424,qv),(2082,qO)]),(layer 13 [(69,qO),(5410,qC),(2048,qe)]),(layer 16 [(33344,qe),(19,qO),(8192,qB)]),t8,qO]
def t10 : Plan := .split [qk,q1w,qk,q9,q8,qG,qF,qN,q1w,qd,qG,qk,q1w,qE,q19,e,q8,e,q1w]
def t11 : Plan := .split [qO,qf,qO,qk,e,qk,qO,qk,e,qd,qu,qv,qk,qe,qO,e,e,e,e,e,e,e,e,qH,e,e]
def t12 : Plan := .split [qd,qU,qd,q1x,qG,qd,qE,qE,qd,e,q16,e,qU,q1x,qe,e,qC,q1x,e,e,e,q1A,e,e,qF,e]
def t9 : Plan := .split [qN,qc,qF,qF,(layer 12 [(2444,qE),(16,q1c),(512,qS)]),e,(layer 10 [(2,qN),(32,qH),(512,qI)]),e,e,e,q16,e,t10,e,e,qF,(layer 18 [(133136,qe),(641,qO),(4,q18)]),e,t11,e,qb,qF,qF,e,e,(layer 7 [(18,qG),(4,qu)]),e,e,(layer 6 [(21,qk),(2,q19)]),e,t12,e]
def t16 : Plan := .split [q0,q0,q18,qF,qF,qG,q1y,qE,e,q1z,e,qS,q8,e]
def t15 : Plan := .split [t16,(layer 18 [(4124,qF),(1,qS),(33152,q1T)]),qF,qG,e]
def t18 : Plan := .split [qE,qE,qN,q18,qO,qP,qd,q1y,q1J,e,q9,q19,q18,q19,e,qE,q19,q20,q10,q1y]
def t20 : Plan := .split [q1e,qE,q1e,qE,q8,qE,q1e,qd,q8,qO,qe,qd,q8,q13,q8,qW,q8,q1d,q23,qe,e,q1d,q8,qe,e,e,q8,qe,q8,q0,q8,q1e,q1e,q24,qe]
def t17 : Plan := .split [qN,q1e,t18,(layer 10 [(512,q1e),(4,qe),(64,q18)]),q0,q0,q0,q0,q1F,q1e,qA,e,qz,q1e,(layer 17 [(32802,q21),(68,q9),(256,qO)]),(layer 8 [(160,q8),(16,qe),(64,qL)]),(layer 5 [(1,qe),(4,q22)]),(layer 13 [(5632,q8),(1,ql),(8,q9)]),(u 4 1 q0),(u 7 1 q0),(layer 11 [(1,q0),(1536,q8),(8,q9)]),e,t20,q1e]
def t23 : Plan := .split [q18,e,q18,q9,q8,qG,qN,qL,qd,q19,q18,e,qE,q19,e,qd,q8,e,e]
def t24 : Plan := .split [ql,qf,q8,q18,e,q18,q1Z,q18,qE,qJ,qe,e,e,e,q22,e,e,e,qH,e]
def t25 : Plan := .split [qE,q23,qE,q25,qE,qE,qE,qd,e,qd,e,q23,qe,e,q22,q8,q1d,q23,e,q18,e,e]
def t22 : Plan := .split [qN,qJ,e,e,e,q23,e,e,e,q23,qk,e,e,q23,t23,e,e,qF,t24,e,(layer 3 [(6,q8),(1,qe)]),qF,e,e,e,e,e,t25,q23]
def t28 : Plan := .split [q26,q13,qd,qE,qE,e,qd,qO,q1I,qd,qz,e,qz,q1b,q1g,q17,e,q26,q1I,q27,e,q1I,e,q1I,e,e,qS,e,q1E,q1I,q1S]
def t26 : Plan := .split [qN,e,(layer 14 [(10,qN),(8192,q1l),(1,qS)]),e,q15,qM,qM,qM,qo,qM,qA,qS,qz,qz,qq,q1H,(layer 11 [(4,qV),(1,qF)]),e,qM,qM,qS,qS,(layer 8 [(129,qF),(32,q22)]),qS,t28,(layer 12 [(580,q1I),(1,q13),(8,qz)])]
def t30 : Plan := .split [qW,e,e,q28,qG,qd,qE,e,qE,qE,qd,q16,qd,e,e,e,q29,q28,e,e,q1I,e,e,e,e,e,e,e,qF,e,q1E,q1S]
def t29 : Plan := .split [(layer 21 [(139268,qd),(1048584,qN),(2080,q2)]),e,qN,e,(layer 10 [(512,q1l),(1,qF)]),e,(layer 15 [(16554,qE),(16,qk),(64,qd)]),e,(layer 12 [(320,qd),(2048,qI),(4,qN)]),e,q16,e,qk,e,e,e,e,e,(layer 7 [(33,qF),(68,qG)]),qF,e,qF,qS,qF,e,e,e,e,e,e,(u 5 7 qH),t30,(layer 7 [(1,q7),(4,q1W),(2,qG)])]
def t31 : Plan := .split [qK,q3,qA,q9,q0,q3,q3,q9]
def t37 : Plan := .split [qO,qO,qF,qF,qF,qG,qk,q1w,qd,qG,qE,q16,e,qF,qG,q1w,qG,e,e,qC,qe,e]
def t38 : Plan := .split [q0,q0,q18,qF,qF,qG,q18,qL,qd,q1y,qE,qH,e,qd,e,qF,e,q8,qF,e]
def t36 : Plan := .split [t37,qF,qF,qG,t38,qF,qF,qG]
def t42 : Plan := .split [qE,q16,qH,q16,qS,qf,qH,qF,qH,qG,qN,q1T,q1T,q1z,qH,qH,qH,qH,qH,qH,q1T,e]
def t40 : Plan := .split [qK,(layer 8 [(8,qH),(128,qI),(16,q19)]),(layer 15 [(16396,qN),(8704,q2A),(2112,qH)]),qN,e,t42,(layer 10 [(80,qd),(1,q16),(2,qH)]),(layer 5 [(20,qd),(1,q16)]),(layer 6 [(5,qK),(34,qQ)]),e]
def t45 : Plan := .split [qE,q16,e,q16,qk,q1c,qO,qO,qk,qF,q2B,qG,qd,qG,e,e,e,e,qS,e,q1C,e,qS,qC,qe,e]
def t46 : Plan := .split [qH,q18,qL,q0,q0,qJ,qF,e,qG,qd,q1y,e,qd,e,e,q1J,q1J,e,q8,q2B,e]
def t47 : Plan := .split [q19,qa,q2C,qE,qd,q8,qd,q13,qV,qG,qd,q1W,q19,q1W,q19,qd,q19,q2C,e,q19,q19,e,qS,qS,e,q8,qm,qC,qV,q8,q19,q2D,q2E,q2F,qm,e,e]
def t43 : Plan := .split [qM,qM,(layer 12 [(1088,qd),(2048,qI),(4,qN)]),e,q3,q9,qF,q19,(layer 21 [(1048588,qN),(16656,qd),(532608,qk)]),e,qN,q2,qF,q19,t45,(layer 9 [(272,qS),(34,qC),(1,qH)]),qk,q19,t46,(layer 5 [(2,qH),(4,q1J)]),q9,q19,t47,q19]
def t61 : Plan := .split [qW,qd,qW,qE,q8,qE,qW,qd,q8,qO,qC,qd,q8,q1G,q8,q9,q8,q9,q8,q4,q8,qF,e,qW,q8]
def t62 : Plan := .split [q1N,e,e,q1m,q2G,q2H,e,qU,e,qF,e,q1n,q2F,e,e,qF]
def t63 : Plan := .split [e,q1V,q2I,q1V,q1V,q1V,q1V,qd,q1r,q1V,q1V,q1V,q1V,q2I,q2I,q1V,e,e,q1V,q1V,qE,qI]
def t64 : Plan := .split [e,e,qU,e,qI,q1V,e,e,qd,q1r,e,q1l,e,e,q1R,qE]
def t65 : Plan := .split [e,e,e,q1V,e,e,e,qW,e,e,e,e,e,e,e,e,qd,e,e,e,e,e,e,e,qN,e]
def t66 : Plan := .split [q13,qf,qG,qE,q8,q1m,q1l,q1n,q1l,qG,e,qG,e,e,qd,q1n,qN]
def t67 : Plan := .split [qd,qd,e,e,qG,e,q2J,e,qU,qU,qd,e,q2G,qC,e,qE]
def t68 : Plan := .split [q1Z,q1Z,e,q1l,q1y,e,qU,q2K,e,q1Z,e,e,e,q8,e,qE]
def t69 : Plan := .split [e,q2G,e,q1V,q2G,q1l,q2J,qU,q2G,qU,q2K,q1l,q2G,e,e,qf,q1r,qW,q2G,qE]
def t70 : Plan := .split [q13,qV,qG,qd,q8,q2H,qI,q2F,qI,qG,e,qU,e,q2F]
def t71 : Plan := .split [qO,qO,qG,e,e,e,e,e,e,e,q2J,e,qA,qU,qU,e,e,e,qd,q8,e,q18]
def t72 : Plan := .split [qO,qO,qG,e,q2J,e,q2J,e,q2J,e,q2J,e,q2J,qU,qC,q2L,qd,q2J,qk]
def t74 : Plan := .split [q0,q8,qG,e,q2K,e,q2K,e,q2K,e,q2J,qU,q1G,q8,e,e,qf,q2K,q18]
def t75 : Plan := .split [qO,qF,qd,qd,q0,q18,qS,qF,q9,qG,qd,q19,qF,qG]
def t76 : Plan := .split [q1V,q1V,q2M,e,q1U,q1U,q2M,qd,q2M,qd,q2M,q1p,q2M,q1V,e,q1V,q1V,e,e,e,e,e,qF,qN,q2M]
def t77 : Plan := .split [q2D,q2D,q1V,q2D,e,e,e,q2D,q2D,q1V,qE,q2D,qV,q2D,q2N,q2D,e,e,e,e,e,e,e,q2O,e,e,qF,qI,q2D,q2D,q2P,e,q2Q,e,q1L,qY,e]
def t78 : Plan := .split [q2H,q1V,qF,e,qU,e,e,e,q1r,q2H,q1r,q1V,qI,q2D,e,e,e,e,q2D,q1V,qE,qV,qb,e,qE,q1V,e,q1L,qY]
def t79 : Plan := .split [qO,qU,qU,qU,qU,q2R,q2S,q2T,q2U,qd,q2T,q1i,q2T,q2U,q2R,e,q1x,e,e,e,e,e,e,e,e,qF,q2V,q1x,q2W,e]
def t81 : Plan := .split [q1V,qE,q1L,qg,q1Z,qg,q2X,e,q2Y,e,qg,q1V,qg,q1L,qg,q1L,q1L,qg,q1L,e,e,e,e,e,e,q18,q1L,q1L,qg,e,e]
def t82 : Plan := .split [q2Z,q28,q17,q29,qh,e,qY,e,e,e,e,e,q2a,q2C,qY,qh,qh,qh,q26,q29,qh,q2a,qh,q28,qh,qY,qh,e,e,e,e,qF,e,q1Q,q28,qY,qh,e,e,e]
def t83 : Plan := .split [q9,q8,qG,e,qf,e,e,q1U,e,e,e,e,e,qU,e,q2b,q8,e,qY,e,qh,e,e,e,e,e,e,e,q2c,e,qf,q1I,e,e,q2d,e,e,e]
def t48 : Plan := .split [q1l,q18,q1l,qI,qN,qI,qK,qF,qA,qU,q0,qF,qS,qF,t61,t62,e,t63,t64,qF,(layer 11 [(1,qZ),(256,qd),(512,qC)]),qF,(layer 10 [(1,qE),(128,qd)]),t65,e,t66,t67,qU,t68,t69,t70,t71,t72,qU,t74,t75,qF,t76,(layer 13 [(48,q1V),(192,q2M),(5120,qd)]),t77,t78,t79,qU,t81,t82,t83]
def t93 : Plan := .split [qS,e,qF,qN,e,qd,qE,qE,qd,e,qd,e,q9,q8,qG,q19,q19,q1w,qF,e]
def t94 : Plan := .split [qd,qd,qF,qU,qG,qU,qI,e,q2J,e,qG,e,e,qF,qd,qC,qU,qF]
def t95 : Plan := .split [qE,qE,qF,e,q1y,q1l,qI,e,qU,q2K,e,qF,q1Z,q8,e,q18]
def t96 : Plan := .split [qW,e,qF,q1N,e,e,q1l,q2G,qI,q2J,qU,q2K,e,e,e,e,e,e,qF,qf,e,qF]
def t98 : Plan := .split [e,e,e,e,e,e,e,e,e,qd,e,qd,qd,e,e,e,e]
def t102 : Plan := .split [qE,q25,qE,q1Z,qg,q1Z,e,e,e,q25,e,q25,qg,q1L,q1L,q1L,e]
def t104 : Plan := .split [qG,e,e,qG,e,e,e,q28,qY,q2c,qf]
def t84 : Plan := .split [q18,qF,q18,qF,qN,qF,qN,qF,qF,qG,qk,qF,qF,qG,qF,qG,t93,qF,t94,qF,qF,qG,t95,qF,t96,qF,qF,qG,e,q2I,e,e,qG,e,t98,e,(layer 6 [(9,qG),(20,q1l)]),(u 3 5 qd),(layer 3 [(6,qI),(1,qG)]),(u 2 3 q1Z),e,(layer 5 [(9,qG),(20,qI),(2,qd)]),(layer 7 [(9,qG),(16,qk)]),(layer 6 [(9,qG),(4,q2J)]),(u 6 1 qG),(u 7 9 qG),q2M,(u 3 3 q1m),q2D,(u 5 5 q2H),q2T,e,t102,q29,t104]
def s1 := mv rb 3392
def s2 := mv s1 2096
def s9 := mv s1 3120
def s15 := mv s1 3376
def s17 := mv s1 2112
def s22 := mv s1 3136
def s26 := mv s1 2128
def s29 := mv s1 3152
def s31 := mv s1 2384
def s36 := mv s1 3408
def s40 := mv s1 3378
def s43 := mv s1 3410
def s48 := mv s1 512
def s84 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h36 : Safe ct 10 s36 := viaPlan t36
set_option maxHeartbeats 1200000 in
theorem h40 : Safe ct 10 s40 := viaPlan t40
set_option maxHeartbeats 1200000 in
theorem h43 : Safe ct 10 s43 := viaPlan t43
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h9 (group [qA] (one h15 (one h17 (one h22 (one h26 (one h29 (one h31 (one h36 (one h40 (one h43 (one h48 (one h84 done))))))))))))))
end A.Pivot.R6
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part6 : FrontPlan.Safe ct 11 (rk.getD 6 blank) := R6.h1
end A.Pivot
namespace A.Pivot.R7
open FrontPlan
def t2 : Plan := .split [qN,(layer 7 [(2,qE),(33,qN),(64,qD)]),qN,qN,q0,qN,qN,qN,q1,q2,qN]
def t3 : Plan := .split [(layer 5 [(2,q1k),(1,qr),(16,qp)]),(layer 9 [(32,qS),(1,q0),(256,qp)]),e,(layer 8 [(1,qf),(2,q23)]),(layer 4 [(1,qd),(2,q2e)]),(u 3 2 qf),e,qp,q1k,q2e]
def t5 : Plan := .split [q1Z,q4,e,e,qs,q4,q4,qE,qs,qs,qt,q4,qu,qv,qw,q2f]
def t6 : Plan := .split [e,e,qd,qn,qO,qv,e,qs,qt,qs,e,qs,e,e,e]
def t7 : Plan := .split [qq,qF,qO,qF,qS,qF,q9,qG,e,qF,qG]
def t8 : Plan := .split [q18,q18,qn,qF,qG,qt,qn,qu,qO,e,q4,qG,e]
def t9 : Plan := .split [q1v,qO,qs,qE,qt,qs,q13,qt,q3,qs,qE,qt,q1s,qs,e,q1v,e,e,e,e,e,e,e,e,e,e,qn,qt,q1p,e,e]
def t4 : Plan := .split [qq,t5,qq,e,qi,t6,q3,qb,(layer 12 [(2077,qE),(130,q18),(32,q9)]),e,t7,qs,qb,t8,(layer 15 [(16906,qv),(4,qs),(256,q2g)]),(layer 15 [(17474,qw),(272,q4)]),t9,qs]
def t13 : Plan := .split [qE,q1q,qE,q1q,qE,qO,qA,qE,qE,q8,q2h,qE,q2h,q18,qE,qs,e,e,qE]
def t14 : Plan := .split [qr,qr,q2g,q9,q4,q2g,qx,qd,q4,qn,qx,q2g,qx,e,qw,e,e,qx]
def t15 : Plan := .split [q1q,q2h,q2g,qF,e,qt,q2g,e,qd,qt,e,qw,e,e,e]
def t16 : Plan := .split [q2g,e,q2g,q2g,e,q2g,e,e,e,e,e,e,e,e,e,e,e,e]
def t17 : Plan := .split [qd,e,qd,q1v,qO,qA,e,qd,e,q13,q8,qE,e,q1v,e,qt,e,e,e,e,q1v,e,e,e,e,e,qO,e,q1v,e]
def t11 : Plan := .split [qq,e,qi,e,q12,e,t13,e,(layer 6 [(4,qS),(1,qO)]),e,t14,e,t15,e,(u 6 9 qO),(u 5 17 qO),e,t16,e,(layer 6 [(4,qw),(18,qO)]),t17,(layer 7 [(9,qd),(2,qO)])]
def t18 : Plan := .split [qN,(layer 14 [(4096,q2i),(9250,qf),(16,qE)]),qo,qo,q0,qo,q0,qo,qz,(u 7 98 qS),qQ,q16,qo]
def t19 : Plan := .split [(layer 11 [(4,qr),(1024,q2i),(1,qn)]),qM,qM,qi,qi,e,(u 4 3 qf),q1k,q2e,qi,e]
def t22 : Plan := .split [qi,e,e,e,e,q2j,q2k,q2k,qE,q2k,q2k,qi,e,e,q1i]
def t25 : Plan := .split [e,e,qO,e,e,q2k,q2k,q1Z,q2k,q1Z,qd,q2k,e,q2k,e,e,e,e,e,e]
def t27 : Plan := .split [e,e,e,q9,qG,q8,e,e,e,q8,(u 11 1053 qO),e,qO,q19,e,e]
def t28 : Plan := .split [q2l,qO,qE,q2k,qd,q3,q2k,qE,q3,q2k,e,q2l,qC,e,e,e,e,qC,qC,e,e,e,qr,q2m,q1i,e,e]
def t20 : Plan := .split [qq,t22,qq,qi,qA,qi,qN,t25,q3,q2k,(layer 15 [(26989,qE),(128,q18)]),(layer 12 [(384,q2k),(4,qr)]),q3,q2k,e,qi,t27,t28,q2k]
def t31 : Plan := .split [qO,qr,qd,qr,qd,qO,qE,qk,q2g,qd,q2g,e,qf,q2k,q1a,e,e,e,e,qd,qd]
def t32 : Plan := .split [qr,q2h,qr,q9,qQ,qr,e,qr,qr,e,e,e,qQ,e,e]
def t29 : Plan := .split [qq,(layer 6 [(2,q2j),(4,qE),(8,qx)]),qA,qi,t31,(layer 8 [(1,qr),(2,qO),(8,qd)]),q12,(layer 16 [(34005,qE),(10,qr),(16384,q2k)]),(u 3 3 qr),(layer 3 [(2,qA),(4,qd)]),t32,e,qi,e,(layer 13 [(2560,qC),(4,q12),(400,q2l)])]
def t33 : Plan := .split [qN,(layer 11 [(1536,q10),(4,q14)]),q10,qo,(layer 7 [(2,qd),(64,q1t)]),q10,e,e,q1t,e,q10]
def t35 : Plan := .split [e,e,e,e,e,(u 5 2 q2h),(u 4 8 q2h),e,e]
def t34 : Plan := .split [e,e,(layer 6 [(1,q2h),(16,qT),(8,q2e)]),(layer 7 [(32,q2h),(16,q2e),(4,q23)]),e,e,e,e,t35]
def t37 : Plan := .split [qq,qF,qO,qF,qS,qF,q9,qG,e,qF,qG]
def t39 : Plan := .split [qE,q0,e,q0,qO,qK,e,e,e,e,e,e,e,e,e,e,e]
def t40 : Plan := .split [qT,qO,q2n,qE,q2n,qd,e,q2o,e,qV,e,q2e,e,qT,e,e,e,e,qX,e,e,q2n,e,e,q0,e,q2p,e,e,e,e,e,e]
def t41 : Plan := .split [qO,q2n,qO,qE,q1s,e,q1M,q2e,e,e,e,e,e,e,e,e,e,e,e]
def t36 : Plan := .split [qq,qK,qN,e,t37,e,qM,t39,q3,(layer 8 [(210,qQ),(8,q0),(1,qK)]),(layer 12 [(261,q0),(3624,qQ),(16,qK)]),(layer 13 [(257,q0),(6224,qQ),(32,qK)]),t40,t41]
def t43 : Plan := .split [qO,q1q,qd,q1q,qE,qO,qA,qd,qd,q8,q2g,qd,q2g,qk,q23,e,qf,e,qd,e,e,qd]
def t45 : Plan := .split [qE,e,qE,qT,qO,qE,e,qd,e,qd,e,qV,q8,qT,e,e,e,e,q2n,e,e,e,e,e,e,e,qO,e,qT,e,e,e]
def t42 : Plan := .split [qA,e,t43,e,(layer 6 [(4,qS),(1,qO)]),e,qM,(layer 8 [(5,qO),(2,q2h)]),(layer 3 [(2,qA),(4,qd)]),e,e,(u 5 15 qO),(u 5 11 qO),t45,(layer 6 [(5,qE),(8,q2q),(2,qO)])]
def t47 : Plan := .split [qq,qA,qA,qi,qA,e,qM,e,qi,qi,e,q1H,qo,e,e,e]
def t46 : Plan := .split [qq,qo,qq,qo,qo,q1H,qo,(layer 8 [(2,qi),(1,qA)]),(u 5 1 qi),e,t47,e,(layer 10 [(1,qA),(6,qi)]),e,e,(layer 8 [(4,q1b),(96,q2r),(1,q2h)]),(layer 10 [(8,q1b),(1,qO)]),qo]
def t48 : Plan := .split [qo,qq,(layer 10 [(4,qn),(1,qA),(2,q8)]),qM,qi,qi,qi,qC,qM,qC,(u 9 65 qn),(layer 10 [(193,qK),(264,qC),(4,qf)]),e]
def t49 : Plan := .split [q10,qq,(layer 9 [(8,qS),(2,qF),(16,q8)]),qM,qK,qK,e,qC,e,qi,qi,qC]
def t51 : Plan := .split [qB,q1Z,q2h,q1Z,q1Z,q1Z,q2A,q1Z,e,q1Z,q1Z,e,e,qM,qM,qi,qi,qi,qi,q1Z]
def t50 : Plan := .split [t51,q1H,qM]
def t56 : Plan := .split [qq,e,qq,e,e,q1k,q2g,e,e,q1j,e,e,e,e,e,e,e,e,e,e,q1j,q2i,q2i]
def t58 : Plan := .split [qq,q1I,qq,qr,q1I,qr,qO,qr,q1I,q1I,e,q1H,q1I,e,qS,qS,q1I,q1I,q1I]
def t59 : Plan := .split [e,e,e,q1I,qr,e,e,e,e,e,e,e,e,e,e]
def t62 : Plan := .split [q8,e,e,e,q1H,e,q1I,q8,qO,e,e,e,(u 14 8241 qO),e,qO,e,e,(u 6 2 q2A),e]
def t53 : Plan := .split [q1k,qA,qi,qA,qi,q1k,qi,q1k,t56,q2i,q1k,qM,q2i,qi,qi,qi,e,t58,e,t59,qi,t62,q2i,q1k]
def t65 : Plan := .split [q1j,q1k,qq,qA,q1k,qA,q1k,e,q1k,e,e,e,e,e,q1k]
def t64 : Plan := .split [q5,q12,qO,q3,q9,q12,(layer 16 [(49207,qO),(64,q2r),(8,qq)]),q12,qO,qC,t65,q12,(layer 15 [(16525,qE),(16,q2h),(2,q18)]),q12,q12,(layer 7 [(10,q8),(64,qC),(1,q18)]),(layer 9 [(5,qN),(64,q4),(16,q2s)]),e,e,e,q12]
def t67 : Plan := .split [qq,qF,qO,qF,qS,qF,q9,qG,e,qF,qG]
def t68 : Plan := .split [qO,qO,qB,qO,qq,qO,qO,qO,qO,e,qn,qO,qC,qK,qO,e,qC,e,qO,e,qO]
def t70 : Plan := .split [q0,q0,qN,qF,e,qG,qN,e,qd,qG,q18,qH,q19,e,qQ,e]
def t71 : Plan := .split [q1V,qE,e,qd,qO,qG,qO,e,e,e,qO,qA,qU,q2q,e,q13,q8,e,q1V,e,e,e,e,e,e,qU,q2J,e,e,e,q18,e,e,e,qU,e]
def t72 : Plan := .split [qE,qd,qG,e,qk,e,e,qG,e]
def t66 : Plan := .split [q1F,e,qO,e,t67,qF,(layer 6 [(4,qS),(1,qO)]),e,t68,(layer 16 [(20,q18),(72,qF),(1024,qC)]),qO,e,qM,e,q12,e,t70,(layer 5 [(12,qk),(1,qO)]),(layer 8 [(6,q2A),(1,qB)]),(layer 7 [(1,qS),(16,q19),(2,q8)]),t71,t72]
def t75 : Plan := .split [qS,q8,q18,qO,qf,qO,qs,qu,e,qO,e,qO,e,e,e,e]
def t73 : Plan := .split [qo,qO,qi,q15,qi,q15,qO,qA,q15,q15,t75,q15,qM,qM,qM,(layer 13 [(16,qS),(10,qE),(512,qr)]),(layer 3 [(2,qS),(1,qE)]),e,e,e,qM,e,q15]
def t78 : Plan := .split [qO,qo,qO,qq,qO,qO,qO,qO,qM,e,e,qK,qK,qO,qO,e,e,qO,qO]
def t79 : Plan := .split [qq,qS,q1H,q0,q0,qA,e,(u 9 5 qO),e,q1H,e,q0,q0,e,e,(u 6 3 q1J),e,e]
def t80 : Plan := .split [qd,qE,qS,qO,q2g,qd,q2g,qO,qO,qk,e,qd,e,qf,e,e,e,q1a,e,qd,qd]
def t77 : Plan := .split [(layer 14 [(8913,qO),(40,q0),(1024,q2e)]),e,qO,q3,q9,(layer 3 [(2,qA),(4,qd)]),t78,(layer 11 [(1036,qC),(18,q9),(128,qQ)]),qO,qC,t79,(layer 8 [(32,qQ),(3,qS)]),t80,(layer 8 [(65,qw),(2,qC)]),q12,(layer 14 [(2,qO),(5120,qC),(192,qQ)])]
def t82 : Plan := .split [q2X,q2u,q2u,e,q2u,e,q2u,q2u,e,e,e,q2u]
def t83 : Plan := .split [qd,e,qO,e,qO,e,e,e,e,e,e,e,e,e,q1P,e,e,qd]
def t84 : Plan := .split [q1p,q1v,qd,e,e,e,e,e,e,q1v,q1v,q1v,e,e,e,e,qO,e,q1v]
def t85 : Plan := .split [qs,e,e,qO,e,q11,e,e,q8,e,e,q1v,e,q1v,e,e,e,e,e,e,e,e,e,qd]
def t81 : Plan := .split [q2t,qq,q2X,qN,e,qn,qr,e,(layer 5 [(1,qN),(2,qd),(4,qE)]),q2h,e,q0,e,q2t,e,t82,t83,e,e,e,(layer 13 [(522,q2e),(1,qE)]),e,qA,t84,t85]
def t86 : Plan := .split [qq,qA,q2g,qr,q2h,e,e,(layer 9 [(3,qE),(64,q2e)]),(u 3 1 qE),e,e,e,e,q2e,q1v,e]
def s1 := mv rb 3105
def s2 := mv s1 2096
def s3 := mv s1 3120
def s4 := mv s1 2352
def s11 := mv s1 3376
def s18 := mv s1 2112
def s19 := mv s1 3136
def s20 := mv s1 2368
def s29 := mv s1 3392
def s33 := mv s1 2128
def s34 := mv s1 3152
def s36 := mv s1 2384
def s42 := mv s1 3408
def s46 := mv s1 2113
def s48 := mv s1 3137
def s49 := mv s1 3153
def s50 := mv s1 2385
def s53 := mv s1 2114
def s64 := mv s1 3395
def s66 := mv s1 3411
def s73 := mv s1 3156
def s77 := mv s1 3412
def s81 := mv s1 512
def s86 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h36 : Safe ct 10 s36 := viaPlan t36
set_option maxHeartbeats 1200000 in
theorem h42 : Safe ct 10 s42 := viaPlan t42
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h49 : Safe ct 10 s49 := viaPlan t49
set_option maxHeartbeats 1200000 in
theorem h50 : Safe ct 10 s50 := viaPlan t50
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h66 : Safe ct 10 s66 := viaPlan t66
set_option maxHeartbeats 1200000 in
theorem h73 : Safe ct 10 s73 := viaPlan t73
set_option maxHeartbeats 1200000 in
theorem h77 : Safe ct 10 s77 := viaPlan t77
set_option maxHeartbeats 1200000 in
theorem h81 : Safe ct 10 s81 := viaPlan t81
set_option maxHeartbeats 1200000 in
theorem h86 : Safe ct 10 s86 := viaPlan t86
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h4 (one h11 (one h18 (one h19 (one h20 (one h29 (one h33 (one h34 (one h36 (one h42 (one h46 (one h48 (one h49 (one h50 (one h53 (one h64 (one h66 (one h73 (one h77 (one h81 (one h86 done)))))))))))))))))))))))
end A.Pivot.R7
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part7 : FrontPlan.Safe ct 11 (rk.getD 7 blank) := R7.h1
end A.Pivot
namespace A.Pivot.R8
open FrontPlan
def t4 : Plan := .split [q1v,qO,qO,q1B,qd,qd,q2v,q1B,qE,q1B,qa,q1v,q2w,e,e,e,e,e,qo,q1p,q1E]
def t3 : Plan := .split [q5,q5,qA,e,q3,q1B,e,e,q7,e,(layer 11 [(520,qF),(64,q0),(1024,qG)]),q1B,q1B,e,qz,e,(u 11 1090 qQ),e,t4,q1B]
def t5 : Plan := .split [qA,q1h,qo,q16,q16,q16,(layer 12 [(2048,q2x),(96,q16)]),qo,q16,qj,qQ,qo,e]
def t6 : Plan := .split [qN,e,qo,qo,q0,qo,q0,qo,qz,(u 6 50 qS),qQ,q16,qo]
def t7 : Plan := .split [qN,e,qo,qo,q0,qo,qE,qQ,q16,qE,q7,qo,qo]
def t11 : Plan := .split [qT,qO,qV,qO,qS,qd,qV,qE,e,qd,e,q1W,e,q0,e,qT,qS,qS,qS,qS,e,e,e,e,qS,qS,qS,e,qS,q2y,e,e,e,qK,qS,qS,qS,qS,q2x,q2x,e,e,e]
def t12 : Plan := .split [qO,qV,qO,qO,qV,e,qa,e,q1M,qS,qS,qS,e,e,e,qS,qS,e,qS,e,qS,qS,q2x,e,e]
def t8 : Plan := .split [qK,qK,qA,qM,q3,qM,qN,q1X,(layer 11 [(520,qF),(64,q0),(1024,qG)]),(layer 6 [(2,qS),(16,q2B)]),q0,q1H,qM,t11,t12]
def t13 : Plan := .split [qA,qM,qQ,qQ,q16,q16,q16,q16,qo,qo,qQ,q2x,q2x]
def t15 : Plan := .split [qo,qK,qM,qM,e,qK,qK,qM,qC,e,e,qC]
def t16 : Plan := .split [qO,e,e,qQ,qC,e,qC,e,e,q1h,q1h]
def t17 : Plan := .split [qo,ql,qA,qq,qA,qA,qi,qp,e,q2z,qM,e,qi,(layer 5 [(12,qS),(2,qr)]),e,q1H,qo,e,e]
def t18 : Plan := .split [qo,qE,qO,qA,qM,qA,qO,qA,qM,q14,e,q2z,qo,e,qM,qM,qM,qM,qM,e,qM,qM,qM,qM,e,(layer 11 [(26,qO),(128,q30),(1,qC)])]
def t19 : Plan := .split [qO,qC,q16,qQ,qQ,qC,(layer 12 [(1040,q1J),(10,qO),(4,qS)]),qQ,qQ,qC]
def t22 : Plan := .split [qN,qK,qN,q16,q16,q16,qd,q31,q16,e,qH,qH,e,qH,e,e]
def t23 : Plan := .split [qN,qK,qN,qF,q16,qG,qN,q16,qd,qG,q1C,qk,q19,e,qH,qQ,e]
def t24 : Plan := .split [e,e,q2L,qd,qO,qG,qO,e,e,q2J,qO,qf,qC,qe,q2O,e,q2J,e,e,q2J,e,e,q2J,q2J,qU,e,qk,e,q2O,q2J,qU,e,e]
def t21 : Plan := .split [qo,q16,qO,q16,(layer 11 [(520,qF),(64,q0),(1024,qG)]),qF,q16,q16,qO,e,qM,e,qQ,e,(layer 14 [(21,qO),(8,qp),(512,qf)]),e,t22,t23,q16,q16,e,t24,(layer 7 [(36,qG),(16,q2J)])]
def t25 : Plan := .split [qo,qE,q1H,q2z,qo,q2z,(layer 6 [(4,qd),(16,q1J)]),q2z,qp,(layer 12 [(5,qO),(128,qf),(16,q1B)]),q2z,q1H,qo,e,e,e,e,e,q2z]
def t26 : Plan := .split [qo,(layer 13 [(1104,q8),(2,qn),(4,qK)]),qo,qA,qo,qN,qo,qo,qo,(layer 25 [(7941555,qE),(8388608,q1V),(131072,q14)]),qo,qK,qj,qo,q14,q1h,qo,e,qQ,qo,q16,q16,qo,qA,q32,e]
def s1 := mv rb 3121
def s3 := mv s1 2352
def s5 := mv s1 3376
def s6 := mv s1 2112
def s7 := mv s1 2128
def s8 := mv s1 2384
def s13 := mv s1 3408
def s15 := mv s1 3153
def s16 := mv s1 3378
def s17 := mv s1 3138
def s18 := mv s1 3154
def s19 := mv s1 3410
def s21 := mv s1 3411
def s25 := mv s1 3156
def s26 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(.cut 8070573679429316608),qo] (one h3 (one h5 (one h6 (group [qo] (one h7 (group [qo] (one h8 (one h13 (group [(.cut 3472487244377407680)] (one h15 (one h16 (one h17 (one h18 (one h19 (one h21 (one h25 (one h26 (group [qo] done)))))))))))))))))))
end A.Pivot.R8
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part8 : FrontPlan.Safe ct 11 (rk.getD 8 blank) := R8.h1
end A.Pivot
namespace A.Pivot.R9
open FrontPlan
def t2 : Plan := .split [qN,q6,qN,qN,qN,(layer 12 [(1024,qU),(64,q0)]),qN,q6,qN,(u 7 32 qU),qN,qi,qM,q2,qJ,qN]
def t5 : Plan := .split [q2j,e,qr,e,qr,e,q4,e,e,e,e,e,e,e,e,e,e,e,e,e,e]
def t6 : Plan := .split [qS,e,q2k,e,qd,e,e,e,e,e,e]
def t8 : Plan := .split [e,e,e,e,q6,e,qS,e,qS,e,q4,q1w,e,e,qU,e]
def t9 : Plan := .split [e,e,e,e,e,e,e,e,e,e,e,e,e,e,qA,e,e,e]
def t10 : Plan := .split [qr,e,qd,e,e,q33,e,q2q,q2u,e,q2u,e,e,e,e,e,e,e,e,e,e,e,e,e]
def t3 : Plan := .split [qi,qi,qp,t5,e,t6,q12,qM,qM,t8,t9,t10]
def t12 : Plan := .split [qA,q2g,qq,qs,qq,qs,qq,qs,q9,qt,qE,qs,qF,qt,qy,e,e,e,qs,qt]
def t13 : Plan := .split [qA,q2g,q2j,e,qr,e,qr,e,e,e,e,e]
def t15 : Plan := .split [e,q0,q0,qA,q1k,e,qd,e,e,q0,e,e,e,e,e,e,e]
def t16 : Plan := .split [q1e,q23,q8,qF,qG,e,e,e,q6,e,qS,e,qS,e,q8,e,qU]
def t11 : Plan := .split [qq,qi,qi,qi,qN,qp,t12,t13,q10,e,q0,e,t15,q12,qM,qM,t16,e,(u 6 3 qd)]
def t18 : Plan := .split [qE,qE,qN,qG,qS,qF,q9,qG,q18,q18,qG,q19,qF,qG]
def t19 : Plan := .split [qE,qE,qE,qV,qE,qE,qd,qE,qE,qE,q2N,qE,q34,qE,e,q35,qE,qE,qE,q2C,q36,q1V,e,qE]
def t17 : Plan := .split [q15,qE,qM,qM,qN,qE,t18,(layer 9 [(256,qU),(8,qS)]),q10,qE,qM,qM,(u 6 16 qU),(layer 5 [(1,qS),(16,qU)]),t19,qE]
def t23 : Plan := .split [q18,qk,qE,qk,qN,qk,qS,e,q4,q1w,q1e,e,qk,e,qU,e]
def t22 : Plan := .split [t23,(layer 12 [(10,qk),(256,q1w),(65,qN)]),q6,e,qS,e,qS,e,q4,q1w,(layer 9 [(352,q8),(8,q1e),(1,q20)]),e,(layer 5 [(5,qd),(8,q1c)]),qU,(layer 10 [(4,qG),(1,q20)])]
def s1 := mv rb 3377
def s2 := mv s1 2096
def s3 := mv s1 64
def s11 := mv s1 2112
def s17 := mv s1 2128
def s22 := mv s1 3411
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h11 (one h17 (group [qM] (one h22 done))))))
end A.Pivot.R9
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part9 : FrontPlan.Safe ct 11 (rk.getD 9 blank) := R9.h1
end A.Pivot
namespace A.Pivot.R10
open FrontPlan
def t4 : Plan := .split [qc,e,qd,q18,qO,qE,qk,q37,q18,e,qF,qG,qF,qS,qF,e,e,e,e]
def t5 : Plan := .split [q1V,qE,qF,qO,qG,qE,qG,qd,qF,q2v,qG,q13,qG,qW,qF,q1v,qU,q1V,q1A,qG,q1A,e,q1A,e,qU,qU,qU,q10,q2G,e,e,q18,qG,q2M,q1A,qU]
def t2 : Plan := .split [qK,(layer 6 [(1,qk),(2,q4)]),qA,e,(layer 11 [(544,qF),(16,qS),(4,q0)]),qF,q1F,q1F,qM,t4,q3,qF,qF,qb,q10,(u 7 5 q18),(layer 13 [(3,qS),(4224,q19),(68,qk)]),(layer 11 [(4,qF),(1032,q37),(512,q18)]),t5,qF]
def t7 : Plan := .split [e,e,q1F,q1F,qM,e,e,e,(layer 16 [(3,qS),(32768,q1t),(68,qk)]),q10,e,e,e,q1t,q37,q10,q10]
def t9 : Plan := .split [qN,(layer 11 [(1536,q10),(4,q14),(256,q19)]),q10,qo,(layer 11 [(512,q1t),(4,qd)]),q10,e,e,q1t,(layer 11 [(1410,q8),(1,qE)]),q10]
def t10 : Plan := .split [qN,(layer 14 [(4096,q10),(1,qS),(10242,qf)]),qo,qo,q0,qo,qQ,q7,qo,q16,qo]
def t12 : Plan := .split [q2l,qE,q8,qO,q8,qE,q8,qV,qV,qd,q8,q1W,e,q2q,q8,q2l,qC,q2C,qS,q8,e,q8,q8,qC,qS,qC,q8,e,e,q8,q8,qS,q8,q2E,q8,qS,q38,e,e]
def t13 : Plan := .split [qE,q8,qE,qO,qE,qV,q8,e,q8,qC,qS,q8,e,q8,q8,qC,qS,qS,q8,qC,q38,q8]
def t11 : Plan := .split [qK,qM,qA,qM,q3,qM,qN,q1c,q3,(layer 7 [(88,q8),(2,qE)]),(layer 13 [(4224,q37),(2,q10),(8,q0)]),(layer 9 [(264,q8),(4,qS)]),qM,qM,(layer 16 [(325,qS),(2,qk),(4096,q19)]),t12,t13]
def t14 : Plan := .split [qM,qC,qc,e,e,qC,q37,q37,qC,qM,e,q1t,qC]
def t17 : Plan := .split [e,qd,q1V,qE,qd,e,qd,qO,qe,qV,qC,q1V,e,qU,qU,q2G,e,qG,e,e,q2J,e,qE,e,q1V,e,qU,e,e]
def t16 : Plan := .split [qO,e,(layer 8 [(4,q0),(144,qe),(3,qE)]),e,qM,(layer 8 [(21,qE),(8,qk)]),e,e,e,e,e,t17,(layer 5 [(5,qd),(2,qE)])]
def t18 : Plan := .split [qo,qA,qA,e,qi,qM,e,qM,qM,e]
def t19 : Plan := .split [qO,qC,qc,e,e,qC,(layer 8 [(4,q0),(3,qE)]),e,q1t,qC]
def t22 : Plan := .split [qC,q39,qC,qd,qE,q8,qE,e,qf,qC,qO,qE,e,qe,e,qC,qf,q4,qf,q8,q8,q1o,qC,e,qC,qC,qC,e]
def t21 : Plan := .split [q10,q7,qE,qC,q3,q9,e,qC,qO,qC,qE,e,e,qC,(layer 13 [(21,qE),(1056,q8),(8,qC)]),e,e,(layer 17 [(77956,q8),(65,qN),(8,q9)]),qC,qC,e,t22,qC]
def t23 : Plan := .split [qo,ql,qM,q37,qM,qM,q37,qp,(layer 13 [(21,qE),(64,qF)]),q37,(layer 6 [(2,qf),(8,qS)]),q37,e,e,qi,e,q37]
def t24 : Plan := .split [q10,qK,qS,qA,qN,q10,q18,e,qS,qS,q10,(u 1 1 qK),(u 6 3 qd),q1t,qp,e,(layer 9 [(1,q7),(288,qC)]),q37,qA,q10,q10]
def s1 := mv rb 3137
def s2 := mv s1 2352
def s7 := mv s1 3376
def s9 := mv s1 2112
def s10 := mv s1 2128
def s11 := mv s1 2384
def s14 := mv s1 3408
def s16 := mv s1 3378
def s18 := mv s1 3154
def s19 := mv s1 3410
def s21 := mv s1 3411
def s23 := mv s1 3156
def s24 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(layer 9 [(315,qN),(128,qB),(64,q2)]),q10] (one h2 (one h7 (one h9 (group [q10] (one h10 (group [q10] (one h11 (one h14 (group [(u 1 1 qM)] (one h16 (group [q10] (one h18 (one h19 (one h21 (one h23 (one h24 (group [q10] done))))))))))))))))))
end A.Pivot.R10
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part10 : FrontPlan.Safe ct 11 (rk.getD 10 blank) := R10.h1
end A.Pivot
namespace A.Pivot.R11
open FrontPlan
def t4 : Plan := .split [q2h,q1Z,e,q1Z,e,e,qi,qi,qi,qi,qB,q1Z,q1Z,q2A,q1Z,q1Z,qM,qM,e,e]
def t2 : Plan := .split [qN,qK,qN,qN,qN,q3,qN,(layer 7 [(32,qU),(24,q2),(2,qH)]),qN,qN,t4,qJ,qM,q2,qi,qN]
def t6 : Plan := .split [qq,qs,qE,qs,qF,qt,qr,qs,q9,qt,q1y,qy,e,e,qs,qt]
def t5 : Plan := .split [q0,q0,q0,q0,qN,qp,t6,e,qz,qi,qi,qi,(layer 12 [(64,q2r),(8,qF),(512,q8)]),qM,qM,q12,e,(layer 8 [(5,qd),(72,q8)])]
def t10 : Plan := .split [qS,qH,qf,qF,qG,qH,qf,qH,qH,qH,e,q16,q16,qH,qH,qH,qH,qU]
def t11 : Plan := .split [q26,qd,qf,(layer 13 [(2692,qf),(1,q26),(4104,q1b)]),qE,e,qO,qf,qd,qf,q13,qf,qz,q1b,qf,q17,e,qf,e,qf,(u 8 193 qf),qf,e,qf,e,e,qf,qA,qf,q3A,qf,q1S]
def t12 : Plan := .split [qd,qf,qd,(layer 17 [(59648,qf),(44,qd),(65600,q1b)]),qf,e,qf,qd,qf,q1b,qf,e,qf,qf,qf,e,qf,qf,q1b,qf,q1b]
def t8 : Plan := .split [q15,qM,qK,qM,qN,q1T,(layer 15 [(8192,q1B),(16418,qf),(1,qA)]),(u 11 1104 qf),qz,qi,qM,qM,e,(layer 6 [(37,qf),(16,q1h)]),t10,t11,t12]
def s1 := mv rb 3393
def s2 := mv s1 2096
def s5 := mv s1 2112
def s8 := mv s1 2128
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h8 (group [qM] done))))
end A.Pivot.R11
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part11 : FrontPlan.Safe ct 11 (rk.getD 11 blank) := R11.h1
end A.Pivot
namespace A.Pivot.R12
open FrontPlan
def t2 : Plan := .split [qN,qA,qd,qN,q0,qN,qN,qd,qN,qp,qd,q1,q2,qp,qd,qN]
def t4 : Plan := .split [qq,qF,qq,qF,q9,qG,qO,qF,qd,qG,qH,qF,qG]
def t5 : Plan := .split [q3C,q13,qE,e,qd,qO,e,qd,qE,e,qa,e,q2w,e,e,q2i,q3D,e,e,e,qz,q2w,q1E,e]
def t3 : Plan := .split [qq,(layer 12 [(2048,q1g),(36,q3B),(16,qr)]),qq,e,q3,e,q5,e,qA,q1j,q7,e,t4,e,e,(layer 12 [(4,qF),(512,q1j),(1032,qG)]),q1j,(layer 6 [(12,q1j),(2,qz)]),(layer 10 [(514,q1G),(17,q2s),(256,q1j)]),q1j,t5,(layer 9 [(8,q1W),(256,q1E),(3,q13)])]
def t6 : Plan := .split [qq,qz,qq,qz,e,qr,e,q1u,(layer 6 [(8,qO),(32,q2K)]),e,q1j,qz,(layer 13 [(97,q1u),(4,qF),(1024,q1j)]),qz,e,q3D,q1G,q3E,q2i]
def t7 : Plan := .split [qN,e,qo,qo,q0,qo,q0,qo,qz,(u 6 50 qS),qQ,q16,qo]
def t13 : Plan := .split [qq,qF,qq,qF,q9,qG,qO,qF,qd,qG,qH,qF,qG]
def t15 : Plan := .split [qV,q0,qV,qE,qV,qE,e,qd,e,q1W,e,qO,qS,qd,qV,qS,qS,qS,e,e,e,qS,qV,qV,qS,e,e,qS,qV,qS,qV,q0,qS,qS,qS,e,e,e,e,qS,qV]
def t16 : Plan := .split [q0,qV,q0,qE,qE,qa,q1z,qS,qV,qS,qS,e,e,qS,qV,qS,e,qV,qS,qS,e,e,qS]
def t12 : Plan := .split [qq,qM,q3,qM,qN,(layer 17 [(65577,q1u),(8320,qH),(64,qV)]),t13,(layer 9 [(5,qS),(64,qH)]),qK,qM,qA,qS,qM,t15,t16]
def t18 : Plan := .split [qE,e,qE,ql,q8,qE,qE,qf,q1z,qO,q1I,ql,ql,ql,qS,ql,e,ql,qV,e,e,e,e,ql,ql,ql,ql,q27,q3C,q3F]
def t17 : Plan := .split [qq,q1H,q1G,q1G,q1u,q1u,(layer 6 [(8,qO),(32,q2K)]),e,q37,q37,qr,q3E,q1G,t18,e]
def t19 : Plan := .split [e,qr,e,q1G,e,(layer 9 [(32,qC),(64,qd)]),qz,(layer 5 [(3,qf),(12,q8)]),qy]
def t21 : Plan := .split [q15,ql,qq,q15,qq,q15,qz,qo,qi,q15,qr,q1I,q1H,q1H,q1H,q1I,qM,qM,q1H,q1H,e,q1I,q15]
def t23 : Plan := .split [qO,qE,qo,qO,qS,qO,qe,qO,qn,q2r,qS,qe,e,e,qe,qS,e,qO]
def t22 : Plan := .split [(layer 10 [(72,q2s),(260,qd),(1,q1Z)]),q1G,q1G,t23,q1G,qr,q1G]
def t25 : Plan := .split [qq,qF,qq,qF,q9,qG,qO,qF,qd,qG,qH,qF,qG]
def t26 : Plan := .split [qO,q18,qE,qB,qO,qO,e,qO,qe,qO,q8,qn,q2r,qk,qe,e,e,qe,e,qO]
def t27 : Plan := .split [q1V,qE,e,qf,q0,qG,q8,e,e,q2K,qf,q1G,e,q8,qO,q1I,e,q1V,q2K,e,e,e,e,q2K,e,q2J,qU,e,q18,e,e,q2K,e,e]
def t28 : Plan := .split [qE,qf,qG,e,e,q2K,qG,e,e]
def t24 : Plan := .split [qz,e,ql,q1z,t25,qF,(layer 6 [(8,qO),(32,q2K)]),e,qz,(layer 12 [(40,q18),(80,qF)]),qz,e,q1G,e,t26,e,qr,e,(layer 16 [(1,q0),(8,qF),(8192,qd)]),e,e,(layer 7 [(2,q2A),(1,qB),(4,q1z)]),t27,t28]
def t33 : Plan := .split [qz,qz,qq,qz,qN,qz,qz,ql,(layer 22 [(788232,qO),(16,qn),(128,qK)]),qz,qA,ql,(layer 26 [(2099785,qE),(16777216,q2S),(16,q18)]),qz,q0,ql,q2i,qz,qz,qz,e,q3D,e,q1G,qD,e,q1u,e,q37,q3E,qq,ql,q2w,q2i,(layer 14 [(15358,q1E),(1,qO)]),(u 4 1 qO)]
def s1 := mv rb 3122
def s2 := mv s1 2096
def s3 := mv s1 2352
def s6 := mv s1 3376
def s7 := mv s1 2112
def s12 := mv s1 2384
def s17 := mv s1 3408
def s19 := mv s1 3378
def s21 := mv s1 3154
def s22 := mv s1 3410
def s24 := mv s1 3411
def s33 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [qz] (one h3 (one h6 (one h7 (group [qz,qA,qi,(layer 14 [(8228,q15),(80,qA),(1024,q30)]),qz] (one h12 (one h17 (one h19 (group [qi] (one h21 (one h22 (one h24 (group [qi] (one h33 (group [qz] done))))))))))))))))
end A.Pivot.R12
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part12 : FrontPlan.Safe ct 11 (rk.getD 12 blank) := R12.h1
end A.Pivot
namespace A.Pivot.R13
open FrontPlan
def t3 : Plan := .split [qO,qF,qd,qd,qS,qF,q9,qG,qd,q19,qF,qG]
def t5 : Plan := .split [q1V,qE,q1e,qE,q1y,qd,q1d,qO,q1y,qd,e,q13,q1y,qW,e,q1V,q1l,q1y,q1d,e,e,q1d,e,q10,e,e,e,e,e,q18,q1y,q10,q10,e,e]
def t6 : Plan := .split [qE,q1e,qE,qE,q1Z,q1y,qZ,q1W,q1a,q1l,q1y,e,q1y,e,q1y,q1l,e,q10,e]
def t2 : Plan := .split [q0,e,t3,(layer 5 [(16,q1y),(1,qu)]),(layer 17 [(65893,qO),(2176,q4),(40960,qC)]),e,qA,e,q1H,e,q3,(layer 6 [(56,q19),(4,qu)]),(layer 5 [(16,q1y),(1,qu)]),(layer 11 [(1280,q19),(1,q18),(512,qN)]),(layer 5 [(1,qB),(6,qJ)]),(u 7 5 q18),(layer 12 [(3,q1J),(3072,q19),(36,qJ)]),e,t5,t6]
def t7 : Plan := .split [(layer 6 [(32,q1l),(1,qO)]),e,qP,qP,e,e,q1H,e,e,e,e,q10,(layer 14 [(3,q1J),(36,qJ),(2048,q20)]),q10,e,e,e,e,e,q10,q10]
def t9 : Plan := .split [qN,(layer 11 [(1536,q10),(4,q14)]),q10,qo,(layer 7 [(2,qd),(64,q1t)]),q10,e,e,q1t,e,q10]
def t11 : Plan := .split [qN,(layer 17 [(32768,q10),(20,qN),(65666,qf)]),q15,qo,qA,q15,qA,q15,q1G,qz,q3G,e,q30,q15]
def t13 : Plan := .split [q1J,q2A,q1J,q9,qG,q8,q1J,e,q1J,q8,qC,e,q19,e,e]
def t14 : Plan := .split [q2l,qE,qE,qV,q21,qd,q1W,q21,qO,qd,qC,q2C,q1t,e,qC,e,e,qC,e,qC,e,q1J,q2E,e,e,q1i,qC]
def t12 : Plan := .split [q0,q1H,q3,q21,qN,qL,q3,q21,(layer 17 [(65889,qO),(16,qK),(128,qn)]),(layer 13 [(4104,qC),(4,q1J),(64,qO)]),qA,q21,q21,t13,(layer 6 [(1,qo),(6,q1J),(16,q3H)]),t14,q21]
def t15 : Plan := .split [q1H,qJ,e,e,q2z,q2z,e,e,e,e]
def t17 : Plan := .split [e,q1Z,q1V,qE,q1Z,e,q1Z,q0,e,qO,e,q13,q8,q1l,e,e,q1l,q1y,e,e,qU,q2K,e,qE,e,q1V,e,e,e]
def t16 : Plan := .split [(layer 20 [(524936,qO),(8256,qK),(262144,qC)]),e,e,e,q1H,(u 6 5 qE),(layer 3 [(6,q8),(1,qO)]),e,e,e,e,t17,(layer 4 [(5,q1Z),(8,q23)])]
def t18 : Plan := .split [qJ,q1H,e]
def t19 : Plan := .split [q15,q0,(layer 8 [(4,q18),(128,q1l)]),e,e,q1H,e,q1H,q1H,e,e]
def t20 : Plan := .split [qJ,e,e,(layer 16 [(32850,qO),(8,qK)]),e,e,e]
def t21 : Plan := .split [q10,q7,qE,q3,q9,e,qE,e,e,(layer 14 [(8197,qO),(16,q2r),(136,qE)]),e,e,e,(u 6 5 qN),e,(layer 10 [(2,qE),(1,q13)])]
def t22 : Plan := .split [q10,qE,e,qE,qJ,e,e]
def t23 : Plan := .split [q10,q3I,q0,qN,q10,q18,q2r,q10,qA,q1J,q10,q10,(u 8 1 q1Z),(layer 3 [(1,qO),(2,q1d)]),e,qB,e,e,e,q2z,e,q0,q10,q10,q2V,e]
def s1 := mv rb 3138
def s2 := mv s1 2352
def s7 := mv s1 3376
def s9 := mv s1 2112
def s11 := mv s1 2128
def s12 := mv s1 2384
def s15 := mv s1 3408
def s16 := mv s1 3378
def s18 := mv s1 3394
def s19 := mv s1 3154
def s20 := mv s1 3410
def s21 := mv s1 3411
def s22 := mv s1 3412
def s23 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(layer 14 [(8521,qN),(4740,qd),(2,qA)]),q10] (one h2 (one h7 (one h9 (group [q10,qA,(layer 7 [(1,qJ),(2,q2z)])] (one h11 (group [q10] (one h12 (one h15 (one h16 (one h18 (one h19 (one h20 (one h21 (one h22 (one h23 (group [q10] done)))))))))))))))))
end A.Pivot.R13
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part13 : FrontPlan.Safe ct 11 (rk.getD 13 blank) := R13.h1
end A.Pivot
namespace A.Pivot.R14
open FrontPlan
def t2 : Plan := .split [qN,qA,qN,qA,qd,qN,q0,qN,qN,q1K,qN,qd,q2,q14,qd,q15,qd,q15,qN]
def t4 : Plan := .split [qS,qF,q9,qG,qO,qF,qd,qd,q0,q18,q19,qd,qF,qG]
def t5 : Plan := .split [q1V,qE,q13,qd,qE,q1m,qd,qO,e,qd,q2v,e,q2w,q1V,q1l,e,e,e,e,e,q1l,e,q18,q3J,e,q1E,e,q1S]
def t3 : Plan := .split [qM,e,q3,e,q7,q7,t4,(layer 5 [(16,q1l),(2,qu)]),q5,e,qA,e,(layer 14 [(8196,ql),(16,q0),(3072,q8)]),e,e,(layer 5 [(16,q1l),(2,qu)]),(layer 12 [(2626,q19),(4,q9),(33,q7)]),e,e,t5,(layer 8 [(3,qE),(4,qv)])]
def t6 : Plan := .split [qM,q7,(layer 5 [(2,qv),(16,q2G)]),e,e,qS,q1D,q15,(layer 9 [(256,q1E),(4,q15),(8,qk)]),q15,e,q15,e,q15,e,q3K,q3L,e,q3G,q30,(layer 10 [(2,qv),(256,q1E),(512,q1S)])]
def t9 : Plan := .split [qK,qk,qS,e,qj,e,e,e,e,e,qU,e]
def t7 : Plan := .split [qA,qA,qA,qA,qM,t9,qA]
def t10 : Plan := .split [qM,qM,q15,qi,q15,qM,qM,qM,e,q2V]
def t14 : Plan := .split [qN,(layer 12 [(1,q1J),(4,qN)]),q15,qo,qA,q15,qA,q15,q1G,qz,q3G,e,q30,q15]
def t16 : Plan := .split [q3K,q3K,qM,qS,q3K,q3K,q3K]
def t18 : Plan := .split [q3L,q3L,qM,qS,q3L,q2E,q3L]
def t22 : Plan := .split [q2C,qE,qV,qf,e,e,e,qf,e,qS,qV,q1M,qS,e,e,qS,qV,e,e,e,qC,qV,q3M,q19,qC,qS,qS,qV,e,e,qE,q2C,qS,e,e,qS,e]
def t20 : Plan := .split [q7,(layer 11 [(272,q19),(512,qj)]),(u 4 1 qv),e,qM,qM,qS,qS,q1H,q1H,t22,e]
def t23 : Plan := .split [qE,(u 4 1 qv),e,e,qS,e,e,e,e,e,e,e,e,q7,e,q7,e,q7,e,(layer 10 [(2,qE),(4,qv),(256,q1E)])]
def t27 : Plan := .split [qH,qf,qE,qE,qO,qK,qK,qv,qf,e,q2e,e,qv,qK,qv,e,e,qC,qu,qe,qO,qv,e]
def t28 : Plan := .split [q1r,qf,q1V,qE,e,e,q2G,qf,qW,qv,qV,q1M,e,e,e,q2G,e,q1V,q2G,q1l,e,q2J,qU,q2G,qU,q2K,q1l,q2G,qE,e,q1V,q2G,e,e,e]
def t26 : Plan := .split [qM,e,(u 4 1 qv),e,t27,(layer 6 [(3,qE),(4,qk)]),qS,e,(layer 13 [(4,q0),(3,qE),(16,qf)]),e,e,e,e,e,t28,(layer 6 [(2,qE),(1,qf)])]
def t31 : Plan := .split [qO,q3G,q30,qO,q1D,qO,qQ,q14,q7,qo,q16,qo,q2V,qO,q2E,q1t,q3J,q10,qo]
def t32 : Plan := .split [qO,qO,qd,qO,qd,qO,qO,qO,qn,qO,qO,qO,qO,qO,q3G,q30,qO,qO,q1D,qO,qO,qC,q1I,qC,qO,q16,qO,qO,qO,qO,q2l,qC,q1v,q10,qO]
def t33 : Plan := .split [ql,ql,q15,q1G,qz,qz,q2z,q3G,e,q30,qP,q1D,q15,q2E,e,q3J,q10,q2V,e]
def t30 : Plan := .split [q17,qS,q15,q15,q1t,qN,q15,q18,t31,q15,t32,q15,qA,t33,q15,q15,q3K,q3L,e,q7,q7,e,q3G,q15,e,q30,e,q1D,q15,q15,q15,q3J,e,q2V,(layer 12 [(48,q1E),(1,qE),(386,q1I)]),q15]
def s1 := mv rb 3139
def s2 := mv s1 2096
def s3 := mv s1 2352
def s6 := mv s1 3376
def s7 := mv s1 320
def s10 := mv s1 1344
def s14 := mv s1 2128
def s16 := mv s1 1313
def s18 := mv s1 2337
def s20 := mv s1 3361
def s23 := mv s1 3377
def s26 := mv s1 3378
def s30 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [q15] (one h3 (one h6 (group [(layer 12 [(2572,qo),(16,q0),(128,qQ)]),q15] (one h7 (one h10 (group [qA,qM] (one h14 (group [q15,qq,(layer 5 [(1,q3K),(2,q3L),(4,q1H)])] (one h16 (one h18 (one h20 (one h23 (group [qM] (one h26 (group [qM] (one h30 (group [q15] done)))))))))))))))))))
end A.Pivot.R14
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part14 : FrontPlan.Safe ct 11 (rk.getD 14 blank) := R14.h1
end A.Pivot
namespace A.Pivot.R15
open FrontPlan
def t2 : Plan := .split [qN,q3,qN,qN,qM,qN,qN,qA,qd,qN,q3,qN,(u 10 768 qI),qN,qd,q7,q2,q16,qd,(layer 7 [(6,q2s),(17,qd)]),qc,qd,qJ,(layer 17 [(6,q2g),(16384,qS),(4168,qd)]),qN]
def t4 : Plan := .split [q2,q9,q9,q2,qM,q2,q2,qS,q2,q2,q3,q9,q2,q9,q1C,q3,qd,q9,qR,q3,q9,q9,e,q2,q2,q3K,q3L,(layer 10 [(6,q19),(8,qj)]),qQ,e,q1G,e,e,e,e,q2]
def t6 : Plan := .split [qK,q3,qA,q9,q0,q3,q3,q9]
def t12 : Plan := .split [qO,qO,qA,qF,q9,qG,qE,qF,qF,qG,qn,qF,q4,qG,qv,q2B,qn,qn,qF,qG]
def t14 : Plan := .split [qO,qk,qO,qF,qG,q2B,qO,qS,e,qS,qC,qe,q16,q16,e,e,e,e]
def t15 : Plan := .split [qO,qO,qd,qO,qE,qE,qO,qO,qd,qO,qO,qO,qS,qS,qS,qO,qS,qC,e,qC,qO,e,e,qO,qO,qO,q1v,e]
def t10 : Plan := .split [qA,qO,qM,qM,qA,qO,qK,qK,qN,qO,t12,(layer 13 [(4128,q2B),(5,qS),(16,qK)]),(layer 14 [(8913,qO),(40,q0),(2048,q2e)]),qO,qM,qK,qM,qM,q3,q3,(layer 14 [(146,qS),(8512,qe),(2048,qo)]),t14,(layer 13 [(4416,qe),(2,qK)]),t15,qO]
def t17 : Plan := .split [qd,qC,qC,qC,q8,qC,qE,qE,qC,q2,qC,q8,qS,qC,e,qC,qe,qC,qS,qS,qC,qC,qS,qC,e]
def t16 : Plan := .split [qQ,qC,qM,qC,qM,qC,qM,qM,q2,qC,q2B,q2B,e,qC,q3,q9,q3,qC,(layer 16 [(530,qS),(321,qO),(33800,qe)]),q3,qM,qM,qM,qM,qM,qM,qC,q1G,(layer 9 [(36,qS),(9,qC),(2,q2B)]),e,t17,qC]
def t22 : Plan := .split [qq,e,qq,e,q9,q1y,qE,e,qF,q1y,qO,e,qd,q1y,qR,q1y,e,e,e,e,e,q1y]
def t23 : Plan := .split [q3P,qE,qE,qE,q3N,q0,qd,q3N,q2v,qO,qe,qd,e,q3N,e,qe,e,e,qe,e,qe,e,q0,e,e,e,qe]
def t20 : Plan := .split [qq,q3N,q1H,q1H,q0,q0,q0,q0,qN,q3N,t22,(layer 11 [(5,q1J),(32,qe)]),(layer 14 [(8913,qO),(40,q0),(2048,q2e)]),q3N,qA,(layer 6 [(10,qe),(1,q0)]),q1H,q3,q3,e,(layer 15 [(8,qF),(1,q0),(320,q1J)]),(layer 9 [(7,q0),(24,q1J),(32,q3O)]),t23,q3N]
def t24 : Plan := .split [q1G,q21,q1H,qM,q1H,q2,(layer 17 [(37,q1J),(1024,qC),(512,qH)]),e,e,qS,e,q3,q3,q3K,q3L,q1H,(layer 5 [(2,qH),(4,q1J)]),(layer 5 [(10,q1J),(5,q8)]),(u 9 3 qE)]
def t30 : Plan := .split [qd,q1W,qE,q9,qE,q1W,q13,q1W,qO,q1W,qd,q1W,e,q1W,q9,q9,q1W,q1W,qF,e,q9,qQ,q4,q1G,q39,e,e,q12,q1W,q1W]
def t33 : Plan := .split [e,e,e,q3M,q19,qC,qS,qS,qV,e,e,qS,qE,q2C,e,qV,qf,qV,e,qV,e,qE]
def t35 : Plan := .split [qd,qd,q8,q13,qG,qV,qS,e,qS,q8,qC,qV,q8,e,q2F,q19]
def t39 : Plan := .split [qV,q2C,q8,q3M,q19,qC,qV,q8,qV,qV,qV,q2C,qS,q2N,e,q2D,qS,qV,e,q2C,qE,qb,qV,qE,q2C,e,qS,e]
def t25 : Plan := .split [q2E,q1t,q3,qS,qS,qS,qN,q9,t30,q3,qK,q9,qA,qS,q0,q9,q3K,q2E,t33,q9,qm,q9,qQ,qS,q1G,q1R,t35,q1t,qS,e,qm,qS,qm,(layer 9 [(1,qO),(12,qQ),(32,qA)]),q3,q9,q3,q3,q2p,t39,q3Q,qm,q3R,qS,q2Y]
def s1 := mv rb 3395
def s2 := mv s1 2096
def s4 := mv s1 3120
def s6 := mv s1 2352
def s10 := mv s1 2112
def s16 := mv s1 3136
def s20 := mv s1 2128
def s24 := mv s1 3152
def s25 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h6 (group [q3] (one h10 (one h16 (group [qA,q3] (one h20 (one h24 (one h25 (group [q3] done)))))))))))
end A.Pivot.R15
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part15 : FrontPlan.Safe ct 11 (rk.getD 15 blank) := R15.h1
end A.Pivot
namespace A.Pivot.R16
open FrontPlan
def t2 : Plan := .split [q1p,q1v,q1p,q1v,(layer 3 [(1,q3S),(2,q1V)]),q10,q1v,(layer 3 [(1,q3S),(2,q1T)]),e,q1p,e,q1v,q1v,q1v,q3T,e,e,(layer 11 [(321,q1v),(1024,qm),(512,qR)]),q1p,qn]
def t6 : Plan := .split [q1v,qN,q3V,q1v,q3S,q1v,e,e,q1e,q1v,e,q32,q1v,q1v,q3S,e,q3J,e,e,q1v]
def t4 : Plan := .split [q1p,q3U,q3V,q2w,q3U,(layer 5 [(1,q1v),(2,q1V)]),q10,q3U,(layer 6 [(2,q1v),(48,q3U),(1,qN)]),e,(u 7 85 q1V),t6,(layer 18 [(65572,q1e),(139584,q1V),(2,qN)]),q32,q3S,(layer 14 [(11465,q1V),(32,q1e),(256,q1c)]),q3S,q3J,q3U,e,(layer 6 [(1,qp),(2,q1e)])]
def t9 : Plan := .split [q2,q2,qN,q2,q1f,q2,q1v,e,qd,e,qR,e,q2,e,qm,e]
def t10 : Plan := .split [q1v,q1v,qf,q3V,q3V,e,q3W,qN,e,qf,e,q3X,e,e,q3V,e,e,e,e,e,q13,e,e]
def t7 : Plan := .split [q1p,q3C,q3T,q2w,q3V,q2w,q2w,q3C,q3J,q3C,t9,q2w,q13,q1U,e,(u 6 16 q3V),e,q3C,e,(layer 7 [(8,q1C),(32,qR),(64,qm)]),t10,(layer 19 [(1064,q1c),(264208,q3X),(516,qf)]),(layer 5 [(1,q3C),(4,q1T)]),(layer 17 [(1064,qL),(67584,q3X),(3,q1V)]),q2w,q3C,qz]
def t12 : Plan := .split [(layer 8 [(139,q1v),(4,q1V)]),(layer 6 [(2,q1v),(4,q1V)]),(layer 12 [(3163,q1V),(260,q1f)]),q1f]
def t14 : Plan := .split [q2,q1f,qN,q1V,q1f,q1f,q1v,q1f,qd,q1f,qR,q1f,q1f,e,e,q1f,q1f]
def t15 : Plan := .split [q1V,q1V,e,e,q1V,e,q1V,e,e,q3V,q1V,q1V,e,e,e,q1V,e]
def t13 : Plan := .split [q10,q1V,q3V,q3Y,q10,q1V,q3J,q1V,t14,q1l,e,q1V,q3Y,q1V,q1V,e,t15,(layer 17 [(148,q1X),(67,q1V),(32,q1U)]),q3Y,e,q1l,q1V,q18]
def t17 : Plan := .split [(layer 7 [(14,q1v),(1,q1V)]),(layer 6 [(2,q3S),(32,q1L),(1,q1e)]),(layer 5 [(2,q1v),(9,q1V)]),e,q2]
def t20 : Plan := .split [q1v,q1v,e,e,qd,e,q3V,e,q1f,e,e,e,e,e]
def t23 : Plan := .split [q1v,q3Z,q1v,q1f,q1f,q3Z,q1v,q3Z,q1v,e,q3Z,e,qd,q3Z]
def t24 : Plan := .split [q1v,q1Z,q1v,q1p,q1v,qd,q3V,q1v,q1v,q1V,q1v,q1v,e,q1v,e,e,e,e,e,e,e,e,e,q1v,qO,e]
def t18 : Plan := .split [q1p,q1v,qN,(layer 6 [(3,q3V),(4,q1V)]),q2w,q1v,q3T,q3T,q10,q1v,t20,e,q3T,q32,q1v,q1v,q3T,q3T,(layer 7 [(5,q1v),(8,q3S)]),(layer 5 [(1,q1v),(4,q3S)]),q3J,t23,t24,q1v]
def t30 : Plan := .split [q1v,q1v,q1V,q1V,q1f,q38,q1U,q38,qd,q38,e,q38,q38,e,q1c,q38,q38]
def t29 : Plan := .split [q10,q1V,qN,q10,q10,q1V,q3J,q1V,t30,q10,q3T,qc,q1V,q1V,e,qc,q3T,q10,q1V]
def t34 : Plan := .split [q3V,e,q1f,e,q1U,e,qd,e,q1v,e,qd,e,e,e,e]
def t33 : Plan := .split [q2w,q3C,qN,q2w,q2w,q3C,q3V,q3V,q3J,q3C,t34,q2w,e,e,q3V,q3J,e,e,q3V,q2w,q3C]
def t35 : Plan := .split [q10,q1V,qN,qJ,q10,q1V,q3V,q10,q3J,q1V,(layer 17 [(16,q1U),(256,q1v),(1088,qd)]),q10,qJ,e,q1V,e,qJ,e,q10,q1V]
def t40 : Plan := .split [qN,q2,q1f,q1f,qN,q2,q2,q2,q1v,q3W,qd,q1U,q1U,q1U,q1f,q2,e,q1f,e,q38,e,e,e,e,e,q1U,q1U,q1W]
def t41 : Plan := .split [q1v,q1v,q10,q1v,q1V,q1v,q32,q1v,q1v,q1v,qd,q1v,q1v,q1v,q38,e,e,q1f,q1f,q1v,q3a,q1v,q1v,q1v]
def t42 : Plan := .split [q3C,e,q10,e,q1V,q1V,q2w,e,q1U,q3U,qd,q3O,q1v,e,qd,e,q1V,q1f,q1f,q38,q3O,e,e,e]
def t39 : Plan := .split [t40,q3Q,qN,q1f,t41,q3Q,q3V,q1f,t42,q3Q,q3Q,q1f]
def t48 : Plan := .split [qE,q1v,q2M,q1e,q2M,q2w,q2M,q3W,q2,q2,q2M,q2M]
def t47 : Plan := .split [q3V,q1p,t48,(layer 13 [(12,qO),(1024,q3b),(512,q3D)]),e,q10,q2i,qJ,e,q2]
def s1 := mv rb 512
def s2 := mv s1 3088
def s4 := mv s1 3104
def s7 := mv s1 3120
def s12 := mv s1 3376
def s13 := mv s1 3136
def s17 := mv s1 3392
def s18 := mv s1 3105
def s29 := mv s1 3137
def s33 := mv s1 3122
def s35 := mv s1 3138
def s39 := mv s1 3395
def s47 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h35 : Safe ct 10 s35 := viaPlan t35
set_option maxHeartbeats 1200000 in
theorem h39 : Safe ct 10 s39 := viaPlan t39
set_option maxHeartbeats 1200000 in
theorem h47 : Safe ct 10 s47 := viaPlan t47
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [q3T] (one h4 (one h7 (one h12 (one h13 (one h17 (one h18 (group [(.cut 3459028397416574976),q3T] (one h29 (group [q3T] (one h33 (one h35 (group [(.cut 263886817259520)] (one h39 (group [qq] (one h47 done)))))))))))))))))
end A.Pivot.R16
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part16 : FrontPlan.Safe ct 11 (rk.getD 16 blank) := R16.h1
end A.Pivot
namespace A.Pivot.R17
open FrontPlan
def t2 : Plan := .split [q3V,qA,qn,qO,qo,qO,(layer 3 [(1,qp),(2,qE)]),q18,qO,qK,qO,qO,qO,q4,qu,qn,qn,qv,qw,qA,q1p]
def t3 : Plan := .split [q3V,e,(layer 5 [(2,q31),(8,q1W)]),q10,e,e,q2o,q3W,e,e,qJ,e,q2]
def t7 : Plan := .split [q8,qA,qA,q11,q11,q8,e,q8,q1e,q8,q11,e,qe,qe,qp,q1v,qO,q2A,q8,e,e,q8,q11,q8]
def t5 : Plan := .split [q3J,qq,qn,q2v,qA,qz,q2v,q2s,q18,q2v,q0,t7,(layer 22 [(2883905,q8),(1048616,q1e),(2054,q0)]),qp,qy,(layer 8 [(1,qE),(4,q2v)]),(layer 14 [(12320,qe),(64,q1X),(1025,qO)]),qp,q1F,qp,e,(layer 11 [(1238,q8),(1,q2v),(32,qR)]),qq,(layer 6 [(1,q3S),(24,q1V)])]
def t8 : Plan := .split [q3J,e,q2i,qJ,(layer 12 [(2080,ql),(1,q13)]),e,e,qJ,q3S,(u 7 1 q3C),(layer 9 [(1,q1V),(8,q1e)]),e,qc,e,q2]
def t12 : Plan := .split [qE,q1W,q3W,q1W,q1W,q1W,q3W,q1W,e,e,e,e,e,q1U,e]
def t13 : Plan := .split [qO,qO,qf,qr,qr,q13,qf,e,e,e,e,q3d,e,e,qA,q13,q1b,e,q1I,q13,q8,qS,q13,e,e]
def t14 : Plan := .split [qE,qE,qf,qS,qS,q1c,qf,q1c,q1W,q3d,q1W,q3d,e,qA,e,qS,e,e,qC,e,q3d]
def t15 : Plan := .split [qE,qE,qf,q1J,q1J,q13,qf,qL,q1W,e,q1W,q3d,qd,q1J,e,q13,q8,q13,e]
def t9 : Plan := .split [qz,q3,qz,qo,q13,qA,qz,qA,qz,qz,q13,q18,q13,qM,qz,qz,qz,(u 7 18 qA),q3B,ql,q3c,(layer 7 [(8,q1C),(32,qR),(64,qm)]),q3B,t12,(layer 11 [(3,qE),(256,qc),(512,qJ)]),t13,t14,(layer 5 [(4,q1T),(1,q13),(10,qf)]),t15,qz,q13,q2w]
def t17 : Plan := .split [q1p,q1p,(layer 5 [(2,q31),(8,q1W)]),(u 4 4 q2M),e,q2i,q1l,q2,q2,q1W,q1p,q2,e,(layer 12 [(2048,q1U),(32,q1W),(4,q3W)]),(layer 5 [(16,q3b),(4,q3e)]),qc,qJ,(layer 7 [(1,q9),(16,q1l)])]
def t19 : Plan := .split [(layer 8 [(139,qO),(4,qE)]),q2s,(layer 12 [(3163,qE),(4,q18)]),q2]
def t21 : Plan := .split [qE,qE,qS,q8,q9,q8,qO,qC,qd,q8,q18,q8,q8,q9,q8,q8,q18,e,q3,q8]
def t20 : Plan := .split [q18,(layer 11 [(544,qF),(1,qO),(4,q0)]),q18,q18,qE,qA,q18,q18,qE,q18,qE,t21,q18,q18,q18,qE,q1q,qE,qE,q19,q1q,q19,q18,(layer 19 [(84,q1X),(35,qE),(1024,q1u)]),q1q,q18,q18,qE,q1l]
def t24 : Plan := .split [(layer 12 [(3136,q2M),(2,q1v),(768,q2)]),q1l,q10,qc,qJ,qJ,q1l,q1m,q2,q2,q1l,qc,qJ,e,q2,q3Y,(layer 12 [(67,q1V),(12,q3W),(32,q1W)]),e,e,e,q1l,q1m]
def t25 : Plan := .split [qK,q0,q0,qM,q2]
def t28 : Plan := .split [qn,e,e,qc,e,q2M,e,qJ,e,q2]
def t29 : Plan := .split [q3V,e,e,q3S,qc,e,q2]
def t30 : Plan := .split [q3V,q3T,(layer 11 [(16,q1v),(64,q1e)]),e,q2w,q2w,e,q2,e,qc,qJ]
def t31 : Plan := .split [qz,q2w,q1p,(layer 12 [(3341,q1v),(32,q1X)]),q1p,q3V,q3W,e,q1p,(u 12 2117 q1V),q1p,q1p,q3W,e,(layer 13 [(180,q3W),(4160,q1f),(256,q1C)]),(u 6 5 q1T),q1p,q3W]
def t33 : Plan := .split [qz,qz,e,(u 4 2 q13),e,q2,q2,(layer 13 [(660,q3W),(2056,q2),(3,q1l)]),q2,e]
def t35 : Plan := .split [q1V,q1v,qN,q1v,q1V,q1v,q1v,q1v,q1v,q1v,q38,q1v,e,e,q1v,e,e,q1v,q1v,q1v]
def t36 : Plan := .split [q1V,q1e,qN,q1e,q1V,q1e,q1v,q1e,qd,q1e,q3C,q1e,qL,q1e,e,e,q3U,e,q1e,q1e]
def t38 : Plan := .split [qN,q2,qN,q3W,q1f,q2,q1W,e,q2,q1C,qd,qR,q1f,qm]
def t39 : Plan := .split [q2M,qd,q2M,q1v,q2M,qd,q2M,q2M,q2M,q3C,q1U,q1p,q2M,q1V,q1V,q1V,e,q1V,q1V,e,q2M,e,q1U,q1U,e,e,e,e,qN,q2M,q2P,q1V,qF,q2W,e,q1L,qY,e]
def t34 : Plan := .split [q18,q1l,q1l,t35,e,q3V,q2M,t36,e,e,e,q1p,q2M,(layer 7 [(3,qN),(16,q1T),(4,q2M)]),t38,t39,q2M]
def t43 : Plan := .split [q1V,q1V,e,qd,e,e,qf,e,q2M,q2M,e,q1m,e,e,e,qd,e,e,qg,qh]
def t41 : Plan := .split [q18,q18,qc,qc,qJ,qJ,e,e,q2,q2,q2,t43,(u 3 5 q1m)]
def t45 : Plan := .split [q3J,e,q1v,e,qO,q1v,e,q3V,e,q3W,e,q1V,e,q2M,e,e,e,q1p,e]
def t46 : Plan := .split [q1Z,e,q1Z,qd,e,e,e,e,qd,q8,qd,e,q3W,e,e,e,q3f,e,e,e,e]
def t47 : Plan := .split [q1Z,q2o,e,e,qd,q1s,qd,e,q2M,e,e,qf,q3f,e,e]
def t49 : Plan := .split [q1v,qf,q1v,q3W,q3W,q3b,q1v,q3b,q1v,e,q3b,q13,e,q1V,q3b,e,e,e,q3b]
def t50 : Plan := .split [q1v,e,q1v,q2M,q2M,e,q1v,e,q1v,qE,q1V,e,q3b,e,e,e]
def t51 : Plan := .split [e,q1Z,e,qs,e,e,qO,qd,e,q1v,e,qf,e,q10,e,e,q1v,e,e,q11,e,e,e,q8,e,e,e,e,e,e,qd]
def t44 : Plan := .split [qn,qO,e,e,qN,q2g,qN,q1v,t45,(layer 13 [(4097,q1v),(16,q3V),(64,q1V)]),(layer 11 [(12,qO),(1,q1Z),(16,qf)]),e,q2i,q2i,t46,(layer 6 [(26,qd),(1,q1Z)]),q10,e,t47,(u 5 13 qd),qA,(layer 17 [(45,q1Z),(16384,qk)]),e,e,(u 2 1 q1Z),q2i,q2s,qk,t49,e,t50,e,e,(layer 8 [(2,q3f),(128,q3b),(96,qd)]),t51,(layer 8 [(10,qd),(128,q8),(1,q1Z)])]
def t52 : Plan := .split [qo,qO,(layer 5 [(2,q31),(8,q1W)]),qN,e,qN,q1v,(layer 12 [(128,q2M),(2048,q1p)]),e,e,q2i,q10,q1X,e,e,e,e,e,e,qk,(layer 14 [(33,q1v),(3072,q1X),(12,q2M)]),(layer 3 [(5,q31),(2,q1q)]),(layer 6 [(24,qd),(4,qe)]),e]
def t55 : Plan := .split [q3D,e,qp,e,e,e,e,e,e,e,e,e]
def t54 : Plan := .split [(layer 9 [(2,q2v),(4,qE),(128,q2M)]),qN,t55,e,(layer 11 [(12,qE),(16,q2M),(1,qf)]),e,e]
def t57 : Plan := .split [q1v,q2M,q1V,q2M,qN,q2M,qE,q1V,q2M,q1e,q2M,q2w,q2M,q3W,q2M,q10,e,e,e,q2M,q2M]
def t56 : Plan := .split [q18,qE,q10,q10,qN,qk,qN,q1V,t57,q10,qc,q10,q10,q10,q10,q10,q1c,q10,e,qk,e,qc,q10,(layer 8 [(6,qd),(1,qf)]),(layer 4 [(6,qd),(1,q3d)]),qc,(layer 15 [(129,q1V),(24,q3W),(64,q1v)]),qc,(layer 7 [(4,qe),(24,qd)]),q10,q10]
def t60 : Plan := .split [qu,qN,e,q1T,e]
def t63 : Plan := .split [q2,q1W,q1z,e,qd,qa,qd,e,q2M,e,e,e,qd,e]
def t61 : Plan := .split [qz,ql,q2i,qN,q2s,qN,q3C,(layer 16 [(5,q3V),(1024,q2M),(32,q3C)]),q2i,(u 4 2 q13),q2i,qd,q2i,q10,t63,q2i,q2s,q2s,e,q3D,e,q2A,(layer 14 [(12,q2M),(1024,q1v),(2048,q3V)]),e,(u 6 21 qf),q2i]
def t65 : Plan := .split [q1V,qJ,qN,qJ,qE,q1V,q1e,q1v,e,qd,e,q2w,e,q3W,e,e,e,e,e,q10,q10]
def t64 : Plan := .split [q18,qE,qJ,q1e,qN,qJ,qN,q1V,t65,q10,qJ,qJ,q10,q1e,qd,q10,q10,q1e,qL,q10,qJ,(layer 8 [(130,q1V),(4,q1v)]),qJ,e,(layer 7 [(6,q1Z),(1,qf)]),e,qJ,(layer 14 [(65,q1V),(24,q3W),(512,qJ)]),qJ,e,q10,q1e]
def t68 : Plan := .split [q18,qE,q1l,qN,e,qN,q1V,(layer 15 [(10,qN),(16384,q3J),(1,q2w)]),e,e,q10,(u 9 431 qd),(u 5 16 q1E),qd,e,q10,(layer 5 [(4,q1l),(10,q1Z)]),e,e,e,e,q7,e,e,qH,(layer 9 [(260,q1V),(2,qE)]),e,e,(layer 16 [(480,q10),(16384,q1E),(2,q1l)])]
def t70 : Plan := .split [qN,q1W,q18,q1W,qE,q1W,qS,q1W,q3W,q9,q1W,qO,q1W,qd,q1W,q2v,q1W,e,q2,q3W,q1W,e,e,e,q1W,q1W,q3d,e,e,q2,e,q1W,q1W,q2]
def t69 : Plan := .split [t70,e,q2,q2,qN,q9,qN,q2,q1p,q1f,q2,q2,q1C,e,qd,q3f,qR,e,qm,q3f]
def s1 := mv rb 1536
def s2 := mv s1 2080
def s3 := mv s1 3104
def s5 := mv s1 2096
def s8 := mv s1 3120
def s9 := mv s1 2112
def s17 := mv s1 3136
def s19 := mv s1 2368
def s20 := mv s1 2128
def s24 := mv s1 3152
def s25 := mv s1 2384
def s28 := mv s1 3361
def s29 := mv s1 2097
def s30 := mv s1 2113
def s31 := mv s1 2369
def s33 := mv s1 3393
def s34 := mv s1 2385
def s41 := mv s1 3409
def s44 := mv s1 3122
def s52 := mv s1 3138
def s54 := mv s1 3394
def s56 := mv s1 3154
def s60 := mv s1 3410
def s61 := mv s1 3139
def s64 := mv s1 3155
def s68 := mv s1 3156
def s69 := mv s1 3412
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h28 : Safe ct 10 s28 := viaPlan t28
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h41 : Safe ct 10 s41 := viaPlan t41
set_option maxHeartbeats 1200000 in
theorem h44 : Safe ct 10 s44 := viaPlan t44
set_option maxHeartbeats 1200000 in
theorem h52 : Safe ct 10 s52 := viaPlan t52
set_option maxHeartbeats 1200000 in
theorem h54 : Safe ct 10 s54 := viaPlan t54
set_option maxHeartbeats 1200000 in
theorem h56 : Safe ct 10 s56 := viaPlan t56
set_option maxHeartbeats 1200000 in
theorem h60 : Safe ct 10 s60 := viaPlan t60
set_option maxHeartbeats 1200000 in
theorem h61 : Safe ct 10 s61 := viaPlan t61
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h68 : Safe ct 10 s68 := viaPlan t68
set_option maxHeartbeats 1200000 in
theorem h69 : Safe ct 10 s69 := viaPlan t69
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (group [qA] (one h5 (one h8 (one h9 (one h17 (one h19 (one h20 (one h24 (one h25 (group [(.cut 8070573679429316608),q3T] (one h28 (one h29 (one h30 (one h31 (one h33 (group [(.cut 4629771063792812224)] (one h34 (one h41 (one h44 (one h52 (one h54 (one h56 (one h60 (one h61 (one h64 (one h68 (one h69 done)))))))))))))))))))))))))))))
end A.Pivot.R17
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part17 : FrontPlan.Safe ct 11 (rk.getD 17 blank) := R17.h1
end A.Pivot
namespace A.Pivot.R18
open FrontPlan
def t2 : Plan := .split [qp,(layer 7 [(30,q1E),(1,qS)]),q2f,q2V,q2f,(layer 8 [(136,q1E),(80,qC)]),e,qi,q2f,qM,qM,q2f]
def t5 : Plan := .split [qd,q2f,qV,q1I,qC,q1I,qC,e,e,q2l,qC,q1v,e]
def t3 : Plan := .split [q3g,e,q2f,qi,q2V,qM,qM,(u 5 6 q1E),q1i,q1i,(layer 10 [(1,qS),(512,qU)]),t5]
def t6 : Plan := .split [q1q,q1q,q2f,e,qM,qM,qM,(layer 11 [(64,qS),(1024,qU),(1,qA)]),qM,(layer 15 [(16704,qC),(4,q1i),(2,q2f)])]
def t8 : Plan := .split [qp,qp,(u 14 13873 q1E),q1E,q2V,(layer 12 [(3072,qp),(48,q1E)]),qp,q1E,q3g,qp,qp,q1E,e,qp,qN]
def t9 : Plan := .split [(layer 7 [(7,qO),(16,q1E)]),qp,qi,q3g,q2V,qM,q3g,q3g,(u 10 864 q1E),q1E,e,q3g,(u 9 259 q1I),(layer 16 [(51134,q1E),(1,qr)]),q1E,q1E,(u 6 33 q1i),(u 9 10 q1E),q3h,q3g,qN]
def t13 : Plan := .split [q1E,q1E,q1E,q1E,qd,q1E,qO,q1E,q1i,q1E,q2S,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,qC,e,q1E,q1E,q1E,q1E,q1E,q1E,q9,e]
def t11 : Plan := .split [q2f,q1i,(layer 22 [(1475676,q1E),(2689058,qe)]),q1E,q2V,q1E,q3R,q1i,(layer 14 [(455,q1E),(1024,qC)]),q1i,(layer 11 [(1696,qC),(65,q1E)]),t13,q1E]
def t16 : Plan := .split [qd,qe,q2V,q24,q2S,qe,qp,q24,qO,qe,q1E,qe,q1i,q24,q2T,q3h,qe,q2S,e,qe,q24,qe]
def t18 : Plan := .split [q2R,q2S,q2T,q2U,qd,q2T,qO,qU,q2T,q1x,q1E,q1x,q1i,q2T,q2U,q2R,e,q1x,qU,e,e,e,e,qU,e,e,e,qU,e,q2V,q1x,q2W,e,q2Q,e,qF,e,e,e]
def t15 : Plan := .split [q2f,q2T,t16,e,qM,(layer 17 [(82458,q1E),(1,q3g),(9216,q2T)]),q3R,q2T,(layer 14 [(3,qS),(68,qk)]),t18,q2T]
def t21 : Plan := .split [qr,q1E,q1E,q1E,q1E,q1E,qO,q1E,q1E,q1E,q2T,q1E,q1E,q1E,q1E,q1E,q1E,q1j,q1E,q1E]
def t22 : Plan := .split [q1E,q1E,qO,q1E,qO,qd,q1E,q1E,q2S,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,ql,q1E,q1E]
def t20 : Plan := .split [qi,qi,qp,q1E,t21,q1E,q2V,q1E,qM,(u 5 12 q1E),qi,q1E,q1E,(u 4 2 q1E),qi,(layer 13 [(481,q1E),(8,q2T)]),t22,q1E]
def t24 : Plan := .split [q2S,q2S,q2V,q2V,qO,e,q1E,e,q1i,e,q2V,q3h,q2V,q2S,q2V,e,e,e]
def t23 : Plan := .split [(layer 7 [(4,q1E),(96,qC)]),q2V,q2V,q2S,t24,q2V,q2V,q2S,(layer 15 [(8576,q1i),(64,qd),(3,q2S)]),q2V,q2V,q2V,q2S,q2V,e,(layer 11 [(1,q1E),(8,q1i),(512,qC)]),q2V,q2S]
def t26 : Plan := .split [q1E,qO,q2S,qO,q1E,qO,qO,q2V,q1E,q2V,qo,qO]
def t27 : Plan := .split [q1E,q1E,q1E,q1E,q1E,q1E,q2V,q1E,qO,q1E,q1E,q1E,q1E,q1E,q1E,q2V,q1E,q1E]
def t25 : Plan := .split [t26,q2V,qM,q2V,q2V,q1E,t27,q1E,q2V,q1E,qi,q2V,qM,q2V,q2V,qM,q1E,q2V,q2V,q2V,q1E]
def t30 : Plan := .split [q1E,qe,q1i,q1i,q2S,qe,qS,e,qO,qe,qd,qe,e,e,q2S,q1i,qe,q1i,qe,e,e,qe]
def t29 : Plan := .split [qM,q1i,q3g,q3R,q3R,q1i,t30,q3R,q3R,q1i]
def t35 : Plan := .split [e,q1E,q1v,q1E,q1E,q1E,q1E,q1E,e,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,e,q3h,q1E,q1E,q1E,qN]
def t38 : Plan := .split [e,q3i,qd,q1E,q1v,q3i,e,q3i,q3i,q3i]
def t34 : Plan := .split [q3g,(layer 17 [(4230,q1E),(3073,q1v),(16,q2R)]),t35,q3g,q2W,q3g,q3T,q3T,q3T,q2W,q2W,t38,qA,q3g,q3T]
def t40 : Plan := .split [q1E,q1E,q1E,q2t,q1E,qO,q1E,q1E,q1E,q1E,q1E,qS,q1E,q1E,q1E,q1E,q1E,q1E,q1E,e,q1E,e,q3h,q1E,q1E,q1E,qN]
def t42 : Plan := .split [q1E,q1E,q1E,q1v,q1E,q1E,q1E,q1E,q1E,q3i,q1E,q1E,e,q1E,q1E]
def t43 : Plan := .split [q2S,q2R,q3g,q1v,e,q3h,q3h,q1E,q1E,q3i,e,e,q2W,e]
def t39 : Plan := .split [q3g,(layer 19 [(17416,q1E),(12432,qe),(64,q2S)]),q3g,t40,q1E,q3g,q2V,q3g,qk,(layer 6 [(3,q1v),(16,q1E)]),q3g,q3g,t42,q1E,q3g,t43,q3g,e,(layer 8 [(1,q1q),(16,q1E)]),q1E,q3h,q1E,(layer 13 [(532,q1E),(40,qd),(128,q3i)]),qN]
def s1 := mv rb 529
def s2 := mv s1 3344
def s3 := mv s1 3376
def s6 := mv s1 3392
def s8 := mv s1 3105
def s9 := mv s1 3121
def s11 := mv s1 3377
def s15 := mv s1 3393
def s20 := mv s1 3122
def s23 := mv s1 3138
def s25 := mv s1 3139
def s29 := mv s1 3395
def s34 := mv s1 529
def s39 := mv s1 1553
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h39 : Safe ct 10 s39 := viaPlan t39
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h6 (one h8 (one h9 (one h11 (group [(.cut 5764695487991050240)] (one h15 (one h20 (one h23 (one h25 (one h29 (group [qq] (one h34 (one h39 done)))))))))))))))
end A.Pivot.R18
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part18 : FrontPlan.Safe ct 11 (rk.getD 18 blank) := R18.h1
end A.Pivot
namespace A.Pivot.R19
open FrontPlan
def t2 : Plan := .split [qn,qp,(layer 7 [(8,qv),(1,qS),(20,qf)]),qn,q1q,qK,q4,qu,qn,qn,qv,qM,qn]
def t3 : Plan := .split [q2t,qN,e,qn,qi,qM,qM,qK,q6,qM,(layer 12 [(1,qS),(576,q8),(2048,qU)]),(layer 13 [(2,qn),(1104,q8),(1,qd)])]
def t9 : Plan := .split [q1E,e,q1i,e,q2S,e,q2T,e,e,e,e,e,e,e]
def t8 : Plan := .split [qq,qp,t9,e,qi,qi,qi,q2V,(layer 12 [(896,qj),(16,q1E),(64,q1i)]),(layer 6 [(24,qC),(4,qS)]),qi,q2r,(layer 13 [(7000,qC),(4,q1i)]),(layer 9 [(256,qU),(32,qS),(64,qC)]),qM,qM,(layer 12 [(260,q2S),(2,q1E),(544,qC)])]
def t14 : Plan := .split [qA,q2S,q2V,q2V,q2f,q2T,q1E,q2T,q1i,q1x,q2V,e,q2S,q2S,q2V,q2f,qU,q1x]
def t13 : Plan := .split [qK,q2V,t14,q2V,q2V,q2V,qM,q2V,qK,q2V,q2S,q2S,q2V,(layer 12 [(2304,qC),(4,q1i),(32,q2S)]),qi,q2V]
def t15 : Plan := .split [(u 7 7 qO),q2t,qr,qS,e,e,(layer 9 [(262,q1I),(64,qS)]),q1E,(layer 8 [(16,q1E),(1,qO),(136,q1I)]),q1I,q1I,e,(layer 10 [(2,q14),(548,q1P),(128,qS)]),e,(layer 15 [(3,qS),(16,q1E)]),e]
def t17 : Plan := .split [qC,q1I,qC,qd,qO,qf,qO,qC,qe,qC,e,qC,qC,q1E,q8,q1E,qC,qC,qC,qd,e,qC,e]
def t16 : Plan := .split [qn,q9,(layer 18 [(52233,q1E),(209092,qO)]),q1E,(layer 12 [(42,qO),(3200,qe),(1,q1j)]),e,(layer 12 [(40,qO),(2,qV)]),e,(layer 6 [(5,qO),(40,qC)]),qC,(u 5 26 qC),qC,q1o,t17,qC]
def t18 : Plan := .split [qK,qF,(layer 19 [(467140,qO),(1032,qk),(34816,qC)]),e,(layer 12 [(2688,qe),(42,qO)]),e,qS,e,(layer 6 [(5,qO),(40,qC)]),e,(layer 5 [(1,qd),(8,q19)]),qU,e]
def t21 : Plan := .split [q2r,q2r,q2V,q2S,qd,(layer 11 [(21,qO),(64,q1I)]),e,e,(layer 10 [(898,qC),(21,qO),(64,qd)]),e,q2r,e,e,e,e,e,e]
def t29 : Plan := .split [q1I,qO,q1I,qO,q1E,qe,q1I,qV,q1I,q1I,q1E,e,e,e,e,q1I]
def t28 : Plan := .split [qN,q2f,qp,t29,q1q,q1p,q3g,(layer 10 [(24,q1E),(2,q1v)]),(u 9 10 q1v),(layer 10 [(1,q3B),(32,q10)]),e,e,q1E,e,(u 4 1 qe),e,(layer 5 [(8,q1E),(1,q1I)]),e]
def s1 := mv rb 1553
def s2 := mv s1 2336
def s3 := mv s1 2368
def s8 := mv s1 2097
def s13 := mv s1 2129
def s15 := mv s1 3138
def s16 := mv s1 3394
def s18 := mv s1 3410
def s21 := mv s1 3155
def s28 := mv s1 1570
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h28 : Safe ct 10 s28 := viaPlan t28
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (group [qK,(.cut 8070573679429316608)] (one h8 (group [(.cut 3459028397416574976)] (one h13 (group [qp] (one h15 (one h16 (group [q1q] (one h18 (group [qi] (one h21 (group [qM,qM,q3T] (one h28 done)))))))))))))))
end A.Pivot.R19
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part19 : FrontPlan.Safe ct 11 (rk.getD 19 blank) := R19.h1
end A.Pivot
namespace A.Pivot.R20
open FrontPlan
def t3 : Plan := .split [(layer 16 [(24972,q1S),(33826,q1b),(16,qE)]),q3j,(u 7 87 q1S),(u 7 3 q18),(u 8 132 q1S),e]
def t4 : Plan := .split [(layer 13 [(328,q1S),(48,q1L)]),q1L,qo,q2X,q1L,q15,q1H,q1L,q1L,(u 6 40 q1S),q1S,q1L,(u 9 384 q1L),q1L,q1S,e,q1S,e,e,(layer 2 [(1,q1Z),(2,q1b)]),q1L]
def t6 : Plan := .split [q1S,q13,q1S,q1S,q13,qO,q1S,q1S,qE,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,e,e,q1S,q1S,q1S,q1S,e,e]
def t5 : Plan := .split [q3k,q1S,q2X,q3l,q3j,q1S,q2Y,q3l,(layer 14 [(455,q1S),(8192,q1L),(1024,q3l)]),e,(u 5 5 q1S),(u 6 11 q1S),t6,q1S]
def t7 : Plan := .split [qB,q2X,q3j,q15,(layer 15 [(10273,q1S),(16,qO),(17408,q8)]),q1S,q1L,q3j,q3j,q1L,q1S,q3j,q3j,q1S,e,q3j]
def t10 : Plan := .split [q1V,qE,q1L,qg,q1Z,qg,qO,q25,q2X,e,q13,q25,q2Y,e,qg,q1V,qg,q1L,qg,q1L,q1L,qg,q1L,e,e,e,e,e,e,q18,q1L,q1L,qg,q1L,q1L,e,e,e,e]
def t11 : Plan := .split [qE,q25,qE,q1Z,qg,q1Z,q25,e,q1S,e,e,q25,e,q25,qg,q1L,q1L,q1L,q1L,e,e]
def t8 : Plan := .split [q3k,e,q2X,e,q1H,(layer 18 [(147850,q1S),(33,q1L)]),q2Y,(u 3 4 q25),(layer 7 [(16,q1S),(1,qB),(6,q1L)]),(layer 14 [(3,q1J),(68,q1L)]),t10,t11]
def t12 : Plan := .split [qo,(layer 14 [(15911,q1S),(16,qE)]),q1S,qo,q1H,qo,e,q1S,q1S,e,(layer 11 [(32,q1b),(1,qO),(514,q1S)]),qo]
def t13 : Plan := .split [q1L,q3j,e,e]
def t14 : Plan := .split [qB,(layer 11 [(4,q1S),(144,q3l),(1,q18)]),q3j,qo,e,q3j,q3j,q3j,q3j,e,q3j]
def t15 : Plan := .split [q1L,q1H,e]
def t16 : Plan := .split [(layer 9 [(262,q15),(200,q3j)]),q15,q15,(layer 17 [(110727,q1S),(64,qO),(16,q18)]),q1S,qo,(layer 5 [(12,q3j),(3,q1S),(16,q2X)]),q15,q2X,q15,q1H,q3j,q3j,q1S,e,q3j,q3j,q15]
def t17 : Plan := .split [q1L,q2Y,q2Y,q3P,q3k,q2Y,q2X,q3P,q2Y,q3P]
def t20 : Plan := .split [q1S,q1S,e,q1S,e,q1S,q1V,q1S,e,q1S,q13,q1S,q1S,q1S,q1S,q1S,q1S,e,e,q1S,q1S,q13]
def t19 : Plan := .split [(u 10 81 q1S),q1L,t20,q1L,(layer 13 [(2057,q1V),(512,q1S),(4096,qE)]),q1L,q32,(u 3 2 q1V),e,(u 3 2 q1S),q3J,(layer 10 [(866,q3P),(16,q1v)]),qq,q1L]
def t22 : Plan := .split [q13,q1S,q13,qO,q13,q2X,q13,q2X,q13,qE,q13,q1J,q13,q13,q13,q1b,q1S,q1b,q1S,q1S,e,q1S,e,e,q13,q13,q1S]
def t23 : Plan := .split [qE,q1V,q1L,q1v,e,e,e,q1S,q1S,q3P,e,e,e,q1L,q1L]
def t21 : Plan := .split [qn,q1L,q1L,t22,q1S,q1L,q18,q1L,q1L,q1L,(layer 5 [(10,q1S),(4,q1V)]),q1L,q1L,(layer 16 [(56670,q1S),(128,q1V),(512,q3P)]),q1S,q1L,t23,q1L,q1S,e,e,e,q1S,(layer 13 [(6274,q3P),(516,q1S)])]
def t25 : Plan := .split [qO,e,e,e,q2S,e,e,q1v,e,e,e,e,e,e,e,e,e,e,q1Z]
def t24 : Plan := .split [q2f,q3k,q3k,e,e,q3m,e,q3m,e,qq,e,t25]
def t26 : Plan := .split [qn,q3k,q2r,q3k,q2t,q3m,e,e,e,e,e,e,(layer 11 [(240,q1v),(1024,qO)]),e]
def s1 := mv rb 546
def s3 := mv s1 3361
def s4 := mv s1 3121
def s5 := mv s1 3377
def s7 := mv s1 3137
def s8 := mv s1 3393
def s12 := mv s1 3122
def s13 := mv s1 3378
def s14 := mv s1 3138
def s15 := mv s1 3394
def s16 := mv s1 3139
def s17 := mv s1 3395
def s19 := mv s1 529
def s21 := mv s1 1553
def s24 := mv s1 546
def s26 := mv s1 1570
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [(.cut 8070573679429316608)] (one h3 (one h4 (one h5 (one h7 (one h8 (one h12 (one h13 (one h14 (one h15 (one h16 (one h17 (one h19 (one h21 (one h24 (one h26 done))))))))))))))))
end A.Pivot.R20
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part20 : FrontPlan.Safe ct 11 (rk.getD 20 blank) := R20.h1
end A.Pivot
namespace A.Pivot.R21
open FrontPlan
def t3 : Plan := .split [q2b,q2b,q26,q3,q1Q,q1Q,q2l,e,q26,e,q2l,e,q3,q1Q,e,qY,qY]
def t2 : Plan := .split [q1Q,q17,q1Q,q1Q,q1Q,t3,q1Q,e,q13,q1Q,(layer 12 [(28,q3),(2,q17)]),e,(layer 19 [(5,q3),(131072,q1i)]),e,q2b,e,q1Q,q1Q,e,(layer 18 [(100360,qC),(288,q8)]),(layer 3 [(1,qh),(6,q8)]),e,q1Q,qN,e,q1Q,(.cut 5787213827046133840),(layer 8 [(28,qC),(1,q2l)]),q3n]
def t5 : Plan := .split [q2l,q2m,q2l,q2m,q2l,q2l,q2m,q27,e,q2l,q3o,e,q2l,q2m,q2l,qo,q2x]
def t10 : Plan := .split [q2E,q2E,q3,q3q,q3q,e,q3,e,q3q,e,e,e,q3q,e,e,e]
def t11 : Plan := .split [q2E,q2E,q3,q26,q28,q3,e,q3,q3r,q1I,e,q28,qY]
def t12 : Plan := .split [q2l,e,q27,e,e,qf,q3r,e,q3r,q3s,e,e,e,q26,e,e,q13]
def t13 : Plan := .split [q2l,qC,e,q26,q26,qf,e,qf,qf,q3r,e,q3r,q3s,e,q26,e,e,q39]
def t4 : Plan := .split [t5,q1g,q2m,q1g,q17,q27,(layer 15 [(6517,q2l),(8,q3)]),q1g,q2E,q1g,q17,q27,e,(u 5 5 q1Q),q3p,t10,t11,t12,t13,(layer 6 [(4,q3),(10,q1I)]),(layer 15 [(10906,q3s),(1,q2l),(4,q27)]),q1g,q27,qz,(layer 5 [(10,q2Z),(1,qh)])]
def t16 : Plan := .split [q17,q1I,q1Q,q1I,q2m,q2m,q2l,q2l,q2l,q2l,q2C,q3p,q26,q1I,q1I,e,e,q1I,q2l,q2l,q2l,q3p,q1I,qn,q1I]
def t20 : Plan := .split [q2l,e,q8,q26,q28,q1I,q8,q1I,q2l,e,qC,q8,e,e]
def t22 : Plan := .split [q2l,q3o,q8,qh,q1I,q8,q1I,qC,q17,q8,e,q3o,e,q3o,e,e,q3u,q3u,q3o,q3o,e,e,e,e,e]
def t15 : Plan := .split [q1Q,q2l,t16,q2m,q2m,q2l,q2E,q2l,q17,q17,e,(layer 11 [(1488,q1I),(1,q2l)]),q2l,(layer 14 [(1408,q3),(6144,qC),(6,q17)]),q17,q2m,q2l,q2l,q2l,(u 1 1 q3o),q2l,e,t20,q2l,q2m,q2l,(layer 12 [(2190,qO),(48,q1I),(64,qK)]),(layer 8 [(216,q1I),(1,q26)]),q2m,q3t,t22,(.cut 3472328296227680304)]
def t23 : Plan := .split [q1Q,(layer 9 [(149,q2l),(8,q3r)]),q2E,q26,e,e,qA,q36]
def t25 : Plan := .split [q3,q3,q3,q1Q,q2m,q3r,q2l,q2l,q26,q2C,e,q29,q3r,q3r,e,e,q2l,e,e,q13]
def t28 : Plan := .split [q2l,e,q8,q29,q28,q1b,e,e,q8,q1b,qC,e,e,e,e,e]
def t29 : Plan := .split [q3v,e,qh,e,e,e,e,e,e,e,e,e,q3A,e,e,e,e,e,e,e,q2l,e,e,e,q2w,e]
def t30 : Plan := .split [q2l,e,q8,qh,q1b,q8,q1g,q1b,q2l,e,qC,e,q2C,e,(layer 15 [(160,q3u),(8196,q3v)]),e,e,q3w,e,e,e,e,e,e,e,q2i]
def t31 : Plan := .split [q2l,qC,q1E,qC,qC,e,q2l,e,q2l,q1E,q1E,q1E,e,q2l,q2l,qC,q1i,q1E,e,q1E]
def t24 : Plan := .split [q1Q,q2l,t25,(u 6 18 q2l),q2m,q2l,q17,q2l,q2E,q2l,(layer 11 [(32,q2l),(4,qh),(130,q26)]),e,q1g,e,(layer 12 [(1,q2l),(258,q3)]),e,q2l,(layer 9 [(129,q2l),(10,q8)]),e,t28,q2l,(layer 5 [(1,q2l),(10,q8)]),(layer 12 [(3444,q2l),(130,q2C),(8,qh)]),q2l,e,e,t29,t30,t31,q2l]
def t33 : Plan := .split [q2b,q3,q2C,q2E,q3r,q3r,e,q2E,e,q2C,q2E,q2C,e,q3x,e,q18,q3]
def t34 : Plan := .split [q2b,q2b,q1Q,q3,q2C,q2C,q1Q,q2E,q2l,q3r,q26,q3r,q2l,e,q3,q3,q2E,q2E,q3r,q3r,q2E,e,q2C,q2E,q2C,e,e,e,q18,q3]
def t36 : Plan := .split [q2l,q8,e,qC,qC,q8,qC,qC,e,qC,e,q8,e,q3r,q3r,qC,qC,e,qC,qC,qC]
def t39 : Plan := .split [q2C,q3y,q8,qh,q3y,q8,e,q2C,e,qC,e,q8,e,e,q3y,e,q2a,e,e,e,e,e,e,q3y,e]
def t41 : Plan := .split [q2l,qC,qC,qC,qC,qC,q1E,qC,e,qC,e,qC,e,qC,qC,e]
def t32 : Plan := .split [q1Q,q2C,t33,q2E,t34,q2E,q2E,q2C,q17,q2E,q2E,q2C,(u 2 2 q2N),q2E,q2E,(layer 12 [(16,qC),(2112,q3),(1,q2C)]),(u 5 19 qC),q2C,q2E,q2C,q2E,q2C,t36,(layer 9 [(9,q2C),(22,q8)]),e,e,q2E,q2C,q1t,q1t,q3x,t39,q3z,t41,(.cut 4042322160)]
def t43 : Plan := .split [q1Q,q17,q17,q26,q17,q26,q17,q26,(layer 12 [(1749,q2l),(32,q29)]),q17,(layer 14 [(164,q3),(3,q1Q),(2064,q28)]),q26,q17,q26]
def t57 : Plan := .split [qh,q8,q2E,q2b,q2E,q2b,q2C,q8,q1Q,q2b,q2l,q8,q26,qC,q2l,q8,q3,q3,q3,q3,q3,e,qC,e,q29,qC,q3r,q8,qC,e,q8,q8,q2b,q8,qW,q8,e,e,q1i,qC,e]
def t58 : Plan := .split [qh,q2E,e,q2E,q2C,q1Q,e,e,e,q29,q28,q29,qC,q29,q8,e,e,e,e,e,e,e,e,e,e,e,e]
def t60 : Plan := .split [q2l,q8,q2E,q2l,q2l,q8,q1Q,q2l,q2l,q8,q1g,q8,q2l,q8,q2l,q2l,q29,e,q2l,q2l,q8,q0,q8]
def t61 : Plan := .split [q2a,q2C,qY,qh,qh,qh,q2Z,q28,q17,q29,q2l,q28,q26,q29,q2l,q28,qh,q2a,qh,q28,qh,e,qY,qh,qY,qh,e,e,e,e,e,e,e,e,e,q1Q,q28,qY,qh,qY,qY,qF,e,e,e,e]
def t56 : Plan := .split [t57,t58,q17,q29,q2m,e,q17,q29,t60,e,(u 6 7 q1Q),t61,q29]
def t65 : Plan := .split [q2m,q2m,q2l,q2l,q3,q3r,q27,q3r,q2C,e,q29,e,e,e,e,e,qn,e]
def t66 : Plan := .split [q2l,e,q8,q29,q28,e,q2l,e,qC,q8,q26,e,e,e]
def t63 : Plan := .split [q2m,q2l,e,q2m,q1Q,q2l,t65,q2m,q2E,q2l,(layer 12 [(4,q3),(256,q29),(64,qh)]),q2m,e,q2l,e,q17,t66,q2m,q2l,qA,(layer 10 [(21,q2l),(2,q40)])]
def t70 : Plan := .split [q2l,q2l,q2C,q2C,q1Q,q2E,q2b,q3r,q26,q3r,q2l,q2l,q2E,q2E,q2l,e,e,q18,q1t]
def t68 : Plan := .split [q2E,q2l,q17,q2E,q1Q,q2l,t70,q2E,q2E,q2l,q2E,q2E,q2E,q2l,q2E,q2l,qA,q1t]
def t78 : Plan := .split [q2C,q2C,q1Q,q2E,q2b,q29,q27,q28,q2l,q2l,q26,q28,q2E,q2E,q2E,q29,q28,q18,q2d]
def t76 : Plan := .split [q2E,q2l,(layer 10 [(34,q26),(64,q2E),(16,q2l)]),q2E,q1Q,q2l,t78,q2E,q2E,q2l,q17,q2l,q2E,q2E,q2E,q2E,q2l,q0,(u 6 17 q2l)]
def t84 : Plan := .split [e,e,q2Z,q28,q8,qW,e,q8,q13,qG,qC,q1I,q8,q41,e]
def t83 : Plan := .split [q1Q,(layer 8 [(1,q13),(34,q1I)]),q3,q3,q2m,q2x,q17,q36,q1g,e,q2E,(u 7 68 q1I),q3,q3,qS,e,t84,q36]
def t86 : Plan := .split [q3u,q3v,q3A,q3v,q3v,q2a,q3v,e,q1Q,q1Q,q1Q,q1Q,e,e,q3v,e,e,e,e,q3v,q2Z,q3W,q1E,e,q1S]
def t91 : Plan := .split [q1Q,q26,q1Q,q26,q26,q2l,q2l,q26,q2l,q1Q,q0,q3]
def t85 : Plan := .split [t86,q1Q,q3t,q1Q,e,q3x,q1Q,q3A,e,q3t,q3x,q3A,q3x,t91,q1Q,q3T,(layer 11 [(1048,q3A),(33,q3w),(128,q3v)])]
def t95 : Plan := .split [q2l,q2C,q2l,q8,q1g,q2l,q8,q2l,q2l,q8,e,q2l,q2l,q1Q,q2l,q1Q,q2l,e,q2l,q2l,q2l,q1Q,qN,q8]
def t97 : Plan := .split [q2Z,q1Q,q3t,q3w,q3u,q3w,q3A,e,q3w,q2a,q3w,q3w,q1Q,e,e,e,e,q3w,q3C]
def t98 : Plan := .split [q2C,q2a,q1Q,e,e,q3w,e,q3u,e,q3A,e,e,e,e,qY,qY]
def t99 : Plan := .split [q2l,q8,e,qh,e,qh,q3u,e,e,e,e,qf,q3y,e,q17,e,e,e,e,e,qd]
def t100 : Plan := .split [q2l,q8,q42,qh,q42,qh,q2a,e,e,q42,q3y,qf,q3y,e,q42,e,e,q1Z]
def t92 : Plan := .split [q3,q1Q,q1Q,q2m,q1Q,q1Q,t95,q1Q,q2E,q1Q,q1Q,t97,q1Q,q1Q,q3A,q1Q,q1Q,q1Q,t98,q1Q,e,e,t99,(layer 18 [(70676,q3y),(40,qh),(1,q2l)]),e,t100,qN,(layer 7 [(6,qh),(1,q27)])]
def t102 : Plan := .split [q17,q1E,q1E,q1E,q2l,q1E,q43,q1E,q1E,q1E,q1E,q1E,e,q1E,e,e,q1E,q1E,q1E,q1E,q1Q]
def t103 : Plan := .split [q2l,e,q1i,e,q1E,q1E,q2l,e,e,e]
def t105 : Plan := .split [q2l,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1i,q1E,q1E,q1E,qC,q1E]
def t106 : Plan := .split [q1E,q1E,q1E,e,e,q1E,q3u,q1E,e,q17,q1E,q1Q,q3V,q1E]
def t107 : Plan := .split [q1E,q1E,q1E,q1E,q2l,q1E,q43,q1E,q1E,q3u,q1E,q1E,q1E,q1E,e,q1E,e,q1E,e,qh,qd,q1E]
def t101 : Plan := .split [q2m,q2m,q2m,t102,q17,(layer 15 [(19478,q1E),(4097,q2l),(8192,qd)]),q3z,t103,q3z,(layer 5 [(8,q0),(16,q3),(4,q2l)]),qA,t105,t106,t107]
def t110 : Plan := .split [e,q1S,q2l,q1S,q1S,q2C,q1S,q1S,q1S,e,q1S,e,e,q1S,q13]
def t111 : Plan := .split [e,e,q1S,q1S,q2l,e,q2X,e,e,e,e]
def t112 : Plan := .split [q1S,q1S,q3n,q1S,q3n,q1S,q1S,q1S,e,e,q2X,q1S,q3J,q1S]
def t114 : Plan := .split [q2l,q2l,q2l,e,e,e,e,q2X,q2X,q2X,e,e]
def t109 : Plan := .split [t110,q2X,(layer 9 [(357,q1S),(8,q2l)]),qD,q2X,q3n,t111,(.cut 4042322160),q2X,qq,(layer 9 [(195,q1S),(264,q2X),(16,q2C)]),t112,q3n,t114,q2X]
def s1 := mv rb 563
def s2 := mv s1 3088
def s4 := mv s1 3344
def s15 := mv s1 3104
def s23 := mv s1 3360
def s24 := mv s1 3120
def s32 := mv s1 3136
def s43 := mv s1 3392
def s56 := mv s1 3393
def s63 := mv s1 3122
def s68 := mv s1 3138
def s76 := mv s1 3139
def s83 := mv s1 1536
def s85 := mv s1 529
def s92 := mv s1 1553
def s101 := mv s1 546
def s109 := mv s1 563
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h32 : Safe ct 10 s32 := viaPlan t32
set_option maxHeartbeats 1200000 in
theorem h43 : Safe ct 10 s43 := viaPlan t43
set_option maxHeartbeats 1200000 in
theorem h56 : Safe ct 10 s56 := viaPlan t56
set_option maxHeartbeats 1200000 in
theorem h63 : Safe ct 10 s63 := viaPlan t63
set_option maxHeartbeats 1200000 in
theorem h68 : Safe ct 10 s68 := viaPlan t68
set_option maxHeartbeats 1200000 in
theorem h76 : Safe ct 10 s76 := viaPlan t76
set_option maxHeartbeats 1200000 in
theorem h83 : Safe ct 10 s83 := viaPlan t83
set_option maxHeartbeats 1200000 in
theorem h85 : Safe ct 10 s85 := viaPlan t85
set_option maxHeartbeats 1200000 in
theorem h92 : Safe ct 10 s92 := viaPlan t92
set_option maxHeartbeats 1200000 in
theorem h101 : Safe ct 10 s101 := viaPlan t101
set_option maxHeartbeats 1200000 in
theorem h109 : Safe ct 10 s109 := viaPlan t109
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h15 (one h23 (one h24 (one h32 (one h43 (group [(.cut 8070573679429316608),(.cut 4665800408420073664),(.cut 4665800408420073664),(.cut 4629771063792812224)] (one h56 (one h63 (one h68 (group [(.cut 4629771063792812224)] (one h76 (group [qq] (one h83 (one h85 (one h92 (one h101 (group [(.cut 4629771063792812224)] (one h109 done))))))))))))))))))))
end A.Pivot.R21
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part21 : FrontPlan.Safe ct 11 (rk.getD 21 blank) := R21.h1
end A.Pivot
namespace A.Pivot.R22
open FrontPlan
def t3 : Plan := .split [qN,qN,qE,q7,q9,q9,qO,qk,qd,qd,q0,qJ,qN,q9,q9,qd,qI,qI]
def t2 : Plan := .split [qN,q3,qN,qN,qA,qd,qN,qN,t3,qN,qN,qN,qN,qd,qN,e,qd,q2s,q2s,q7,q2,q2s,qc,qd,qJ,qN,qN,q1Q,e,q3g,qd,q1L]
def t4 : Plan := .split [q3,q3,q3,qD,q36,qC,e,q1t,(layer 15 [(3,qW),(12416,q2Z),(512,qC)]),e,q13,e,q13,(u 10 30 q3),qd,e,qW,e,q1Q,e,q3,e,e,e,e,e,e,q3,qC,(u 3 3 q8),e,e,q1E,qC,q1S]
def t6 : Plan := .split [qO,qn,qO,q4,qO,qO,e,q14,q4,ql,q16,q16,ql,qv,qQ,qo,q2t,qO]
def t8 : Plan := .split [qO,qO,qn,qO,qO,qO,qd,qO,qO,qO,qE,qO,qK,qO,qn,qO,qO,q4,qO,qO,qO,qO,e,q1I,qC,qO,q16,q16,qO,q1I,qC,qO,qO,qO]
def t10 : Plan := .split [qE,qE,q18,qE,q18,qE,qE,qE,qS,qE,qE,qE,qd,qE,qE,qE,qE,q18,qE,qE,qE,qE,qE,qE,qE,q19,q3B,e,q3B,qE,qE,qE,qE]
def t12 : Plan := .split [q18,q18,q1W,q1W,q1W,q1W,q1W,q9,q1W,e,e,e,q1W,q19,e,q1U,e]
def t13 : Plan := .split [q18,q18,q1W,q13,qG,q13,q1W,q9,qb,q1I,e,qG,e]
def t14 : Plan := .split [qO,q13,q13,q13,qf,qb,e,qb,e,q39,e,e,e,q1I,q13,e,e]
def t15 : Plan := .split [qE,qE,q39,q13,qV,qf,qf,q1W,q39,q1W,qf,e,q39,e,qV,e,qC,q39]
def t5 : Plan := .split [q1Q,qN,qz,t6,qz,t8,qz,qA,q13,(layer 16 [(514,q13),(37,qd),(72,qE)]),q13,t10,qz,qS,q13,q3,q3,q3B,t12,t13,e,q3B,ql,q3c,q3,t14,t15,e,(layer 14 [(160,q1W),(2062,q13),(512,q39)]),qz,q13]
def t18 : Plan := .split [qO,qC,q2x,q1I,q2l,q44,qC,qC,qC,q1I,q13,e,q3o,q1g,e,q2l,e,q44,qC,e,q1E,qC]
def t19 : Plan := .split [qO,qO,q8,qD,qC,q1I,q2l,qC,q26,qC,q8,q8,qC,q1I,q2x,q1I,q2l,qC,q44,qC,qC,qC,q1I,q13,q1I,q1I,qC,q2l,q1I,qC,qC]
def t20 : Plan := .split [qE,qE,q8,e,e,q3,q2d,q3,q2C,q2C,q2Z,q3L,q8,qC,q1I,q8,e,e,q2d,q2d,q2C,q2C,q3L,q13,q30,q1g,e,q3p,q27,e]
def t21 : Plan := .split [q3,q2d,q3,q3,e,q8,q1W,e,q2Z,q3q,q8,q41,e]
def t17 : Plan := .split [q1Q,q1Q,(layer 8 [(1,q13),(34,q1I)]),t18,e,t19,q1I,q36,(layer 5 [(20,q2l),(8,q2C)]),t20,(layer 5 [(3,q3),(4,q2Z),(16,q27)]),(layer 4 [(4,qC),(2,q2x)]),e,e,q3,q3,q3,q1I,t21,(u 3 3 q3),e,q3p,q1I,q27,e,q3,q3,e,(layer 8 [(42,qf),(129,qC)]),q1I,e,(layer 8 [(68,q1I),(2,q36),(1,qd)])]
def t23 : Plan := .split [qo,qn,qO,qO,qd,q1I,qd,q1I,qn,qn,qE,q3B,qV,q1I,q9,q9,qu,qu,qO,qO,qO,q1I,q1I,q9,qn,q3B,q1I]
def t24 : Plan := .split [qO,qr,qO,qn,qO,qn,qO,qE,q0,qO,q1k,qO,qO,e,e,q2e,e,e,qO,qO,q2l,q1v,q2i]
def t27 : Plan := .split [q3B,q1I,q1I,qO,qO,qO,q1I,q1I,q16,e,qd,q1I,q1I,e,q1I,e,q1I,q1I,q1I,qd]
def t28 : Plan := .split [qO,e,qO,qV,qG,q1I,qO,e,qO,q1I,q8,q8,e,e]
def t29 : Plan := .split [qO,qO,qO,qd,qO,q2f,qO,qV,qO,q1I,qC,qO,q1I,qC,qO,e,e,qO,qO,q1v,e]
def t31 : Plan := .split [q1v,q1v,qd,q1v,q1v,q3A,e,e,q1v,e,e,q1v,qd,q1v,q3Q,q1v,q1v,q1v,q1v,q1v,q3A,q1v,e,e,q1v,qO,e,q1v,q1v]
def t32 : Plan := .split [qO,e,qO,qd,q1I,qO,q36,q1I,q8,q8,e,q16,e,e,e,q1v,q1v,e,e,e,e,e,e,qd,e,e,qd]
def t22 : Plan := .split [q17,qA,q36,qN,qO,t23,(layer 13 [(3284,q1I),(4609,qO)]),t24,qO,q10,qO,qK,(layer 7 [(84,q1I),(8,q16),(1,q36)]),qo,qO,q5,qO,qO,qO,e,t27,e,(layer 6 [(56,q1I),(1,q2j)]),(layer 18 [(200804,q1I),(18434,qV),(1,qK)]),(layer 5 [(12,qO),(1,qE)]),e,(layer 20 [(655360,qd),(272,q1I),(1536,q8)]),t28,e,qA,qO,t29,q2m,(layer 13 [(1986,q1I),(2080,qC),(8,q26)]),t31,t32,q3k]
def t36 : Plan := .split [q3,q1I,q13,q1I,q2x,q1I,qC,qh,q1I,q26,q1I,q2d,q1I,q1I,q2Z,q2Z,e,q1I,q2l,q2l,q1I,q2Z,q1I]
def t37 : Plan := .split [q3,q1I,qV,qV,qf,qC,q2C,q1I,qf,q26,q1I,qf,q1I,qV,q26,q26,q1I]
def t38 : Plan := .split [q3p,q1I,q1I,q1I,q1I,q2l,qC,e,q1I,q1I,q17,q1I,q1I,e,q1I,q1I,q1I,q1I,q1I,q1I]
def t34 : Plan := .split [q17,q17,q36,qD,t36,q1I,(layer 15 [(14,q3),(8704,qC),(272,q2l)]),q1t,t37,q1I,e,e,(layer 15 [(32336,q1I),(5,qO)]),q1I,e,(layer 12 [(290,q3),(1536,qC),(1,qE)]),(layer 8 [(236,q1I),(16,q16)]),q1I,q2m,q2l,q2x,qC,(layer 10 [(5,q2x),(64,q17),(162,qC)]),qC,qC,(u 4 6 qf),t38,q1I,e,q2l,(layer 18 [(233862,q1I),(1,q26),(32,qC)]),q1I,(u 5 5 q2l),(layer 7 [(25,q1I),(34,q8)]),(layer 7 [(69,q8),(42,q1I),(16,qC)]),(layer 6 [(1,qd),(6,qf),(40,q1I)]),q1i,(layer 19 [(271072,q3A),(6144,q3u)]),(layer 10 [(19,q8),(12,q1I)]),(layer 13 [(5786,q1S),(2305,q2X)])]
def t41 : Plan := .split [q2m,q2x,e,e,q1t,qV,e,e,q45,q17,qC,(u 3 7 qC),e]
def t43 : Plan := .split [q13,qd,qE,qo,q13,qO,q13,qd,qE,q13,q13,q13,q13,q1B,q1B,e,e,q4,q9,e,e,q13]
def t44 : Plan := .split [qO,qr,qO,qn,qO,qn,qO,qE,q0,qO,qO,qO,e,q1k,e,q2e,e,e,qO,qO,q2l,q1v,q2i]
def t46 : Plan := .split [qW,q23,q8,q13,qG,q1b,qz,e,q1b,q8,qe,e,q3E,e,e,e]
def t47 : Plan := .split [q3W,e,qd,e,e,q3C,e,e,e,e,e,e,q46,q1Z,q46,qd,q2i,q3Q,e,q3C,e,q47,e,e,e,e,qz,q2i,q3J,e]
def t48 : Plan := .split [q2v,e,q8,qd,q1b,qy,e,q1b,e,q8,qe,e,q1z,e,e,e,e,q2w,q2w,e,e,e,e,e,e,q1Z,qd,e,q1Z]
def t49 : Plan := .split [qO,qe,qe,qe,qe,q1i,qO,qC,e,q1i,q3R,q1i,q1E,e,q1E,q1E,q1E,qC,q1E,e,qz,q1i,qe,e,q1E]
def t42 : Plan := .split [qD,qq,qD,qN,e,t43,e,t44,e,qA,e,q10,e,q0,e,qz,e,(layer 8 [(1,q13),(16,ql)]),e,e,q2i,e,(layer 5 [(3,qE),(4,q3N)]),qD,(layer 11 [(1,q11),(4,qz),(2,q8)]),e,t46,(layer 16 [(36865,qE),(24736,qe),(66,q8)]),(u 5 1 q2e),qq,e,(layer 16 [(16932,q2l),(10,q3),(33040,qC)]),(layer 4 [(8,q1E),(1,q2C)]),t47,t48,t49,(layer 17 [(4344,qe),(33281,qO)])]
def t50 : Plan := .split [qD,qD,qD,e,(layer 13 [(32,qC),(4480,q2Z),(2,q13)]),(layer 15 [(14,q3),(8256,qC),(1056,q2l)]),q36,q1t,(layer 8 [(12,q2C),(32,qC),(192,q2Z)]),qz,e,(layer 13 [(1,qE),(130,q3)]),e,q1g,e,e,(layer 7 [(34,q2C),(9,q2l)]),q2l,(u 6 3 q2l),q48,(layer 5 [(5,q2l),(2,q2C)]),qC,(u 5 3 q8),(layer 6 [(9,q1b),(18,q8)]),(layer 6 [(37,q8),(26,q1b)]),qC,(u 3 3 q8),(u 1 1 qE),(layer 20 [(448,q46),(8208,q3w)]),(layer 11 [(43,q8),(20,q1b)]),q1i,qC]
def t54 : Plan := .split [qE,q18,e,q9,qb,q1B,q18,qE,q9,qE,e,qE,q1h,q4,q18,q18,q1p,q1l]
def t55 : Plan := .split [qE,qE,qN,q18,qd,e,q9,q9,qO,qb,qd,q1B,q18,q18,q18,q18,q9,q9,q1B,q1B,qE,q9,qE,e,qE,q1h,q4,q18,q18,q1l,q1l]
def t58 : Plan := .split [q3,e,qW,qE,e,qC,e,qE,e,qW,q2,qW,qW,e,e,e,e,qW,e,qd,e,qW]
def t59 : Plan := .split [qE,qE,q6,qC,qC,qE,e,qC,e,qC,q8,q8,e,qb,qb,qC,qC,qC,qC,qC,qC,qC,qC]
def t61 : Plan := .split [q1V,q1V,qN,qd,q1V,q1V,q1V,q1V,e,e,e,e,q1V,q1V,q1f,q1V,qd,q1V,q1V,q1V,q1V,q1V,q1V,q1V,q1V,e,e,q1V,q1V,qE,e,q1V,q1V]
def t62 : Plan := .split [qE,q1m,qE,qd,e,qE,e,q3c,q8,qC,e,q8,q1l,q1l,e,q1V,e,e,e,e,e,e,e,q2,qd,e,e]
def t64 : Plan := .split [qO,qC,qC,q8,qC,qC,q1E,q1E,qC,qC,qC,e,qC,e,qC,qC,qC,e]
def t53 : Plan := .split [q3,q3,q3,qN,qE,t54,q1t,t55,q1t,q10,qE,qA,q1t,q10,qE,q15,qE,q3,q3,qE,(layer 10 [(4,qC),(1,q7),(256,q19)]),qE,e,qE,t58,q3,(layer 15 [(24610,qC),(1,qK)]),(u 5 3 qE),q3N,t59,(u 10 7 qE),(u 7 18 q18),q2e,q1t,qE,q2E,q1t,t61,t62,q2V,t64,q3j]
def t67 : Plan := .split [qW,q1W,q3,q2d,q2d,e,e,q2Z,qC,e,q3,q3,q6,qC,q2C,q1t,q2Z,qC,e,e,qC,q49,q3q,e,e]
def t68 : Plan := .split [qW,qW,q13,q1W,q2d,q2d,qh,e,q2Z,q2Z,qC,q1I,q1W,q1W,q3,q2d,q2Z,q2Z,e,q3,q6,q2C,q2Z,e,q49,e,e]
def t69 : Plan := .split [q3,e,q2b,q3c,q3,q2C,e,qC,e,q2C,e,e,e,q2b,q3c,e,q1I,e,e,e,q2b,qW]
def t66 : Plan := .split [q3,q3,q3,q1t,t67,q1t,t68,q1t,q1t,q36,qC,q1t,(u 6 32 q2N),e,(layer 13 [(4098,qE),(16,qC),(4,q7)]),e,(layer 16 [(16422,q3c),(64,qC),(8,qW)]),e,(u 7 86 qC),qC,q2E,q2C,q1t,q1t,q3,e,(layer 5 [(1,q8),(16,q41)]),qC,e,t69,e,q3,(layer 13 [(3232,qC),(1,q17)]),qC,(layer 6 [(6,q2C),(1,q2l)]),e,qC,(u 6 3 q8),q1t,e,e,q1i,qC,(u 13 3652 q1S)]
def t75 : Plan := .split [qO,qO,q8,qV,qC,qC,q1I,q2l,qC,q26,qC,q8,q1I,q8,qV,q1I,qV,q1I,qC,qC,q2l,qC]
def t74 : Plan := .split [q2E,q2E,(u 7 68 q1I),(layer 10 [(4,q3),(8,q2C),(1,qd)]),(layer 4 [(4,qC),(2,q2x)]),t75,q1I,q36,e,q17,q17,q3,q3,(u 4 3 q3),q1I,(layer 11 [(584,q2N),(17,qE),(292,q1I)])]
def t78 : Plan := .split [q1Q,q1Q,q2C,e,q26,q26,q2l,q17,q26,q26,q2l,e,q1Q,q26,q26,qY,qY]
def t79 : Plan := .split [q2l,qC,q17,q17,e,e,e,e,q2b,qf,e,e,q17,e,q2C,e,e,qd]
def t76 : Plan := .split [q1Q,q1g,q1Q,q1Q,q17,q1Q,q1Q,(layer 5 [(8,qN),(1,q1Q)]),q1Q,q1Q,t78,q1Q,q1Q,q1Q,q1Q,(layer 9 [(384,qY),(1,q2b)]),q1Q,e,(layer 7 [(50,q26),(1,q2C)]),e,t79,(layer 3 [(1,qh),(2,q1I)]),e,q1Q,qN,e]
def t82 : Plan := .split [e,e,q2Z,q17,q8,q2d,qE,e,q8,q13,qV,qC,q1I,q8,q17,q1I,e]
def t80 : Plan := .split [qz,qz,(layer 8 [(4,qC),(2,q2x),(8,q2d)]),qD,q36,q1I,e,e,e,e,t82,e,e,e,e,e,e,q1I,e,e,e,e,qz,q1I,(layer 10 [(16,qW),(72,q8)]),e,qd,(layer 7 [(1,qE),(16,qV)]),e,(layer 9 [(69,qf),(32,qW)]),q1I,e,e]
def t83 : Plan := .split [qN,q1Q,q3,q2m,q3,q17,q2Z,(u 14 6325 q2l),q3,q2E,q3,q3,q2Z,(layer 13 [(36,q2Z),(1168,q8),(256,qC)]),q3,(layer 7 [(48,q8),(8,q2Z)]),q3,q2Z]
def t84 : Plan := .split [qN,qN,e,e,q3,e,e,q3,q49,q2Z,(u 3 7 q8),q3,(layer 3 [(4,q8),(1,qf)]),q3]
def t87 : Plan := .split [qA,qA,q36,qD,e,q2x,q1t,(layer 15 [(64,qE),(16384,q2x),(4368,q8)]),q2x,q44,e,e,q2l,e,q44,qC,qC,qS,e,e,q2x]
def t91 : Plan := .split [q2l,q40,q2i,qr,e,e,q49,q45,q1I,q17,qV,q1I,e,q2X]
def t90 : Plan := .split [(layer 20 [(561716,qO),(8,qn),(24576,q16)]),(u 9 206 q1I),e,t91,e,(layer 17 [(3,q2C),(65536,q36),(1540,qf)]),q17,qV,q1I,(layer 6 [(20,q8),(8,qC),(32,qV)])]
def t93 : Plan := .split [q2C,e,q2C,q26,qh,e,q29,e,q2l,q2l,q26,q26,e,e]
def t92 : Plan := .split [qq,qD,qD,q1Q,q2l,(layer 13 [(128,q29),(68,q2C),(16,q26)]),q1g,q2m,q2l,q17,q2l,q2E,q2l,t93,q1g,(layer 6 [(13,q2l),(48,q26)]),(layer 12 [(257,q2l),(4,q29),(512,q1I)]),(layer 9 [(261,q2l),(32,qf),(192,q26)]),q1g,q2l,qq,e]
def t94 : Plan := .split [qq,qq,qD,e,e,q2x,q36,q1I,e,(layer 13 [(112,qE),(512,qC),(1024,q1I)]),e,q1g,e,e,e,q1J,(u 3 6 q8),q1I,e]
def t97 : Plan := .split [qS,qS,e,e,e,q1t,(layer 10 [(23,q36),(512,q1E),(32,q17)]),(layer 6 [(32,q1E),(8,q3L)]),q36,q1I,e,(layer 5 [(1,q3L),(16,q1I)]),e,q3L,e,q3L,(u 1 1 qE),e,q45,q1I,qS,(u 3 2 qW),q1I,(layer 9 [(32,q2N),(8,qC),(1,q26)])]
def t98 : Plan := .split [q3,q2E,q3,q1Q,q3,q3,q2Z,q2m,q3,q17,q2Z,(layer 16 [(25385,q2l),(64,q29),(2,q17)]),q3,q3,q2Z]
def t104 : Plan := .split [q2l,qC,qf,q17,qC,qC,q2x,qE,qO,qd,qC,qf,qf,e,q17,e,e,q3L,qC,qC,q2l,qV,qC]
def t102 : Plan := .split [q1t,q3,q1t,(layer 10 [(16,q13),(1,qh)]),q3,q3,t104,qC,q3,(layer 9 [(8,qE),(128,q3L)]),q3]
def t107 : Plan := .split [q13,qo,q2x,qO,qC,q2l,qO,qz,q1b,qE,qC,qV,e,q2l,q4,qD,qC,qC,qC,qD,qN]
def t108 : Plan := .split [q2d,qC,qW,e,q8,qV,qa,e,e,q2Z,q44,q8,q8,q44,q44,qC,e]
def t106 : Plan := .split [qN,qD,t107,qD,(layer 8 [(146,qC),(4,q2l),(32,q44)]),q1Q,qD,(layer 10 [(65,q2Z),(26,q2l),(512,q1Q)]),qD,e,qD,qD,t108,qD,e,(layer 7 [(3,qO),(8,qu),(4,qe)]),q3r,(u 2 1 qC),q2l,(layer 6 [(5,q2l),(8,q44)]),(u 5 1 qO),qD,qC,qC,qS,q2l,e,(layer 11 [(1474,qC),(513,q2l),(4,q2Z)]),qC,qD,qD]
def t110 : Plan := .split [qd,q8,qn,q1I,q26,qd,q8,q11,q8,qE,q8,qV,q1I,e,q1I,q2Z,q8,q8,e,e,e,q8,q1I,q2Z,q8,q8,qA,q8,q3A,e,q17,q8,q2X]
def t111 : Plan := .split [q8,e,q11,q8,q8,q13,q8,q8,q2l,q8,q8,q40,q8,q8,q8,e,q2l,q8,q8,qV,q45,q8,q8]
def t112 : Plan := .split [qf,q1t,qE,qE,q8,qV,qV,qf,q2C,q2C,qf,q2Z,q17,q8,q8,q2d,qV,q2C,q17,e,e,q36]
def t109 : Plan := .split [t110,(layer 19 [(373564,q8),(19649,q1I),(2,q26)]),e,e,t111,t112,q3r,e,e,qV,q1I,e,q1I,q45,q1I,q17,e,e]
def t113 : Plan := .split [qN,e,(layer 12 [(65,q13),(1152,q1I),(20,qd)]),e,e,q1Q,e,e,e,e,qD,q36,e,e,(layer 13 [(2,qW),(512,qC)]),e,ql,e,e,e,qd,q1J,q2l,e,q48,e,(layer 7 [(33,q8),(24,qf)]),(u 3 3 q8),e]
def t115 : Plan := .split [q13,qE,e,qV,q2C,qE,qO,q1I,qd,qz,q1b,e,e,q1I,q2C,q19,e,q1I,e,q1I,e,qN]
def t114 : Plan := .split [qN,q1t,t115,e,e,q1Q,e,q3,e,q3,qD,q36,e,e,e,e,e,(u 6 6 q16),e,e,qH,q2C,(u 7 68 q2C),e,(layer 8 [(9,qf),(66,q36)]),e,e,qd,e,q4A,e,e,(layer 11 [(1025,q8),(24,qf),(64,q36)]),e]
def t117 : Plan := .split [qd,q8,q18,qW,q18,qW,qE,q8,qN,qW,q2Z,q9,q8,qO,q8,qd,qC,qW,q8,q7,e,qW,qW,q2Z,q8,qC,e,q8,qW,q2Z,q8,qC,e,q8,qC,q44,q8,e,q8,q8,qW,q8,e,e,q2b,q8,q1i,qC,e]
def t118 : Plan := .split [qd,q18,e,q18,qE,qN,q28,qG,e,qd,q23,q7,q2Z,q28,q8,qC,e,q8,e,e,e,q41,q41,e,e,qF,e,q29,e,e]
def t119 : Plan := .split [q3,q8,q3,q8,q3,q2Z,q8,q8,q8,qC,q8,q3,q8,q3,q3,qC,q2b,q2b,q8,q8,q2b,q8,qC,q8,q8,q8,e,q1E,q8]
def t122 : Plan := .split [qf,q1t,qC,qD,qO,qO,q8,qV,qC,qf,q2l,qC,qf,q44,qC,q8,q8,e,e,q44,qC,qC,e,e,qC,q2l,qC]
def t123 : Plan := .split [q8,q2d,q8,e,qW,q8,q8,q13,q8,q8,q2l,q8,q8,e,q8,q8,q8,q1I,q8,q1M,q2C,q8,q8,q8]
def t124 : Plan := .split [q1Q,q17,q1Q,q2Z,q8,q28,q1Q,q41,qh,q28,qE,q2C,e,q41,e,q2E]
def t125 : Plan := .split [e,q2c,e,qf,q9,qG,q8,e,e,qf,q26,q28,qf,q2b,e,q8,qC,q1I,q8,e,e,e,q1U,e,e,qY,qh,e,e,e,e,e,e,e,qU,e,e,e,e,q2d,e,e,e,e]
def t126 : Plan := .split [q2c,qf,qG,e,q28,e,e,qG,e,q28,e,qY]
def t116 : Plan := .split [t117,t118,t119,e,qS,qF,(layer 5 [(4,qC),(2,q2x)]),e,(layer 18 [(8,q1Q),(65536,q17),(320,q26)]),(layer 19 [(33,q1Q),(131072,q29),(16,q2C)]),(layer 6 [(36,q1I),(2,q13)]),e,q3,q29,q3,e,t122,e,q36,e,t123,e,t124,e,e,t125,t126]
def t128 : Plan := .split [qO,qr,qO,qn,qO,qn,qO,qE,q0,qO,qO,qO,e,q1k,e,q2e,e,e,qO,qO,q2l,q1v,q2i]
def t129 : Plan := .split [q2m,q40,q2l,qC,q17,q40,qO,q2l,qh,q40,q2Z,q2C,q40,q2Z,e,e,e,q2m]
def t130 : Plan := .split [qD,e,qC,q3,e,q13,qt,qf,e,e,qf,q2Z,q3r,q2d,e,q3r,e,e,e,e]
def t131 : Plan := .split [qC,q2e,q2e,qV,q1M,qf,(u 14 8785 qf),e,qf,q2Z,q44,qf,e,q44,q44,e]
def t127 : Plan := .split [t128,qO,(layer 15 [(14,q3),(8448,qC),(1152,q2l)]),qr,qr,e,q2m,q2l,q2x,t129,(layer 6 [(3,q2l),(8,q2C)]),(layer 8 [(8,qO),(1,qD),(4,q36)]),qD,t130,(layer 6 [(1,qC),(32,q2l)]),q1t,t131,e,qA,e,q2m,q2l,e,qC,qC,e,(layer 16 [(17934,q2l),(257,q17),(32768,qq)]),(layer 8 [(224,q1I),(1,q36),(2,qO)]),qS,e,(layer 8 [(21,q2l),(2,q2Z)]),q48,e,(layer 6 [(21,q2l),(2,q2Z)]),(layer 8 [(145,q8),(8,qC),(32,q13)]),(layer 17 [(2320,q2l),(2,q2k),(32,qf)])]
def t136 : Plan := .split [q2l,qC,q2C,q17,q2Z,q8,qE,q2l,q8,qh,q44,q2Z,q8,q2l,q8,q17,q26,e,q2E,q8]
def t137 : Plan := .split [qC,q36,q2d,qW,e,q8,q13,qG,qf,(u 13 2125 qf),e,qf,q2Z,q3r,q8,q8,q3r,e,q2C,q1t,q2l,e]
def t132 : Plan := .split [q10,qE,q1t,qC,qS,qS,(layer 15 [(30452,qf),(8,q2l),(2051,qC)]),qC,q2E,q2l,q1t,qC,t136,q1t,(layer 13 [(24,qE),(5028,q8),(64,qf)]),qC,qD,qC,t137,q1t,q1t,qC,e,qS,(u 2 1 q2C),q2C,q1t,q1t,qC,(u 5 1 qC),(layer 6 [(33,q8),(6,q36)]),(layer 14 [(9280,qC),(2049,q2l),(8,q2Z)]),qC,q2l,e,q1t,qC]
def t140 : Plan := .split [qE,q8,qK,q1I,q26,qd,q8,qd,q8,q3,q1I,q2e,q8,q1I,q2Z,q8,e,e,q8,q1I,q2Z,q8,e,q8,q8,qA,q8,q17,q8,q3A,e,q2X]
def t141 : Plan := .split [q8,q1I,q26,q8,q8,q8,q1I,q8,q1I,q1I,q1I,q8,q1I,q8,q8,q8,q3A,q8]
def t142 : Plan := .split [q2C,qf,q17,e,qd,q26,qf,qh,qf,q1g,qf,q2l,qf,qV,qf,e,q17,qf,qA,qf]
def t143 : Plan := .split [qf,qD,qd,q8,e,qf,qf,qh,qf,q2Z,qf,q8,q8,e,qf,qf,e,qf,qf,q17,qf,qf]
def t144 : Plan := .split [q8,(u 5 25 q8),q2e,q8,q8,qr,q8,q8,q2l,q8,q8,q40,q8,q8,q8,e,qV,q2C,q8,q8,q8]
def t139 : Plan := .split [t140,t141,t142,(layer 12 [(3185,qf),(4,qd),(2,q2x)]),t143,t144,q17,e]
def t147 : Plan := .split [qD,q2d,qW,q1a,q13,q1W,qf,(u 11 612 qf),e,qf,q2Z,q28,qC,q1I,e,e,q2C,e,e,e]
def t145 : Plan := .split [q10,qE,q1t,q1J,q1J,e,q2E,q2l,e,(layer 15 [(272,q2l),(32,qh),(132,q2Z)]),e,(u 5 2 qE),e,t147,e,q1t,q36,e,q1J,e,q2C,e,e,(u 4 1 q8),e,e,(u 4 3 q2l),(layer 14 [(4,qE),(2064,q2l),(32,qf)])]
def t150 : Plan := .split [qd,qh,q3u,q3A,q3w,q3A,q3w,q3w,q2a,e,q3w,e,e,e,e,e,e,q1Q,q27,qN]
def t151 : Plan := .split [q3W,q4B,e,q1Z,q3w,e,e,e,e,q3A,q4C,e,e,e,e,qd,q3U,e,e,e,e,e,q8]
def t152 : Plan := .split [q1V,q1V,e,e,e,q2a,q2a,e,e,e,q4C,q3A,q4C,e,e,q2a,e,qd,e,e,e,e,q2c]
def t153 : Plan := .split [e,q3v,qh,q3v,q1V,q2a,q3v,q3u,q3v,q3v,q3v,e,q3v,q3v,q3v]
def t154 : Plan := .split [e,qf,q1v,q1v,e,q3V,q3V,qf,q3u,q3u,qf,e,e,e,q4C,e,q3A,q3V,q3A,q3u,q3u,e,q3A,e,e,e,e,e,e,e]
def t155 : Plan := .split [q4C,qf,q1V,q1V,q4C,e,q4C,qf,q2a,q2a,qf,e,q4C,e,q4C,q3A,e,q2a,e,e,e,q4C]
def t156 : Plan := .split [q4C,qf,q1V,q1V,q4C,e,q4C,qf,q2a,q2a,qf,e,q4C,e,q4C,q3A,e,q2a,e,q42,e,q4C]
def t157 : Plan := .split [q13,q2Z,q1I,q2d,qd,qV,q2l,q26,q8,q2l,q2C,q2Z,q8,q8,qC,q1I,q8,q3A]
def t148 : Plan := .split [q1p,(layer 13 [(1056,q3v),(2048,q1E),(4096,q1S)]),qN,e,t150,(layer 7 [(6,q3A),(1,qd)]),q1Q,e,e,q3A,t151,t152,e,q3V,q3A,(layer 13 [(129,q2w),(16,q1v),(4096,q3J)]),(u 5 24 q3v),q3t,e,q3A,q3A,(layer 13 [(2113,q3w),(32,q3A)]),e,q3x,e,t153,(u 8 6 q1V),t154,t155,q3A,t156,t157,e]
def t161 : Plan := .split [qC,q1I,qO,qO,q8,qd,q2l,qC,q3,q8,q8,qC,e,qC,q4,qC,qw,q2l,e,qC,qC,q3A]
def t162 : Plan := .split [q8,q1b,q2v,q8,q8,q1Z,q2l,q8,q3,q8,q8,q1I,q8,e,q8,q8,ql,q8,qd,e,q2l,q8,e,q8,q8,e]
def t165 : Plan := .split [q2c,e,e,e,e,q3C,q2M,e,e,q3v,e,e,e,q3A,e,e,e]
def t166 : Plan := .split [e,e,e,qh,q8,qh,e,q3v,q3v,e,e,q3y,e,e,e,e]
def t158 : Plan := .split [q3,e,q3,qN,e,q1g,e,(layer 8 [(1,qd),(36,q1I),(2,q36)]),q1Q,(layer 5 [(1,q9),(8,q1t),(20,q8)]),t161,e,q36,t162,e,q2d,(u 5 8 q1U),(u 6 1 q3),q2w,(layer 7 [(1,q9),(16,q1l)]),e,q1Q,e,(layer 13 [(1632,q3v),(8,qh),(4096,q1Q)]),e,e,e,q3A,e,e,e,t165,e,qd,(layer 7 [(6,qd),(1,q19),(8,q3C)]),(u 6 6 qh),e,e,(layer 7 [(1,q2l),(6,qh)]),(layer 8 [(6,qh),(1,q2C)]),t166,e,(layer 14 [(102,qf),(16,q2i),(4097,q8)]),(layer 10 [(102,qf),(257,qC),(16,q10)]),(u 4 10 qf),(layer 10 [(102,qf),(257,q8),(16,q1e)])]
def t168 : Plan := .split [qA,q1E,qO,q1E,q1E,qd,q1E,e,q1E,q2S,q1E,q1E,q1E,q1E,q1E,q1E,e,q1E,q1E,e,q1E,q1E,q1E,e,q1E,q1E,q13]
def t173 : Plan := .split [q2l,q1E,qd,q1E,q1E,q1E,q1E,q1E,q1E,q1i,q1E,q1E,qC,q1E,q1E,q1E]
def t175 : Plan := .split [q2l,qC,q2S,q1i,qC,q1E,q1E,q1i,qC,q2l,q1i,q1i,qC]
def t177 : Plan := .split [qC,q1i,e,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1i,e,q1E,e,e,e]
def t178 : Plan := .split [q1E,q1E,q1E,qd,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q1E,q3u,q1E,q3A,q1E,q1E,q1E,q1E,q1E,q1E,e,q1E,e,q1E,q1E,q3A]
def t167 : Plan := .split [q2t,q1E,q2m,q1i,(layer 17 [(30906,q1E),(1,qd),(33792,qC)]),(layer 15 [(1200,q1E),(1,q1i),(27140,qC)]),t168,q1E,qS,q1E,(.cut 5787213827046133840),q1E,t173,q1E,(layer 20 [(509928,q1E),(2048,q17),(8193,q2l)]),q1E,q3z,q1E,t175,q1i,q1E,q1E,t177,(layer 21 [(8912,q1E),(2,q2S),(4105,qC)]),(layer 12 [(260,q2Z),(2600,q8),(64,q2C)]),t178,q1E]
def t182 : Plan := .split [qC,q3,qC,q8,qO,qf,q2x,qC,qf,q2l,q8,qf,qC,q8,qC,qC]
def t183 : Plan := .split [q1b,qO,qC,q1E,qC,q1E,q1E,q1E,q1i,qC,qC,q1E,e,qC,e,q2l,qC,qC,qV,qC,q45,qC,qC]
def t184 : Plan := .split [qC,qO,qC,q1E,qC,q1E,q1E,q1E,q1i,qC,qC,q1E,e,qC,qC,qV,q43,qC,qC,q2l,qC]
def t185 : Plan := .split [qO,qf,qO,q1I,q1I,qd,qe,e,qV,q4,qC,e,q1I,q1o,q1E,e,e,qd]
def t180 : Plan := .split [qo,q2x,q2m,(layer 13 [(5993,q8),(6,qd),(128,q1I)]),(layer 18 [(71680,qC),(2,qd),(80,qf)]),t182,q2m,q1E,q1E,t183,t184,t185,q1I,qV,q1I,e,q1I,(layer 11 [(1824,qC),(12,q1E),(65,q2l)]),qC,q2l,q1I,q45,q1I,q17,qC,e,(layer 6 [(9,qC),(34,q1E)]),(layer 6 [(39,qC),(16,q1I),(8,qV)]),(layer 7 [(35,qC),(4,qe)]),q3A,(layer 10 [(544,q1E),(6,qC)])]
def t188 : Plan := .split [q13,q1Z,qo,q13,qO,q13,q13,qE,q13,q13,q13,q13,q1S,e,q1S,q1S,q1S,e,e,q13]
def t189 : Plan := .split [e,e,q8,q13,q1S,q1b,q1S,q1S,q1b,e,e,q8,e,q2X,e,e]
def t190 : Plan := .split [q1S,q1S,q1Z,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,q1S,e,q1S,q1S,q1S,e,q1S,e,e,q1S,q1S]
def t192 : Plan := .split [qO,q2X,q2l,q2X,q2X,q2X,e,e,e,e,e,e,e,e,e,e,e,e,e,e,q1S,e,e]
def t187 : Plan := .split [t188,q1S,q2X,q1S,q1J,q1S,q3n,q1S,(layer 12 [(2818,q1S),(4,q2l),(32,q2C)]),q1S,(layer 11 [(266,q1S),(548,q2l)]),q1S,q2X,q2X,q48,q1S,(layer 9 [(32,q2l),(4,q1S),(2,q2C)]),(u 3 1 qE),q1S,q2X,q1S,t189,(layer 17 [(1028,q1S),(1,qE),(514,q8)]),q2X,t190,q1S,t192,q2X]
def s1 := mv rb 1587
def s2 := mv s1 2080
def s4 := mv s1 3104
def s5 := mv s1 2336
def s17 := mv s1 3360
def s22 := mv s1 2096
def s34 := mv s1 3120
def s41 := mv s1 3376
def s42 := mv s1 2112
def s50 := mv s1 3136
def s53 := mv s1 2128
def s66 := mv s1 3152
def s74 := mv s1 3408
def s76 := mv s1 2081
def s80 := mv s1 3105
def s83 := mv s1 2337
def s84 := mv s1 3361
def s87 := mv s1 3121
def s90 := mv s1 3377
def s92 := mv s1 2113
def s94 := mv s1 3137
def s97 := mv s1 3153
def s98 := mv s1 2385
def s102 := mv s1 3409
def s106 := mv s1 3122
def s109 := mv s1 3378
def s113 := mv s1 3138
def s114 := mv s1 3154
def s116 := mv s1 3410
def s127 := mv s1 3139
def s132 := mv s1 3155
def s139 := mv s1 3411
def s145 := mv s1 3156
def s148 := mv s1 546
def s158 := mv s1 1570
def s167 := mv s1 563
def s180 := mv s1 1587
def s187 := mv s1 580
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h41 : Safe ct 10 s41 := viaPlan t41
set_option maxHeartbeats 1200000 in
theorem h42 : Safe ct 10 s42 := viaPlan t42
set_option maxHeartbeats 1200000 in
theorem h50 : Safe ct 10 s50 := viaPlan t50
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h66 : Safe ct 10 s66 := viaPlan t66
set_option maxHeartbeats 1200000 in
theorem h74 : Safe ct 10 s74 := viaPlan t74
set_option maxHeartbeats 1200000 in
theorem h76 : Safe ct 10 s76 := viaPlan t76
set_option maxHeartbeats 1200000 in
theorem h80 : Safe ct 10 s80 := viaPlan t80
set_option maxHeartbeats 1200000 in
theorem h83 : Safe ct 10 s83 := viaPlan t83
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h87 : Safe ct 10 s87 := viaPlan t87
set_option maxHeartbeats 1200000 in
theorem h90 : Safe ct 10 s90 := viaPlan t90
set_option maxHeartbeats 1200000 in
theorem h92 : Safe ct 10 s92 := viaPlan t92
set_option maxHeartbeats 1200000 in
theorem h94 : Safe ct 10 s94 := viaPlan t94
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h98 : Safe ct 10 s98 := viaPlan t98
set_option maxHeartbeats 1200000 in
theorem h102 : Safe ct 10 s102 := viaPlan t102
set_option maxHeartbeats 1200000 in
theorem h106 : Safe ct 10 s106 := viaPlan t106
set_option maxHeartbeats 1200000 in
theorem h109 : Safe ct 10 s109 := viaPlan t109
set_option maxHeartbeats 1200000 in
theorem h113 : Safe ct 10 s113 := viaPlan t113
set_option maxHeartbeats 1200000 in
theorem h114 : Safe ct 10 s114 := viaPlan t114
set_option maxHeartbeats 1200000 in
theorem h116 : Safe ct 10 s116 := viaPlan t116
set_option maxHeartbeats 1200000 in
theorem h127 : Safe ct 10 s127 := viaPlan t127
set_option maxHeartbeats 1200000 in
theorem h132 : Safe ct 10 s132 := viaPlan t132
set_option maxHeartbeats 1200000 in
theorem h139 : Safe ct 10 s139 := viaPlan t139
set_option maxHeartbeats 1200000 in
theorem h145 : Safe ct 10 s145 := viaPlan t145
set_option maxHeartbeats 1200000 in
theorem h148 : Safe ct 10 s148 := viaPlan t148
set_option maxHeartbeats 1200000 in
theorem h158 : Safe ct 10 s158 := viaPlan t158
set_option maxHeartbeats 1200000 in
theorem h167 : Safe ct 10 s167 := viaPlan t167
set_option maxHeartbeats 1200000 in
theorem h180 : Safe ct 10 s180 := viaPlan t180
set_option maxHeartbeats 1200000 in
theorem h187 : Safe ct 10 s187 := viaPlan t187
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h5 (one h17 (one h22 (one h34 (group [qA] (one h41 (one h42 (one h50 (one h53 (one h66 (group [qM] (one h74 (one h76 (one h80 (one h83 (one h84 (group [(.cut 3459028397416574976)] (one h87 (group [(.cut 4665800408420073664)] (one h90 (one h92 (one h94 (group [(.cut 263886817259520)] (one h97 (one h98 (one h102 (one h106 (one h109 (one h113 (one h114 (one h116 (one h127 (one h132 (one h139 (one h145 (one h148 (one h158 (one h167 (one h180 (one h187 done))))))))))))))))))))))))))))))))))))))))))
end A.Pivot.R22
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part22 : FrontPlan.Safe ct 11 (rk.getD 22 blank) := R22.h1
end A.Pivot
namespace A.Pivot.R23
open FrontPlan
def t3 : Plan := .split [q1r,q2N,qE,q2N,q4D,q2N,q2N,q2N,qT,q2N,qV,q2N,ql,q2N,q2N,q2N,q2N,q2N,q2N,qN,qI]
def t4 : Plan := .split [qT,qT,qS,qS,e,e,qX,e,qX,q1r,e,e,qS,e,e,e,qT,e,qX,e,qX,q1s,e,e,e,q3j,q2E]
def t6 : Plan := .split [qT,qT,e,e,e,qX,e,q2L,e,e,e,e,e,e,qd]
def t8 : Plan := .split [q2N,q2N,e,e,e,q2D,qE,e,e,e,q2O,e,e,q2N,q2N,e,q2C,qh,e,e,e,e,e,q36,e,e,e,e,e,qf,e,e,e]
def t2 : Plan := .split [qB,qS,qI,qp,e,qI,qS,t3,qI,e,e,e,t4,e,(layer 11 [(1,ql),(2,qX),(4,q1r)]),q1r,e,e,e,e,t6,q2O,e,e,qI,qN,qI,e,q2Q,e,q1L,qY,t8]
def t14 : Plan := .split [qS,q4E,qE,q4E,qT,qT,q4F,q4E,q1O,q4E,q2N,q4G,q4E,q4G,q2p,qT,qT,e,q4E,q4E,qK,qb]
def t17 : Plan := .split [qS,q2N,qE,q2N,qT,qT,e,q2N,q2N,q2N,e,q2N,q2N,q2N,q2N,q2N,qK,e]
def t19 : Plan := .split [qT,qT,e,e,e,qV,qE,qT,qS,e,qp,qT,e,e,e,e,e,q2N,e,e,e,q4H,e,e,e,q1P]
def t22 : Plan := .split [qT,q4K,qT,e,q4K,e,qE,qT,qp,e,e,e,e,q4K,q1V,q4I,e,e,e,e,q4L,e,q4L,q4K,q10]
def t24 : Plan := .split [qT,q2N,qT,q2x,q2x,e,qS,qE,qT,e,qT,e,e,e,q2N,q2N,e,q2C,q4M,q36,q36,e,e,e,e,q36,e,q36,qC,q36,e,e]
def t12 : Plan := .split [qB,qT,t14,q2p,q2p,qT,qS,qT,t17,q2p,(layer 5 [(8,qS),(1,q4H)]),e,(layer 12 [(273,qT),(4,qV),(2,qp)]),qS,q2p,qT,(layer 13 [(3406,qT),(1,q3I)]),qT,qT,e,qp,t19,(layer 14 [(257,qT),(8,q2N),(64,qX)]),(layer 15 [(8211,qT),(32,qV),(64,qS)]),q2p,qT,qK,(layer 5 [(1,qV),(24,qS),(4,q34)]),(layer 18 [(12804,qT),(65536,q4I),(3,qE)]),q4J,t22,(.cut 3472328296227680304),(.cut 3472328296227680304),t24]
def t25 : Plan := .split [(layer 10 [(36,q1O),(8,q2N),(256,q4L)]),(layer 5 [(8,q3j),(2,q4N)]),(layer 4 [(3,ql),(4,q4N)]),(layer 13 [(3072,q36),(16,q4O),(1,qV)]),e,q4P,qA]
def t28 : Plan := .split [q4S,q1V,q1V,q1V,q4S,q4S,e,e,q1V,q1V,e,e,e,qE,e,q1V,q1V]
def t29 : Plan := .split [q2D,e,q4Q,qE,e,qT,e,e,e,q1V,e,e,q4S,e,e,q4L,e,e,e,q10]
def t30 : Plan := .split [q2N,q2C,q2C,q2C,e,e,e,e,e,q2C,q2C,e,e,e,qE,e,q2C,q2l,q3x,e,q3z,e]
def t31 : Plan := .split [q2N,q2N,q4Q,qE,e,e,e,e,e,e,qT,e,q2C,q2N,e,e,e,e,e,q36,e,e,q8,e,e]
def t26 : Plan := .split [qp,q4Q,q4R,q2p,q4Q,qS,qS,q4Q,(layer 4 [(1,q4D),(2,qT),(12,q2N)]),e,(layer 17 [(18592,qT),(6,qS)]),qB,(u 8 9 q4Q),e,(u 11 1 ql),(u 12 561 qT),(u 7 9 q4Q),(layer 3 [(4,q2N),(1,q2D)]),q0,t28,t29,(layer 12 [(280,q2S),(7,qT),(1024,q2W)]),e,t30,t31]
def t34 : Plan := .split [q1r,q1r,qE,q4T,q3I,q4U,q2N,q4U,qT,qS,qV,qV,ql,ql,q4T,q4U,qV,e,qV,qS,qV,ql,qS,q4T,q4T,qS,qS]
def t38 : Plan := .split [qV,qV,q3I,q4U,q3I,qV,q3I,e,qE,e,qV,e,q3I,e,q2N,e,q2N,e,e,e,q4U,q4U,e,e,e,e,qf]
def t41 : Plan := .split [q2C,qE,q4X,q2N,q2N,qE,q4X,q2N,e,q2N,e,q2N,e,q4W,q36,q4W,e,e,e,e,e,e,qV,q2N,q2E,q4W,q26,e,e,e,e,e,e]
def t42 : Plan := .split [qE,q2N,qE,qV,q2N,qV,qE,q2N,e,q2N,qV,q2N,q2N,q2N,q2N,e,q2N,e,q2N,q4W,e,q36,q4W,qf,e,e,e]
def t43 : Plan := .split [q3C,q4Y,e,q4Y,e,q1V,q4Z,q4Z,e,e,e,q4a,q4Y,q1V,q4Z,q1V,q1V,q4Y,q4Y,e,e,qV,e,q4Y,q4Y,q3J,q1V]
def t44 : Plan := .split [qV,q4b,qV,e,e,q2D,qE,e,q2N,e,qV,e,e,e,e,q1V,e,q4c,e,e,e,q4L,e,e,e,qf]
def t32 : Plan := .split [qS,qV,t34,qS,qS,qV,qS,qV,qS,qV,e,(layer 8 [(49,q2N),(64,q3)]),(layer 6 [(3,q4V),(24,q2N)]),e,qV,t38,e,qS,qV,(layer 17 [(4097,qV),(168,q3I),(49152,q4W)]),qS,qV,e,qS,qS,qV,qS,qS,t41,t42,t43,t44,qS,qV,e]
def t47 : Plan := .split [qT,qT,qT,qT,q2N,qT,qT,qT,q4O,qT,qT,qT,q2N,q2N,qT,qT,qT,qO]
def t46 : Plan := .split [(layer 14 [(1633,q4D),(260,q2N),(128,q4V)]),(layer 9 [(98,q2N),(128,q1V)]),(layer 20 [(33804,q2N),(197120,q4D),(16384,q4V)]),e,q4R,t47,(u 6 19 q2N),qS,(layer 5 [(3,ql),(4,qT),(24,q2N)]),q2N,q2N,(layer 16 [(2289,q2N),(6,q4R),(1024,q2C)]),q1t]
def t50 : Plan := .split [q1r,e,qb,q4E,q4Q,e,qV,qV,q2N,e,q4E,q4E,e,qV,e,qp,e,q4O,q4P,qS,qS,qS,qS,q4a,q4L,e,q36,q36]
def t51 : Plan := .split [ql,qp,qb,q4F,q4Q,q4Q,qE,q4F,ql,q4N,q2N,q4F,q4N,q4O,e,q4F,q4F,qA,qS]
def t52 : Plan := .split [q1O,q1O,q4O,q1O,qV,qV,qE,q1O,ql,ql,q4O,q4O,e,ql,ql,q1O,q1O,qA,qS]
def t49 : Plan := .split [t50,t51,t52,q4O,e,q4P,qA,qS]
def t53 : Plan := .split [qp,q4R,qp,qp,qS,qp,qp,(layer 16 [(15017,q2N),(4,q1r),(64,qT)]),qp,q4R,qp,e,qp,e,qp,qp,qp,qN,qp]
def t55 : Plan := .split [qT,qT,(u 11 129 qE),e,e,e,e,e,ql,q2N,e,q4H,e,e,e,e,e,e,e,qd]
def t54 : Plan := .split [qS,(layer 19 [(493494,qE),(8,q3I),(64,qT)]),e,qB,qS,e,qp,(layer 5 [(18,qE),(8,qN)]),e,(u 9 32 qh),(u 11 464 q2N),(layer 6 [(8,ql),(4,q1O)]),e,e,(layer 11 [(976,q2N),(40,q4H)]),q1O,e,q4U,q4U,(layer 10 [(48,q4H),(3,q1O)]),t55,(layer 13 [(24,qp),(1,ql),(2,qS)]),qN,(layer 12 [(6,qS),(2560,q4H)])]
def t57 : Plan := .split [q1r,q1r,qS,q1r,qV,q1r,q2N,q2N,qT,q1r,qV,q1r,ql,q1r,q4T,q4T,q2N,q2N,e,e,e,q2N,qb,q4O,e,e,q2N,e,e,q1r,q1r,qa,qb,q4Z,e,e,q2N,e,e,e]
def t58 : Plan := .split [qT,qT,q4O,qT,qT,qT,q2N,qT,qT,qT,qE,qT,qT,qT,q4O,q2N,q2N,q2N,qT,qT,qT,qO,qb]
def t59 : Plan := .split [ql,ql,q4U,ql,ql,ql,q2N,q2N,ql,ql,qE,ql,qT,ql,qV,ql,q2N,q2N,q2N,ql,ql,ql,ql]
def t56 : Plan := .split [t57,qb,q4R,q2N,t58,qb,qS,q2N,t59,qb,q2N,qb,q2N,q3,qb]
def t63 : Plan := .split [q3I,qb,qT,qT,e,e,qE,e,q1O,e,q2N,q4G,q4G,e,e,e,qn,qb]
def t64 : Plan := .split [q3I,q2N,qT,qT,qS,q2N,q2p,q2N,qE,q2N,e,q2N,q2N,q2N,q2N,q2N,qr,e]
def t65 : Plan := .split [q3I,qT,qT,qT,qT,qT,qT,q2N,qT,qT,e,e,e,qT,qT,qO,e]
def t66 : Plan := .split [qT,qS,q4N,qS,q4N,qT,q4N,qV,q4N,q4N,q4N,e,q4N,q2N,e,e,e,e,q4N,q4N,qq,e]
def t67 : Plan := .split [qT,qE,qT,q2p,qT,qE,qp,qT,qT,q4U,qT,qT,qT,qT,e,e,e,e,e,qT,qO,e,q4I,e]
def t62 : Plan := .split [q2p,qT,(layer 7 [(17,q3I),(8,q4D)]),(layer 8 [(2,qS),(8,q3I),(65,qT)]),qp,qT,t63,e,q4U,qT,t64,(layer 10 [(4,qS),(3,qT),(32,qE)]),t65,qT,t66,(layer 8 [(96,q4D),(13,qT),(128,q2N)]),(layer 16 [(321,qT),(8216,q2N),(17568,q4d)]),t67,qT,qA,(layer 5 [(20,qS),(8,q4R)])]
def t70 : Plan := .split [qT,qT,qS,q1O,q2N,q4G,q1r,q4O,qE,q4O,ql,ql,q4G,e,ql,q4O,q4O,qo,qb]
def t68 : Plan := .split [qS,qT,(layer 13 [(7576,qE),(32,q4D),(4,qS)]),q2x,qB,qT,t70,q2x,q4U,qT,(.cut 3472487244377407680),(layer 11 [(10,q4V),(964,q2N)]),e,(layer 15 [(36,qS),(19,qT),(128,qV)]),q2x,qT,qA,q2x]
def t73 : Plan := .split [qV,qV,q2N,q2N,q1r,e,q4E,e,q4Q,e,q2N,q2N,e,e,e,q2N,q4P,qp,qS,qS,qS,qS,q36,q2N,q4a,q4L,e]
def t74 : Plan := .split [q4N,q2N,q4Q,e,qp,e,q2N,q2N,e,e,qA,qS]
def t75 : Plan := .split [ql,q4N,q2N,q2N,q4Q,q4Q,qE,e,ql,qp,(u 12 532 qE),e,q2N,q2N,e,e,qA,qS]
def t72 : Plan := .split [t73,(layer 15 [(1158,q2N),(16,qE),(8,q1r)]),t74,t75,qA,qS]
def t78 : Plan := .split [q3I,q4U,q3I,q4U,q2N,q4U,q1r,e,qE,e,qT,e,qV,e,q4U,e,e,e,e,qz,e]
def t76 : Plan := .split [qS,ql,(layer 5 [(2,q4D),(4,qT),(1,q3I)]),q4U,qp,ql,t78,q4U,q4U,ql,qS,q4P,(layer 3 [(3,q4D),(4,qT)]),q4U,q4P,q4U,ql,qq,(layer 5 [(1,qS),(8,q4R),(16,q4P)])]
def t86 : Plan := .split [qd,q1r,q2D,qT,q2D,qV,q2D,q4R,q2D,qS,q2D,q2N,q2D,q2D,q2D]
def t85 : Plan := .split [q4D,t86,(layer 9 [(1,qd),(4,qb),(16,qS)]),q4H,qS,qS,q4H,q3I,q2p,(layer 7 [(33,qV),(80,qS),(4,qI)])]
def t89 : Plan := .split [q4I,e,q4a,e,q4S,e,q3C,e,q4Z,e,q1V,e,e,e,e,e,q1V,q1V,e,q1V,e,e,e,e,e,e,q2D,q2M,q1V,q2Q,e,q1L,qY,e]
def t90 : Plan := .split [q4S,e,q1V,q4I,e,q4a,q3C,e,q4Z,e,e,q1V,q1V,e,e,e,qp,qN,q1V]
def t91 : Plan := .split [q3C,q3C,q1V,q3C,q4I,q3C,q4a,q3C,q4a,q3C,q3C,q3C,q4Z,q4Z,e,e,q3C,e,e,q3C,q3C,ql,qN,q3C]
def t92 : Plan := .split [q4Z,q1V,q4Z,q1V,q1V,q4I,q1V,q1V,q1V,q4Z,e,q1V,q1V]
def t95 : Plan := .split [q3C,q3C,e,q3C,q3C,q3C,q1V,q1V,q4I,q3C,q4a,q3C,e,e,q1V,e,q3C,q3C,q3C,q1V]
def t96 : Plan := .split [qE,qV,q2N,qE,qE,qT,qT,qV,ql,q4a,q0,qE]
def t88 : Plan := .split [t89,(layer 7 [(42,q1V),(1,q4I)]),q4J,q4a,t90,t91,(layer 5 [(1,q4Z),(2,q4I)]),q4a,t92,q4J,q4J,q4a,t95,t96,(layer 9 [(1,q1V),(4,q4c),(48,q4L)]),q3T,(layer 10 [(749,q1V),(256,q4c),(16,q4a)])]
def t98 : Plan := .split [q1V,qE,q2D,qT,q2D,qV,q2D,q2D,q2D,qV,q2D,q2N,q2D,q1V,q2D,e,e,e,q2D,q2D,e,e,e,e,q2O,e,e,q2D,q2D,qF,qI,q2P,q2Q,e,q1L,qY,e]
def t99 : Plan := .split [q1V,q1V,q4K,e,q4b,e,e,e,e,q1V,e,e,e,q1l,q2U,qg,qh]
def t101 : Plan := .split [q1V,qE,q2D,e,qE,qT,qp,qV,ql,ql,q2N,qp,e,qp,e,qp,e,qp,qp,q3I,e,qN,qp]
def t105 : Plan := .split [e,q4e,e,qE,e,q4e,q1V,q4e,q4K,q4L,e,q2N,q4c,q4e,e]
def t106 : Plan := .split [qT,qT,e,e,e,q4I,q4I,e,e,e,q4K,e,q4b,e,qS,e,e,e,e,e,qd]
def t107 : Plan := .split [ql,ql,q4b,e,q4b,q3C,q3C,e,q4b,e,q4b,e,q4b,q4L,e,q2N,q4b,q4b,qf]
def t97 : Plan := .split [t98,t99,q4D,qb,e,qS,t101,(layer 10 [(65,q1V),(8,q4b),(16,ql)]),q4U,(layer 13 [(2260,q4b),(1,q4c)]),(layer 5 [(1,q2p),(2,qT),(4,qp)]),q2P,e,q4J,q4a,q4L,e,(layer 10 [(1,q1V),(96,q3C),(2,q4a)]),q4Z,(u 8 3 ql),q4L,t105,t106,(layer 18 [(66560,q4K),(3,qT),(96,q4I)]),q4L,t107,qN,e]
def t109 : Plan := .split [qT,q4f,e,q4f,q2S,q4f,e,q4f,q4f,q4f,q1E,q4f]
def t110 : Plan := .split [q4I,q2Q,q2R,q2Q,q2Q,q2U,q4I,q2R,e,qS,q2U,q4a,q3V,q2R]
def t108 : Plan := .split [q2V,(layer 11 [(406,qT),(512,qO)]),(layer 11 [(356,qT),(1,qV),(512,qO)]),q2V,q2V,qp,q2Q,t109,(layer 17 [(25224,q3F),(4,qV),(67600,q2S)]),(layer 5 [(17,qE),(8,q0),(4,ql)]),qA,q2V,t110,q2Q]
def t112 : Plan := .split [q4H,qb,(layer 12 [(705,qT),(2,qV),(16,qB)]),q2Q,(layer 16 [(8858,qT),(1024,q4P),(1,qE)]),(layer 15 [(6547,qT),(4,q2S),(8192,qO)]),e,(layer 11 [(2,qT),(256,q2N)]),qp,(u 10 11 qT),(u 9 5 qT),q4P,qA,qS,q4a,q4L]
def t115 : Plan := .split [q1L,q1V,q1L,qg,q1L,qg,q1V,q1V,e,e,q3I,qg,q3J,q1V]
def t114 : Plan := .split [q3j,q3j,q3j,qB,e,q1L,(layer 13 [(1634,q3l),(16,qT)]),(u 12 521 qT),(u 4 2 qg),qq,q3j,t115,q1L,(layer 12 [(7,qT),(536,q2S),(256,q2X)]),(layer 13 [(30,qT),(1,qE)])]
def t139 : Plan := .split [q4W,q4X,q2N,e,q4X,q2x,q4X,q2x,q36,e,q4X,e,e,e,q2C,q2N,e,q2N,e,q2N,e,q4X,qf,e,e,e]
def t140 : Plan := .split [q2N,q2N,q2N,q2N,qE,q2N,qT,qV,q2N,q2N,q2N,q2N,q2N,e,e,q2N,q2N,q2N,e,q2N,e,e,q2N,e,q2N,q2N,qd,e,q2U,e,qg]
def t143 : Plan := .split [qh,qh,q2N,e,q4X,q2x,e,q2x,q36,e,e,q2N,q2N,q2N,q2N,e,q2N,q27,e,qf]
def t144 : Plan := .split [qT,qV,qT,qT,qT,qE,qT,qT,qT,qb,qT,qT,qT,qT,qT,qT,qT,qT,q2N,q2N,q2N,qT,e,qT,qT,qT,qT,q2N,q2N,qO,q36,q4I,e,qT]
def t146 : Plan := .split [q2C,qE,q2N,q2N,q2N,qE,q2N,q2N,q2N,qb,q2N,qT,q2N,qV,q2N,q2N,q2N,q4U,q2N,q2N,q2N,q2N,e,e,e,e,q2N,q2N,q2N,q2N,qz,e,e,e,e,e]
def t149 : Plan := .split [ql,ql,q2N,q4W,e,q2x,q36,e,e,e,q2N,q2N,q2N,q2N,e,q2N,e,ql,e,e,qf]
def t150 : Plan := .split [q2N,q2N,q2N,e,q2N,q2C,q2N,q4M,q2N,q2N,q2N,e,q2N,q2N,q2N,q2Z,q49]
def t152 : Plan := .split [qE,q2C,q27,q27,q27,q2C,q27,qh,q27,e,q27,q27,q27,q36,q27,q27,q27,ql,q2N,q2l,q27]
def t153 : Plan := .split [q2N,e,q2N,qE,q4X,e,e,e,q2C,q2N,e,q36,e,q4T,e,e,e,e,e,e,q2c]
def t154 : Plan := .split [qT,q2N,q2x,e,q2x,qh,q2x,q2N,e,q2N,e,e,e,q36,qb,e,q4M,q36,q36,e,e,e,e,qf]
def t155 : Plan := .split [qT,qT,q2N,q2x,e,q2x,q27,q4M,q2x,q2N,e,q2N,e,e,e,e,qS,q36,q4M,q4M,e,e,e,q2C,e,e,q8]
def t156 : Plan := .split [qE,q8,qV,qf,q2C,qf,q2Z,q8,qf,q2d,qC,q1I,q8,q2N,q36]
def t157 : Plan := .split [qE,q2N,qV,qV,q4W,q2C,q4X,q2N,e,q2N,q4X,e,q36,q36,e]
def t158 : Plan := .split [q4c,e,e,e,e,e,qh,e,e,e,e,e,e,q4a,e,q2a,e,e,e,e,e,e,e,e,e,q2N,e,q3A,e]
def t159 : Plan := .split [q2N,e,q2N,q1O,e,q27,e,e,q2N,q2N,e,q4X,e,q36,e,q3C,q4b,e,qh,e,e,e,e,e,e,e,e,q4L,e,e,e,e,qf]
def t160 : Plan := .split [qT,q36,q4M,q36,q36,q36,q3F,e,q43,e,e,e,e,e,e,e,e,e,q2N,q1E,q36,e,e]
def t162 : Plan := .split [e,e,e,e,q2C,e,e,e,e,e,e,e,e,e,e,e,e,e,q1S,e,e,e,e,e]
def t135 : Plan := .split [q2p,q2N,q3I,t139,t140,q2N,q4U,t143,t144,q2N,qS,q36,t146,q2N,q2E,q2N,qY,t149,t150,q2N,q2x,q2x,q36,q2N,t152,(layer 14 [(1,qE),(3588,q2N),(8,q4W)]),t153,q36,t154,q36,(layer 22 [(643,q2N),(32,qh)]),t155,t156,t157,t158,t159,t160,q36,t162]
def s1 := mv rb 580
def s2 := mv s1 3088
def s12 := mv s1 3104
def s25 := mv s1 3360
def s26 := mv s1 3120
def s32 := mv s1 3136
def s46 := mv s1 3392
def s49 := mv s1 3361
def s53 := mv s1 3121
def s54 := mv s1 3137
def s56 := mv s1 3393
def s62 := mv s1 3122
def s68 := mv s1 3138
def s72 := mv s1 3394
def s76 := mv s1 3139
def s85 := mv s1 1536
def s88 := mv s1 529
def s97 := mv s1 1553
def s108 := mv s1 546
def s112 := mv s1 1570
def s114 := mv s1 563
def s135 := mv s1 1604
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h32 : Safe ct 10 s32 := viaPlan t32
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h49 : Safe ct 10 s49 := viaPlan t49
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h54 : Safe ct 10 s54 := viaPlan t54
set_option maxHeartbeats 1200000 in
theorem h56 : Safe ct 10 s56 := viaPlan t56
set_option maxHeartbeats 1200000 in
theorem h62 : Safe ct 10 s62 := viaPlan t62
set_option maxHeartbeats 1200000 in
theorem h68 : Safe ct 10 s68 := viaPlan t68
set_option maxHeartbeats 1200000 in
theorem h72 : Safe ct 10 s72 := viaPlan t72
set_option maxHeartbeats 1200000 in
theorem h76 : Safe ct 10 s76 := viaPlan t76
set_option maxHeartbeats 1200000 in
theorem h85 : Safe ct 10 s85 := viaPlan t85
set_option maxHeartbeats 1200000 in
theorem h88 : Safe ct 10 s88 := viaPlan t88
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h108 : Safe ct 10 s108 := viaPlan t108
set_option maxHeartbeats 1200000 in
theorem h112 : Safe ct 10 s112 := viaPlan t112
set_option maxHeartbeats 1200000 in
theorem h114 : Safe ct 10 s114 := viaPlan t114
set_option maxHeartbeats 1200000 in
theorem h135 : Safe ct 10 s135 := viaPlan t135
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [(.cut 11529390971955507200)] (one h12 (one h25 (one h26 (one h32 (one h46 (group [(.cut 8070573679429316608)] (one h49 (one h53 (one h54 (one h56 (one h62 (one h68 (one h72 (one h76 (group [qq] (one h85 (one h88 (one h97 (one h108 (one h112 (one h114 (group [(.cut 17294086455919964160)] (one h135 done)))))))))))))))))))))))))
end A.Pivot.R23
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part23 : FrontPlan.Safe ct 11 (rk.getD 23 blank) := R23.h1
end A.Pivot
namespace A.Pivot.R24
open FrontPlan
def t3 : Plan := .split [qO,qF,qd,qd,q0,q18,qS,qF,q9,qG,qd,q19,qF,qG]
def t5 : Plan := .split [qN,qN,qN,q8,qE,qf,q9,q8,qO,qf,qd,qd,ql,q8,q8,q9,q8,qd,qN,qd,q3,q8]
def t10 : Plan := .split [qd,q8,q3c,qf,qf,e,qf,qf,qE,qf,q16,qd,e,q3,q8,qf,qh,qf,qf,qf,e,qf,q4A,qf,qf,q2d,q1I,qD,qf,qf,qf,qf,qf,q1E,q1S]
def t2 : Plan := .split [qN,t3,qN,qN,qA,qd,q0,qq,qN,qN,t5,qN,qN,qN,qN,qd,qN,qN,qk,qd,qJ,q7,q2,qk,qk,qd,q2A,qN,qN,qI,qI,qk,qd,q1L,q1Q,t10]
def t12 : Plan := .split [qd,q1r,q2D,qT,q2D,qV,q2D,q4R,q2D,qS,q2D,q2N,q2D,q2D,q2D]
def t13 : Plan := .split [qa,qf,qb,qE,q8,qE,e,q4G,qE,q3K,q2N,q2N,q4G,q2n,qV,ql,q8,q2N,q2N,e,q2D,e,e]
def t17 : Plan := .split [q2H,e,q3M,qE,e,qE,q1r,e,q2C,qh,q2C,e,e,e,e,q4X]
def t11 : Plan := .split [t12,qI,(layer 9 [(1,qd),(4,qb),(16,qS)]),qI,qB,qS,qI,qp,e,qI,qS,t13,qI,(u 7 1 q7),e,q1s,(layer 6 [(18,qS),(32,q34)]),qd,(layer 13 [(4,qf),(1,qd),(2,q1s)]),qa,(u 6 40 q2D),e,q4D,qI,qI,e,e,(layer 5 [(1,qf),(16,q4T)]),(layer 6 [(1,q34),(16,q2p)]),(layer 5 [(1,qT),(20,q1r)]),e,e,q4V,(layer 14 [(10496,q2D),(3,qV),(12,q2N)]),e,e,(layer 10 [(4,qf),(24,qE)]),e,(layer 5 [(16,q4R),(4,qf)]),qI,e,q2V,e,q3j,q2E,t17]
def t19 : Plan := .split [qO,qO,qK,qO,qd,qO,qO,qO,qO,qO,q4,qO,qn,qO,qO,qO,q4,q18,qO,e,qC,qC,qO,qO,qO]
def t20 : Plan := .split [qd,qf,qS,qf,qS,q19,qO,qf,qd,q1I,ql,qf,q19,qf,q19,e,qf,q1I,ql,qf,q18,q18,q1I,q1I,q18,q2d,qf]
def t18 : Plan := .split [q18,qN,t19,q18,qA,q18,t20,q18,q18,q18,q18,qu,q19,e,q19,q18,(layer 15 [(3,qO),(64,q1W),(8,qE)]),q20,q18,q18]
def t21 : Plan := .split [q4D,(layer 13 [(3,qO),(16,qV),(8,qb)]),(layer 15 [(129,qV),(6144,q4R),(16,q2N)]),q4R,q4R,e,e,e,(layer 8 [(82,q2D),(1,q4V)]),e,e]
def t43 : Plan := .split [qS,q1s,qS,qE,q2o,qE,qE,e,qV,q2D,qV,e,q2y,q4G,q2o,q2D,q2D,e,e,qT,e,e,q2D,e]
def t45 : Plan := .split [qS,e,qS,qE,q8,qE,qE,q3K,qV,q2N,qV,e,q4G,e,q8,q2N,q2N,e,q2D,e]
def t47 : Plan := .split [qE,(layer 13 [(896,qV),(4192,qS)]),e,qS,qV,qV,qV,q34,qS]
def t48 : Plan := .split [qT,q2H,qT,qV,q2D,qV,q1s,qX,qT,q4g,qT,e,qS,qX,e]
def t50 : Plan := .split [qd,qd,qV,q2S,qE,qB,q4G,e,qS,qS,q4g,qS,qE]
def t51 : Plan := .split [q4h,e,e,q1V,q1V,e,q4a,q4a,q1V,e,q1V,q1V,q1V,q1V,q1V,q4i,q1V,q1V,e,qE,q4i]
def t53 : Plan := .split [qS,q2x,qC,qE,q2n,qE,qV,e,qC,q36,q2C,e,q36,q36,e]
def t40 : Plan := .split [qS,qS,qS,qS,qB,q2n,t43,e,(layer 13 [(256,qX),(8,qb),(128,q4g)]),q2n,qS,qS,t45,(layer 7 [(5,qS),(10,qE),(64,qX)]),qK,e,(layer 13 [(534,qe),(1,qO)]),qS,qS,q1t,q4H,qT,e,(layer 12 [(7,qE),(64,qS)]),e,q2n,t47,e,t48,(layer 5 [(4,q1s),(16,q34)]),q4H,e,qX,(layer 4 [(7,qV),(8,q2n)]),qp,(layer 13 [(80,qS),(168,qE),(5,qV)]),(layer 7 [(2,q4G),(32,qX)]),(layer 6 [(24,qS),(32,q4P),(4,qe)]),t50,q2n,(layer 17 [(40,qV),(57344,qS),(3,qE)]),t51,e,q3j,q2E,t53]
def t55 : Plan := .split [q4H,(layer 9 [(72,q2y),(128,qS),(2,q2D)]),(layer 3 [(1,q34),(2,qS)]),(layer 9 [(1,qV),(128,q34),(4,q2N)]),q34,qS,e]
def t64 : Plan := .split [q3I,qp,(layer 13 [(256,qX),(8,qb),(128,q4g)]),qS,q1M,q4H,e,e,(u 4 1 qT),(u 10 1 qV),qB,e,e,e,e,e,q1V,e,q2S,e,q2C,e]
def t87 : Plan := .split [qa,qf,qb,qE,q1W,qE,q4G,qE,e,q2N,q2D,q4G,qS,qV,ql,q1W,q2D,q2D,e,q19,qV,qS,qS,qS,qV,e,e]
def t89 : Plan := .split [qV,q2D,qV,q2N,q2D,q2N,qf,q1r,qV,q2D,qV,q2N,q2p,qV,e,q2D]
def t91 : Plan := .split [q2C,qE,e,qE,qf,qE,q2N,q4W,q2N,q2N,e,e,q36,e,q1I,q4X,e,e,e,e,qE,q2C,e,e,e]
def t92 : Plan := .split [q3C,e,e,qf,q1V,e,q4c,q4c,q1V,q4i,q1V,q1V,q1V,q1V,q1V,q4c,q1V,q4Y,q1V,qE,e]
def t84 : Plan := .split [q2p,qS,(layer 7 [(33,qV),(80,qS),(4,qI)]),qS,qS,qV,t87,qS,qS,qV,qS,qV,qS,qV,e,(layer 11 [(1,q7),(2,qf)]),e,qV,qS,qS,qS,qS,(layer 12 [(90,qE),(33,qV),(4,qf)]),e,qS,qV,(layer 5 [(3,qE),(8,qV)]),q4V,t89,(layer 5 [(9,qV),(4,qf),(16,q2D)]),qS,qV,qV,e,qS,qV,e,qS,qS,qV,t91,(layer 9 [(13,qE),(18,qV),(384,q2N)]),t92,e,qS,qV,q3j]
def t95 : Plan := .split [qO,qO,qK,qO,qd,qO,qO,qO,qn,qO,qO,qO,qj,qC,qC,qO,e,qO,qO]
def t93 : Plan := .split [q3I,q15,(layer 15 [(19001,qd),(8262,qN),(256,q1q)]),q1t,qN,q1t,q18,t95,q1t,qA,(layer 5 [(1,qq),(4,qO),(2,qd)]),q3,q3,q3,q4j,(u 8 1 q7),q4j,q1t]
def t97 : Plan := .split [q3I,(layer 12 [(64,q2N),(1024,q1V),(1,qd)]),(layer 14 [(8,q2D),(4,qI),(2048,q2N)]),(layer 12 [(3,qO),(16,qV),(512,q2N)]),q2p,q2N,(layer 4 [(12,q2N),(1,qI)]),e,(layer 8 [(1,q4V),(198,q2D)]),e]
def t98 : Plan := .split [q18,qS,(layer 11 [(72,qV),(1,q2N)]),(layer 7 [(32,q1V),(1,qd)]),e,e,e,e,e,e,e]
def t103 : Plan := .split [qT,qT,q4R,qT,qT,qT,qE,qT,qT,qT,qT,qT,q2N,qT,q34,q34,q4G,q2p,qT,qT,qT,qO,qb]
def t104 : Plan := .split [ql,q4R,q4R,q4R,ql,q4Q,qT,q4k,qV,q4k,ql,q4k,q2N,q4k,e,e,q4k,q4k,q0]
def t105 : Plan := .split [q1O,q4U,q3I,q4U,qV,qV,qE,e,qT,qS,qV,qV,ql,ql,q3I,e,q4U,q4U,e,qV,qV,(layer 19 [(16514,qV),(40,qE)]),e,qS,qS]
def t106 : Plan := .split [e,e,e,q4R,q2D,qE,q4g,q34,e,q4R,e,q2D,q2D,q2D,qV,e,e,e,qF]
def t108 : Plan := .split [q1V,qE,q2D,qT,q2D,qV,q2D,q2D,q2D,qV,q2D,q2N,q2D,q2D,q2D,q1V,q2D,e,e,e,e,e,e,e,e,e,q2D,q2D,e,q2O,e,e,q2D,q2D,q2P,e,qF,qI,q2Q,e,q1L,qY,e]
def t99 : Plan := .split [qN,qI,qI,t103,e,qS,q2D,t104,e,t105,t106,qb,q2D,t108,q2D]
def t113 : Plan := .split [qE,qT,qB,q34,qB,qS,qE,qO,qO,qB,qE,qd,e,qS,q35,q34,e,qb,e,q2D,e,e,q2D,qC,e]
def t114 : Plan := .split [qE,qS,qS,qS,qS,q2y,qE,qd,qf,qV,qE,e,qS,qV,ql,qE,e,qS,qS,qS,e,e,qV,q2D,qV,e]
def t116 : Plan := .split [q1r,q1r,q2H,q1V,qE,q4G,qV,e,qV,qb,q1V,qI,q2D,e,e,e,e,q2D,q2H,q1V,qF,e,e,qU,e,e,e,qE,q1V,e,q1L,qY]
def t110 : Plan := .split [qN,qN,qI,qI,t113,e,qS,(u 1 1 q1s),(layer 14 [(16,qd),(1,qp),(12,qE)]),e,t114,(layer 8 [(17,qE),(130,q2D)]),qb,(u 1 1 qa),q34,(u 3 4 q1s),q2D,(u 4 8 qa),t116,(u 5 5 q2H)]
def t117 : Plan := .split [qA,qS,qB,(layer 15 [(64,qS),(4,q1r),(2064,q4R)]),q4H,q4H,q3I,(layer 13 [(3168,q2N),(16,q4H),(4,qV)]),q4H,(layer 11 [(260,q2N),(32,qT)]),(u 6 1 qS),q4H,qA]
def t118 : Plan := .split [qA,(layer 10 [(24,qd),(1,q2D),(32,qS)]),(layer 11 [(24,qV),(1028,qS),(1,q2N)]),e,e,q2p,e]
def t121 : Plan := .split [qT,qV,qE,q4V,q1O,e,q4O,e,ql,q4P,q4V,e,e,q36,q36,qA,qS]
def t119 : Plan := .split [q2p,(layer 15 [(16,q1O),(1,qT),(32,q2N)]),(layer 14 [(256,q2N),(68,ql),(1,qT)]),t121]
def t124 : Plan := .split [qE,qS,qS,qS,qS,qO,qf,qV,qE,q4j,q2y,e,ql,qS,qS,qS,q4j,e,q34,q36]
def t122 : Plan := .split [qK,(layer 12 [(81,qV),(768,qS),(8,qb)]),(layer 21 [(42,qB),(16,qO),(196608,qS)]),(layer 11 [(12,qO),(512,qS),(80,ql)]),t124,qS,qS]
def t126 : Plan := .split [q1r,e,qT,e,qV,q4E,q4H,q4H,q2N,q4T,q4T,e,e,e,q18]
def t125 : Plan := .split [q0,q3I,qp,t126,q4H,q4H,qS,q4H,q3I,(layer 13 [(3736,q2N),(257,qV),(64,qT)]),q4H,e,e,q4H,q0]
def t127 : Plan := .split [q0,(layer 12 [(4,qd),(1,q2D),(16,qb)]),qS,(layer 12 [(132,qV),(1,q2N)]),e,e,e,e,e]
def t129 : Plan := .split [q1t,(layer 12 [(16,qd),(1,q2D),(4,qS)]),(layer 6 [(45,qS),(2,qK),(16,q34)]),qS,(layer 3 [(1,q3K),(2,q4R)]),q3K,q3K,e,qS,(u 5 2 qf),qS]
def t132 : Plan := .split [qT,qT,q2N,qT,qT,qT,qE,qT,qT,qT,q4O,qT,qT,qT,q2N,qS,q2N,q2N,qT,qT,qT,qO,qS]
def t133 : Plan := .split [ql,q4l,q2N,q2N,qV,q4Q,ql,q4l,e,q4l,qT,q4l,qV,q4l,q2N,q2N,q4l,q4l,q0]
def t130 : Plan := .split [qS,qS,qS,(layer 23 [(82950,q2N),(136,qV),(1,q1O)]),q2p,qb,q2N,t132,q2p,qS,q2N,t133,q2p,q2p,q2N]
def t139 : Plan := .split [qE,qS,q2D,qS,q2y,qE,qd,qV,qE,q19,qB,qV,ql,q2D,q2D,qI,e,q19,q3K,q2N,q2p,e,e,qW,qd,e]
def t140 : Plan := .split [qE,qT,qS,qS,qS,qS,qE,qO,qO,qV,qE,qK,qB,qb,e,qS,qS,qS,qS,qS,q2N,q2D,e,qC,qS]
def t141 : Plan := .split [qV,qV,qV,q2C,qE,q2H,qb,qS,qV,e,q2C,qS,q2N,e,q2D,qS,qV,e,qV,q2C,q8,q3M,q19,qC,qV,q8,qE,q2C,e,qS,e]
def t136 : Plan := .split [qS,qS,qS,qS,t139,e,qb,(u 1 1 qa),t140,(layer 8 [(82,qS),(128,qC)]),qS,qS,(layer 14 [(48,q0),(1,qS),(12,qE)]),e,t141,(u 5 5 qV)]
def t143 : Plan := .split [q2D,q34,qT,q34,qO,qT,qB,qB,qB,qS,e,q2N,e,qB,qB]
def t144 : Plan := .split [q4G,qb,qa,qf,e,qE,q8,qE,qE,q35,qE,q2N,q2N,q35,ql,q2N,e,q35]
def t142 : Plan := .split [qN,qB,(layer 19 [(478137,qE),(64,q15)]),qB,qE,qB,qB,qE,t143,qB,(layer 11 [(12,qO),(64,qS),(1072,qB)]),qB,qp,qB,t144,qB,e,qu,e,e,e,qb,qT,e,qB,qB,e,e,(layer 18 [(143650,qC),(129,qO),(16,qd)]),e,qB,qB,e,e,(layer 11 [(65,qT),(12,q2N),(256,qV)]),e,qB,qB]
def t146 : Plan := .split [qd,q1s,qK,q1s,qV,qd,qV,q0,q1s,qV,qV,q3,q1s,q1s,q2D,q1s,qp,e,e,e,qS,qS,e,qA,qS,q4i,e,qS,qS,e,q36,q36]
def t147 : Plan := .split [qE,qb,qV,qV,qV,e,qV,e,e,e,qV,e,e,q2D,e,qS,qS,qS,q4i,e,q36]
def t148 : Plan := .split [qE,qb,q0,q8,e,qE,e,qE,q4F,e,e,e,ql,e,e,q34,q8,qS,qS,e]
def t149 : Plan := .split [q2y,qb,qV,qf,qV,qE,q2y,qE,qE,qS,qE,qS,qS,qS,ql,e,q4j,qS,qS,qS,qS,ql,q34,e,q36]
def t145 : Plan := .split [t146,t147,(layer 13 [(7281,qE),(2,q4R),(128,q2N)]),qE,t148,t149,q34,(u 3 1 qE),qb,q4j,e,e,e,qS,qS,qS,qS,(layer 5 [(2,q4m),(1,ql)])]
def t150 : Plan := .split [q0,qp,q18,q18,qp,(layer 15 [(24896,qp),(8,ql),(512,qS)]),qp,(layer 11 [(2,qd),(1288,qp),(32,qS)]),qp,qp,qS,qp,qp,(layer 17 [(2,qa),(8448,q2N),(34816,qp)]),qp,q18,e,e,qp,e,qd,(u 4 3 qd),qp,qp,qp,q3I,(layer 11 [(12,q2N),(256,qT)]),e,qp,qp,qp]
def t152 : Plan := .split [qN,qE,qE,q18,qE,qE,qE,qE,qO,qE,qE,qE,q19,qE,qE,e,qE,qE,q2y,e,qE,e,qE,qE,qE]
def t153 : Plan := .split [q2D,q2D,qS,qS,q2N,qS,qd,qV,qV,qT,qS,qV,qV,q4l,q2D,qS,qS]
def t154 : Plan := .split [e,q2N,e,qd,e,e,e,e,e,e,e]
def t155 : Plan := .split [ql,qS,qS,qE,qE,qB,qp,qp,e,e,e,e,e,e,q27,e,e]
def t151 : Plan := .split [qN,qS,t152,e,qE,e,q3I,qE,t153,e,(layer 13 [(5186,qS),(24,qd),(2208,qV)]),e,qB,qS,e,qp,(layer 10 [(604,qE),(2,q4R)]),e,e,(layer 12 [(1,q7),(288,q2N)]),e,(layer 13 [(4104,qd),(192,q1W)]),e,t154,e,(u 7 6 qd),(u 1 1 qd),e,(layer 15 [(65,qd),(17920,qW),(16,qf)]),e,(layer 22 [(6,qS),(88,q4U),(512,q1O)]),e,(u 9 323 q2N),(u 2 2 qf),q2y,e,(layer 15 [(16840,ql),(3,qE),(32,qf)]),(layer 12 [(2,qE),(33,ql),(8,qf)]),qd,e,q4H,(layer 6 [(4,qd),(1,qS)]),(layer 4 [(1,q1O),(4,q4H)]),(layer 2 [(1,q2y),(2,q1P)]),q4H,(u 5 4 q13),e,t155]
def t158 : Plan := .split [qE,qS,qE,qI,q2N,q2N,q4G,q2n,qV,ql,e,e,e,e,q1r,q2D,q1r,q2N,q2p,e,e,qb,e,e,e,e]
def t160 : Plan := .split [qS,qb,qS,qB,qO,qO,q2n,qE,e,qE,qE,qT,qE,e,e,e,ql,qb,q35,qT,e,qC,e,q2N,e,e]
def t161 : Plan := .split [qE,e,qE,qp,q0,q8,ql,qE,ql,qE,ql,e,ql,e,ql,qV,e,q8,e,q2N,e,ql]
def t156 : Plan := .split [qH,qb,t158,qb,q18,q9,qE,q4G,q4V,qb,qE,qb,qb,q2N,qb,q4G,t160,qb,qS,q4G,t161,qb,(layer 16 [(1,q3I),(324,q4U),(8,q2N)]),e,q2N,e,q35,e,e,qb,q4G]
def t165 : Plan := .split [qT,e,qO,qT,q2n,qI,e,q2D,e,qS,e,q2N,e,q2p,e]
def t166 : Plan := .split [qE,qb,qE,q1s,e,e,qE,qt,qE,e,q2D,e,e,q2y,q4G,e,q2e,e,e,e]
def t167 : Plan := .split [qE,e,qE,qS,e,q1M,e,e,qE,q8,qE,e,q2N,q2N,e,e,q4G,q2N,e,e,e,e]
def t168 : Plan := .split [qE,e,qE,qO,qS,e,e,e,e,qB,e,e,e,q8,e,e,e,e,e]
def t169 : Plan := .split [qS,e,qS,e,qV,q8,qV,e,q3I,qS,e,qS,e,e,e,q8,q3I,e,e,q4P,e,e,e]
def t170 : Plan := .split [qT,e,qT,q2D,q2D,e,qT,e,qT,qd,q4D,qS,q4d,e]
def t171 : Plan := .split [q2S,qE,e,e,e,e,qE,qE,e,qT,q2n,qp,q4G,q2x,e,e,e,e,e,e,e,q8,e,e,e,e,qE,e]
def t163 : Plan := .split [q0,qO,(layer 13 [(256,qX),(8,qb),(128,q4g)]),e,q2h,q2h,q4H,qT,t165,(layer 9 [(65,qS),(256,qT)]),(layer 9 [(2,qO),(32,qS),(8,qI)]),e,qp,qp,t166,e,q2x,e,t167,(layer 8 [(25,qE),(2,qS)]),qT,e,(layer 4 [(1,qO),(8,qS)]),t168,(u 6 6 qE),t169,q2e,t170,e,q3I,(layer 16 [(325,qT),(24,q2N),(6144,qV)]),e,(layer 10 [(2,q4G),(96,qE),(128,q4d)]),t171,(layer 7 [(9,qE),(2,qV)])]
def t174 : Plan := .split [qT,qS,qS,qS,q2N,qS,qO,qT,qV,qI,e,q2D,e,q4l,e,qS,qS]
def t176 : Plan := .split [qb,qS,q4G,qa,qf,e,qE,q1W,qE,qE,e,qE,q2D,q4O,e,ql,e,e,e,e,e,e]
def t172 : Plan := .split [qK,qO,qS,qS,(layer 19 [(442224,qE),(128,qd),(4,qA)]),q2x,qE,q2x,q3I,qT,qE,q2n,t174,q2x,(layer 11 [(1539,qS),(8,qO),(64,qI)]),q2x,qB,q2n,t176,q2x,q2x,q2n,e,qT,e,(layer 14 [(8,q1q),(11282,qC),(32,qd)]),e,q4V,(u 7 99 qS),(layer 7 [(4,qV),(8,q2O)]),e,(u 5 1 qf),(layer 10 [(68,qS),(2,qE),(8,qf)]),(layer 13 [(69,qT),(24,q2D),(128,qS)]),(layer 4 [(1,qS),(4,qd)]),e,e,q2x,q2n]
def t179 : Plan := .split [qV,qV,qK,e,qV,qd,qV,qd,e,q19,e,q0,e,qS,q2N,qS,e,q35,e,e,q2D,e,e,qp,qA,qS,q36,q36,qS,qS,q4i,e,e]
def t180 : Plan := .split [qE,e,qV,qV,qV,q2H,e,e,e,e,qS,q2N,e,q2D,e,qS,q36,q4i,e]
def t181 : Plan := .split [q2y,qB,qd,q2H,qE,qZ,qE,qE,qE,q2D,q34,qI,ql,q35,qZ,q34,q34,e,qW,qS,q2N,e,e]
def t182 : Plan := .split [e,e,q2q,e,q33,e,e,e,e,e,qp,e,q4j,e,qS,qS,q2N,qS,q35,q34,e,e,e]
def t183 : Plan := .split [qE,e,q0,q8,e,qE,q33,qE,e,e,e,e,ql,e,e,e,q8,qS,q2N,q34,e]
def t178 : Plan := .split [t179,t180,(layer 11 [(1841,qE),(64,q4R),(2,q2N)]),qE,t181,t182,t183,q2N,qS,q34,(u 4 8 qd)]
def t186 : Plan := .split [qS,qS,q2N,qS,q0,qV,qV,qI,e,q2D,e,qT,qS,qV,qV,qS,qS]
def t187 : Plan := .split [qE,e,qE,q4G,qa,qf,e,qE,q1W,qE,e,q2D,e,e,qb,qV,e,q3N,e,e,e,e]
def t188 : Plan := .split [ql,q2C,qE,qS,ql,qS,qE,q8,qE,ql,qV,ql,qV,qp,ql,q2x,qV,e,q8,e,e,ql,q1z,q1I,e,e,e,e,qE,q3C,q3F]
def t184 : Plan := .split [q0,ql,qS,ql,(layer 6 [(2,qd),(4,qO),(1,q0)]),(layer 6 [(2,qf),(4,qO)]),q3I,ql,t186,e,(layer 10 [(4,q0),(832,qS),(3,qE)]),e,qp,ql,t187,(layer 6 [(13,qE),(2,qf)]),q2x,ql,qS,e,q3N,q3I,(layer 7 [(16,qT),(96,q2N)]),e,e,e,(layer 15 [(321,ql),(24,q2D),(4096,qT)]),(layer 5 [(5,ql),(8,qf)]),q4P,e,t188,ql]
def t190 : Plan := .split [q2M,qd,q2M,q1v,q2M,qd,q2M,q2M,q2M,q3C,q1U,q1p,q2M,q1V,q1V,q2M,e,q1U,q1U,q1V,e,q1V,q1V,e,e,e,e,e,qN,q2M,qF,q2P,q1V,q2W,e,q1L,qY,e]
def t191 : Plan := .split [e,e,q1V,q4h,q4i,q1V,q3C,e,q1V,q1V,q1V,e,e,q1V,q1V,e,q1V,q1V,e,q1V,q1V,e,e,qI,q2R,q1V,q2a]
def t192 : Plan := .split [q1v,q1v,q4h,qd,q1V,q1V,q4I,q1V,e,e,q4h,q3C,e,e,q4I,e,e,e,e,q4h,qB]
def t193 : Plan := .split [q2M,q4B,q1V,q1Z,q1V,q1V,e,q1V,q4h,q4i,q3C,e,q1V,e,q1V,e,qd,q1V,q1V,e,q1V,e,e,qp]
def t194 : Plan := .split [q3C,qf,q3C,q1V,q3C,q1V,q1V,q3C,q1V,e,q3C,e,q3C,q4i,q3C,q4i,q3C,e,e,e,e,e,e,q4c,qd,e,e,e,q3C,ql]
def t195 : Plan := .split [q1p,q1V,q1p,q1V,qd,q1V,q1V,q1v,q1V,qd,q1V,q1f,q1V,q1V,q38,q1V,q1V,q1V]
def t197 : Plan := .split [q4h,e,q1v,q1v,q1V,q1V,q1V,q1V,q1V,e,e,q1V,q3C,e,q4i,q1V,q4a,q1V,e,e,e,q1V,q1V,e,e]
def t198 : Plan := .split [q3C,e,q1v,qf,e,q1V,e,q1V,q1V,q4I,q1V,e,e,e,q3C,q4i,q4I,e,e,e,e,e,e]
def t199 : Plan := .split [q3C,e,q3C,qf,q1V,q1V,q1V,q1V,q1V,e,q3C,q1V,q3C,q4i,e,q1V,q1V,e,e,e,q3C]
def t200 : Plan := .split [qE,qE,q2D,qE,qV,q4G,qE,qE,qE,qE,qE,qE,qV,qE,qE,qE,qE,qE,q2N,qE,qE,qS,qV,qE,q1V]
def t189 : Plan := .split [t190,t191,qN,q1V,q2P,q1V,(layer 5 [(1,q2P),(2,q4I)]),(layer 7 [(1,q2M),(18,q1V)]),t192,q4i,t193,t194,e,q3V,q1V,t195,q1V,q4J,q1V,q4a,q4i,(layer 15 [(8501,q1V),(64,q4a)]),q1V,(layer 18 [(198325,q1V),(320,q4a)]),q1V,q4Z,(layer 9 [(4,q3J),(144,q1V)]),t197,t198,q4i,t199,t200,e]
def t202 : Plan := .split [q1V,qE,qF,qF,qd,qF,qO,qG,qd,qF,q0,qG,q13,qG,qW,qF,q1V,qG,qG,q1N,q1n,qU,qU,q1l,q2G,q2F,qU,qU,qU,q2K,qN,qG,q2M,q2D,qI,qU,qU,q1L,qY,e]
def t203 : Plan := .split [q1V,q1V,e,qd,e,e,qf,e,q1m,e,e,e,q2M,q2M,e,qd,e,e,qg,qh]
def t204 : Plan := .split [q1V,qE,q1r,q1r,q2H,q4G,qV,e,qV,qb,q1V,qF,e,qU,e,e,e,q1V,q2D,e,e,e,e,e,q2D,qE,q1V,e,q1L,qY]
def t206 : Plan := .split [q1V,qE,q0,q8,e,qE,qE,q4k,e,e,qp,qV,ql,qb,q4k,e,qp,q23,e,qd,q8,qp,qp,e,e,qE,q1V]
def t207 : Plan := .split [ql,q4G,q13,qf,qV,qE,ql,qE,qE,ql,qE,qS,ql,qS,ql,qS,ql,qV,ql,ql,q3d,e,e,q1W,e,e,e,qd,e,e,e,ql,q3C]
def t209 : Plan := .split [qE,q1V,e,qd,e,e,q4I,e,q4a,e,e,e,e,e,q4c,e,q2P,e]
def t210 : Plan := .split [qE,q1V,qd,qd,e,e,q4i,e,e,q4h,e,e,q1V]
def t211 : Plan := .split [ql,q3C,e,qf,e,q1V,q3W,q1V,q1V,q4h,q1V,q4c,q4c,q4h,e,q4i,e,q4c,e,q4h]
def t212 : Plan := .split [e,e,e,q2N,q2N,e,e,q4c,q4c,e,qf,e,e,q4L,e,e]
def t201 : Plan := .split [t202,t203,t204,(u 5 9 q1V),qN,qE,q4R,e,qE,e,qI,qI,qb,e,qS,t206,(u 7 33 q1V),t207,(layer 9 [(128,q1U),(1,q4h),(8,q4b)]),(layer 7 [(3,qI),(12,qE),(16,qB)]),q1l,q1l,q1V,e,(layer 7 [(41,q1V),(4,q4c),(2,q4a)]),q1V,t209,(u 9 3 qE),t210,e,e,q4i,e,e,(u 12 35 q1V),t211,(layer 6 [(1,ql),(2,qf)]),qd,e,(layer 19 [(5,q1l),(5120,q10),(2064,qd)]),e,e,e,q4L,e,e,e,e,e,t212,(layer 5 [(16,qf),(2,q2H)]),e,(layer 10 [(64,q4e),(16,qf),(1,ql)]),e,(layer 11 [(1,ql),(16,qf),(64,q4b)])]
def t214 : Plan := .split [qT,q34,qd,q2V,q2V,e,e,qS,e,q4f,e,q2Q,e]
def t215 : Plan := .split [qT,qS,q1E,qV,qV,q2U,e,q4f,e,e,e,qS,qS]
def t216 : Plan := .split [e,qd,qV,q2S,e,q2S,q2S,q2S,qS,e,qS,qp,q2S,e,e,e,e,e,e,e,q1i,e,e,q3F,e,e,e,q2y]
def t217 : Plan := .split [q4f,q1E,q1E,e,q2S,qC,q2S,q2S,q4f,q2S,q4f,q4f,q4f,e,e,e,e,q4f]
def t219 : Plan := .split [e,qU,e,e,qd,q2S,q2S,e,q2S,q2U,e,qp,q3F,e,e,q2R,e,q2R,q2R,q2R,e,e,e,e,e,e,e,e,e,e,e,e]
def t213 : Plan := .split [q2V,q2S,(layer 11 [(1632,qT),(128,qS),(2,qV)]),q2V,(layer 17 [(49152,qS),(56,q2S),(1,qd)]),(layer 18 [(33440,qS),(5,qV),(8448,qT)]),q2V,q2S,q2V,q2S,q2V,q2S,t214,q2V,q2V,q2S,q2V,q2S,t215,q2V,qp,t216,t217,(layer 19 [(24784,q2S),(1280,qS),(2,q1E)]),(layer 12 [(2811,qE),(4,q2D),(256,q2N)]),q2W,t219]
def t221 : Plan := .split [qE,qO,q4n,q2S,e,qT,e,e,e,qp,e,q3F,e,e,qT,e,qC,q34,qS,qS,q2S]
def t222 : Plan := .split [q4n,qO,qV,q2S,q4j,q2S,qT,qS,qS,qS,qS,q4n,e,q3F,q4n,qC,qS,qS,q34,e,q36]
def t220 : Plan := .split [q10,qE,q2p,(layer 12 [(6,qd),(1408,qS),(512,q4g)]),qb,(layer 17 [(368,qE),(10,qV),(2048,qB)]),q2V,q2S,(layer 23 [(168,q2S),(3145728,qS),(256,q34)]),t221,t222,(layer 15 [(2,qO),(64,q1I),(16400,qd)]),e,q4j,e,e,e,q34,e,(u 12 1045 qT),e,qS,qS,qS,qS,qp,e,e,e,q4i,e]
def t224 : Plan := .split [q1Z,qg,qg,qT,e,e,e,e,e,q4o,e,q1L,q1L]
def t226 : Plan := .split [q1L,q1V,q1Z,q1V,qg,q1V,q1L,qg,q1L,qg,q1V,q1V,q1V,e,q1V,q1V,e,q1V,e,e,qE,qg]
def t223 : Plan := .split [q18,q3j,q3j,q3j,t224,q3j,q3j,(layer 3 [(1,qT),(2,qg)]),q3j,q3I,(layer 13 [(8048,q4o),(8,qg),(128,qT)]),q3j,qB,e,q1L,(layer 16 [(3,q1S),(35328,q3l),(40,qE)]),e,e,t226,q1L,q3m,e]
def t234 : Plan := .split [q2Z,q2N,q2E,qh,q4W,q27,q4W,q4M,q4W,q36,q4W,e,q4W,q4W,q4W]
def t236 : Plan := .split [e,q27,e,q2C,qf,q2C,q2C,q27,q2C,q27,q27,q27,q2x,q27,q2x,q27,e,e,e,qY,e,q1I,e,e,e,q27,ql]
def t237 : Plan := .split [q2l,q8,e,q2C,q1I,q2C,q2C,q2N,q2C,e,e,e,qh,e,e,q36,q1I,q2N,e,q4M,q36,q36,e,e,e,e,e,q36,q36,q36,e,e]
def t238 : Plan := .split [q2l,q8,q2C,q2C,q1b,q2C,q2C,e,e,q2C,qh,e,e,q36,q1b,q2C,e,q2C,q2C,q2C,e,q2C,e,e,e,e,e]
def t240 : Plan := .split [q2N,e,q27,e,qh,qh,qh,q4M,e,q36,e,e,e,qY,qY]
def t243 : Plan := .split [e,q2x,q2l,q8,q2C,q2C,q2C,q2C,q2C,e,e,q2C,qh,e,q36,q2C,q36,q2C,e,e,e,qE]
def t244 : Plan := .split [qV,qE,qE,qE,qE,qE,q2N,qE,q2y,q4G,qS,qV,qE,q2D,qE,qV,qE,q2C,q36]
def t245 : Plan := .split [q26,qf,e,q2C,q8,q2C,q2C,q4X,q2C,q2N,q2N,e,qh,q49,q36,q36,q27,qV,q4W,qV,e,q36]
def t229 : Plan := .split [q3,q2E,q2E,q2C,q2E,q2C,t234,q2E,qY,t236,t237,q36,t238,q2E,q2C,q2E,q2C,q2E,q2C,t240,q2E,q2E,q2C,q36,q2E,q2E,q2C,qY,q36,qY,t243,t244,t245,q3x,qY,q3z,q36,(.cut 4042322160)]
def t254 : Plan := .split [q2C,qE,qV,qV,qV,q2H,qb,qS,qV,e,qV,q2C,q8,q3M,q19,qC,qV,q8,q2C,qS,q2N,e,q2D,qS,qV,e,qE,q2C,e,qS,e]
def t256 : Plan := .split [q26,qf,qf,qf,q8,qf,qf,q1t,qf,qC,qf,e,qf,q8,qf,qf,qf,q2N,qf,q17,qf,qf,qf,q1I,qf,qf,qf,q1E,q1b]
def t257 : Plan := .split [qE,q2N,qE,qE,qE,qE,q4R,qE,q4R,qE,qE,qV,qE,qE,q2N,q2N,q2N,q2N,qE,e,e,qE,qE,qE,q2C,q2N,qE,q1V,q4e,q2S,e,qE]
def t261 : Plan := .split [q49,q4G,qd,q2H,qE,e,qE,qE,qE,qI,e,qI,qB,qV,ql,q2y,q49,e,e,q8,e,q2N,e,qd,e,e,e,qb,e,qh,e,qg]
def t262 : Plan := .split [qh,q2y,qS,ql,qS,qE,qf,qE,qE,ql,qE,qV,ql,qV,qb,ql,qb,qV,e,ql,e,e,e,q3,e,q2N,q1I,e,e,e,ql]
def t263 : Plan := .split [qh,e,qf,e,q4W,q2x,e,q27,e,q3,e,q2N]
def t264 : Plan := .split [q36,qV,qO,qO,qS,qE,q1I,qE,qE,qT,qE,qV,e,qV,qB,qb,e,q2n,qT,q36,q36,e,q8,e,q2N,e,e,e,e,qS,q36,q36,e,e]
def t265 : Plan := .split [q36,q8,q1I,q2N,e,q36,q1I,q2N,e,q2x,q36,q8,e,q2N]
def t266 : Plan := .split [q2C,qE,q0,q8,e,qE,q1b,qE,q2N,e,e,e,ql,qb,e,qV,ql,q8,e,q2N,e,q1z,e,e,e,e,e,qE,q2C,e,e]
def t269 : Plan := .split [qE,q2C,q2N,q2N,q4W,q2N,qh,q2N,q2N,q2N,q4M,q2N,q2N,q2N,e,q2N,q2N,q2N]
def t270 : Plan := .split [qE,q2C,q26,q26,e,qh,q49,e,q36,e,q2C]
def t272 : Plan := .split [q49,qh,e,qf,e,q2C,q8,q2C,q2C,q49,q2C,q2N,q2N,q49,e,q36,e,e,e,e,qY]
def t275 : Plan := .split [qE,q2C,q2l,q8,q27,q2C,q27,q2C,q27,e,q27,e,qh,e,q27,q36,q4W,e,e,q2C,qE]
def t277 : Plan := .split [q2N,e,q2N,qV,q2D,q4W,e,e,e,q2N,e,q2N,qf,e,e,q36,e,e]
def t278 : Plan := .split [qB,q2x,qh,q49,qf,e,q4X,e,q36,qV,qC,e,e]
def t279 : Plan := .split [e,q2x,q27,e,q8,e,e,e,qS,e,q36,e,qV,q8,q2C,e]
def t280 : Plan := .split [q4h,e,e,qh,e,qf,e,e,q4Y,e,e,q4i,q2a,e,q2a,q2a,e,q2a,e,e,e,e,e,e,q3A,e,e,e,q36]
def t281 : Plan := .split [q4G,q2y,q27,qh,e,qf,e,e,q3C,qh,e,e,e,e,e,q3y,e,e]
def t282 : Plan := .split [q36,q36,qC,q36,qV,e,qV,q3F,q1i,qC,q43,q43,e,q43,e,e,e,e,e,e,e,e,e,e,q36,e]
def t283 : Plan := .split [e,e,e,e,e,q2C,q8,q2C,e,e,e,e,e,e,e,e,e,q2X,e,e,e,e,e,e]
def t251 : Plan := .split [q3,q3,t254,(layer 9 [(129,q2C),(264,q2N),(64,q8)]),q15,t256,qE,e,t257,q2N,qE,e,qS,(layer 11 [(3,q2C),(1040,q2N),(128,q2x)]),qS,(layer 3 [(1,q2C),(2,q8)]),t261,(layer 13 [(1026,q8),(4232,q2N),(1,q49)]),t262,t263,t264,t265,qS,q36,t266,(layer 12 [(2120,q2N),(1025,q2C),(36,q1b)]),q2E,q1t,q2C,e,q2E,(layer 20 [(10912,q4X),(3,qV),(32776,q8)]),q2C,(layer 6 [(33,qV),(2,q8)]),t269,q2N,t270,(layer 2 [(2,qf),(1,qE)]),qY,e,t272,(layer 7 [(2,qf),(48,q2N),(8,q4X)]),q2x,q2x,q36,q36,t275,(layer 9 [(34,q8),(1,qE),(256,q4W)]),q2d,e,q36,q36,(layer 24 [(642,q2N),(4214848,q4X),(32,q2C)]),e,t277,e,(layer 19 [(642,q2N),(4,qV),(1,qE)]),e,q36,q36,(layer 20 [(2068,q4W),(642,q2N),(1,qE)]),e,t278,q36,e,t279,t280,t281,t282,q36,t283]
def s1 := mv rb 1604
def s2 := mv s1 2080
def s11 := mv s1 3104
def s18 := mv s1 2336
def s21 := mv s1 3360
def s40 := mv s1 3120
def s55 := mv s1 3376
def s64 := mv s1 3136
def s84 := mv s1 3152
def s93 := mv s1 2384
def s97 := mv s1 3408
def s98 := mv s1 3105
def s99 := mv s1 2337
def s110 := mv s1 3361
def s117 := mv s1 2097
def s118 := mv s1 3121
def s119 := mv s1 2353
def s122 := mv s1 3377
def s125 := mv s1 2113
def s127 := mv s1 3137
def s129 := mv s1 3153
def s130 := mv s1 2385
def s136 := mv s1 3409
def s142 := mv s1 3122
def s145 := mv s1 3378
def s150 := mv s1 3138
def s151 := mv s1 3154
def s156 := mv s1 3410
def s163 := mv s1 3139
def s172 := mv s1 3155
def s178 := mv s1 3411
def s184 := mv s1 3156
def s189 := mv s1 546
def s201 := mv s1 1570
def s213 := mv s1 563
def s220 := mv s1 1587
def s223 := mv s1 580
def s229 := mv s1 597
def s251 := mv s1 1621
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h40 : Safe ct 10 s40 := viaPlan t40
set_option maxHeartbeats 1200000 in
theorem h55 : Safe ct 10 s55 := viaPlan t55
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h93 : Safe ct 10 s93 := viaPlan t93
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h98 : Safe ct 10 s98 := viaPlan t98
set_option maxHeartbeats 1200000 in
theorem h99 : Safe ct 10 s99 := viaPlan t99
set_option maxHeartbeats 1200000 in
theorem h110 : Safe ct 10 s110 := viaPlan t110
set_option maxHeartbeats 1200000 in
theorem h117 : Safe ct 10 s117 := viaPlan t117
set_option maxHeartbeats 1200000 in
theorem h118 : Safe ct 10 s118 := viaPlan t118
set_option maxHeartbeats 1200000 in
theorem h119 : Safe ct 10 s119 := viaPlan t119
set_option maxHeartbeats 1200000 in
theorem h122 : Safe ct 10 s122 := viaPlan t122
set_option maxHeartbeats 1200000 in
theorem h125 : Safe ct 10 s125 := viaPlan t125
set_option maxHeartbeats 1200000 in
theorem h127 : Safe ct 10 s127 := viaPlan t127
set_option maxHeartbeats 1200000 in
theorem h129 : Safe ct 10 s129 := viaPlan t129
set_option maxHeartbeats 1200000 in
theorem h130 : Safe ct 10 s130 := viaPlan t130
set_option maxHeartbeats 1200000 in
theorem h136 : Safe ct 10 s136 := viaPlan t136
set_option maxHeartbeats 1200000 in
theorem h142 : Safe ct 10 s142 := viaPlan t142
set_option maxHeartbeats 1200000 in
theorem h145 : Safe ct 10 s145 := viaPlan t145
set_option maxHeartbeats 1200000 in
theorem h150 : Safe ct 10 s150 := viaPlan t150
set_option maxHeartbeats 1200000 in
theorem h151 : Safe ct 10 s151 := viaPlan t151
set_option maxHeartbeats 1200000 in
theorem h156 : Safe ct 10 s156 := viaPlan t156
set_option maxHeartbeats 1200000 in
theorem h163 : Safe ct 10 s163 := viaPlan t163
set_option maxHeartbeats 1200000 in
theorem h172 : Safe ct 10 s172 := viaPlan t172
set_option maxHeartbeats 1200000 in
theorem h178 : Safe ct 10 s178 := viaPlan t178
set_option maxHeartbeats 1200000 in
theorem h184 : Safe ct 10 s184 := viaPlan t184
set_option maxHeartbeats 1200000 in
theorem h189 : Safe ct 10 s189 := viaPlan t189
set_option maxHeartbeats 1200000 in
theorem h201 : Safe ct 10 s201 := viaPlan t201
set_option maxHeartbeats 1200000 in
theorem h213 : Safe ct 10 s213 := viaPlan t213
set_option maxHeartbeats 1200000 in
theorem h220 : Safe ct 10 s220 := viaPlan t220
set_option maxHeartbeats 1200000 in
theorem h223 : Safe ct 10 s223 := viaPlan t223
set_option maxHeartbeats 1200000 in
theorem h229 : Safe ct 10 s229 := viaPlan t229
set_option maxHeartbeats 1200000 in
theorem h251 : Safe ct 10 s251 := viaPlan t251
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h11 (one h18 (one h21 (group [qK] (one h40 (group [qA] (one h55 (group [q0] (one h64 (group [qM] (one h84 (one h93 (one h97 (group [(.cut 5764695487991050240)] (one h98 (one h99 (one h110 (one h117 (one h118 (one h119 (one h122 (one h125 (one h127 (group [(.cut 263886817259520)] (one h129 (one h130 (one h136 (one h142 (one h145 (one h150 (one h151 (one h156 (one h163 (one h172 (one h178 (one h184 (one h189 (one h201 (one h213 (one h220 (one h223 (one h229 (one h251 done))))))))))))))))))))))))))))))))))))))))))))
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
theorem node : Bank.SubRefute INP_ALL 17361641481138401520 12 := by
  apply @rootsBound ct 12 [rb]
  · intro s hs; have eq : s = rb := List.mem_singleton.mp hs; subst s
    exact childSafe after0 (by decide +kernel)
  · exact (ball_cons F930 (ball_cons F931 (ball_cons F932 (ball_cons F933 (ball_cons F934 (ball_cons F935 (ball_cons F936 (ball_cons F937 (ball_cons F938 (ball_cons F939 (ball_cons F940 (ball_cons F941 (ball_cons F942 (ball_cons F943 (ball_cons F944 (ball_cons F945 (ball_cons F946 (ball_cons F947 (ball_cons F948 (ball_cons F949 (ball_cons F950 (ball_cons F951 (ball_cons F952 ball_nil)))))))))))))))))))))))
  all_goals decide +kernel
end A.Pivot
namespace A
def lastCut : List Supports.Claim := [⟨17361641481138401520,INP_ALL,12⟩]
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
