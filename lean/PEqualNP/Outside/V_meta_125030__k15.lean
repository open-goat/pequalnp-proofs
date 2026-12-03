import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_125030__k15_aux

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

end Por

section Lists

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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K) :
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
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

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

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 19491975612

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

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

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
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

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (19491975612 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
end CircP

def onlyInversion (mask inverter input : Nat) : Finset Nat :=
  (uopM mask input).filter (· = inverter)

theorem broaden_trace {M inverter target : Nat} {zs : List Nat} {s : Finset Nat}
    (trace : liveTrace (bopM M) (onlyInversion M inverter) target zs s) :
    liveTrace (bopM M) (uopM M) target zs s := by
  induction zs generalizing s with
  | nil => exact trace
  | cons z zs ih =>
    rcases trace with ⟨next, ⟨a,r,h,hf,hS,hn⟩, after⟩
    refine ⟨next, ⟨a,r, ?_,hf,hS,hn⟩, ih after⟩
    rcases h with hb | ⟨w,hw,hu⟩
    · exact Or.inl hb
    · exact Or.inr ⟨w, hw, (Finset.mem_filter.mp hu).1⟩

theorem no_unary_trace {M inverter target : Nat} {zs : List Nat} {s : Finset Nat}
    (trace : liveTrace (bopM M) (onlyInversion M inverter) target zs s)
    (absent : inverter ∉ zs) :
    liveTrace (bopM M) (fun _ => ∅) target zs s := by
  induction zs generalizing s with
  | nil => exact trace
  | cons z zs ih =>
    rcases trace with ⟨next, ⟨a,r,h,hf,hS,hn⟩,after⟩
    refine ⟨next, ⟨a,r, ?_,hf,hS,hn⟩, ih after (fun hm => absent (List.mem_cons_of_mem _ hm))⟩
    rcases h with hb | ⟨w,hw,hu⟩
    · exact Or.inl hb
    · exact (absent (List.mem_cons.mpr (Or.inl (Finset.mem_filter.mp hu).2.symm))).elim

def binaryKids (cell pairs guard budget : Nat) (st : St) : List St :=
  let count := lenW st.ws
  let maxWires := Nat.succ budget
  if Nat.beq count (Nat.succ maxWires) then
    if Nat.beq (ncuts false st.ws) pairs then
      kidsBOuter cell pairs guard false maxWires count st.ls st.pz st.ws st.ws [] 0
    else []
  else kidsBOuter cell pairs guard true maxWires count st.ls st.pz st.ws st.ws [] 0

def unaryKids (cell pairs guard budget : Nat) (st : St) : List St :=
  let count := lenW st.ws
  let maxWires := Nat.succ budget
  if Nat.beq count (Nat.succ maxWires) then []
  else kidsU cell pairs guard true maxWires count st.ls st.pz st.ws st.ws [] 0

def avMOf (raw : List Nat) (mask : Nat) : Finset Nat :=
  (raw.map (· &&& mask)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ mask)

theorem project_inputs {raw : List Nat} {mask : Nat} {s : Finset Nat}
    (included : s ⊆ avMOf raw CELL_FULL) (sub : CELL_FULL &&& mask = mask) :
    ∀ w ∈ s, inAvailM mask (avMOf raw mask) (w &&& mask) := by
  intro w hw
  obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := by
    simpa only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] using included hw
  rw [Nat.and_assoc, sub]
  by_cases h0 : u &&& mask = 0
  · exact Or.inl h0
  by_cases h1 : u &&& mask = mask
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))

def checkNodeOf (raw : List Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  raw.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (raw.map (fun x => Nat.land x M)).contains w.tt)

def exactWire (lanes : List (Nat × Nat)) (wire : W) : W :=
  let a := packFlatA wire.tt lanes
  let b := packFlatB wire.tt lanes
  { wire with a := a, b := b, c := Nat.lor a b }

def tightenHead (lanes : List (Nat × Nat)) (state : St) : St :=
  match state.ws with
  | [] => state
  | w :: tail =>
    let update := exactWire lanes w
    ⟨state.ls, Nat.sub state.pz (Nat.sub update.c w.c), update :: tail⟩

lemma laneVal_packFlatA (tt : Nat) (lanes : List (Nat × Nat)) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (packFlatA tt lanes) l =
      if Nat.land tt (lanes.getD l (0,0)).1 = 0 then 1 else 0 := by
  induction lanes generalizing l with
  | nil => simp at hl
  | cons lane tail ih =>
    cases l with
    | zero =>
      rw [laneVal_zero]
      simp only [packFlatA, List.getD_cons_zero, land_eq]
      by_cases h : tt &&& lane.1 = 0 <;> simp [Nat.beq_eq, h]
    | succ l =>
      rw [laneVal_succ]
      have h : ((if Nat.beq (Nat.land tt lane.1) 0 then 1 else 0) +
          64 * packFlatA tt tail) / 64 = packFlatA tt tail := by
        split_ifs <;> omega
      simp only [packFlatA, List.getD_cons_succ]
      rw [h]
      exact ih l (by simpa using hl)

lemma laneVal_packFlatB (tt : Nat) (lanes : List (Nat × Nat)) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (packFlatB tt lanes) l =
      if Nat.land tt (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1 then 1 else 0 := by
  induction lanes generalizing l with
  | nil => simp at hl
  | cons lane tail ih =>
    cases l with
    | zero =>
      rw [laneVal_zero]
      simp only [packFlatB, List.getD_cons_zero, land_eq]
      by_cases h : tt &&& lane.1 = lane.1 <;> simp [Nat.beq_eq, h]
    | succ l =>
      rw [laneVal_succ]
      have h : ((if Nat.beq (Nat.land tt lane.1) lane.1 then 1 else 0) +
          64 * packFlatB tt tail) / 64 = packFlatB tt tail := by
        split_ifs <;> omega
      simp only [packFlatB, List.getD_cons_succ]
      rw [h]
      exact ih l (by simpa using hl)

lemma exactWire_valid {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) : WWF M pairs lanes (exactWire lanes w) :=
  ⟨valid.sub, valid.hlo, valid.hhi, valid.hs1, valid.hs0,
    packFlatA_bitLane w.tt lanes, packFlatB_bitLane w.tt lanes, rfl⟩

lemma exactWire_c_lane (lanes : List (Nat × Nat)) (w : W) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (exactWire lanes w).c l =
      if isFlatOn (lanes.getD l (0,0)).1 w.tt then 1 else 0 := by
  rw [show (exactWire lanes w).c = packFlatA w.tt lanes ||| packFlatB w.tt lanes from rfl]
  rw [laneVal_lor, laneVal_packFlatA w.tt lanes l hl, laneVal_packFlatB w.tt lanes l hl]
  simp only [land_eq, isFlatOn_iff]
  have combine (a b : Prop) [Decidable a] [Decidable b] :
      ((if a then 1 else 0 : Nat) ||| (if b then 1 else 0)) = (if a ∨ b then 1 else 0) := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  exact combine _ _

lemma exactWire_c_mono {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) (l : Nat) (hl : l < lanes.length) :
    laneVal w.c l ≤ laneVal (exactWire lanes w).c l := by
  have old := (WWF_c_bitLane valid).2 l hl
  rw [exactWire_c_lane lanes w l hl]
  by_cases flat : isFlatOn (lanes.getD l (0,0)).1 w.tt = true
  · rw [ite_eq_left flat]; exact old.1
  · have h0 : laneVal w.c l = 0 := by
      by_contra h
      exact flat (old.2 (by have := old.1; omega))
    rw [ite_eq_right flat, h0]

lemma tightened_valid {M : Nat} {pairs lanes : List (Nat × Nat)} {s : St}
    (valid : ∀ w ∈ s.ws, WWF M pairs lanes w) :
    ∀ w ∈ (tightenHead lanes s).ws, WWF M pairs lanes w := by
  intro w mem
  obtain ⟨rank, allowance, wires⟩ := s
  cases wires with
  | nil => exact valid w mem
  | cons head tail =>
    have hm : w ∈ exactWire lanes head :: tail := mem
    rcases List.mem_cons.mp hm with rfl | other
    · exact exactWire_valid (valid _ (by simp))
    · exact valid w (List.mem_cons_of_mem _ other)

lemma tightened_same (lanes : List (Nat × Nat)) (s : St) :
    (tightenHead lanes s).ws.map W.tt = s.ws.map W.tt := by
  rcases s with ⟨rank, allowance, wires⟩
  cases wires <;> rfl

section Fresh

variable {α : Type} [DecidableEq α]

def countFresh : List α → Finset α → Nat
  | [], _ => 0
  | z :: zs, seen => (if z ∈ seen then 0 else 1) + countFresh zs (insert z seen)

theorem countFresh_le (zs : List α) (seen : Finset α) : countFresh zs seen ≤ zs.length := by
  induction zs generalizing seen with
  | nil => rfl
  | cons z zs ih =>
    have h := ih (insert z seen)
    by_cases hz : z ∈ seen <;> simp only [countFresh, hz, ↓reduceIte, List.length_cons] <;> omega

theorem countFresh_lt {zs : List α} {seen : Finset α}
    (collision : (∃ z ∈ zs, z ∈ seen) ∨ ¬ zs.Nodup) :
    countFresh zs seen < zs.length := by
  induction zs generalizing seen with
  | nil => simp at collision
  | cons z zs ih =>
    by_cases h : z ∈ seen
    · have hl := countFresh_le zs (insert z seen)
      simp only [countFresh, h, ↓reduceIte, List.length_cons]
      omega
    · have tailCollision : (∃ w ∈ zs, w ∈ insert z seen) ∨ ¬ zs.Nodup := by
        rcases collision with ⟨w, hw, hm⟩ | dup
        · rcases List.mem_cons.mp hw with rfl | ht
          · exact (h hm).elim
          · exact Or.inl ⟨w, ht, Finset.mem_insert_of_mem hm⟩
        · by_cases hz : z ∈ zs
          · exact Or.inl ⟨z, hz, Finset.mem_insert_self _ _⟩
          · exact Or.inr (fun hnd => dup (List.nodup_cons.mpr ⟨hz, hnd⟩))
      have hl := ih tailCollision
      simp only [countFresh, h, ↓reduceIte, List.length_cons]
      omega

theorem liveTrace_replay {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {s seen : Finset α} (trace : liveTrace bop uop goal zs s) (included : s ⊆ seen) :
    build bop uop goal (countFresh zs seen) seen := by
  induction zs generalizing s seen with
  | nil =>
    change s = {goal} at trace
    exact included (trace ▸ Finset.mem_singleton_self _)
  | cons z zs ih =>
    rcases trace with ⟨_, ⟨op, rest, edge, _, hStart, rfl⟩, tailTrace⟩
    have hRest : rest ⊆ seen := Finset.Subset.trans (hStart ▸ Finset.subset_union_right) included
    have tail := ih tailTrace (Finset.insert_subset_insert z hRest)
    by_cases hz : z ∈ seen
    · simpa [countFresh, hz, Finset.insert_eq_of_mem hz] using tail
    · have nextCount : countFresh (z :: zs) seen = countFresh zs (insert z seen) + 1 := by
        simp [countFresh, hz, Nat.add_comm]
      rw [nextCount]
      rcases edge with ⟨a, b, hab, rfl, hx⟩ | ⟨a, rfl, hx⟩
      · exact Or.inr (Or.inl ⟨a, included (hStart ▸ Finset.mem_union_left _ (by simp)),
          b, included (hStart ▸ Finset.mem_union_left _ (by simp)), hab, z, hx, tail⟩)
      · exact Or.inr (Or.inr ⟨a, included (hStart ▸ Finset.mem_union_left _ (by simp)), z, hx, tail⟩)

end Fresh

lemma tightened_rank (lanes : List (Nat × Nat)) (s : St) :
    (tightenHead lanes s).ls = s.ls := by
  rcases s with ⟨rank, allowance, wires⟩
  cases wires <;> rfl

def listedInputs (raw : List Nat) (mask : Nat) : List Nat :=
  (raw.map (· &&& mask)).filter (fun w => w != 0 && w != mask)

lemma listedInputs_member {raw : List Nat} {mask x : Nat}
    (member : x ∈ listedInputs raw mask) : x ∈ avMOf raw mask := by
  simp [listedInputs, avMOf] at member ⊢
  tauto

def tightenedChild (raw : List Nat) (lanes : List (Nat × Nat)) (guard : Nat) (c : St) : Option St :=
  if raw.contains c.ls then none else
    let c' := tightenHead lanes c
    if Nat.beq (Nat.land c'.pz guard) guard then some c' else none

lemma ncuts0_of_binary {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (fun _ => ∅) target zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) (by intro a z hz; simp at hz) h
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

def backwardCuts (ws : List W) : Nat :=
  List.rec 0 (fun w _ tail => Nat.lor (Nat.land w.hi w.s1) tail) ws

def pairRows (cell target : Nat) : List Nat :=
  (List.range NM).filter fun p => cell.testBit p && target.testBit p

def pairColumns (cell target : Nat) : List Nat :=
  (List.range NM).filter fun q => cell.testBit q && !target.testBit q

def pairRowBits (width mask row : Nat) (word : Nat) : Nat :=
  Nat.land (Nat.shiftRight word (row * width)) mask

def forcedPairColumns (width mask missing : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun row _ tail => Nat.lor (pairRowBits width mask row missing) tail) rows

def inversionRectangle (height width allPairs : Nat) (s : List W) : Bool :=
  stT (Nat.xor allPairs (ncuts false s)) fun missing =>
  if Nat.beq missing 0 then true else
    let rows := List.range height
    stT (2^width - 1) fun rowMask =>
    stT (forcedPairColumns width rowMask missing rows) fun forced =>
    stT (backwardCuts s) fun reverse =>
    rows.all fun i =>
      Nat.beq (pairRowBits width rowMask i missing) 0 ||
      Nat.beq (Nat.land (pairRowBits width rowMask i reverse) forced) forced

lemma firstForcedInversion {m goal z p q : Nat} {history : List Nat} {s : Finset Nat}
    (hg : goal.testBit p = true ∧ goal.testBit q = false)
    (_masked : m.testBit p = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missing : ∀ w ∈ s, ¬ (w.testBit p = true ∧ w.testBit q = false)) :
    z.testBit p = true ∧ z.testBit q = false := by
  by_contra nz
  let D (w : Nat) := w.testBit p = true ∧ w.testBit q = false
  have impossible : ∀ a, ∀ u ∈ onlyInversion m z a, D u → D a := by
    intro a u hu hd
    have same := (Finset.mem_filter.mp hu).2
    exact (nz (same ▸ hd)).elim
  obtain ⟨w, present, forward⟩ := liveTrace_separates D hg (bopM_mon m p q) impossible trace
  exact missing w present forward

lemma reverseOrNoInversion {m goal z p q : Nat} {history : List Nat} {s : Finset Nat}
    (hz : z.testBit p = true ∧ z.testBit q = false)
    (masked : m.testBit p = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missing : ∀ w ∈ s, ¬ (w.testBit q = true ∧ w.testBit p = false)) :
    liveTrace (bopM m) (fun _ => ∅) goal history s := by
  induction history generalizing s with
  | nil => exact trace
  | cons u tail ih =>
    obtain ⟨next, ⟨a, rest, edge, fresh, all, into⟩, tr⟩ := trace
    have noA : ∀ w ∈ a, ¬ (w.testBit q = true ∧ w.testBit p = false) :=
      fun w hw => missing w (all ▸ Finset.mem_union_left _ hw)
    rcases edge with ⟨l, r, distinct, rfl, connects⟩ | ⟨l, rfl, unary⟩
    · refine ⟨next, ⟨{l,r},rest,Or.inl ⟨l,r,distinct,rfl,connects⟩,fresh,all,into⟩, ?_⟩
      apply ih tr
      intro w hw backward
      rcases Finset.mem_insert.mp (into ▸ hw) with rfl | fromRest
      · rcases bopM_mon m q p l r w connects backward with left | right
        · exact noA l (by simp) left
        · exact noA r (by simp) right
      · exact missing w (all ▸ Finset.mem_union_right _ fromRest) backward
    · have bound := Finset.mem_filter.mp unary
      have gate := bound.1
      rw [uopM, Finset.mem_filter, Finset.mem_singleton] at gate
      have bitsP := congrArg (fun w : Nat => w.testBit p) (bound.2.symm.trans gate.1)
      have bitsQ := congrArg (fun w : Nat => w.testBit q) (bound.2.symm.trans gate.1)
      simp only [hz.1, hz.2, Nat.testBit_xor, masked.1, masked.2] at bitsP bitsQ
      have hp : l.testBit p = false := by cases h : l.testBit p <;> simp [h] at bitsP ⊢
      have hq : l.testBit q = true := by cases h : l.testBit q <;> simp [h] at bitsQ ⊢
      exact (noA l (by simp) ⟨hq,hp⟩).elim

lemma rectangular_reverse_required {m goal z p q pp qq : Nat} {history : List Nat} {s : Finset Nat}
    (hg : goal.testBit p = true ∧ goal.testBit qq = false)
    (hh : goal.testBit pp = true ∧ goal.testBit q = false)
    (masked : m.testBit p = true ∧ m.testBit q = true)
    (maskG : m.testBit p = true ∧ m.testBit qq = true)
    (maskH : m.testBit pp = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missingG : ∀ w ∈ s, ¬ (w.testBit p = true ∧ w.testBit qq = false))
    (missingH : ∀ w ∈ s, ¬ (w.testBit pp = true ∧ w.testBit q = false)) :
    ∃ w ∈ s, w.testBit q = true ∧ w.testBit p = false := by
  by_contra! impossible
  have hZp := (firstForcedInversion hg maskG trace missingG).1
  have hZq := (firstForcedInversion hh maskH trace missingH).2
  have binary := reverseOrNoInversion ⟨hZp,hZq⟩ masked trace (fun w h pair => impossible w h pair.1 pair.2)
  obtain ⟨w, hw, forward⟩ :=
    liveTrace_separates (fun x => x.testBit p = true ∧ x.testBit qq = false)
      hg (bopM_mon m p qq) (by intro a v h; simp at h) binary
  exact missingG w hw forward

theorem mkPairs_get_grid (ps qs : List Nat) (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
    (ps.flatMap (fun p => qs.map (p,·)))[i * qs.length + j]? = some (ps[i],qs[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega), List.length_map]
      have eq : (i+1)*qs.length+j-qs.length = i*qs.length+j := by
        rw [Nat.succ_mul]; omega
      rw [eq]
      exact ih i (by simpa using hi)

lemma pairRowBits_test (i width word j : Nat) :
    (pairRowBits width (2^width-1) i word).testBit j =
      (decide (j < width) && word.testBit (i*width+j)) := by
  simp [pairRowBits, Nat.testBit_shiftRight, Nat.add_comm]

lemma forcedPairColumns_test (rows : List Nat) (width missing j : Nat) :
    (forcedPairColumns width (2^width-1) missing rows).testBit j =
    rows.any (fun i => (decide (j < width) && missing.testBit (i*width+j))) := by
  induction rows with
  | nil => simp [forcedPairColumns]
  | cons i is ih =>
    change ((pairRowBits width (2^width-1) i missing) |||
      (forcedPairColumns width (2^width-1) missing is)).testBit j = _
    rw [Nat.testBit_lor, pairRowBits_test, ih, List.any_cons]

lemma backwardWire_test {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) {k p q : Nat}
    (entry : pairs[k]? = some (p,q)) :
    (Nat.land w.hi w.s1).testBit k = (w.tt.testBit q && !w.tt.testBit p) := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp entry
  change (w.hi &&& w.s1).testBit k = _
  rw [WWF_testBit_sA valid]
  simp only [hk, ↓reduceDIte, eq, Bool.and_comm]

lemma backwardCuts_test {M : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W}
    (valid : ∀ w ∈ ws, WWF M pairs lanes w) {k p q : Nat}
    (entry : pairs[k]? = some (p,q)) :
    (backwardCuts ws).testBit k = ws.any (fun w => w.tt.testBit q && !w.tt.testBit p) := by
  induction ws with
  | nil => simp [backwardCuts]
  | cons w trail ih =>
    change ((Nat.land w.hi w.s1) ||| backwardCuts trail).testBit k = _
    rw [Nat.testBit_lor, backwardWire_test (valid w (by simp)) entry, List.any_cons]
    congr 1
    exact ih (fun x hx => valid x (by simp [hx]))

theorem inversionRectangle_complete {m goal inverter : Nat} {lanes : List (Nat × Nat)}
    {ws : List W} {history : List Nat}
    (valid : ∀ w ∈ ws, WWF m (mkPairs m goal (List.range NM)) lanes w)
    (trace : liveTrace (bopM m) (onlyInversion m inverter) goal history (ws.map W.tt).toFinset) :
    inversionRectangle (pairRows m goal).length (pairColumns m goal).length
      (2^(mkPairs m goal (List.range NM)).length-1) ws = true := by
  let ps := pairRows m goal
  let qs := pairColumns m goal
  let pairs := mkPairs m goal (List.range NM)
  let width := qs.length
  let mask := 2^width - 1
  let missing := (2^pairs.length - 1) ^^^ ncuts false ws
  let rows := List.range ps.length
  let forced := forcedPairColumns width mask missing rows
  let backward := backwardCuts ws
  have layout (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
      pairs[i*width+j]? = some (ps[i],qs[j]) := mkPairs_get_grid ps qs i j hi hj
  have pairGood (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
      m.testBit ps[i] = true ∧ goal.testBit ps[i] = true ∧
        m.testBit qs[j] = true ∧ goal.testBit qs[j] = false := by
    obtain ⟨h, equality⟩ := List.getElem?_eq_some_iff.mp (layout i j hi hj)
    exact valid_mkPairs _ _ _ _ (equality ▸ List.getElem_mem h)
  have missingPair (i j : Nat) (hi : i < ps.length) (hj : j < qs.length)
      (h : missing.testBit (i*width+j) = true) :
      ∀ w ∈ (ws.map W.tt).toFinset, ¬ (w.testBit ps[i] = true ∧ w.testBit qs[j] = false) := by
    obtain ⟨index, equality⟩ := List.getElem?_eq_some_iff.mp (layout i j hi hj)
    change ((2^pairs.length-1) ^^^ ncuts false ws).testBit (i*width+j) = true at h
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_ncuts] at h
    simp only [index, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
    intro x hx hd
    obtain ⟨w, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have forward : (wsep false w).testBit (i*width+j) = true := by
      change w.s0.testBit (i*width+j) = true
      rw [WWF_testBit_s0 (valid w member)]
      change (if h : i*width+j < pairs.length then
        w.tt.testBit pairs[i*width+j].1 && !w.tt.testBit pairs[i*width+j].2 else false) = true
      simp only [index, ↓reduceDIte, equality, hd.1, hd.2, Bool.not_false, Bool.and_self]
    exact Bool.false_ne_true (h.symm.trans (List.any_eq_true.mpr ⟨w,member,forward⟩))
  unfold inversionRectangle
  simp only [stT_eq]
  change (if Nat.beq missing 0 then true else
    rows.all fun i => Nat.beq (pairRowBits width mask i missing) 0 ||
      Nat.beq (Nat.land (pairRowBits width mask i backward) forced) forced) = true
  split
  · rfl
  apply List.all_eq_true.mpr
  intro i hrow
  have hi : i < ps.length := List.mem_range.mp hrow
  by_cases hz : pairRowBits width mask i missing = 0
  · simp [hz]
  have existsBit : ∃ j, (pairRowBits width mask i missing).testBit j = true := by
    by_contra! noBit
    exact hz (Nat.eq_of_testBit_eq fun j => by simp [noBit j])
  obtain ⟨a,ha⟩ := existsBit
  rw [pairRowBits_test, Bool.and_eq_true, decide_eq_true_eq] at ha
  have goodA := pairGood i a hi ha.1
  have absentA := missingPair i a hi ha.1 ha.2
  apply Bool.or_eq_true_iff.mpr
  right
  apply Nat.beq_eq.mpr
  change pairRowBits width mask i backward &&& forced = forced
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land]
  cases hit : forced.testBit j
  · simp
  rw [Bool.and_true, pairRowBits_test, Bool.and_eq_true, decide_eq_true_eq]
  have hit' := hit
  rw [forcedPairColumns_test] at hit'
  obtain ⟨b,hb,hbit⟩ := List.any_eq_true.mp hit'
  rw [Bool.and_eq_true, decide_eq_true_eq] at hbit
  have hj := hbit.1
  have hb' : b < ps.length := List.mem_range.mp hb
  have goodB := pairGood b j hb' hj
  have absentB := missingPair b j hb' hj hbit.2
  obtain ⟨w, inBank, reversed⟩ := rectangular_reverse_required
    ⟨goodA.2.1,goodA.2.2.2⟩ ⟨goodB.2.1,goodB.2.2.2⟩ ⟨goodA.1,goodB.2.2.1⟩
    ⟨goodA.1,goodA.2.2.1⟩ ⟨goodB.1,goodB.2.2.1⟩ trace absentA absentB
  obtain ⟨v, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inBank)
  refine ⟨hj, ?_⟩
  show (backwardCuts ws).testBit (i*width+j) = true
  rw [backwardCuts_test valid (layout i j hi hj)]
  exact List.any_eq_true.mpr ⟨v,member,by simp [reversed.1,reversed.2]⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem gate_stepM_tagged {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (g.op ≠ GateOp.not ∧ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
                · exact Or.inr (Or.inl ⟨by simp, _, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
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
                · exact Or.inr (Or.inl ⟨by simp, _, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def allowedInversions (cell : Nat) (values : Finset Nat) (a : Nat) : Finset Nat :=
  (uopM cell a).filter (· ∈ values)

def inversionValues : List Gate → List (List Bool) → Nat → Finset Nat
  | [], _, _ => ∅
  | g :: gs, W, rows =>
      let next := W.map (fun w => step w g)
      let tail := inversionValues gs next (rows + 1)
      @ite (Finset Nat) (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not) (insert (beh next rows) tail) tail

theorem inversionValues_card_le (gs : List Gate) (W : List (List Bool)) (rows : Nat) :
    (inversionValues gs W rows).card ≤ (gs.filter (fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not))).length := by
  induction gs generalizing W rows with
  | nil => simp [inversionValues]
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not
    · simp only [inversionValues, hg, ↓reduceIte, decide_true, List.filter_cons, List.length_cons]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih _ _))
    · simpa [inversionValues, hg] using ih (W.map (fun w => step w g)) (rows + 1)

theorem to_buildSelected (gs : List Gate) (valid : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) (values : Finset Nat) :
    ∀ (L : Nat) (W : List (List Bool)) (av : Finset Nat),
      (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → inversionValues gs W L ⊆ values →
      ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (allowedInversions CELL_FULL values) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ inv _ o out
    rcases (out ▸ inv o) with zero | one | free
    · exact absurd zero ht0
    · exact absurd one ht1
    · exact free
  | cons g gs ih =>
    intro L W av hLen hCells inv covers o out
    obtain ⟨z, operation, hz⟩ := gate_stepM_tagged hLen hCells av inv g (valid g (by simp))
    let next := W.map (fun w => step w g)
    have newLength : ∀ w ∈ next, w.length = L + 1 := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      simp [step, hLen w0 hw0]
    have sameCells : next.length = NM := by simp [next, hCells]
    have tailValid : ∀ g ∈ gs, okGateN g := fun g hg => valid g (List.mem_cons_of_mem _ hg)
    have tailCovers : inversionValues gs next (L + 1) ⊆ values := by
      intro word member
      apply covers
      by_cases hg : g.op = GateOp.not
      · simpa [inversionValues, hg, next] using
          (Finset.mem_insert_of_mem member : word ∈ insert (beh next L) (inversionValues gs next (L + 1)))
      · simpa [inversionValues, hg, next] using member
    have extend (b : Finset Nat) (has : inAvailM CELL_FULL b z) (larger : av ⊆ b) :
        ∀ i, inAvailM CELL_FULL b (beh next i) := by
      intro i
      by_cases hi : i = L
      · subst i
        rw [show beh next L = z from hz]
        exact has
      · rw [show beh next i = beh W i from beh_old hLen g hi]
        rcases inv i with h0 | h1 | member
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (larger member))
    have added : ∀ i, inAvailM CELL_FULL (insert z av) (beh next i) :=
      extend _ (Or.inr (Or.inr (Finset.mem_insert_self _ _))) (Finset.subset_insert _ _)
    rw [List.length_cons]
    rcases operation with available | ⟨_, a, ha, b, hb, hab, computed⟩ | ⟨gNot, a, ha, computed⟩
    · exact Or.inl (ih tailValid (L + 1) next av newLength sameCells
        (extend av available (Finset.Subset.refl _)) tailCovers o out)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, computed,
        ih tailValid (L + 1) next (insert z av) newLength sameCells added tailCovers o out⟩)
    · have marked : z ∈ values := covers (by simp [inversionValues, gNot, hz])
      exact Or.inr (Or.inr ⟨a, ha, z, Finset.mem_filter.mpr ⟨computed, marked⟩,
        ih tailValid (L + 1) next (insert z av) newLength sameCells added tailCovers o out⟩)

theorem liveTrace_proj_submat_one {M M' target inverter : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (onlyInversion M inverter) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (onlyInversion M' (inverter &&& M')) (target &&& M') m av := by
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
      have hInverter : z = inverter := (Finset.mem_filter.mp hz).2
      have hz : z ∈ uopM M a := (Finset.mem_filter.mp hz).1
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
            Or.inr (Or.inr ⟨a', ha', z &&& M',
               Finset.mem_filter.mpr ⟨hz', congrArg (· &&& M') hInverter⟩, hb'⟩)⟩

def SubRefuteOneOf (raw : List Nat) (cell k : Nat) : Prop :=
  ∀ inverter, ¬ build (bopM cell) (onlyInversion cell inverter)
    (TARGET_FULL &&& cell) k (avMOf raw cell)

theorem no_one_trace_with_savings {raw : List Nat} {mask k inverter : Nat}
    (refuted : SubRefuteOneOf raw mask k)
    (maskSub : mask &&& CELL_FULL = mask)
    (hasPositive : TARGET_FULL &&& mask ≠ 0)
    (hasNegative : TARGET_FULL &&& mask ≠ mask)
    {zs : List Nat} {s : Finset Nat}
    (trace : liveTrace (bopM CELL_FULL) (onlyInversion CELL_FULL inverter) TARGET_FULL zs s)
    (inputs : s ⊆ avMOf raw CELL_FULL)
    (saving : zs.length ≤ k + (s.filter (fun w => isFlatOn mask w = true)).card) : False := by
  obtain ⟨gates, cost, projected⟩ := liveTrace_proj_submat_one maskSub hasPositive hasNegative zs s
    (avMOf raw mask) trace (project_inputs inputs (by rwa [Nat.and_comm]))
  exact refuted _ (build_mono projected (by omega))

theorem restrict_unary_outputs {k cell target : Nat} {av : Finset Nat}
    {values : Finset Nat} {inverter : Nat} (selected : ∀ z ∈ values, z = inverter)
    (wellFormed : build (bopM cell) (allowedInversions cell values) target k av) :
    build (bopM cell) (onlyInversion cell inverter) target k av := by
  induction k generalizing av with
  | zero => exact wellFormed
  | succ k ih =>
    rcases wellFormed with skip | ⟨a, ha, b, hb, hab, z, hz, next⟩ | ⟨a, ha, z, hz, next⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih next⟩)
    · have hz' := Finset.mem_filter.mp hz
      exact Or.inr (Or.inr ⟨a, ha, z, Finset.mem_filter.mpr ⟨hz'.1, selected _ hz'.2⟩, ih next⟩)

variable {inverter : Nat}

def LaneInvOne (inverter : Nat) (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (onlyInversion M_l (inverter &&& M_l)) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard_one {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvOne inverter avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (onlyInversion M inverter) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat_one hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma laneInv_binary_step_one {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvOne inverter avM_fn lanes (k + 1) pz ws)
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
    LaneInvOne inverter avM_fn lanes k pz' cws ∧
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
        reachAv (bopM M_l) (onlyInversion M_l (inverter &&& M_l)) u' (avM_fn M_l) av' ∧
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

lemma laneInv_unary_step_one {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ onlyInversion M inverter a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvOne inverter avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvOne inverter avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (onlyInversion M_l (inverter &&& M_l)) u' (avM_fn M_l) av' ∧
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
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) (Finset.mem_filter.mp hz_uop).1 with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' (Finset.mem_filter.mpr
          ⟨hz', congrArg (· &&& (lanes.getD l (0, 0)).1) (Finset.mem_filter.mp hz_uop).2⟩), ?_, by omega⟩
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

theorem reachAv_with_inputs {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {n : Nat} {initial found : Finset α}
    (h : reachAv bop uop n initial found) :
    reachAv bop uop n initial (found ∪ initial) := by
  induction n generalizing initial with
  | zero => exact Finset.union_subset h (Finset.Subset.refl _)
  | succ n ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz, reachAv_subset_right (ih next)
        (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _))⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz, reachAv_subset_right (ih next)
        (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _))⟩)

def freeResult (raw : List Nat) (mask z : Nat) : Bool :=
  let piece := z &&& mask
  Nat.beq piece 0 || Nat.beq piece mask || (listedInputs raw mask).contains piece

theorem freeResult_available {raw : List Nat} {mask z : Nat} (reuse : freeResult raw mask z = true) :
    inAvailM mask (avMOf raw mask) (z &&& mask) := by
  unfold freeResult at reuse
  simp only [Bool.or_eq_true, Nat.beq_eq] at reuse
  rcases reuse with (zero | one) | listed
  · exact Or.inl zero
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr (listedInputs_member (List.contains_iff_mem.mp listed)))

lemma tightened_laneInv_one {M budget inverter : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {s : St}
    (valid : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (inv : LaneInvOne inverter avM_fn lanes budget s.pz s.ws)
    (nonempty : ∀ l < lanes.length, 32 ≤ laneVal s.pz l) :
    LaneInvOne inverter avM_fn lanes budget (tightenHead lanes s).pz (tightenHead lanes s).ws := by
  obtain ⟨rank, pz, wires⟩ := s
  cases wires with
  | nil => exact inv
  | cons w rest =>
    change (∀ l < lanes.length, 32 ≤ laneVal pz l) at nonempty
    let fresh := exactWire lanes w
    have hw := valid w (by simp)
    have before := WWF_c_bitLane hw
    have after := WWF_c_bitLane (exactWire_valid hw)
    have d := laneVal_sub_packed lanes.length fresh.c w.c after.1 before.1
      (fun l hl => exactWire_c_mono hw l hl)
    have dOne (l : Nat) (hl : l < lanes.length) : laneVal (fresh.c - w.c) l ≤ 1 := by
      rw [d.2 l hl]
      have h1 : laneVal fresh.c l ≤ 1 := (after.2 l hl).1
      omega
    have sub := laneVal_sub_packed lanes.length pz (fresh.c - w.c) inv.1 d.1
      (fun l hl => by have := dOne l hl; have := nonempty l hl; omega)
    refine ⟨sub.1, fun l hl => ?_⟩
    obtain ⟨ok, u, av, reach, available, hcost⟩ := inv.2 l hl
    change laneVal pz l ≤ 62 at ok
    change laneVal pz l + _ + sumLaneC (w :: rest) l = _ at hcost
    refine ⟨?_, u, av, reach, ?_, ?_⟩
    · change laneVal (pz - (fresh.c - w.c)) l ≤ 62
      rw [sub.2 l hl]
      omega
    · intro v hv
      have mem : v ∈ fresh :: rest := hv
      rcases List.mem_cons.mp mem with rfl | hm
      · exact available w (by simp)
      · exact available v (List.mem_cons_of_mem _ hm)
    · change laneVal (pz - (fresh.c - w.c)) l + _ + sumLaneC (fresh :: rest) l = _
      rw [sub.2 l hl, d.2 l hl]
      simp only [sumLaneC, List.map_cons, List.sum_cons] at hcost ⊢
      have hd : laneVal w.c l ≤ laneVal fresh.c l := exactWire_c_mono hw l hl
      have h1 : laneVal fresh.c l ≤ 1 := (after.2 l hl).1
      have h32 := nonempty l hl
      omega

lemma annotatedStep_sources {M target inverter : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvOne inverter avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (onlyInversion M inverter) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c,
      (c ∈ binaryKids M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩ ∨
       (c ∈ unaryKids M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩ ∧ c.ls = inverter)) ∧
      ∃ zs', zs = c.ls :: zs' ∧ zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvOne inverter avM_fn lanes (k + 2) c.pz c.ws ∧
         (∀ w ∈ c.ws, w.tt = c.ls ∨ w.tt ∈ ws.map W.tt) ∧
        livePor (bopM M) (onlyInversion M inverter) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have oneTrace := livePor_to_trace hpor
  have htr := broaden_trace oneTrace
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := broaden_trace (livePor_to_trace htl_por)
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard_one hL_ok hnd hwf hinv oneTrace hle)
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
            ∃ zs'', z :: zs' = c.ls :: zs'' ∧ zs''.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvOne inverter avM_fn lanes (k + 2) c.pz c.ws ∧
         (∀ w ∈ c.ws, w.tt = c.ls ∨ w.tt ∈ ws.map W.tt) ∧
              livePor (bopM M) (onlyInversion M inverter) target c.ls zs'' (c.ws.map W.tt).toFinset := by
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
        have hli := laneInv_binary_step_one (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInvOne inverter avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard_one hL_ok hnc hwfc hstep_inv' (hfc ▸ livePor_to_trace htl_por) hle'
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
        have inherited : ∀ w ∈ cws, w.tt = z ∨ w.tt ∈ ws.map W.tt := by
          intro w hw
          have hw' : w.tt ∈ insert z rest := hfc ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hw)
          rcases Finset.mem_insert.mp hw' with this | fromRest
          · exact Or.inl this
          · exact Or.inr (List.mem_toFinset.mp (hset ▸ Finset.mem_union_right _ fromRest))
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', rfl, hle', hnc, hwfc, hstep_inv', inherited, hfc ▸ htl_por⟩
      unfold binaryKids unaryKids; simp only [lenW_eq]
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
        · obtain ⟨c, flags, more⟩ := go hws hs hz hpor_pair hcut_child
          exact ⟨c, Or.inl flags, more⟩
        · obtain ⟨c, flags, more⟩ :=
            go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨c, Or.inl flags, more⟩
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
          exact ⟨c, Or.inl hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, Or.inl hc, rest_ex⟩
    · have restrictedGate := hz
      have inversionEq : z = inverter := (Finset.mem_filter.mp hz).2
      have hz : z ∈ uopM M a_tt := (Finset.mem_filter.mp hz).1
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInv_unary_step_one (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl restrictedGate hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard_one hL_ok hnd_c hwfc hstep_inv (hfc ▸ livePor_to_trace htl_por) hle'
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
      unfold binaryKids unaryKids; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      have inherited : ∀ w ∈ cws, w.tt = z ∨ w.tt ∈ ws.map W.tt := by
        intro w hw
        have hw' : w.tt ∈ insert z rest := hfc ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hw)
        rcases Finset.mem_insert.mp hw' with this | fromRest
        · exact Or.inl this
        · exact Or.inr (List.mem_toFinset.mp (hs ▸ Finset.mem_union_right _ fromRest))
      exact ⟨⟨z, cpz, cws⟩, Or.inr ⟨hmem_un, inversionEq⟩, zs', rfl, hle', hnd_c, hwfc, hstep_inv, inherited, hfc ▸ htl_por⟩

def packFlags (f : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (if f i then 1 else 0) + 64 * packFlags f n (i+1)

lemma packFlags_small (f : Nat → Bool) (n i : Nat) : packFlags f n i < 64^n := by
  induction n generalizing i with
  | zero => simp [packFlags]
  | succ n ih =>
    rw [packFlags, Nat.pow_succ, Nat.mul_comm (64^n) 64]
    have h := ih (i+1)
    split <;> omega

lemma laneVal_flags (f : Nat → Bool) (n i l : Nat) (hl : l < n) :
    laneVal (packFlags f n i) l = if f (i+l) then 1 else 0 := by
  induction n generalizing i l with
  | zero => omega
  | succ n ih =>
    rw [packFlags]
    cases l with
    | zero =>
      rw [laneVal_zero, Nat.add_zero]
      have h (v : Nat) (hv : v < 64) :
          (v + 64 * packFlags f n (i+1)) % 64 = v := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      exact h _ (by split <;> decide)
    | succ l =>
      rw [laneVal_succ]
      have h (v : Nat) (hv : v < 64) :
          (v + 64 * packFlags f n (i+1)) / 64 = packFlags f n (i+1) := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, Nat.zero_add]
      rw [h _ (by split <;> decide), ih (i+1) l (by omega), show i + (l+1) = i+1+l by omega]

def projectedBank (raw : List Nat) (lanes : List (Nat × Nat)) : List (Nat × List Nat) :=
  lanes.map (fun p => (p.1, listedInputs raw p.1))

lemma projectedBank_get (raw : List Nat) (lanes : List (Nat × Nat)) {i : Nat} (hi : i < lanes.length) :
    (projectedBank raw lanes).getD i (0,[]) =
      ((lanes.getD i (0,0)).1, listedInputs raw (lanes.getD i (0,0)).1) := by
  simp only [projectedBank, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

def gateRebate (projections : List (Nat × List Nat)) (parent child : St) : Nat :=
  if Nat.ble (lenW parent.ws) 63 && Nat.ble (lenW child.ws) 63 then
    stT (sumC parent.ws) fun oldFlat =>
    stT (sumC child.ws) fun newFlat =>
    packFlags (fun i =>
      let portion := projections.getD i (0,[])
      let w := Nat.land child.ls portion.1
      (Nat.beq (laneVal parent.pz i + laneVal oldFlat i) (laneVal child.pz i + laneVal newFlat i)) &&
        (Nat.beq w 0 || Nat.beq w portion.1 || portion.2.contains w)) projections.length 0
  else 0

def rebateHead (projections : List (Nat × List Nat)) (parent child : St) : St :=
  { child with pz := Nat.sub child.pz (gateRebate projections parent child) }

theorem rebateHead_sound {raw : List Nat} {M inverter k : Nat}
    {pairs lanes : List (Nat × Nat)} {parent child : St}
    (old : ∀ w ∈ parent.ws, WWF M pairs lanes w)
    (new : ∀ w ∈ child.ws, WWF M pairs lanes w)
    (previous : LaneInvOne inverter (avMOf raw) lanes (k+1) parent.pz parent.ws)
    (after : LaneInvOne inverter (avMOf raw) lanes k child.pz child.ws)
    (h32 : ∀ i < lanes.length, 32 ≤ laneVal child.pz i)
    (sources : ∀ w ∈ child.ws, w.tt = child.ls ∨ w.tt ∈ parent.ws.map W.tt) :
    LaneInvOne inverter (avMOf raw) lanes k (rebateHead (projectedBank raw lanes) parent child).pz child.ws := by
  unfold rebateHead gateRebate
  change LaneInvOne inverter (avMOf raw) lanes k
    (Nat.sub child.pz (if Nat.ble (lenW parent.ws) 63 && Nat.ble (lenW child.ws) 63 then _ else 0)) child.ws
  split
  · rename_i hSizes
    simp only [stT_eq]
    let test (i : Nat) :=
      let portion := (projectedBank raw lanes).getD i (0,[])
      let w := Nat.land child.ls portion.1
      (Nat.beq (laneVal parent.pz i + laneVal (sumC parent.ws) i)
        (laneVal child.pz i + laneVal (sumC child.ws) i)) &&
        (Nat.beq w 0 || Nat.beq w portion.1 || portion.2.contains w)
    change LaneInvOne inverter (avMOf raw) lanes k
      (child.pz - packFlags test (projectedBank raw lanes).length 0) child.ws
    have hlens : (projectedBank raw lanes).length = lanes.length := by simp [projectedBank]
    rw [hlens]
    have ps := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hSizes).1
    have cs := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hSizes).2
    rw [lenW_eq] at ps cs
    have subtract := laneVal_sub_packed lanes.length child.pz (packFlags test lanes.length 0)
      after.1 (packFlags_small _ _ _) (fun i hi => by
        rw [laneVal_flags test _ _ i hi]
        have bound := h32 i hi
        split <;> omega)
    refine ⟨subtract.1, fun i hi => ?_⟩
    rw [subtract.2 i hi, laneVal_flags test _ _ i hi, Nat.zero_add]
    by_cases applies : test i = true
    · rw [ite_eq_left applies]
      obtain ⟨_, used, av, reached, available, cost⟩ := previous.2 i hi
      let cut := (lanes.getD i (0,0)).1
      simp only [test, projectedBank_get raw lanes hi, land_eq, Bool.and_eq_true, Nat.beq_eq] at applies
      obtain ⟨eq, free⟩ := applies
      have available' : ∀ w ∈ child.ws, inAvailM cut (av ∪ avMOf raw cut) (w.tt &&& cut) := by
        intro w member
        rcases sources w member with output | older
        · rw [output]
          change freeResult raw cut child.ls = true at free
          rcases freeResult_available free with zero | one | input
          · exact Or.inl zero
          · exact Or.inr (Or.inl one)
          · exact Or.inr (Or.inr (Finset.mem_union_right _ input))
        · obtain ⟨v, hv, same⟩ := List.mem_map.mp older
          rw [← same]
          rcases available v hv with zero | one | input
          · exact Or.inl zero
          · exact Or.inr (Or.inl one)
          · exact Or.inr (Or.inr (Finset.mem_union_left _ input))
      rw [((sumC_props old ps).2 i hi).1, ((sumC_props new cs).2 i hi).1] at eq
      have hi32 := h32 i hi
      have hi62 := (after.2 i hi).1
      refine ⟨by omega, used, av ∪ avMOf raw cut, reachAv_with_inputs reached, available', ?_⟩
      omega
    · simpa [Bool.eq_false_iff.mpr applies] using after.2 i hi
  · change LaneInvOne inverter (avMOf raw) lanes k (child.pz - 0) child.ws
    simpa only [Nat.sub_zero] using after

lemma any_option_eq {α β : Type} (f : α → Option β) (test : β → Bool) (inputs : List α) :
    inputs.any (fun x => (f x).elim false test) =
      (inputs.filterMap f).any test := by
  induction inputs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.any_cons, List.filterMap_cons, h, ih]

def refinedEntry (height width pairs : Nat) (seen : Bool) (s : St) : Bool :=
  if seen then Nat.beq (ncuts false s.ws) pairs else inversionRectangle height width pairs s.ws

def refinedChild (input : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (guard : Nat) (parent child : St) : Option St :=
  (tightenedChild input lanes guard child).bind fun c =>
    let fresh := rebateHead projections parent c
    if Nat.beq (Nat.land fresh.pz guard) guard then some fresh else none

def refinedStep (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) : Bool :=
  if refinedEntry height width pairs seen s then
    let callback (mode : Bool) (rank balance : Nat) (wires : List W) :=
      (refinedChild raw projections lanes guard s ⟨rank,balance,wires⟩).elim false (next mode)
    let count := lenW s.ws
    let capacity := Nat.succ budget
    orB (isGoalW target s.ws)
      (if Nat.beq count (Nat.succ capacity) then
        if Nat.beq (ncuts false s.ws) pairs then
          bOuter cell pairs guard false capacity count s.ls s.pz (callback seen) s.ws s.ws [] 0
        else false
      else
        orB (bOuter cell pairs guard true capacity count s.ls s.pz (callback seen) s.ws s.ws [] 0)
          (if seen then false else uAux cell pairs guard true capacity count s.ls s.pz
            (callback true) s.ws s.ws [] 0))
  else false

theorem refinedStep_eq (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) :
    refinedStep raw projections lanes height width cell target pairs guard budget next seen s =
    (if refinedEntry height width pairs seen s then
      let legal := refinedChild raw projections lanes guard s
      orB (isGoalW target s.ws) (orB
        ((binaryKids cell pairs guard budget s).filterMap legal |>.any (next seen))
        (if seen then false else (unaryKids cell pairs guard budget s).filterMap legal |>.any (next true)))
    else false) := by
  unfold refinedStep binaryKids unaryKids
  split
  · cases cap : Nat.beq (lenW s.ws) (Nat.succ (Nat.succ budget))
    · simp only [cap, Bool.false_eq_true, ↓reduceIte, bOuter_eq, uAux_eq]
      congr 1
      have shape (c : St) : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
      simp only [shape, any_option_eq]
    · simp only [cap, ↓reduceIte, bOuter_eq]
      have shape (c : St) : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
      cases h : Nat.beq (ncuts false s.ws) pairs <;> cases seen <;>
        simp [h, orB_eq, shape, any_option_eq]
  · rfl

def runRefined (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  Nat.rec (motive := fun _ => Bool → St → Bool)
    (fun _ s => isGoalW target s.ws) (fun k previous =>
    Nat.rec (motive := fun _ => Bool → St → Bool)
      (fun _ s => reach1W target ngoal s.ws) (fun r _ =>
      Nat.rec (motive := fun _ => Bool → St → Bool)
        (fun _ s => reach2W cell target ngoal s.ws) (fun _ _ =>
          refinedStep raw projections lanes height width cell target pairs guard k previous) r) k)

def fastRefined (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  runRefined (listedInputs raw cell) (projectedBank raw lanes) lanes
    (pairRows cell target).length (pairColumns cell target).length cell target ngoal pairs guard

theorem fastRefined_complete {M inverter target : Nat}
    {lanes : List (Nat × Nat)} {raw : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) (avMOf raw p.1)) :
    let pairs := mkPairs M target (List.range NM)
    let input := listedInputs raw M
    ∀ (k : Nat) (seen : Bool) (s : St) (zs : List Nat),
      (s.ws.map W.tt).Nodup → (∀ w ∈ s.ws, WWF M pairs lanes w) →
      LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws →
      livePor (bopM M) (onlyInversion M inverter) target s.ls zs (s.ws.map W.tt).toFinset →
      zs.length ≤ k → (∀ z ∈ zs, input.contains z = false) → zs.Nodup → (seen = true → inverter ∉ zs) →
      fastRefined raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k seen s = true := by
  intro pairs input k
  let h := (pairRows M target).length
  let w := (pairColumns M target).length
  have hp := valid_mkPairs M target (List.range NM)
  induction k with
  | zero =>
    intro seen s zs hnd _ _ hpor hle _ _ _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst zs
    obtain ⟨x, hw, hx⟩ := singleton_list_map hnd hpor
    simp [fastRefined, runRefined, isGoalW_eq, hw, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro seen s zs hnd _ _ hpor hle _ _ _
      exact reach1W_complete hnd (broaden_trace (livePor_to_trace hpor)) hle
    | succ k =>
      cases k with
      | zero =>
        intro seen s zs hnd hwf _ hpor hle _ _ _
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1
          (broaden_trace (livePor_to_trace hpor)) hle
      | succ k =>
        intro seen s zs hnd hwf hinv hpor hle fresh unrepeatable used
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let b := binaryKids M m g (k+2) s
        let u := unaryKids M m g (k+2) s
        let legal := refinedChild input (projectedBank raw lanes) lanes g s
        let callback := fastRefined raw lanes M target (M ^^^ target) m g (k+2)
        have forward : refinedEntry h w m seen s = true := by
          unfold refinedEntry
          cases hn : seen
          · simpa only [hn, Bool.false_eq_true, ↓reduceIte] using
              inversionRectangle_complete hwf (livePor_to_trace hpor)
          · simp only [hn, ↓reduceIte]
            exact Nat.beq_eq.mpr (ncuts0_of_binary hp hwf (no_unary_trace (livePor_to_trace hpor) (used hn)))
        change refinedStep input (projectedBank raw lanes) lanes h w M target m g (k+2) callback seen s = true
        rw [refinedStep_eq]
        change (if refinedEntry h w m seen s then
          orB (isGoalW target s.ws) (orB
            ((b.filterMap legal).any (callback seen))
            (if seen then false else (u.filterMap legal).any (callback true))) else false) = true
        rw [ite_eq_left forward, orB_eq, orB_eq, Bool.or_eq_true, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        right
        obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, sources, cPor⟩ :=
          annotatedStep_sources hp hL_ok hnd hwf hinv hpor hle ready
        have noInput : input.contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, input.contains z = false :=
          fun z hz => fresh z (by simp [splitTrace, hz])
        have tailDistinct : (c.ls :: tail).Nodup := splitTrace ▸ unrepeatable
        let base := tightenHead lanes c
        let c' := rebateHead (projectedBank raw lanes) s base
        have nameEq := tightened_rank lanes c
        have same := tightened_same lanes c
        have d' : (base.ws.map W.tt).Nodup := by simpa only [base, same] using different
        have w' := tightened_valid wValid
        have por' : livePor (bopM M) (onlyInversion M inverter) target base.ls tail (base.ws.map W.tt).toFinset := by
          simpa only [base, nameEq, same] using cPor
        have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
          (laneInv_guard_one hL_ok different wValid cInv (livePor_to_trace cPor) fits)
        have baseInv := tightened_laneInv_one wValid cInv g32
        have baseReady := laneInv_guard_one hL_ok d' w' baseInv (livePor_to_trace por') fits
        have base32 := (laneVal_guard_iff lanes.length base.pz baseInv.1).mp baseReady
        have foundSources : ∀ v ∈ base.ws, v.tt = base.ls ∨ v.tt ∈ s.ws.map W.tt := by
          intro v hv
          have hmap : v.tt ∈ c.ws.map W.tt := same ▸ List.mem_map_of_mem hv
          obtain ⟨x, hx, word⟩ := List.mem_map.mp hmap
          rw [← word]
          exact nameEq ▸ sources x hx
        have inv' := rebateHead_sound hwf w' hinv baseInv base32 foundSources
        have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
          (by simpa only [land_eq] using laneInv_guard_one hL_ok d' w' inv' (livePor_to_trace por') fits)
        have baseKeeps : tightenedChild input lanes g c = some base := by
          have baseOk : Nat.beq (Nat.land base.pz g) g = true :=
            Nat.beq_eq.mpr (by simpa only [land_eq] using baseReady)
          simp only [tightenedChild, noInput, Bool.false_eq_true, ↓reduceIte]
          change (if Nat.beq (Nat.land base.pz g) g then some base else none) = some base
          rw [ite_eq_left baseOk]
        have keep : legal c = some c' := by
          simp only [legal, refinedChild, baseKeeps, Option.bind_some]
          change (if Nat.beq (Nat.land c'.pz g) g then some c' else none) = some c'
          rw [ite_eq_left ready']
        rcases allowed with isBinary | ⟨isUnary, computes⟩
        · left
          apply List.any_eq_true.mpr
          exact ⟨c', List.mem_filterMap.mpr ⟨c,isBinary,keep⟩, ih seen c' tail d' w' inv' por' fits
            tailFresh (List.nodup_cons.mp tailDistinct).2 (fun h hm => used h (by simp [splitTrace, hm]))⟩
        · right
          have notUsed : seen = false := Bool.eq_false_iff.mpr
            (fun h => used h (by simp [splitTrace, computes]))
          rw [ite_eq_right (by simp [notUsed])]
          apply List.any_eq_true.mpr
          exact ⟨c', List.mem_filterMap.mpr ⟨c,isUnary,keep⟩, ih true c' tail d' w' inv' por' fits
            tailFresh (List.nodup_cons.mp tailDistinct).2
            (fun _ => by simpa only [computes] using (List.nodup_cons.mp tailDistinct).1)⟩

def oneStart (pairs : Nat) (s : Bool × St) : Bool :=
  !s.1 || Nat.beq (ncuts false s.2.ws) pairs

def oneKids (raw : List Nat) (lanes : List (Nat × Nat)) (cell pairs guard budget : Nat)
    (s : Bool × St) : List (Bool × St) :=
  if oneStart pairs s then
    let legal := tightenedChild raw lanes guard
    ((binaryKids cell pairs guard budget s.2).filterMap legal).map (fun c => (s.1,c)) ++
    (if s.1 then [] else ((unaryKids cell pairs guard budget s.2).filterMap legal).map (fun c => (true,c)))
  else []

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

def rawWithout (word : Nat) : List Nat := INP_ALL.filter (· != word)

def rawNoR2 : List Nat := rawWithout 258048
def rawNoR5 : List Nat := rawWithout 67645734912
def fourByFiveA : Nat := 0x1f7c07df
def fourByFiveB : Nat := 0x2fbc0bef
def fiveByFiveA : Nat := 0x1f7df7df
def fiveByFiveB : Nat := 0x2fbefbef
def withoutMiddleRows : Nat := 0xffffc003f

def swapLastColumns : List (Nat × Nat) :=
  [(4,5), (10,11), (16,17), (22,23), (28,29), (34,35)]

theorem live_separating_input {p q : Nat} (same : CELL_FULL.testBit p = CELL_FULL.testBit q)
    (opposed : TARGET_FULL.testBit p ≠ TARGET_FULL.testBit q) {zs : List Nat} {s : Finset Nat}
    (trace : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s) :
    ∃ w ∈ s, w.testBit p ≠ w.testBit q := by
  apply liveTrace_separates (fun w => w.testBit p ≠ w.testBit q) opposed _ _ trace
  · intro a b z hz diff
    by_contra sameAB
    push Not at sameAB
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    · exact diff (by simp [Nat.testBit_land, sameAB.1, sameAB.2])
    · exact diff (by simp [Nat.testBit_lor, sameAB.1, sameAB.2])
  · intro a z hz diff ha
    have hz' := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    exact diff (by simp [hz', Nat.testBit_xor, same, ha])

theorem allRaw_full {w : Nat} (source : w ∈ avMOf INP_ALL CELL_FULL) : w ∈ INP_ALL := by
  have h : INP_ALL.map (· &&& CELL_FULL) = INP_ALL := by decide +kernel
  have mem := (Finset.mem_filter.mp source).1
  simpa only [List.mem_toFinset, h] using mem

theorem subset_omit {word : Nat} {s : Finset Nat} (included : s ⊆ avMOf INP_ALL CELL_FULL)
    (absent : word ∉ s) : s ⊆ avMOf (rawWithout word) CELL_FULL := by
  have rawSubset : ∀ w ∈ INP_ALL, w &&& CELL_FULL = w := by decide +kernel
  intro w hw
  obtain ⟨⟨raw, rawIn, eq⟩, notZero, notConstant⟩ := by
    simpa only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] using included hw
  rw [rawSubset _ rawIn] at eq
  subst raw
  have rawNe : w ≠ word := fun h => absent (h ▸ hw)
  apply Finset.mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, ?_, rawSubset _ rawIn⟩), notZero, notConstant⟩
  simp [rawWithout, rawIn, rawNe]

theorem forced_selector {s : Finset Nat} {zs : List Nat} {p q a b : Nat}
    (inputs : s ⊆ avMOf INP_ALL CELL_FULL)
    (trace : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s)
    (equalCells : CELL_FULL.testBit p = CELL_FULL.testBit q)
    (opposed : TARGET_FULL.testBit p ≠ TARGET_FULL.testBit q)
    (only : ∀ w ∈ INP_ALL, w.testBit p ≠ w.testBit q → w = a ∨ w = b) :
    a ∈ s ∨ b ∈ s := by
  obtain ⟨sep, member, diff⟩ := live_separating_input equalCells opposed trace
  rcases only _ (allRaw_full (inputs member)) diff with rfl | rfl
  · exact Or.inl member
  · exact Or.inr member

theorem savings_pair {s : Finset Nat} {mask a b : Nat} (distinct : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (fa : isFlatOn mask a = true) (fb : isFlatOn mask b = true) :
    2 ≤ (s.filter (fun w => isFlatOn mask w = true)).card := by
  have included : ({a,b} : Finset Nat) ⊆ s.filter (fun w => isFlatOn mask w = true) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, fa⟩
    · exact Finset.mem_filter.mpr ⟨hb, fb⟩
  simpa [Finset.card_pair distinct] using Finset.card_le_card included

theorem savings_triple {s : Finset Nat} {mask a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (fa : isFlatOn mask a = true) (fb : isFlatOn mask b = true) (fc : isFlatOn mask c = true) :
    3 ≤ (s.filter (fun w => isFlatOn mask w = true)).card := by
  have included : ({a,b,c} : Finset Nat) ⊆ s.filter (fun w => isFlatOn mask w = true) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, fa⟩
    · exact Finset.mem_filter.mpr ⟨hb, fb⟩
    · exact Finset.mem_filter.mpr ⟨hc, fc⟩
  simpa [ab, ac, Finset.card_pair bc] using Finset.card_le_card included

structure MaskSymmetry (cell target : Nat) (avail : Finset Nat) where
  swaps : List (Nat × Nat)
  cell_fixed : permGateWord swaps cell = cell
  goal_fixed : permGateWord swaps target = target
  avail_fixed : avail.image (permGateWord swaps) = avail

theorem permGateWord_bop (swaps : List (Nat × Nat)) {m a b z : Nat}
    (hz : z ∈ bopM m a b) :
    permGateWord swaps z ∈ bopM (permGateWord swaps m)
      (permGateWord swaps a) (permGateWord swaps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases hz.1 with rfl | rfl
    · exact Or.inl (permGateWord_and swaps a b)
    · exact Or.inr (permGateWord_or swaps a b)
  · intro he
    apply hz.2.1 (permGateWord_inj swaps (he.trans (permGateWord_zero swaps).symm))
  · intro he
    exact hz.2.2 (permGateWord_inj swaps he)

theorem permGateWord_uop (swaps : List (Nat × Nat)) {m a z : Nat}
    (hz : z ∈ uopM m a) :
    permGateWord swaps z ∈ uopM (permGateWord swaps m) (permGateWord swaps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨by rw [hz.1, permGateWord_xor], fun he =>
    hz.2.1 (permGateWord_inj swaps (he.trans (permGateWord_zero swaps).symm)),
    fun he => hz.2.2 (permGateWord_inj swaps he)⟩

def bankWeight (s : Finset Nat) : Nat := s.sum id

theorem bankWeight_mono {s t : Finset Nat} (h : s ⊆ t) :
    bankWeight s ≤ bankWeight t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

abbrev CellSwaps := List (Nat × Nat)

def bankOf (s : St) : Finset Nat := (s.ws.map W.tt).toFinset

def minimumRoot (swaps : List CellSwaps) (s : St) : Bool :=
  let bank := bankOf s
  swaps.all (fun sw => Nat.ble (bankWeight bank) (bankWeight (bank.image (permGateWord sw))))

def rootStabilizers (swaps : List CellSwaps) (s : St) : List CellSwaps :=
  let bank := bankOf s
  swaps.filter (fun sw => decide (bank.image (permGateWord sw) = bank))

def preferredFirst (swaps : List CellSwaps) (z : Nat) : Bool :=
  swaps.all (fun sw => Nat.ble z (permGateWord sw z))

def symmetricOneKids (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell pairs guard budget : Nat) (s : St) : List (Bool × St) :=
  if minimumRoot swaps s then
    (oneKids raw lanes cell pairs guard budget (false,s)).filter
      (fun child => preferredFirst (rootStabilizers swaps s) child.2.ls)
  else []

theorem permGateWord_trace_one (swaps : List (Nat × Nat)) {m target inverter : Nat}
    {zs : List Nat} {s : Finset Nat} (trace : liveTrace (bopM m) (onlyInversion m inverter) target zs s) :
    liveTrace (bopM (permGateWord swaps m)) (onlyInversion (permGateWord swaps m) (permGateWord swaps inverter))
      (permGateWord swaps target) (zs.map (permGateWord swaps)) (s.image (permGateWord swaps)) := by
  induction zs generalizing s with
  | nil =>
    change s = {target} at trace
    simp [trace, liveTrace]
  | cons z zs ih =>
    rcases trace with ⟨_, ⟨a, rest, edge, fresh, all, rfl⟩, after⟩
    let f := permGateWord swaps
    change ∃ s', liveStep (bopM (f m)) (onlyInversion (f m) (f inverter)) (s.image f) (f z) s' ∧
      liveTrace (bopM (f m)) (onlyInversion (f m) (f inverter)) (f target) (zs.map f) s'
    refine ⟨(insert z rest).image f, ⟨a.image f, rest.image f, ?_, ?_, ?_, ?_⟩, ih after⟩
    · rcases edge with ⟨x, y, distinct, rfl, hb⟩ | ⟨x, rfl, hu⟩
      · exact Or.inl ⟨f x, f y, fun eq => distinct (permGateWord_inj swaps eq),
          by simp, permGateWord_bop swaps hb⟩
      · have h := Finset.mem_filter.mp hu
        exact Or.inr ⟨f x, by simp, Finset.mem_filter.mpr
          ⟨permGateWord_uop swaps h.1, congrArg f h.2⟩⟩
    · rintro hm
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
      have same : v = z := permGateWord_inj swaps eq
      exact fresh (same ▸ hv)
    · rw [all, Finset.image_union]
    · rw [Finset.image_insert]

theorem min_symmetric_trace_one {m target k : Nat} {av : Finset Nat}
    (possible : ∃ inverter, build (bopM m) (onlyInversion m inverter) target k av) :
    ∃ (inverter : Nat) (zs : List Nat) (s : Finset Nat), zs.length ≤ k ∧ s ⊆ av ∧
      livePor (bopM m) (onlyInversion m inverter) target 0 zs s ∧ zs.Nodup ∧
      (∀ z ∈ zs, z ∉ av) ∧
      (∀ f : MaskSymmetry m target av, bankWeight s ≤ bankWeight (s.image (permGateWord f.swaps))) ∧
      match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry m target av, s.image (permGateWord f.swaps) = s →
          z ≤ permGateWord f.swaps z := by
  classical
  let hk : ∃ n, ∃ inverter, build (bopM m) (onlyInversion m inverter) target n av := ⟨k, possible⟩
  let minK := Nat.find hk
  obtain ⟨code, optimal⟩ := Nat.find_spec hk
  have minK_le : minK ≤ k := Nat.find_min' hk possible
  let hW : ∃ w, ∃ s ⊆ av, (∃ d, build (bopM m) (onlyInversion m d) target minK s) ∧
      bankWeight s = w := ⟨bankWeight av, av, Finset.Subset.refl _, ⟨code, optimal⟩, rfl⟩
  obtain ⟨bank, hBank, ⟨seed, canBuild⟩, weight⟩ := Nat.find_spec hW
  have shortest (inv : Nat) : ∀ zs, zs.length < minK → ∀ s ⊆ av,
      ¬ liveTrace (bopM m) (onlyInversion m inv) target zs s := by
    intro zs shorter s ss ht
    exact Nat.find_min hk shorter ⟨inv, build_subset (liveTrace_to_build ht) ss⟩
  have existing : ∃ zs, zs.length = minK ∧ ∃ inv, ∃ s ⊆ bank,
      liveTrace (bopM m) (onlyInversion m inv) target zs s := by
    obtain ⟨zs, hb, s, hs, ht⟩ := compress_trace canBuild
    exact ⟨zs, le_antisymm hb (Nat.le_of_not_gt (fun h => shortest seed zs h _ (hs.trans hBank) ht)), seed, s, hs, ht⟩
  obtain ⟨zs, hSize, ⟨inverter, s, hs, trace⟩, lex⟩ := exists_lex_min minK
    (fun xs => ∃ inv, ∃ s ⊆ bank, liveTrace (bopM m) (onlyInversion m inv) target xs s) existing
  have hav : s ⊆ av := hs.trans hBank
  have hpor := suffix_por_of_min hs (fun xs h ss hi => shortest inverter xs h ss (hi.trans hBank))
    (fun ys h fit => lex ys h ⟨inverter, fit⟩) zs [] s rfl hSize rfl trace
  have noCollision : ¬ ((∃ z ∈ zs, z ∈ av) ∨ ¬ zs.Nodup) := by
    intro collision
    have less : countFresh zs av < minK := hSize ▸ countFresh_lt collision
    exact Nat.find_min hk less ⟨inverter, liveTrace_replay trace hav⟩
  refine ⟨inverter, zs, s, by simpa only [hSize] using minK_le, hav,
    by simpa using hpor, by by_contra hn; exact noCollision (Or.inr hn), ?_, ?_, ?_⟩
  · intro z hz raw
    exact noCollision (Or.inl ⟨z,hz,raw⟩)
  · intro f
    have imageTrace := permGateWord_trace_one f.swaps trace
    rw [f.cell_fixed, f.goal_fixed] at imageTrace
    have projected := liveTrace_to_build imageTrace
    rw [List.length_map, hSize] at projected
    have imageSub : s.image (permGateWord f.swaps) ⊆ av := by
      intro x hx
      have hx' := (Finset.image_subset_image hav) hx
      rwa [f.avail_fixed] at hx'
    have best := Nat.find_min' hW ⟨s.image (permGateWord f.swaps), imageSub,
      ⟨permGateWord f.swaps inverter, projected⟩, rfl⟩
    apply (bankWeight_mono hs).trans
    rw [weight]
    exact best
  · cases zs with
    | nil => trivial
    | cons z tail =>
      intro f same
      apply Nat.le_of_not_gt
      intro below
      have hImage := permGateWord_trace_one f.swaps trace
      rw [f.cell_fixed, f.goal_fixed, same] at hImage
      exact lex _ (by simpa using hSize) ⟨permGateWord f.swaps inverter, s, hs, hImage⟩ (Or.inl below)

def reachRootRefined (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (s : St) : Bool :=
  match k with
  | 0 | 1 | 2 => fastRefined raw lanes cell target ngoal pairs guard k false s
  | n+3 =>
      (minimumRoot swaps s && isGoalW target s.ws) ||
      (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (n+2) s).any
        (fun c => fastRefined raw lanes cell target ngoal pairs guard (n+2) c.1 c.2)

theorem reachRootRefined_complete {M target k inverter : Nat}
    {pairs lanes : List (Nat × Nat)} {bank : Finset Nat} {swaps : List CellSwaps}
    {raw : List Nat} {s : St} {zs : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (pairLayout : pairs = mkPairs M target (List.range NM))
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1)
        (p.2 - 1) (avMOf raw p.1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target bank, f.swaps = sw)
    (weightMin : ∀ f : MaskSymmetry M target bank,
      bankWeight (bankOf s) ≤ bankWeight ((bankOf s).image (permGateWord f.swaps)))
    (headMin : match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry M target bank, (bankOf s).image (permGateWord f.swaps) = bankOf s →
          z ≤ permGateWord f.swaps z)
    (hnd : (s.ws.map W.tt).Nodup) (hwf : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (hinv : LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws)
    (hpor : livePor (bopM M) (onlyInversion M inverter) target s.ls zs (bankOf s))
    (hle : zs.length ≤ k) (fresh : ∀ z ∈ zs, (listedInputs raw M).contains z = false) (uniq : zs.Nodup) :
    reachRootRefined swaps raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
      (packedGuard lanes.length) k s = true := by
  have weightOk : minimumRoot swaps s = true := by
    apply List.all_eq_true.mpr
    intro sw member
    obtain ⟨f,rfl⟩ := hSwaps sw member
    exact Nat.ble_eq.mpr (weightMin f)
  have complete (k : Nat) (seen : Bool) (s : St) (zs : List Nat)
      (distinct : (s.ws.map W.tt).Nodup) (wvalid : ∀ w ∈ s.ws, WWF M pairs lanes w)
      (inv : LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws)
      (tr : livePor (bopM M) (onlyInversion M inverter) target s.ls zs (s.ws.map W.tt).toFinset)
      (fits : zs.length ≤ k) (fresh : ∀ z ∈ zs, (listedInputs raw M).contains z = false)
      (unique : zs.Nodup) (used : seen = true → inverter ∉ zs) :
      fastRefined raw lanes M target (M ^^^ target) (2^pairs.length-1) (packedGuard lanes.length) k seen s = true := by
    rw [pairLayout] at wvalid ⊢
    exact fastRefined_complete ht0 ht1 hL_ok k seen s zs distinct wvalid inv tr fits fresh unique used
  have basic := complete k false s zs hnd hwf hinv hpor hle fresh uniq (by simp)
  cases k with
  | zero => simpa [reachRootRefined] using basic
  | succ k =>
    cases k with
    | zero => simpa [reachRootRefined] using basic
    | succ k =>
      cases k with
      | zero => simpa [reachRootRefined] using basic
      | succ k =>
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let legal := tightenedChild (listedInputs raw M) lanes g
        let refineKids := symmetricOneKids swaps (listedInputs raw M) lanes M m g (k+2) s
        let good (c : Bool × St) :=
          fastRefined raw lanes M target (M ^^^ target) m g (k+2) c.1 c.2
        change ((minimumRoot swaps s && isGoalW target s.ws) || refineKids.any good) = true
        rw [weightOk, Bool.true_and, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        right
        rw [List.any_eq_true]
        obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, _, cPor⟩ :=
          annotatedStep_sources hp hL_ok hnd hwf hinv hpor hle ready
        have preferred : preferredFirst (rootStabilizers swaps s) c.ls = true := by
          apply List.all_eq_true.mpr
          intro sw member
          have hentry := List.mem_filter.mp member
          obtain ⟨f, rfl⟩ := hSwaps sw hentry.1
          have fixes : (bankOf s).image (permGateWord f.swaps) = bankOf s :=
            of_decide_eq_true hentry.2
          rw [splitTrace] at headMin
          exact Nat.ble_eq.mpr (headMin f fixes)
        have noInput : (listedInputs raw M).contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, (listedInputs raw M).contains z = false :=
          fun z hz => fresh z (by simp [splitTrace, hz])
        have tailDistinct : (c.ls :: tail).Nodup := splitTrace ▸ uniq
        let c' := tightenHead lanes c
        have nameEq := tightened_rank lanes c
        have same := tightened_same lanes c
        have d' : (c'.ws.map W.tt).Nodup := by simpa only [c', same] using different
        have w' := tightened_valid wValid
        have por' : livePor (bopM M) (onlyInversion M inverter) target c'.ls tail (c'.ws.map W.tt).toFinset := by
          simpa only [c', nameEq, same] using cPor
        have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
          (laneInv_guard_one hL_ok different wValid cInv (livePor_to_trace cPor) fits)
        have inv' := tightened_laneInv_one wValid cInv g32
        have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
          (by simpa only [land_eq] using
            laneInv_guard_one hL_ok d' w' inv' (livePor_to_trace por') fits)
        have keep : legal c = some c' := by simp only [legal, tightenedChild, c', noInput,
          Bool.false_eq_true, ↓reduceIte, ready']
        have preferred' : preferredFirst (rootStabilizers swaps s) c'.ls = true := nameEq ▸ preferred
        have locate (mode : Bool) (memb : (mode, c') ∈ oneKids (listedInputs raw M) lanes M m g (k+2) (false,s)) :
            (mode, c') ∈ refineKids := by
          unfold refineKids symmetricOneKids
          rw [ite_eq_left weightOk]
          exact List.mem_filter.mpr ⟨memb, preferred'⟩
        have reaches (mode : Bool) (allowedInv : mode = true → inverter ∉ tail) :
            good (mode,c') = true := by
          unfold good
          exact complete (k+2) mode c' tail d' w' inv'
            por' fits tailFresh (List.nodup_cons.mp tailDistinct).2 allowedInv
        have rootMoves : oneKids (listedInputs raw M) lanes M m g (k+2) (false,s) =
          ((binaryKids M m g (k+2) s).filterMap legal).map (fun b => (false,b)) ++
          ((unaryKids M m g (k+2) s).filterMap legal).map (fun b => (true,b)) := rfl
        rcases allowed with fromBinary | ⟨fromUnary, isInv⟩
        · refine ⟨(false,c'), locate false ?_, reaches false (by simp)⟩
          rw [rootMoves]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨c,fromBinary,keep⟩, rfl⟩)
        · refine ⟨(true,c'), locate true ?_, reaches true ?_⟩
          · rw [rootMoves]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨c,fromUnary,keep⟩, rfl⟩)
          · intro _
            simpa only [isInv] using (List.nodup_cons.mp tailDistinct).1

theorem prove_submat_refined {raw : List Nat} {swaps : List CellSwaps} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeOf raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefuteOneOf raw p.1 (p.2 - 1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target (avMOf raw M), f.swaps = sw)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !reachRootRefined swaps raw lanes M target ngoal m60 guard K s) = true) :
    SubRefuteOneOf raw M K := by
  intro originalInversion hb
  unfold checkNodeOf at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  rw [← ht_eq] at hb
  obtain ⟨inverter, zs, S, hzs_le, hS_sub, hpor, hNotRepeat, hNoRaw, hWeight, hHead⟩ :=
    min_symmetric_trace_one ⟨originalInversion, hb⟩
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) ((avMOf raw) p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp (inverter &&& p.1)
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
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
      simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (onlyInversion M inverter) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := broaden_trace (livePor_to_trace hpor')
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
  have hinv_l : LaneInvOne inverter (avMOf raw) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, (avMOf raw) (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  have actualTrace := livePor_to_trace hpor'
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard_one hL_props hl_nd hwf_l hinv_l actualTrace hzs_le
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
  have unused : ∀ z ∈ zs, (listedInputs raw M).contains z = false := by
    intro z hz
    apply Bool.eq_false_iff.mpr
    intro present
    exact hNoRaw z hz (listedInputs_member (List.contains_iff_mem.mp present))
  have bankEq : bankOf ⟨0,binit - sumC l,l⟩ = S := hl_fs
  have h1 := reachRootRefined_complete (s := ⟨0,binit - sumC l,l⟩) ht0 ht1 rfl hpairs hL_props hSwaps
    (by simpa only [bankEq] using hWeight) (by cases zs <;> simpa only [bankEq] using hHead)
    hl_nd hwf_l hinv_l hpor' hzs_le unused hNotRepeat
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !reachRootRefined swaps raw lanes M target ngoal m60 guard K ⟨0, binit - sumC l, l⟩ = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem expandRefined (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (roots : List St)
    (noGoal : roots.all (fun s => !(minimumRoot swaps s && isGoalW target s.ws)) = true)
    (children : (roots.flatMap (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2))).all
      (fun c => !fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2) = true) :
    roots.all (fun s => !reachRootRefined swaps raw lanes cell target ngoal pairs guard (k+3) s) = true := by
  rw [List.all_eq_true]
  intro s hs
  change (Bool.not ((minimumRoot swaps s && isGoalW target s.ws) ||
    (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2) s).any
      (fun c => fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2))) = true
  rw [Bool.not_eq_true', Bool.or_eq_false_iff]
  refine ⟨by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp noGoal s hs, ?_⟩
  cases yes : (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2) s).any
      (fun c => fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2)
  · rfl
  · obtain ⟨c, hc, result⟩ := List.any_eq_true.mp yes
    have impossible := List.all_eq_true.mp children c (List.mem_flatMap.mpr ⟨s,hs,hc⟩)
    simp [result] at impossible

def refinedMoves (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (h w cell pairs guard budget : Nat) (parent : Bool × St) : List (Bool × St) :=
  if refinedEntry h w pairs parent.1 parent.2 then
    let legal := refinedChild raw projections lanes guard parent.2
    ((binaryKids cell pairs guard budget parent.2).filterMap legal |>.map (parent.1, ·)) ++
      (if parent.1 then [] else ((unaryKids cell pairs guard budget parent.2).filterMap legal |>.map (true,·)))
  else []

theorem expandRefinedMoves (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (h w cell target ngoal pairs guard k : Nat) (parent : Bool × St)
    (ng : isGoalW target parent.2.ws = false)
    (tiles : (refinedMoves raw projections lanes h w cell pairs guard (k+2) parent).all
      (fun c => !runRefined raw projections lanes h w cell target ngoal pairs guard (k+2) c.1 c.2) = true) :
    !runRefined raw projections lanes h w cell target ngoal pairs guard (k+3) parent.1 parent.2 = true := by
  let after := runRefined raw projections lanes h w cell target ngoal pairs guard (k+2)
  change !(refinedStep raw projections lanes h w cell target pairs guard (k+2) after parent.1 parent.2) = true
  rw [refinedStep_eq]
  have noMove :
      ((refinedMoves raw projections lanes h w cell pairs guard (k+2) parent).any
        (fun c => after c.1 c.2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨c, member, hr⟩ := List.any_eq_true.mp found
    have contra := List.all_eq_true.mp tiles _ member
    change !(after c.1 c.2) = true at contra
    simp only [hr] at contra
    exact Bool.false_ne_true contra
  cases ha : refinedEntry h w pairs parent.1 parent.2
  · simp
  · simp only [refinedMoves, ha, ↓reduceIte, List.any_append, List.any_map] at noMove
    cases hb : parent.1 <;>
      simpa [ha, hb, ng, orB_eq, Function.comp_def] using noMove

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_refuted (never : SubRefuteOneOf INP_ALL CELL_FULL 14)
    (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (notSmall : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (19491975612 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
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
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  let values := inversionValues C.gates X_FULL 12
  have small : values.card ≤ 1 :=
    (inversionValues_card_le C.gates X_FULL 12).trans notSmall
  obtain ⟨inverter, bounds⟩ : ∃ z, ∀ n ∈ values, n = z := by
    by_cases someWord : values.Nonempty
    · obtain ⟨z, hz⟩ := someWord
      exact ⟨z, fun n hn => Finset.card_le_one.mp small n hn z hz⟩
    · exact ⟨0, fun n hn => (someWord ⟨n,hn⟩).elim⟩
  have issued := to_buildSelected C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 values
    12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv (Finset.Subset.refl _) C.output hfin
  have hb := build_mono (restrict_unary_outputs bounds issued) hs
  rw [← hTARGET_proper.2.2] at hb
  exact never inverter hb

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem transport_restricted_bound {raw : List Nat} {a b k : Nat} (swaps : List (Nat × Nat))
    (maskEq : permGateWord swaps b = a)
    (goalEq : permGateWord swaps (TARGET_FULL &&& b) = TARGET_FULL &&& a)
    (inputsEq : (avMOf raw b).image (permGateWord swaps) = avMOf raw a)
    (source : SubRefuteOneOf raw a k) : SubRefuteOneOf raw b k := by
  intro inverter candidate
  obtain ⟨zs, budget, s, included, trace⟩ := compress_trace candidate
  have projected := permGateWord_trace_one swaps trace
  rw [maskEq, goalEq] at projected
  have fits : s.image (permGateWord swaps) ⊆ avMOf raw a := by
    rw [← inputsEq]
    exact Finset.image_subset_image included
  have shorter := build_mono (build_subset (liveTrace_to_build projected) fits) (by simpa using budget)
  exact source _ shorter

theorem finish_from_three_restricted_bounds
    (four : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOneOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 12) :
    SubRefuteOneOf INP_ALL CELL_FULL 14 := by
  intro inverter possible
  have hGoal : TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
  rw [hGoal] at possible
  obtain ⟨zs, size, s, inputs, chosenTrace⟩ := compress_trace possible
  have trace := broaden_trace chosenTrace
  have row2or5 : 258048 ∈ s ∨ 67645734912 ∈ s :=
    forced_selector inputs trace (p := 12) (q := 30)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases row5 : 67645734912 ∈ s
  · have column45 : 17452565520 ∈ s ∨ 34905131040 ∈ s :=
      forced_selector inputs trace (p := 34) (q := 35)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    by_cases row2 : 258048 ∈ s
    · rcases column45 with col4 | col5
      · have mirrored : SubRefuteOneOf INP_ALL fourByFiveB 11 :=
          transport_restricted_bound swapLastColumns (by decide +kernel) (by decide +kernel) (by decide +kernel) four
        have three := savings_triple (mask := fourByFiveB)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col4
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace inputs (by omega)
      · have three := savings_triple (mask := fourByFiveA)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col5
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings four (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace inputs (by omega)
    · have narrowed : s ⊆ avMOf rawNoR2 CELL_FULL := subset_omit inputs row2
      rcases column45 with col4 | col5
      · have mirrored : SubRefuteOneOf rawNoR2 fiveByFiveB 12 :=
          transport_restricted_bound swapLastColumns (by decide +kernel) (by decide +kernel) (by decide +kernel) five
        have two := savings_pair (mask := fiveByFiveB) (by decide +kernel) row5 col4
          (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace narrowed (by omega)
      · have two := savings_pair (mask := fiveByFiveA) (by decide +kernel) row5 col5
          (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings five (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace narrowed (by omega)
  · have narrowed : s ⊆ avMOf rawNoR5 CELL_FULL := subset_omit inputs row5
    have row2 := row2or5.resolve_right row5
    have row1or5 : 4032 ∈ s ∨ 67645734912 ∈ s :=
      forced_selector inputs trace (p := 8) (q := 32)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have row1 := row1or5.resolve_right row5
    have two := savings_pair (mask := withoutMiddleRows) (by decide +kernel) row1 row2
      (by decide +kernel) (by decide +kernel)
    exact no_one_trace_with_savings last (by decide +kernel) (by decide +kernel)
      (by decide +kernel) chosenTrace narrowed (by omega)

theorem lower_from_restricted_cases
    (four : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOneOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 12)
    (C : Circuit) (basis : FanInTwo C) (one : PEqualNP.NotBracket.notCount C ≤ 1)
    (rep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C) :
    15 ≤ C.size := by
  by_contra below
  exact circuit_refuted (finish_from_three_restricted_bounds four five last) C
    (fun g hg => ⟨(basis g hg).1, (basis g hg).2⟩) (by omega) one rep

theorem bound_for_smaller_bank {raw restricted : List Nat} {cell budget : Nat}
    (included : restricted ⊆ raw) (bound : SubRefuteOneOf raw cell budget) :
    SubRefuteOneOf restricted cell budget := by
  intro inverter candidate
  apply bound inverter
  apply build_subset candidate
  intro w listed
  simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at listed ⊢
  obtain ⟨⟨word, member, eq⟩, zero, one⟩ := listed
  exact ⟨⟨word,included member,eq⟩,zero,one⟩

theorem remove_row_two_bound {cell k : Nat} (h : SubRefuteOneOf INP_ALL cell k) :
    SubRefuteOneOf rawNoR2 cell k :=
  bound_for_smaller_bank List.filter_sublist.subset h

theorem remove_row_five_bound {cell k : Nat} (h : SubRefuteOneOf INP_ALL cell k) :
    SubRefuteOneOf rawNoR5 cell k :=
  bound_for_smaller_bank List.filter_sublist.subset h

theorem transfer_b3c03cb (source : SubRefuteOneOf INP_ALL 0xd3403cf 8) :
    SubRefuteOneOf INP_ALL 0xb3c03cb 8 :=
  transport_restricted_bound [(31,32), (30,33), (25,26), (24,27), (13,14), (12,15), (7,8), (6,9), (5,23), (4,22), (3,18), (2,19), (1,20), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aebac002b (source : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0xaebac002b 9 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aeba40029 (source : SubRefuteOneOf INP_ALL 0x175805d6 8) :
    SubRefuteOneOf INP_ALL 0xaeba40029 8 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_8eba4002b (source : SubRefuteOneOf INP_ALL 0x135805d7 8) :
    SubRefuteOneOf INP_ALL 0x8eba4002b 8 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aeb00002b (source : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0xaeb00002b 8 :=
  transport_restricted_bound [(32,35), (32,34), (26,29), (26,28), (20,23), (20,22), (14,17), (14,16), (8,11), (8,10), (2,5), (2,4)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

deriving instance DecidableEq for W, St

abbrev GatePacket := Bool × Nat × Nat × Nat

def decodeTail (input : List W) : Nat → Nat → List W :=
  Nat.rec (motive := fun _ => Nat → List W) (fun _ => [])
    (fun _ rest word =>
      let slot := word &&& 15
      if slot = 0 then []
      else input.getD (slot-1) ⟨0,0,0,0,0,0,0,0⟩ :: rest (word >>> 4))

def decodePacket (input : List W) (cell goal : Nat) (cuts : List (Nat × Nat)) (p : GatePacket) : Bool × St :=
  let rank := p.2.1
  let word := mkW (mkPairs cell goal (List.range NM)) cuts rank
  (p.1, ⟨rank,p.2.2.1,word :: decodeTail input 16 p.2.2.2⟩)

namespace Witness

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [3, 19]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [20, 23]⟩,
    ⟨.or, [24, 22]⟩,
    ⟨.or, [2, 25]⟩], 26⟩

set_option maxRecDepth 100000 in
theorem upper : ∃ C : Circuit,
    FanInTwo C ∧
    NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end Witness

structure ShapeConfig where
  rawInputs : List Nat
  cell : Nat
  target : Nat
  opposing : Nat
  pairs : Nat
  guard : Nat
  initialCredit : Nat
  budget : Nat
  lanes : List (Nat × Nat)
  inputs : List W
  swaps : List CellSwaps

namespace ShapeConfig

def inputRoles (d : ShapeConfig) : List Nat := listedInputs d.rawInputs d.cell

def roots (d : ShapeConfig) : List St :=
  (d.inputs.sublists.filter (okRoot d.pairs d.guard d.initialCredit d.budget)).map
    (fun bank => ⟨0, Nat.sub d.initialCredit (sumC bank), bank⟩)

def steps (d : ShapeConfig) (k : Nat) (s : St) : List (Bool × St) :=
  symmetricOneKids d.swaps d.inputRoles d.lanes d.cell d.pairs d.guard k s

def frontier (d : ShapeConfig) : List (Bool × St) :=
  d.roots.flatMap (d.steps (d.budget-1))

def refuted (d : ShapeConfig) (s : St) : Bool :=
  !reachRootRefined d.swaps d.rawInputs d.lanes d.cell d.target d.opposing d.pairs d.guard d.budget s

def check (d : ShapeConfig) : Bool :=
  checkNodeOf d.rawInputs d.cell d.target d.opposing d.pairs d.guard d.initialCredit d.budget d.lanes d.inputs

def checksSymmetries (d : ShapeConfig) : Bool :=
  d.swaps.all fun s => decide (
    permGateWord s d.cell = d.cell ∧ permGateWord s d.target = d.target ∧
    (avMOf d.rawInputs d.cell).image (permGateWord s) = avMOf d.rawInputs d.cell)

def goalLabelGone (d : ShapeConfig) : Bool :=
  d.roots.all fun s => !(minimumRoot d.swaps s && isGoalW d.target s.ws)

theorem checked_bound (d : ShapeConfig) (valid : d.check = true) (moves : d.checksSymmetries = true)
    (validCuts : ∀ p ∈ d.lanes, SubRefuteOneOf d.rawInputs p.1 (p.2-1))
    (excluded : d.roots.all d.refuted = true) :
    SubRefuteOneOf d.rawInputs d.cell d.budget := by
  apply prove_submat_refined valid validCuts _ excluded
  intro sw present
  have x : permGateWord sw d.cell = d.cell ∧ permGateWord sw d.target = d.target ∧
      (avMOf d.rawInputs d.cell).image (permGateWord sw) = avMOf d.rawInputs d.cell :=
    of_decide_eq_true (List.all_eq_true.mp moves sw present)
  exact ⟨⟨sw, x.1, x.2.1, x.2.2⟩, rfl⟩

def reject (d : ShapeConfig) (k : Nat) (s : Bool × St) : Bool :=
  !fastRefined d.rawInputs d.lanes d.cell d.target d.opposing d.pairs d.guard k s.1 s.2

theorem certify (d : ShapeConfig) (k : Nat) (budget : d.budget = k+3)
    (goalGone : d.goalLabelGone = true)
    (checked : d.frontier.all (d.reject (k+2)) = true) :
    d.roots.all d.refuted = true := by
  have prev : d.budget - 1 = k+2 := by omega
  simp only [frontier, prev] at checked
  change d.roots.all (fun s => !reachRootRefined d.swaps d.rawInputs d.lanes d.cell d.target d.opposing
    d.pairs d.guard d.budget s) = true
  rw [budget]
  exact expandRefined d.swaps d.rawInputs d.lanes d.cell d.target d.opposing d.pairs d.guard k d.roots goalGone checked

end ShapeConfig

def wireFromBits (tt lo hi flatZero flatOne : Nat) : W :=
  let different := Nat.xor lo hi
  ⟨tt,lo,hi,Nat.land lo different,different,flatZero,flatOne,Nat.lor flatZero flatOne⟩

def ShapeConfig.withInputTruths (raw : List Nat) (cell target opposing pairs guard credit budget : Nat)
    (cuts : List (Nat × Nat)) (truths : List Nat) (swaps : List CellSwaps) : ShapeConfig :=
  let dependencies := mkPairs cell target (List.range NM)
  ⟨raw, cell, target, opposing, pairs, guard, credit, budget, cuts,
    truths.map (mkW dependencies cuts), swaps⟩

namespace Core135805d7
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths INP_ALL 0x135805d7 0x1480194 0x12100443
    0x1ffffffffffff 0x0 0x0 8
    []
    [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410]
    [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Core135805d7_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Core135805d7

namespace Core175805d6
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths INP_ALL 0x175805d6 0x1480194 0x16100442
    0x1ffffffffffff 0x0 0x0 8
    []
    [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410]
    [[(0,18), (1,20), (2,19), (3,21), (4,22), (5,23), (7,8), (13,14), (25,26), (31,32)]]

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Core175805d6_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Core175805d6

namespace Cored3403cf
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths INP_ALL 0xd3403cf 0x904018c 0x4300243
    0x1ffffffffffff 0x0 0x0 8
    []
    [0xf, 0x3c0, 0x340000, 0xd000000, 0x1040041, 0x82, 0x4100104, 0x8200208]
    []

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cored3403cf_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Cored3403cf

namespace Cycle10
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths INP_ALL 0xf3c03cf 0x90c018c 0x6300243
    0xffffffffffffffff 0x820 0x820 9
    [(0xd3403cf, 9), (0xb3c03cb, 9)]
    [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208]
    [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,6), (1,9), (2,8), (3,7), (4,10), (5,11), (13,15), (18,24), (19,27), (20,26), (21,25), (22,28), (23,29), (31,33)], [(0,9), (0,20), (0,25), (1,6), (1,21), (1,26), (2,7), (2,18), (2,27), (3,8), (3,19), (3,24), (4,10), (4,22), (4,28), (5,11), (5,23), (5,29), (12,15), (12,14), (12,13), (30,33), (30,32), (30,31)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)], [(0,25), (0,20), (0,9), (1,26), (1,21), (1,6), (2,27), (2,18), (2,7), (3,24), (3,19), (3,8), (4,28), (4,22), (4,10), (5,29), (5,23), (5,11), (12,13), (12,14), (12,15), (30,31), (30,32), (30,33)], [(0,26), (1,25), (2,24), (3,27), (4,28), (5,29), (6,20), (7,19), (8,18), (9,21), (10,22), (11,23), (12,14), (30,32)]]

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cycle10_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Cycle10

namespace Diagonal10
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths INP_ALL 0x175c05d7 0x14c0194 0x16100443
    0xffffffffffffffff 0x820 0x820 9
    [(0x135805d7, 9), (0x175805d6, 9)]
    [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]
    [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]

abbrev roles := shape.rawInputs
abbrev cell := shape.cell
abbrev target := shape.target
abbrev neg := shape.opposing
abbrev pairBits := shape.pairs
abbrev guard := shape.guard
abbrev lanes := shape.lanes
abbrev permutations := shape.swaps
abbrev roots := shape.roots
abbrev first := shape.frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Diagonal10_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Diagonal10

namespace Diagonal11
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR2 0x175d75d7 0x14d7194 0x16100443
    (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 0x21860 10
    [(0x175c05d7, 10), (0x175805d6, 9), (0x135805d7, 9)]
    [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1041041, 0x2082082, 0x4104104, 0x10410410]
    [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Diagonal11_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Diagonal11

namespace PlainOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ⟨INP_ALL, 0x1f7c07df, 0x94c019c, 0x16300643,
    (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff), 0x20820820, 0x21861861, 11,
    [(0x1e78079e, 10), (0x1d74075d, 10), (0x1b6c06db, 10), (0x175c05d7, 10), (0xf3c03cf, 10)],
    [wireFromBits 0x1f 0x3fffffff (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300c0300c03) 0x0 0x0, wireFromBits 0x7c0 0x3ffffc0000000 (Nat.lor (Nat.shiftLeft 0x701c0701 64) 0xc0701c0701c0701c) 0x0 0x0, wireFromBits 0x7c0000 (Nat.lor (Nat.shiftLeft 0xffff 64) 0xfffc000000000000) (Nat.lor (Nat.shiftLeft 0x180601806 64) 0x180601806018060) 0x0 0x0, wireFromBits 0x1f000000 (Nat.lor (Nat.shiftLeft 0xfffff0000 64) 0x0) (Nat.lor (Nat.shiftLeft 0xe0380e038 64) 0xe0380e0380e0380) 0x0 0x0, wireFromBits 0x1040041 (Nat.lor (Nat.shiftLeft 0x3ff0000 64) 0xffc000000000000) (Nat.lor (Nat.shiftLeft 0x14050140 64) 0x5014050140501405) 0x1 0x0, wireFromBits 0x2080082 (Nat.lor (Nat.shiftLeft 0x3f 64) 0xf00000ffc0000000) (Nat.lor (Nat.shiftLeft 0x208822088 64) 0x2208822088220882) 0x40 0x0, wireFromBits 0x4100104 0x3ff00000003ff (Nat.lor (Nat.shiftLeft 0x481204812 64) 0x481204812048120) 0x1000 0x0, wireFromBits 0x8200208 (Nat.lor (Nat.shiftLeft 0xffc000000 64) 0xffc00) (Nat.lor (Nat.shiftLeft 0x120481204 64) 0x8120481204812048) 0x40000 0x0, wireFromBits 0x10400410 (Nat.lor (Nat.shiftLeft 0xffc0 64) 0x3ff00000) (Nat.lor (Nat.shiftLeft 0x842108421 64) 0x842108421084210) 0x1000000 0x0],
    [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)]]⟩

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots
abbrev first := shape.frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PlainOne_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end PlainOne

namespace FirstOmitOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ⟨rawNoR2, 0x1f7df7df, 0x94df19c, 0x16300643,
    (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff), 0x820820820820820, 0x8618618a28a28a0, 12,
    [(0x1f7c07df, 12), (0x1e78079e, 10), (0x1d74075d, 10), (0x1b6c06db, 10), (0x175c05d7, 10), (0xf3c03cf, 10), (0x1e79e79e, 11), (0x1d75d75d, 11), (0x1b6db6db, 11), (0x175d75d7, 11)],
    [wireFromBits 0x1f 0x3fffffff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300c 64) 0x300c0300c0300c0) 64) 0x300c0300c0300c03) 0x0 0x0, wireFromBits 0x7c0 0x3ffffc0000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c070 64) 0x1c0701c0701c0701) 64) 0xc0701c0701c0701c) 0x0 0x0, wireFromBits 0x7c0000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0xfffffff000000000) 64) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60180 64) 0x6018060180601806) 64) 0x180601806018060) 0x0 0x0, wireFromBits 0x1f000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffc 64) 0x0) 64) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x380e03 64) 0x80e0380e0380e038) 64) 0xe0380e0380e0380) 0x0 0x0, wireFromBits 0x1041041 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffc 64) 0x3ff000000000) 64) 0xffc000000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5014 64) 0x501405014050140) 64) 0x5014050140501405) 0x1000000040 0x0, wireFromBits 0x2082082 (Nat.lor (Nat.shiftLeft 0xffc0000000003f 64) 0xf00000ffc0000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x82208 64) 0x8220882208822088) 64) 0x2208822088220882) 0x40000001000 0x0, wireFromBits 0x4104104 (Nat.lor (Nat.shiftLeft 0xffc0 64) 0x3ff00000003ff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120481 64) 0x2048120481204812) 64) 0x481204812048120) 0x1000000040000 0x0, wireFromBits 0x8208208 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff000 64) 0x3ff0000) 64) 0xffc00) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48120 64) 0x4812048120481204) 64) 0x8120481204812048) 0x40000001000000 0x0, wireFromBits 0x10410410 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0xff00000ffc000000) 64) 0x3ff00000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210842 64) 0x1084210842108421) 64) 0x842108421084210) 0x40000000 0x0],
    [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)]]⟩

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots
abbrev first := shape.frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FirstOmitOne_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end FirstOmitOne

namespace R5Support7df00001f
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0x7df00001f 0x48900001c 0x356000003
    0xffffffffffffff 0x20 0x20 9
    [(0x3cf00000f, 9)]
    [0x1f, 0x1f000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008, 0x410000010]
    []

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Support7df00001f_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Support7df00001f

namespace R5Support6db6c001b
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0x6db6c001b 0x4894c0018 0x252200003
    0x7fffffffffffffff 0x0 0x0 9
    []
    [0x1b, 0x6c0000, 0x1b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010]
    []

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Support6db6c001b_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Support6db6c001b

namespace R5Supporte79e40039
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0xe79e40039 0x409c40038 0xa70200001
    0x7fffffffffffffff 0x0 0x0 9
    []
    [0x39, 0xe40000, 0x39000000, 0x41040001, 0x208200008, 0x410400010, 0x820800020]
    [[(0,21), (1,19), (2,20), (3,18), (4,22), (5,23), (6,9), (12,15), (24,27), (30,33)]]

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Supporte79e40039_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Supporte79e40039

namespace R5Supportebae8003a
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0xebae8003a 0x488c80038 0xa32200002
    0x7fffffffffffffff 0x0 0x0 9
    []
    [0x3a, 0xe80000, 0x3a000000, 0x82080002, 0x208200008, 0x410400010, 0x820800020]
    []

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Supportebae8003a_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Supportebae8003a

namespace R5Supportdf7dc0037
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0xdf7dc0037 0x481cc0034 0x976100003
    (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 0x0 10
    []
    [0x37, 0xdc0000, 0x37000000, 0x41040001, 0x82080002, 0x104100004, 0x410400010, 0x820800020]
    []

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Supportdf7dc0037_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Supportdf7dc0037

namespace SecondOmitOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ⟨rawNoR5, 0xffffc003f, 0x489cc003c, 0xb76300003,
    (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff), (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820), (Nat.lor (Nat.shiftLeft 0x238e38e 64) 0x28a28a28a2861861), 12,
    [(0xefbec003b, 11), (0xdf7dc0037, 11), (0xbefbc002f, 11), (0x7df7c001f, 11), (0xebae8003a, 10), (0xe79e40039, 10), (0xaebac002b, 10), (0x6db6c001b, 10), (0x3cf3c000f, 10), (0xefb00003b, 10), (0x7df00001f, 10), (0xaeb00002b, 9), (0x3cf00000f, 9), (0xaeba40029, 9), (0x8eba4002b, 9)],
    [wireFromBits 0x3f 0xffffffffffff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x300300300300300) 64) 0x3003003003003003) 0x0 0x0, wireFromBits 0xfc0000 (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffff000000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00c00c00c) (Nat.lor (Nat.shiftLeft 0x104 64) 0x1040000000000000) 0x0, wireFromBits 0x3f000000 (Nat.lor (Nat.shiftLeft 0xffffff00000000 64) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 64) 0xf00f00f00f00f00f) 64) 0xf00f00f00f00f0) 0x0 0x0, wireFromBits 0x41040001 (Nat.lor (Nat.shiftLeft 0xfff00000000 64) 0xfff000000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1011 64) 0x110110110110110) 64) 0x1101101101101101) 0x1000000 0x0, wireFromBits 0x82080002 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0xff000000000000ff) 64) 0xf000000000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120 64) 0x1201201201201201) 64) 0x2012012012012012) 0x40000000 0x0, wireFromBits 0x104100004 0xfff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2242 64) 0x2422422422422422) 64) 0x4224224224224224) (Nat.lor (Nat.shiftLeft 0x104004 64) 0x40041041000001) 0x0, wireFromBits 0x208200008 (Nat.lor (Nat.shiftLeft 0xfff00000000000 64) 0xfff000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4084 64) 0x840840840840840) 64) 0x8408408408408408) 0x40 0x0, wireFromBits 0x410400010 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff0 64) 0xfff00) 64) 0xfff000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 64) 0x4004004004004004) 64) 0x40040040040040) (Nat.lor (Nat.shiftLeft 0x104104 64) 0x1001000001000) 0x0, wireFromBits 0x820800020 (Nat.lor (Nat.shiftLeft 0xfff00000 64) 0xfff000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8808 64) 0x8088088088088088) 64) 0x880880880880880) (Nat.lor (Nat.shiftLeft 0x100 64) 0x1001040000040000) 0x0],
    []⟩

abbrev cell := shape.cell
abbrev target := shape.target
abbrev lanes := shape.lanes
abbrev roots := shape.roots
abbrev first := shape.frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma SecondOmitOne_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end SecondOmitOne

namespace Core3cf00000f
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0x3cf00000f 0x8900000c 0x346000003
    0x7ffffffff 0x0 0x0 8
    []
    [0xf, 0xf000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008]
    [[(0,26), (1,25), (2,24), (3,27), (4,28), (5,29), (6,8), (12,14), (18,20), (30,32)]]

abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Core3cf00000f_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end Core3cf00000f

namespace R5Support3cf3c000f
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0x3cf3c000f 0x890c000c 0x346300003
    0x7fffffffffffffff 0x20 0x20 9
    [(0x3cf00000f, 9)]
    [0xf, 0x3c0000, 0xf000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008]
    []

abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Support3cf3c000f_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Support3cf3c000f

namespace R5Supportefbec003b
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0xefbec003b 0x489cc0038 0xa72200003
    (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 0x861860820820 10
    [(0xebae8003a, 10), (0xe79e40039, 10), (0xaebac002b, 10), (0x6db6c001b, 10), (0xefb00003b, 10), (0xaeb00002b, 9), (0xaeba40029, 9), (0x8eba4002b, 9)]
    [0x3b, 0xec0000, 0x3b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010, 0x820800020]
    []

abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Supportefbec003b_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Supportefbec003b

namespace R5Supportbefbc002f
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0xbefbc002f 0x898c002c 0xb66300003
    (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 0x861861820 10
    [(0xaebac002b, 10), (0x3cf3c000f, 10), (0xaeb00002b, 9), (0x3cf00000f, 9), (0xaeba40029, 9), (0x8eba4002b, 9)]
    [0x2f, 0xbc0000, 0x2f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x820800020]
    []

abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Supportbefbc002f_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Supportbefbc002f

namespace R5Support7df7c001f
open PEqualNP.Outside.V_meta_125030__k15_aux

def shape : ShapeConfig :=
  ShapeConfig.withInputTruths rawNoR5 0x7df7c001f 0x4894c001c 0x356300003
    (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 0x860820 10
    [(0x6db6c001b, 10), (0x3cf3c000f, 10), (0x7df00001f, 10), (0x3cf00000f, 9)]
    [0x1f, 0x7c0000, 0x1f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x410400010]
    []

abbrev roots := shape.roots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5Support7df7c001f_valid : shape.check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma labelCheck : shape.goalLabelGone = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symmetryCheck : shape.checksSymmetries = true := by decide +kernel

end R5Support7df7c001f

def CheckedWindows {α : Type} (states : List α) (check : α → Bool)
    (offset : Nat) : List Nat → Prop
  | [] => (states.drop offset).all check = true
  | span :: more =>
    ((states.drop offset).take span).all check = true ∧
    CheckedWindows states check (offset + span) more

theorem checkedWindows_sound {α : Type} (states : List α) (check : α → Bool)
    (offset : Nat) (spans : List Nat) (proof : CheckedWindows states check offset spans) :
    (states.drop offset).all check = true := by
  induction spans generalizing offset with
  | nil => exact proof
  | cons span more ih =>
    change _ ∧ _ at proof
    have rest : ((states.drop offset).drop span).all check = true := by
      rw [List.drop_drop]
      exact ih _ proof.2
    rw [← List.take_append_drop span (states.drop offset), List.all_append, proof.1, rest]
    rfl

theorem coveredByWindows {α : Type} (states : List α) (check : α → Bool)
    (spans : List Nat) (proof : CheckedWindows states check 0 spans) :
    states.all check = true :=
  checkedWindows_sound states check 0 spans proof

def packetFromTag (outputs credits : List Nat) (outputBits creditBits tag : Nat) : GatePacket :=
  let outputIndex := (tag >>> 1) &&& ((1 <<< outputBits) - 1)
  let creditIndex := (tag >>> (1 + outputBits)) &&& ((1 <<< creditBits) - 1)
  (tag.testBit 0, outputs.getD outputIndex 0, credits.getD creditIndex 0, tag >>> (1 + outputBits + creditBits))

def packetEval (d : ShapeConfig) (inputs : List Nat) (banks : List (Nat × List Nat)) (h w : Nat) :=
  runRefined inputs banks d.lanes h w d.cell d.target d.opposing d.pairs d.guard

theorem packetEval_eq (d : ShapeConfig) (inputs : List Nat) (banks : List (Nat × List Nat)) (h w : Nat)
    (hi : inputs = listedInputs d.rawInputs d.cell) (hb : banks = projectedBank d.rawInputs d.lanes)
    (hh : h = (pairRows d.cell d.target).length) (hw : w = (pairColumns d.cell d.target).length)
    (k : Nat) (s : Bool × St) :
    (!packetEval d inputs banks h w k s.1 s.2) = d.reject k s := by
  cases hi
  cases hb
  cases hh
  cases hw
  rfl

theorem checkedMap {α β : Type} (xs : List α) (decode : α → β)
    (check : α → Bool) (wanted : β → Bool) (ys : List β)
    (listed : xs.map decode = ys) (same : ∀ x, check x = wanted (decode x))
    (verified : xs.all check = true) : ys.all wanted = true := by
  rw [← listed]
  apply List.all_eq_true.mpr
  intro e member
  obtain ⟨x, existsHere, rfl⟩ := List.mem_map.mp member
  exact (same x).symm.trans (List.all_eq_true.mp verified x existsHere)

def verifyState (run : Nat → Bool → St → Bool) (k : Nat) (s : Bool × St) : Bool :=
  !run k s.1 s.2

def packetMoves (d : ShapeConfig) (inputs : List Nat) (banks : List (Nat × List Nat)) (h w : Nat) :=
  refinedMoves inputs banks d.lanes h w d.cell d.pairs d.guard

theorem verifiedMoves (d : ShapeConfig) (inputs : List Nat) (banks : List (Nat × List Nat)) (h w : Nat)
    (fuel bound : Nat) (p : Bool × St) (same : fuel+3 = bound)
    (nonGoal : isGoalW d.target p.2.ws = false)
    (movesDone : (packetMoves d inputs banks h w (fuel+2) p).all
      (verifyState (packetEval d inputs banks h w) (fuel+2)) = true) :
    verifyState (packetEval d inputs banks h w) bound p = true := by
  cases same
  exact expandRefinedMoves inputs banks d.lanes h w d.cell d.target d.opposing d.pairs d.guard fuel
    p nonGoal movesDone

theorem certifiedSingleton {α : Type} (states : List α) (check : α → Bool) (selected : α)
    (one : states = [selected]) (verified : check selected = true) : states.all check = true := by
  cases one
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using verified

def packetFromTailTag (outputs credits tails : List Nat) (outputBits creditBits tag : Nat) : GatePacket :=
  let packet := packetFromTag outputs credits outputBits creditBits tag
  (packet.1, packet.2.1, packet.2.2.1, tails.getD packet.2.2.2 0)

abbrev WindowStep := Nat × Nat × Nat × List Nat

def windowWidth (job : WindowStep) : Nat := if job.1 = 0 then 1 else job.1

def pathWidth : List WindowStep → Nat
  | [] => 0
  | task :: rest => windowWidth task + pathWidth rest

theorem concatenateTakes {α : Type} (xs : List α) (a b : Nat) :
    xs.take (a+b) = xs.take a ++ (xs.drop a).take b := by
  induction a generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons x rest => simpa [Nat.succ_add] using congrArg (x :: ·) (ih rest)

def verifyTag (run : Nat → Bool → St → Bool) (budget : Nat)
    (decode : Nat → Bool × St) (tag : Nat) : Bool :=
  verifyState run budget (decode tag)

def recoverFrame (tickets : List Nat) (decode : Nat → Bool × St) (index : Nat) : Bool × St :=
  decode (tickets.getD index 0)

def branchTags (childTags : List Nat) (job : WindowStep) : List Nat :=
  (childTags.drop job.2.1).take job.2.2.1

def branchCertificate (tickets childTags : List Nat)
    (decode : Nat → Bool × St) (unpack : List W → Nat → Bool × St)
    (run : Nat → Bool → St → Bool) (next : Nat → (Bool × St) → List (Bool × St))
    (target fuel index : Nat) (job : WindowStep) : Prop :=
  let parent := recoverFrame tickets decode index
  let selected := tickets.getD index 0
  let codes := branchTags childTags job
  let interpret := unpack parent.2.ws
  ((tickets.drop index).take 1) = [selected] ∧
  isGoalW target parent.2.ws = false ∧
  codes.map interpret = next (fuel+2) parent ∧
  CheckedWindows codes (verifyTag run (fuel+2) interpret) 0 job.2.2.2

def windowCertificate (tickets childTags : List Nat)
    (decode : Nat → Bool × St) (unpack : List W → Nat → Bool × St)
    (run : Nat → Bool → St → Bool) (next : Nat → (Bool × St) → List (Bool × St))
    (target fuel budget : Nat) : Nat → List WindowStep → Prop
  | _, [] => True
  | index, job :: rest =>
      (if job.1 = 0 then branchCertificate tickets childTags decode unpack run next target fuel index job
        else ((tickets.drop index).take job.1).all (verifyTag run budget decode) = true) ∧
      windowCertificate tickets childTags decode unpack run next target fuel budget (index + windowWidth job) rest

theorem windowCertificate_sound (tickets childTags : List Nat)
    (decode : Nat → Bool × St) (unpack : List W → Nat → Bool × St)
    (run : Nat → Bool → St → Bool) (next : Nat → (Bool × St) → List (Bool × St))
    (target fuel budget : Nat)
    (collapse : ∀ frame, isGoalW target frame.2.ws = false →
      (next (fuel+2) frame).all (verifyState run (fuel+2)) = true →
      verifyState run budget frame = true)
    (index : Nat) (plan : List WindowStep)
    (provided : windowCertificate tickets childTags decode unpack run next target fuel budget index plan) :
    ((tickets.drop index).take (pathWidth plan)).all (verifyTag run budget decode) = true := by
  induction plan generalizing index with
  | nil => rfl
  | cons job rest ih =>
    change _ ∧ _ at provided
    have front : ((tickets.drop index).take (windowWidth job)).all (verifyTag run budget decode) = true := by
      by_cases definition : job.1 = 0
      · have branch := provided.1
        rw [if_pos definition] at branch
        obtain ⟨one, different, enumerated, windows⟩ := branch
        have steps := checkedMap _ _ _ _ _ enumerated (fun _ => rfl) (coveredByWindows _ _ _ windows)
        have checked := collapse (recoverFrame tickets decode index) different steps
        unfold windowWidth
        rw [if_pos definition]
        exact certifiedSingleton _ _ _ one checked
      · have branch := provided.1
        unfold windowWidth
        rw [if_neg definition] at branch ⊢
        exact branch
    have back := ih (index + windowWidth job) provided.2
    change ((tickets.drop index).take (windowWidth job + pathWidth rest)).all _ = true
    rw [concatenateTakes, List.drop_drop, List.all_append, front, back]
    rfl

def CertifiedCuts (raw : List Nat) : List (Nat × Nat) → Prop
  | [] => True
  | cut :: rest => SubRefuteOneOf raw cut.1 (cut.2-1) ∧ CertifiedCuts raw rest

theorem cutsValid (raw : List Nat) (cuts : List (Nat × Nat)) (certified : CertifiedCuts raw cuts) :
    ∀ cut ∈ cuts, SubRefuteOneOf raw cut.1 (cut.2-1) := by
  induction cuts with
  | nil => simp
  | cons head tail ih =>
    intro cut occurring
    change _ ∧ _ at certified
    rcases List.mem_cons.mp occurring with rfl | member
    · exact certified.1
    · exact ih certified.2 cut member

theorem shapeCertified (d : ShapeConfig) (stable : d.check = true) (swaps : d.checksSymmetries = true)
    (cuts : CertifiedCuts d.rawInputs d.lanes) (checked : d.roots.all d.refuted = true) :
    SubRefuteOneOf d.rawInputs d.cell d.budget :=
  ShapeConfig.checked_bound d stable swaps (cutsValid _ _ cuts) checked

namespace Core135805d7
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0x5d7, 0x580017, 0x2080097, 0x100117, 0x5805c0, 0x10005c1, 0x1005c4, 0x1580041, 0x2580082, 0x580104,
  0x30800c3, 0x1100145, 0x2180186, 0x135805c0, 0x13580017, 0x130005d7, 0x12580596, 0x11500555, 0x134804d3, 0x13000017,
  0x1000057, 0x130005c0, 0x20805c2, 0x13000041, 0x13080082, 0x13100104, 0x5805d7, 0x13580000, 0x12480492, 0x31801c7,
  0x10400417, 0x13400410, 0x11400451, 0x10580410, 0x10500514, 0x100000, 0x1000000
]
def credits := [0x0]
def tickets := [
  0x7653100, 0x7653200, 0x7652102, 0x7652302, 0x7532604, 0x653206, 0x6532106, 0x6532706, 0x7651208, 0x7651308,
  0x763120a, 0x653170c, 0x76210e, 0x762130e, 0x762150e, 0x7521310, 0x6521712, 0x7321514, 0x7321614, 0x6321516,
  0x6321716, 0x5321618, 0x5321718, 0x765321b, 0x765311d, 0x765211f, 0x7632121, 0x7532123, 0x6532125, 0x7654100,
  0x7654200, 0x7652126, 0x7652426, 0x7642528, 0x6542106, 0x765122a, 0x765142a, 0x76410a, 0x764120a, 0x764150a,
  0x754162c, 0x762152e, 0x7521430, 0x652132, 0x6521432, 0x6521732, 0x7421514, 0x7421614, 0x6421516, 0x6421716,
  0x5421618, 0x5421718, 0x765421b, 0x765411d, 0x7652135, 0x7642121, 0x7542123, 0x6542125, 0x7654102, 0x7654302,
  0x7653126, 0x7653426, 0x7643528, 0x654306, 0x6543106, 0x6543706, 0x7651336, 0x7651436, 0x764130e, 0x764150e,
  0x754110, 0x7541310, 0x7541610, 0x7531430, 0x6531432, 0x6531732, 0x7431514, 0x7431614, 0x6431516, 0x6431716,
  0x5431618, 0x5431718, 0x765431b, 0x765411f, 0x7653135, 0x7643121, 0x7543123, 0x6543125, 0x7654208, 0x7654308,
  0x765322a, 0x765342a, 0x76430a, 0x764320a, 0x764350a, 0x654370c, 0x7652336, 0x7652436, 0x764230e, 0x764250e,
  0x7542310, 0x753230, 0x7532430, 0x7532630, 0x6532432, 0x6532732, 0x7432514, 0x7432614, 0x6432516, 0x6432716,
  0x5432618, 0x5432718, 0x765431d, 0x765421f, 0x7653235, 0x7643221, 0x7543223, 0x6543225, 0x6543206, 0x764310a,
  0x764210e, 0x7542110, 0x7532130, 0x6532132, 0x8653100, 0x8653200, 0x8652102, 0x8652302, 0x8532604, 0x853122c,
  0x862130e, 0x862150e, 0x8321514, 0x8321614, 0x5321638, 0x5321838, 0x865311d, 0x865211f, 0x8632121, 0x653213b,
  0x8654100, 0x8654200, 0x8652126, 0x8652426, 0x8642528, 0x85412c, 0x854122c, 0x854162c, 0x86212e, 0x862142e,
  0x862152e, 0x8521430, 0x8421514, 0x8421614, 0x5421638, 0x5421838, 0x865411d, 0x8652135, 0x8642121, 0x654213b,
  0x8654102, 0x8654302, 0x8653126, 0x8653426, 0x8643528, 0x654313c, 0x8651336, 0x8651436, 0x86410e, 0x864130e,
  0x864150e, 0x8541610, 0x863142e, 0x8531430, 0x65313e, 0x653143e, 0x653183e, 0x8431514, 0x8431614, 0x6431540,
  0x6431840, 0x5431638, 0x5431838, 0x865431b, 0x865411f, 0x8653135, 0x8643121, 0x8543123, 0x654313b, 0x854312c,
  0x864210e, 0x863212e, 0x8532130, 0x8763100, 0x8763200, 0x8762102, 0x8762302, 0x873204, 0x8732104, 0x8732604,
  0x8632706, 0x8721310, 0x862112, 0x8621312, 0x8621712, 0x8321618, 0x8321718, 0x7321638, 0x7321838, 0x876311d,
  0x876211f, 0x8632125, 0x763213b, 0x8764100, 0x8764200, 0x8762126, 0x8762426, 0x8742104, 0x874162c, 0x8621432,
  0x8621732, 0x8421618, 0x8421718, 0x7421638, 0x7421838, 0x876411d, 0x8762135, 0x8642125, 0x764213b, 0x8764102,
  0x8764302, 0x8763126, 0x8763426, 0x8743104, 0x8643706, 0x8761336, 0x8761436, 0x874110, 0x8741310, 0x8741610,
  0x8641312, 0x7641342, 0x863132, 0x8631432, 0x8631732, 0x763183e, 0x8431618, 0x8431718, 0x7431638, 0x7431838,
  0x6431744, 0x6431844, 0x876431b, 0x876411f, 0x8763135, 0x8743123, 0x8643125, 0x764313b, 0x8743204, 0x8742110,
  0x8642112, 0x8632132, 0x8753204, 0x8653206, 0x876210e, 0x8652112, 0x8764228, 0x875412c, 0x876212e, 0x8652132,
  0x8764328, 0x8654306, 0x876410e, 0x8754110, 0x8653132, 0x765313e, 0x87643228, 0x876432128, 0x876432528, 0x87543204,
  0x875432104, 0x875432604, 0x86543206, 0x8754312c, 0x876521336, 0x8764210e, 0x87642130e, 0x87642150e, 0x87542110, 0x86542146,
  0x86542112, 0x865421312, 0x865421712, 0x87632148, 0x876321448, 0x876321548, 0x8763212e, 0x87532130, 0x875321430, 0x875321630,
  0x86532132, 0x865321432, 0x865321732, 0x864321716
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 7 7
def checkTicket (tag : Nat) : Bool := !run 7 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 7 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 5 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 7) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end Core135805d7

namespace Core175805d6
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0x5d6, 0x580016, 0x1000056, 0x2080096, 0x10005c0, 0x2580082, 0x30800c2, 0x6180186, 0x17580016, 0x170005d6,
  0x16580596, 0x134804d2, 0x17000016, 0x4100116, 0x170005c0, 0x20805c2, 0x1000000, 0x17000040, 0x17080082, 0x17100104,
  0x5100144, 0x175805c0, 0x5805d6, 0x15500554, 0x10400416, 0x5805c0, 0x104005d0, 0x1580040, 0x11400450, 0x12480492,
  0x71801c6, 0x17400410, 0x17580000, 0x10580410, 0x10000000, 0x14500514, 0x40
]
def credits := [0x0]
def tickets := [
  0x7653100, 0x7653200, 0x7652102, 0x7652302, 0x763204, 0x7632104, 0x7632504, 0x7532606, 0x7631208, 0x752130a,
  0x732150c, 0x732160c, 0x532160e, 0x532170e, 0x7653111, 0x7652113, 0x7632115, 0x6532117, 0x7654100, 0x7654200,
  0x7652118, 0x7652418, 0x764204, 0x7642104, 0x7642504, 0x654211a, 0x765121c, 0x765141c, 0x764108, 0x7641208,
  0x7641508, 0x754161e, 0x7621420, 0x7621522, 0x7521424, 0x652126, 0x6521426, 0x6521726, 0x742150c, 0x742160c,
  0x6421528, 0x6421728, 0x542160e, 0x542170e, 0x765422b, 0x7654111, 0x765212d, 0x7642115, 0x754212f, 0x6542117,
  0x7654102, 0x7654302, 0x7653118, 0x7653418, 0x7643104, 0x7643504, 0x75410a, 0x754130a, 0x754160a, 0x7631420,
  0x7531424, 0x743150c, 0x743160c, 0x543160e, 0x543170e, 0x7654113, 0x765312d, 0x7643115, 0x6543117, 0x7643204,
  0x7643108, 0x754210a, 0x7632120, 0x7532124, 0x8653100, 0x8653200, 0x8652102, 0x8652302, 0x863204, 0x8632104,
  0x8632504, 0x8532606, 0x6532130, 0x8651232, 0x8651332, 0x853121e, 0x6531834, 0x8621336, 0x8621536, 0x832150c,
  0x832160c, 0x6321538, 0x6321838, 0x532163a, 0x532183a, 0x865322b, 0x8653111, 0x8652113, 0x8632115, 0x853212f,
  0x653213d, 0x8654100, 0x8654200, 0x8652118, 0x8652418, 0x864204, 0x8642104, 0x8642504, 0x654230, 0x6542130,
  0x6542830, 0x865121c, 0x865141c, 0x8641508, 0x85411e, 0x854121e, 0x854161e, 0x8621522, 0x8521424, 0x652143e,
  0x842150c, 0x842160c, 0x6421538, 0x6421838, 0x542163a, 0x542183a, 0x865422b, 0x8654111, 0x865212d, 0x8642115,
  0x854212f, 0x654213d, 0x8654102, 0x8654302, 0x8653118, 0x8653418, 0x8643104, 0x8643504, 0x6543130, 0x8651340,
  0x8651440, 0x864136, 0x8641336, 0x8641536, 0x854160a, 0x8531424, 0x65313e, 0x653143e, 0x653183e, 0x843150c,
  0x843160c, 0x6431538, 0x6431838, 0x543163a, 0x543183a, 0x865432b, 0x8654113, 0x865312d, 0x8643115, 0x854312f,
  0x654313d, 0x8654232, 0x8654332, 0x865321c, 0x865341c, 0x8643508, 0x854321e, 0x8652340, 0x8652440, 0x864236,
  0x8642336, 0x8642536, 0x6542842, 0x8632522, 0x853224, 0x8532424, 0x8532624, 0x653243e, 0x843250c, 0x843260c,
  0x6432538, 0x6432838, 0x543263a, 0x543283a, 0x8654311, 0x8654213, 0x865322d, 0x8643215, 0x854322f, 0x654323d,
  0x8643204, 0x6543230, 0x854311e, 0x8642136, 0x8532124, 0x653213e, 0x8763100, 0x8763200, 0x8762102, 0x8762302,
  0x873206, 0x8732106, 0x8732606, 0x7632130, 0x763134, 0x7631234, 0x7631834, 0x872130a, 0x832160e, 0x832170e,
  0x732163a, 0x732183a, 0x8763111, 0x8762113, 0x8632117, 0x763213d, 0x8764100, 0x8764200, 0x8762118, 0x8762418,
  0x8742106, 0x864211a, 0x764230, 0x7642130, 0x7642830, 0x876121c, 0x876141c, 0x874161e, 0x7641234, 0x8621726,
  0x7621444, 0x842160e, 0x842170e, 0x742163a, 0x742183a, 0x6421746, 0x6421846, 0x876422b, 0x8764111, 0x876212d,
  0x874212f, 0x8642117, 0x764213d, 0x8764102, 0x8764302, 0x8763118, 0x8763418, 0x8743106, 0x7643130, 0x87410a,
  0x874130a, 0x874160a, 0x7631444, 0x763183e, 0x843160e, 0x843170e, 0x743163a, 0x743183a, 0x8764113, 0x876312d,
  0x8643117, 0x764313d, 0x8743206, 0x7643230, 0x7643134, 0x874210a, 0x7632144, 0x8763204, 0x8753206, 0x87631248,
  0x87631208, 0x8753121e, 0x7653134, 0x76531234, 0x876531211, 0x8764204, 0x7654230, 0x8764108, 0x875411e, 0x8762122,
  0x8652126, 0x8764304, 0x875410a, 0x765313e, 0x876532118, 0x87643204, 0x876432104, 0x876432504, 0x87543206, 0x875432106,
  0x875432606, 0x76543230, 0x87643108, 0x876431208, 0x876431508, 0x8754311e, 0x76543134, 0x765431234, 0x765431834, 0x8754210a,
  0x87632120, 0x876321420, 0x876321520, 0x87632122, 0x87532124, 0x875321424, 0x875321624, 0x7653213e, 0x76532143e, 0x76532183e,
  0x764321538
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 7 7
def checkTicket (tag : Nat) : Bool := !run 7 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 7 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 5 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 7) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end Core175805d6

namespace Cored3403cf
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0xf, 0x3c0, 0x340000, 0xd000000, 0x1040041, 0x82, 0x4100104, 0x8200208]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0x3cf, 0x34000f, 0x8f, 0x410010f, 0x3403c0, 0x10403c1, 0x3c2, 0x1340041, 0x340082, 0x4340104,
  0x10400c3, 0x5140145, 0x4100186, 0xd3403c0, 0xd34000f, 0xd0003cf, 0xc30038e, 0xd34034d, 0x92402cb, 0xd00000f,
  0xd0003c0, 0xd040041, 0xd000082, 0xd100104, 0x3403cf, 0x104004f, 0xd340000, 0x41003c4, 0x2, 0x820020f,
  0x200000, 0x8340208, 0x9240249, 0x820028a, 0x51401c7, 0x82003c8, 0x8000000, 0xd200208, 0x4, 0x40,
  0xc30030c, 0x80, 0x40000
]
def credits := [0x0]
def tickets := [
  0x7653100, 0x7653200, 0x7652102, 0x7652302, 0x7532604, 0x6532106, 0x7651208, 0x7651308, 0x763120a, 0x753160c,
  0x762150e, 0x752110, 0x7521310, 0x7521610, 0x652112, 0x6521312, 0x6521712, 0x7321514, 0x7321614, 0x6321516,
  0x6321716, 0x5321618, 0x5321718, 0x765321b, 0x765311d, 0x765211f, 0x7632121, 0x7532123, 0x6532125, 0x7654100,
  0x7654200, 0x7652126, 0x7652426, 0x7542604, 0x6542106, 0x7651228, 0x7651428, 0x764120a, 0x754160c, 0x76212a,
  0x762142a, 0x762152a, 0x75212c, 0x752142c, 0x752162c, 0x652172e, 0x7421514, 0x7421614, 0x6421516, 0x6421716,
  0x5421618, 0x5421718, 0x765421b, 0x765411d, 0x7652131, 0x7642121, 0x7542123, 0x6542125, 0x7654102, 0x7654302,
  0x7653126, 0x7653426, 0x7643532, 0x654306, 0x6543106, 0x6543706, 0x7651334, 0x7651434, 0x7541310, 0x7541610,
  0x6541312, 0x763142a, 0x75312c, 0x753142c, 0x753162c, 0x7431514, 0x7431614, 0x6431516, 0x6431716, 0x5431618,
  0x5431718, 0x765431b, 0x765411f, 0x7653131, 0x7643121, 0x7543123, 0x6543125, 0x7654208, 0x7654308, 0x7653228,
  0x7653428, 0x76430a, 0x764320a, 0x764350a, 0x6543736, 0x7652334, 0x7652434, 0x754210, 0x7542310, 0x7542610,
  0x6542312, 0x763242a, 0x753242c, 0x753262c, 0x7432514, 0x7432614, 0x6432516, 0x6432716, 0x5432618, 0x5432718,
  0x765431d, 0x765421f, 0x7653231, 0x7643221, 0x7543223, 0x6543225, 0x6543206, 0x764310a, 0x7542110, 0x6542112,
  0x763212a, 0x753212c, 0x8653100, 0x8653200, 0x8652102, 0x8652302, 0x8532138, 0x8532604, 0x65323a, 0x653213a,
  0x653283a, 0x8651208, 0x8651308, 0x85310c, 0x853120c, 0x853160c, 0x862150e, 0x852110, 0x8521310, 0x8521610,
  0x652183c, 0x652133e, 0x8321514, 0x8321614, 0x6321540, 0x6321840, 0x5321642, 0x5321842, 0x865321b, 0x865311d,
  0x865211f, 0x8632121, 0x8532123, 0x6532145, 0x8654100, 0x8654200, 0x8652126, 0x8652426, 0x8542138, 0x8542604,
  0x654213a, 0x8651228, 0x8651428, 0x85410c, 0x854120c, 0x854160c, 0x6541846, 0x862152a, 0x85212c, 0x852142c,
  0x852162c, 0x6521848, 0x8421514, 0x8421614, 0x6421540, 0x6421840, 0x5421642, 0x5421842, 0x865421b, 0x865411d,
  0x8652131, 0x8642121, 0x8542123, 0x6542145, 0x8654102, 0x8654302, 0x8653126, 0x8653426, 0x8643532, 0x8543138,
  0x654313a, 0x8651334, 0x8651434, 0x8541310, 0x8541610, 0x65413e, 0x654133e, 0x654183e, 0x853142c, 0x853162c,
  0x8431514, 0x8431614, 0x6431540, 0x6431840, 0x5431642, 0x5431842, 0x865431b, 0x865411f, 0x8653131, 0x8643121,
  0x8543123, 0x6543145, 0x8654208, 0x8654308, 0x8653228, 0x8653428, 0x864350a, 0x854320c, 0x8652334, 0x8652434,
  0x854210, 0x8542310, 0x8542610, 0x654233e, 0x85322c, 0x853242c, 0x853262c, 0x653284a, 0x8432514, 0x8432614,
  0x6432540, 0x6432840, 0x5432642, 0x5432842, 0x865431d, 0x865421f, 0x8653231, 0x8643221, 0x8543223, 0x6543245,
  0x8543238, 0x654323a, 0x854310c, 0x8542110, 0x654213e, 0x853212c, 0x8753100, 0x8753200, 0x8752102, 0x8752302,
  0x8732132, 0x853214c, 0x753283a, 0x8751208, 0x8751308, 0x873124e, 0x8531236, 0x87210e, 0x872130e, 0x872150e,
  0x852112, 0x8521312, 0x8521712, 0x752183c, 0x752133e, 0x8321516, 0x8321716, 0x7321540, 0x7321840, 0x5321750,
  0x5321850, 0x875321b, 0x875311d, 0x875211f, 0x8732121, 0x8532125, 0x7532145, 0x8754100, 0x8754200, 0x8752126,
  0x8752426, 0x8742132, 0x854214c, 0x8751228, 0x8751428, 0x874124e, 0x8541236, 0x7541846, 0x87212a, 0x872142a,
  0x872152a, 0x85212e, 0x852142e, 0x852172e, 0x7521848, 0x752144a, 0x8421516, 0x8421716, 0x7421540, 0x7421840,
  0x5421750, 0x5421850, 0x875421b, 0x875411d, 0x8752131, 0x8742121, 0x8542125, 0x7542145, 0x8754102, 0x8754302,
  0x8753126, 0x8753426, 0x874332, 0x8743132, 0x8743532, 0x854314c, 0x8543706, 0x8751334, 0x8751434, 0x874130e,
  0x8541312, 0x75413e, 0x754133e, 0x754183e, 0x873142a, 0x853142e, 0x753144a, 0x8431516, 0x8431716, 0x7431540,
  0x7431840, 0x5431750, 0x5431850, 0x875431b, 0x875411f, 0x8753131, 0x8743121, 0x8543125, 0x7543145, 0x8754208,
  0x8754308, 0x8753228, 0x8753428, 0x874324e, 0x874350a, 0x854336, 0x8543236, 0x8543736, 0x8752334, 0x8752434,
  0x874230e, 0x8542312, 0x754233e, 0x873242a, 0x853242e, 0x75324a, 0x753244a, 0x753284a, 0x8432516, 0x8432716,
  0x7432540, 0x7432840, 0x5432750, 0x5432850, 0x875431d, 0x875421f, 0x8753231, 0x8743221, 0x8543225, 0x7543245,
  0x8743232, 0x854324c, 0x874314e, 0x8543136, 0x874210e, 0x8542112, 0x754213e, 0x873212a, 0x853212e, 0x753214a,
  0x8763100, 0x8763200, 0x8762102, 0x8762302, 0x873204, 0x8732104, 0x8732604, 0x763283a, 0x8761208, 0x8761308,
  0x8731252, 0x873160c, 0x7631246, 0x872110, 0x8721310, 0x8721610, 0x8621712, 0x762183c, 0x8321618, 0x8321718,
  0x7321642, 0x7321842, 0x6321750, 0x6321850, 0x876321b, 0x876311d, 0x876211f, 0x8732123, 0x8632125, 0x7632145,
  0x8764100, 0x8764200, 0x8762126, 0x8762426, 0x874204, 0x8742104, 0x8742604, 0x8761228, 0x8761428, 0x8741252,
  0x874160c, 0x764146, 0x7641246, 0x7641846, 0x87212c, 0x872142c, 0x872162c, 0x862172e, 0x7621848, 0x762144a,
  0x8421618, 0x8421718, 0x7421642, 0x7421842, 0x6421750, 0x6421850, 0x876421b, 0x876411d, 0x8762131, 0x8742123,
  0x8642125, 0x7642145, 0x8764102, 0x8764302, 0x8763126, 0x8763426, 0x8743104, 0x8643706, 0x8761334, 0x8761434,
  0x874110, 0x8741310, 0x8741610, 0x764183e, 0x87312c, 0x873142c, 0x873162c, 0x763144a, 0x8431618, 0x8431718,
  0x7431642, 0x7431842, 0x6431750, 0x6431850, 0x876431b, 0x876411f, 0x8763131, 0x8743123, 0x8643125, 0x7643145,
  0x8764208, 0x8764308, 0x8763228, 0x8763428, 0x8743252, 0x8643736, 0x7643246, 0x8762334, 0x8762434, 0x8742310,
  0x8742610, 0x873242c, 0x873262c, 0x76324a, 0x763244a, 0x763284a, 0x8432618, 0x8432718, 0x7432642, 0x7432842,
  0x6432750, 0x6432850, 0x876431d, 0x876421f, 0x8763231, 0x8743223, 0x8643225, 0x7643245, 0x8743204, 0x8743152,
  0x7643146, 0x8742110, 0x873212c, 0x763214a, 0x8753204, 0x765323a, 0x875310c, 0x876210e, 0x8752110, 0x8652112,
  0x765213c, 0x8754204, 0x875410c, 0x7654146, 0x876212a, 0x875212c, 0x865212e, 0x7652148, 0x8764332, 0x8654306,
  0x8754110, 0x765413e, 0x875312c, 0x876430a, 0x8654336, 0x8754210, 0x875322c, 0x765324a, 0x87643232, 0x876432132,
  0x876432532, 0x87543204, 0x875432104, 0x875432604, 0x86543206, 0x7654323a, 0x8764310a, 0x87643120a, 0x87643150a, 0x875431252,
  0x8754310c, 0x86543136, 0x76543146, 0x765431246, 0x765431846, 0x876521434, 0x876421554, 0x8764210e, 0x87542110, 0x875421310,
  0x875421610, 0x86542112, 0x865421312, 0x865421712, 0x7654213e, 0x76542133e, 0x76542183e, 0x8763212a, 0x8753212c, 0x87532142c,
  0x87532162c, 0x8653212e, 0x86532142e, 0x86532172e, 0x7653214a, 0x874321614, 0x854321718
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 7 7
def checkTicket (tag : Nat) : Bool := !run 7 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 7 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 5 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 7) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
    8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
    8,8,8,8,8,8,7]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end Cored3403cf

namespace Cycle10
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208]
def frozenBanks : List (Nat × List Nat) := [
  (0xd3403cf, [0xf, 0x3c0, 0x340000, 0xd000000, 0x1040041, 0x82, 0x4100104, 0x8200208]),
  (0xb3c03cb, [0xb, 0x3c0, 0x3c0000, 0xb000000, 0x1040041, 0x2080082, 0x100100, 0x8200208])
]
def outputs := [
  0x3cf, 0x3c000f, 0x1, 0x104004f, 0x2, 0x208008f, 0x410010f, 0x3c03c0, 0x40, 0x10403c1,
  0x80, 0x20803c2, 0x100, 0x41003c4, 0x40000, 0x13c0041, 0x23c0082, 0x100000, 0x43c0104, 0x30c00c3,
  0x5140145, 0x6180186, 0xf3c03c0, 0xf3c000f, 0xf0003cf, 0xe38038e, 0xd34034d, 0xb2c02cb, 0xf00000f, 0x3c03cf,
  0x8, 0x820020f, 0x200, 0x82003c8, 0x200000, 0x83c0208, 0x9240249, 0xa28028a, 0x71c01c7
]
def credits := [0x820]
def tickets := [
  0x7653100, 0x7653200, 0x76532100, 0x7652102, 0x7652302, 0x76523102, 0x76325104, 0x76325106, 0x75326108, 0x753260a,
  0x7532610a, 0x653210c, 0x6532710c, 0x765120e, 0x765130e, 0x7651320e, 0x76315210, 0x7631212, 0x76315212, 0x75316214,
  0x75316216, 0x65317218, 0x6531721a, 0x7621531c, 0x762151e, 0x7621531e, 0x75216320, 0x65217322, 0x652124, 0x6521324,
  0x6521724, 0x65217324, 0x7321526, 0x7321626, 0x73216526, 0x6321528, 0x6321728, 0x63217528, 0x532162a, 0x532172a,
  0x5321762a, 0x765322d, 0x7653212d, 0x765312f, 0x7653122f, 0x7652131, 0x76521331, 0x7632133, 0x76321533, 0x7532135,
  0x75321635, 0x6532137, 0x65321737, 0x76543100, 0x76543200, 0x76542102, 0x76542302, 0x76532138, 0x76532438, 0x76432504,
  0x76432506, 0x75432608, 0x7543260a, 0x654320c, 0x6543210c, 0x6543270c, 0x7654120e, 0x7654130e, 0x76431510, 0x7643112,
  0x76431212, 0x76431512, 0x75431614, 0x75431616, 0x65431718, 0x7642151e, 0x74321526, 0x74321626, 0x64321528, 0x64321728,
  0x76542131, 0x7653213b, 0x75432135, 0x65432137, 0x8653100, 0x8653200, 0x86532100, 0x8652102, 0x8652302, 0x86523102,
  0x86325104, 0x86325106, 0x85326108, 0x853260a, 0x8532610a, 0x6532813c, 0x65323e, 0x653213e, 0x653283e, 0x6532813e,
  0x865120e, 0x865130e, 0x8651320e, 0x86315210, 0x86315212, 0x85316214, 0x8531216, 0x85316216, 0x65318240, 0x65318242,
  0x8621531c, 0x862151e, 0x8621531e, 0x85216320, 0x65218344, 0x6521346, 0x65218346, 0x8321526, 0x8321626, 0x83216526,
  0x6321548, 0x6321848, 0x63218548, 0x532164a, 0x532184a, 0x5321864a, 0x865322d, 0x8653212d, 0x865312f, 0x8653122f,
  0x8652131, 0x86521331, 0x8632133, 0x86321533, 0x8532135, 0x85321635, 0x653214d, 0x6532184d, 0x87653100, 0x87653200,
  0x87652102, 0x87652302, 0x87632104, 0x87632106, 0x87532108, 0x875320a, 0x8753210a, 0x8753260a, 0x7653213c, 0x87631210,
  0x87631212, 0x87531214, 0x87531216, 0x876211e, 0x8762131e, 0x8762151e, 0x87521320, 0x87321526, 0x87321626, 0x86321528,
  0x86321728, 0x76321548, 0x76321848, 0x8532162a, 0x8532172a, 0x8765312f, 0x87652131, 0x86532137, 0x7653214d, 0x8765432100,
  0x8765423102, 0x87643204, 0x8764325104, 0x87643206, 0x876432106, 0x876432506, 0x8764325106, 0x8764211e, 0x87642131e, 0x87642151e,
  0x876421531e, 0x8743216526, 0x8643217528, 0x87653213b, 0x876532143b, 0x76543214d, 0x765432184d
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 8 8
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 6 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 8) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end Cycle10

namespace Diagonal10
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [
  (0x135805d7, [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410]),
  (0x175805d6, [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410])
]
def outputs := [
  0x5d7, 0x5c0017, 0x17000017, 0x1040057, 0x2, 0x2080097, 0x4, 0x4100117, 0x10, 0x20805c2,
  0x175c0000, 0x15c0041, 0x80000, 0x25c0082, 0x100000, 0x45c0104, 0x1000000, 0x17040041, 0x2000000, 0x17080082,
  0x17100104, 0x30c00c3, 0x5140145, 0x6180186, 0x12480492, 0x175c0017, 0x170005d7, 0x5c05d7, 0x16580596, 0x134c04d3,
  0x71c01c7
]
def credits := [0x820]
def tickets := [
  0x43b2a19080, 0x43b2a11882, 0x43b2992084, 0x43b21906, 0x43b219086, 0x43b219286, 0x43b2192886, 0x43aa1908, 0x43aa193088, 0x43aa190a,
  0x43aa1908a, 0x43aa1930a, 0x43aa19308a, 0x432a190c, 0x432a19388c, 0x432a190e, 0x432a1908e, 0x432a1938e, 0x432a19388e, 0x3b2a1910,
  0x3b2a194090, 0x43aa1892, 0x43aa18912, 0x43aa18b12, 0x43aa18b112, 0x43b290994, 0x43b290a14, 0x43b290a194, 0x43b21096, 0x43b210996,
  0x43b210a96, 0x43b210a996, 0x43aa1098, 0x43aa10b198, 0x43aa109a, 0x43aa1099a, 0x43aa10b1a, 0x43aa10b19a, 0x432a109c, 0x432a10b9c,
  0x432a10b99c, 0x432a109e, 0x432a1099e, 0x432a10b9e, 0x432a10b99e, 0x43b190a0, 0x43b190aa0, 0x43b190aa20, 0x43b190a2, 0x43b190a22,
  0x43b190aa2, 0x43b190aa22, 0x43a990a4, 0x43a990b224, 0x43a990a6, 0x43a990a26, 0x43a990b26, 0x43a990b226, 0x432990a8, 0x432990a28,
  0x432990ba8, 0x432990ba28, 0x43a190b2aa, 0x432190baac, 0x42a190bb2e, 0x3aa190c330, 0x43b2a18b3, 0x43b2a18933, 0x43b2a10b5, 0x43b2a109b5,
  0x43b2990b7, 0x43b2990a37, 0x43b2190b9, 0x43b2190ab9, 0x432a190bb, 0x432a190bbb, 0x3b2a190bd, 0x3b2a190c3d
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 5 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 8 8
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

def lastBank : List St := (roots.drop 24).take 1
def difficult := lastBank.flatMap (shape.steps 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = difficult := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lastBankDone : ((roots.drop 24).take 1).all shape.refuted = true := by
  apply expandRefined permutations roles lanes cell target neg pairBits guard 6 lastBank
  · decide +kernel
  exact checkedMap tickets decode checkTicket (shape.reject 8) difficult packetsCover tagCorrect numericTickets

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ready : roots.all shape.refuted = true := by
  apply coveredByWindows roots shape.refuted [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact lastBankDone
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

end Diagonal10

namespace Diagonal11
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1041041, 0x2082082, 0x4104104, 0x10410410]
def frozenBanks : List (Nat × List Nat) := [
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0x175805d6, [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410]),
  (0x135805d7, [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410])
]
def outputs := [
  0x5d7, 0x5c0017, 0x17000017, 0x1, 0x1041057, 0x2, 0x2082097, 0x4, 0x4104117, 0x5c05c0,
  0x170005c0, 0x40, 0x10415c1, 0x80, 0x20825c2, 0x100, 0x41045c4, 0x175c0000, 0x40000, 0x15c1041,
  0x80000, 0x25c2082, 0x100000, 0x45c4104, 0x1000000, 0x17041041, 0x2000000, 0x17082082, 0x4000000, 0x17104104,
  0x30c30c3, 0x5145145, 0x6186186, 0x175d75c0, 0x175d7017, 0x170175d7, 0x5d75d7, 0x16596596, 0x15555555, 0x134d34d3,
  0x10, 0x12492492, 0x71c71c7
]
def credits := [0x21860, 0x21820, 0x20820, 0x20860]
def tickets := [
  0xeca86200, 0xeca86400, 0xeca864200, 0xeca84202, 0xeca84602, 0xeca846202, 0xeca64204, 0xeca64804, 0xeca648204, 0xec864a286,
  0xec864a208, 0xea864c20a, 0xea864c20c, 0xca864e20e, 0xca86410, 0xca864210, 0xca864e10, 0xca864e210, 0xeca82412, 0xeca82612,
  0xeca826412, 0xeca62414, 0xeca62814, 0xeca628414, 0xec862a416, 0xec862418, 0xec862a418, 0xea862c41a, 0xea862c1c, 0xea862c41c,
  0xca862e41e, 0xca862e20, 0xca862e420, 0xeca42622, 0xeca42822, 0xeca428622, 0xec842a724, 0xec84226, 0xec842626, 0xec842a26,
  0xec842a626, 0xea842c628, 0xea8422a, 0xea84262a, 0xea842c2a, 0xea842c62a, 0xca842e2c, 0xca842e62c, 0xca842e62e, 0xec642a830,
  0xec642a32, 0xec642a832, 0xea642c834, 0xea642836, 0xea642c836, 0xca642e9b8, 0xca64283a, 0xca642e83a, 0xe8642a3c, 0xe8642c3c,
  0xe8642ca3c, 0xc8642a3e, 0xc8642e3e, 0xc8642ea3e, 0xa8642c40, 0xa8642e40, 0xa8642ec40, 0xeca86443, 0xeca864243, 0xeca86245,
  0xeca862445, 0xeca84247, 0xeca842647, 0xeca64249, 0xeca642849, 0xec86424b, 0xec8642a4b, 0xea86424d, 0xea8642c4d, 0xca86424f,
  0xca8642e4f, 0x10ca86200, 0x10ca86400, 0x10ca864200, 0x10ca84202, 0x10ca84602, 0x10ca846202, 0x10ca64204, 0x10ca64804, 0x10ca648204,
  0x10c864a286, 0x10c864a208, 0x10a864c20a, 0x10a864c20c, 0xca8650250, 0x10a8621c, 0x10a86241c, 0x10a862c1c, 0x10a862c41c, 0x10ca42622,
  0x10ca42822, 0x10ca428622, 0x10c842a724, 0x10c842a26, 0x10c842a626, 0x10a842c628, 0x10a842c2a, 0x10a842c62a, 0x10c642a830, 0x10c642a32,
  0x10c642a832, 0x10a642c834, 0x10a642836, 0x10a642c836, 0x108642a3c, 0x108642c3c, 0x108642ca3c, 0xa8642c52, 0xa8643052, 0xa86430c52,
  0x10ca86245, 0x10ca862445, 0x10ca84247, 0x10ca842647, 0x10ca64249, 0x10ca642849, 0x10c86424b, 0x10c8642a4b, 0xca864255, 0xca8643055,
  0x10ec86200, 0x10ec86400, 0x10ec864200, 0x10ec84202, 0x10ec84602, 0x10ec846202, 0x10ec64204, 0x10ec64804, 0x10ec648204, 0x10e864c20a,
  0x10e86420c, 0x10e864c20c, 0x10c864e20e, 0x10c864e10, 0x10c864e210, 0xec8650250, 0x10e862c1c, 0x10e862c41c, 0x10ec42622, 0x10ec42822,
  0x10ec428622, 0x10e842c628, 0x10e8422a, 0x10e84262a, 0x10e842c2a, 0x10e842c62a, 0x10c842e2c, 0x10c842e62c, 0x10c842e62e, 0x10e642c834,
  0x10e642c836, 0x10c642e9b8, 0x10c642e83a, 0x108642c40, 0x108642e40, 0x108642ec40, 0xe8642c52, 0xe8643052, 0xe86430c52, 0x10ec86245,
  0x10ec862445, 0x10ec84247, 0x10ec842647, 0x10ec64249, 0x10ec642849, 0x10c86424f, 0x10c8642e4f, 0xec864255, 0xec8643055, 0x10eca86200,
  0x10eca86400, 0x10eca864200, 0x10eca84202, 0x10eca84602, 0x10eca846202, 0x10eca64204, 0x10eca64804, 0x10eca648204, 0x10ec864286, 0x10ec864a286,
  0x10ec864208, 0x10ec864a208, 0x10ea86420a, 0x10ea864c20a, 0x10ea86420c, 0x10ea864c20c, 0x10ca86420e, 0x10ca864e20e, 0x10ca86410, 0x10ca864210,
  0x10ca864e10, 0x10ca864e210, 0xeca864250, 0xeca8650250, 0x10ea8621c, 0x10ea86241c, 0x10ea862c1c, 0x10ea862c41c, 0x10eca42622, 0x10eca42822,
  0x10eca428622, 0x10ec842724, 0x10ec842a724, 0x10ec84226, 0x10ec842626, 0x10ec842a26, 0x10ec842a626, 0x10ea842628, 0x10ea842c628, 0x10ea8422a,
  0x10ea84262a, 0x10ea842c2a, 0x10ea842c62a, 0x10ca8422c, 0x10ca84262c, 0x10ca842e2c, 0x10ca842e62c, 0x10ca84262e, 0x10ca842e62e, 0x10ec642830,
  0x10ec642a830, 0x10ec64232, 0x10ec642832, 0x10ec642a32, 0x10ec642a832, 0x10ea642834, 0x10ea642c834, 0x10ea642836, 0x10ea642c836, 0x10ca6429b8,
  0x10ca642e9b8, 0x10ca64283a, 0x10ca642e83a, 0x10e8642a3c, 0x10e8642c3c, 0x10e8642ca3c, 0x10c8642a3e, 0x10c8642e3e, 0x10c8642ea3e, 0x10a8642c40,
  0x10a8642e40, 0x10a8642ec40, 0xea8642c52, 0xea8643052, 0xea86430c52, 0x10eca86245, 0x10eca862445, 0x10eca84247, 0x10eca842647, 0x10eca64249,
  0x10eca642849, 0x10ec86424b, 0x10ec8642a4b, 0x10ca86424f, 0x10ca8642e4f, 0xeca864255, 0xeca8643055
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 2 t)
abbrev run := packetEval shape frozenInputs frozenBanks 12 8
def checkTicket (tag : Nat) : Bool := !run 9 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 9 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 12 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 7 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 9) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,
    4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,4,1,1,1,1,4,4,1,1,
    1,1,4,4,4,4,4,4,4,4,4,3]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end Diagonal11

namespace PlainOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [
  (0x1e78079e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1d74075d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1040041, 0x4100104, 0x8200208, 0x10400410]),
  (0x1b6c06db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1040041, 0x2080082, 0x8200208, 0x10400410]),
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0xf3c03cf, [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208])
]
def outputs := [
  0x7df, 0x7c001f, 0x10407c1, 0x17c0041, 0x27c0082, 0x1f7c001f, 0x1f0007df, 0x410011f, 0x1f0007c0, 0x82007c8,
  0x1f7c07c0, 0x7c07df, 0x1040041f, 0x7c07c0, 0x104007d0, 0x47c0104, 0x1f00001f, 0x1f040041, 0x1f7c0000, 0x820021f,
  0x20807c2, 0x87c0208, 0x104005f, 0x208009f, 0x41007c4
]
def credits := [0x21820820, 0x20860820, 0x20821820, 0x20820820]
def tickets := [
  0x87653100, 0x87653200, 0x876532100, 0x87652102, 0x87652302, 0x876523102, 0x87631204, 0x8762106, 0x87621306, 0x87521308,
  0x8765310b, 0x87653120b, 0x8765210d, 0x87652130d, 0x87654100, 0x87654200, 0x876542100, 0x8654210e, 0x87651210, 0x87651410,
  0x876514210, 0x87641204, 0x7654112, 0x76541212, 0x87654215, 0x876542115, 0x87652117, 0x876521417, 0x876543100, 0x876543200,
  0x8765432100, 0x876542102, 0x876542302, 0x8765423102, 0x876531210, 0x876531410, 0x8765314210, 0x87643104, 0x876431204, 0x87642106,
  0x876421306, 0x87654210d, 0x876542130d, 0x876532117, 0x8765321417, 0x97653140, 0x97653240, 0x976532140, 0x97652142, 0x97652342,
  0x976523142, 0x9653214e, 0x76532158, 0x9765125a, 0x9765135a, 0x97651325a, 0x97631244, 0x765315c, 0x7653125c, 0x965215e,
  0x9652135e, 0x97653255, 0x976532155, 0x9765314b, 0x97653124b, 0x9765214d, 0x97652134d, 0x97654140, 0x97654240, 0x976542140,
  0x97652160, 0x97652460, 0x976524160, 0x9654214e, 0x7654258, 0x76542158, 0x97651250, 0x97651450, 0x976514250, 0x97641244,
  0x7654125c, 0x9762162, 0x97621462, 0x97654255, 0x976542155, 0x9765414b, 0x97654124b, 0x97652157, 0x976521457, 0x9765425a,
  0x9765435a, 0x97654325a, 0x97653250, 0x97653450, 0x976534250, 0x9764344, 0x97643244, 0x7654325c, 0x97652364, 0x97652464,
  0x976524364, 0x9654235e, 0x97632462, 0x9765434b, 0x97654324b, 0x9765424d, 0x97654234d, 0x97653257, 0x976532457, 0x976543140,
  0x976543240, 0x9765432140, 0x976542142, 0x976542342, 0x9765423142, 0x976532160, 0x976532460, 0x9765324160, 0x9654324e, 0x96543214e,
  0x76543258, 0x765432158, 0x97654125a, 0x97654135a, 0x976541325a, 0x976531250, 0x976531450, 0x9765314250, 0x97643144, 0x976431244,
  0x7654315c, 0x76543125c, 0x976521364, 0x976521464, 0x9765214364, 0x9654215e, 0x96542135e, 0x97632162, 0x976321462, 0x976543255,
  0x9765432155, 0x97654314b, 0x976543124b, 0x97654214d, 0x976542134d, 0x976532157, 0x9765321457, 0x98653180, 0x98653280, 0x986532180,
  0x98652182, 0x98652382, 0x986523182, 0x96532a6, 0x965321a6, 0x86532198, 0x9865129a, 0x9865139a, 0x98651329a, 0x985312a8,
  0x965213aa, 0x98653295, 0x986532195, 0x9865318b, 0x98653128b, 0x9865218d, 0x98652138d, 0x9876531c0, 0x9876532c0, 0x98765321c0,
  0x9876521c2, 0x9876523c2, 0x98765231c2, 0x9876321ec, 0x987532ee, 0x9875321ee, 0x8765321d8, 0x9876312c4, 0x9875312e8, 0x876531dc,
  0x8765312dc, 0x987621c6, 0x9876213c6, 0x9875213c8, 0x9876531cb, 0x98765312cb, 0x9876521cd, 0x98765213cd, 0x9876541c0, 0x9876542c0,
  0x98765421c0, 0x9876421ec, 0x9865421ce, 0x876542d8, 0x8765421d8, 0x9876512d0, 0x9876514d0, 0x98765142d0, 0x9876412c4, 0x987541e8,
  0x9875412e8, 0x9865412f0, 0x976541d2, 0x9765412d2, 0x8765412dc, 0x9876542d5, 0x98765421d5, 0x9876521d7, 0x98765214d7, 0x98765431c0,
  0x98765432c0, 0x987654321c0, 0x98765421c2, 0x98765423c2, 0x987654231c2, 0x9876432ec, 0x98764321ec, 0x8765432d8, 0x87654321d8, 0x98765312d0,
  0x98765314d0, 0x987653142d0, 0x9876431c4, 0x98764312c4, 0x9875431e8, 0x98754312e8, 0x8765431dc, 0x87654312dc, 0x9876421c6, 0x98764213c6,
  0x98765421cd, 0x987654213cd, 0x98765321d7, 0x987653214d7
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 5 2 t)
abbrev run := packetEval shape frozenInputs frozenBanks 10 10
def checkTicket (tag : Nat) : Bool := !run 10 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 10 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 10 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 10 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 8 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 10) shape.frontier packetsCover tagCorrect verified)

def childOutputs := [
  0x10407df, 0x17c07c1, 0x1f0407c1, 0x92407c9, 0x1f00001f, 0x410011f, 0x820021f, 0x1f7c0000, 0x27c0082, 0x1f080082,
  0x1f100104, 0x1e78001e, 0x1f7c07c0, 0x1f0007df, 0x17c005f, 0x1f7c0041, 0x37c00c3, 0x1f0007c0, 0x82007c8, 0x1e00079e,
  0x1f7c001f, 0x20807df, 0x41007df, 0x82007df, 0x104007df, 0x7c07c0, 0x10407c1, 0x20807c2, 0x41007c4, 0x104007d0,
  0x17c0041, 0x47c0104, 0x87c0208, 0x107c0410, 0x1f040041, 0x1f200208, 0x1f400410, 0x7c07df, 0x7c001f, 0x104005f,
  0x208009f, 0x1040041f, 0x27c009f, 0x47c011f, 0x87c021f, 0x107c041f, 0x1f04005f, 0x30c00df, 0x1e780780, 0x1f40041f,
  0x1450051f, 0x1860061f, 0xf3c03c0, 0x1f0807c2, 0x1f1007c4, 0x1f2007c8, 0x1f4007d0, 0x114407d1, 0x27c07c2, 0x61807c6,
  0x1d74001d, 0x107c07d0, 0x186007d8, 0xf3c000f, 0x117c0451
]
def childCredits := [0x21820820, 0x20820820]
def childTails := [
  0x765431, 0x7654321, 0x765423, 0x7654231, 0x7653241, 0x654321, 0x765312, 0x765314, 0x7653142, 0x754312,
  0x65431, 0x654312, 0x765213, 0x765214, 0x7652143, 0x76421, 0x764213, 0x76321, 0x763214, 0x75321,
  0x753214, 0x765432, 0x7654312, 0x765421, 0x7654213, 0x765321, 0x764321, 0x75431, 0x65421, 0x654213,
  0x9876432, 0x9875432, 0x9865432, 0x9765432, 0x8765432, 0x9876541, 0x98765412, 0x9876531, 0x98765312, 0x9876431,
  0x98764312, 0x98754312, 0x9865431, 0x98654312, 0x97654312, 0x87654312, 0x9876421, 0x9875421, 0x9865421, 0x9765421,
  0x8765421, 0x9876321, 0x9875321, 0x9865321, 0x9765321, 0x8765321, 0x987654312, 0xa98765324, 0xa98764325, 0xa9875432,
  0xa98754321, 0xa9765432, 0xa98765314, 0xa98764315, 0xa9875431, 0xa98754312, 0xa9865431, 0xa98654312, 0xa9765431, 0xa8765431,
  0x98765431, 0xa98765214, 0xa98764215, 0xa9875421, 0xa98754213, 0xa9865421, 0xa9765421, 0xa8765421, 0xa87654213, 0x98765421,
  0x987654213, 0xa9875321, 0xa9865321, 0xa9765321, 0xa97653214, 0xa8765321, 0xa87653214, 0x98765321, 0xa9874321, 0xa9864321,
  0xa98643215, 0xa9764321, 0xa97643215, 0xa8764321, 0x98764321, 0x987643215, 0xa98765432, 0x8765431, 0x98765432, 0xa97654213,
  0xa98753214, 0x987653214, 0x87654321, 0x8765423, 0x87654231, 0x8765324, 0x87653241, 0x8764321, 0x8765312, 0x8765314,
  0x87653142, 0x876431, 0x8764312, 0x8754312, 0x8654312, 0x8765213, 0x8765214, 0x87652143, 0x8764213, 0x875421,
  0x8754213, 0x865421, 0x8654213, 0x8763214, 0x875321, 0x8753214, 0x865321, 0x8653214, 0x7653214, 0x87654213,
  0x9876542, 0x98765423, 0x987654231, 0x9876532, 0x987653241, 0x987643251, 0x98764315, 0x987643152, 0x9875431, 0x987642153,
  0x97654213, 0x987632154, 0x98653214, 0x97653214, 0x9874321, 0x98743215, 0x9864321, 0x98643215, 0x9764321, 0x87643215,
  0x987654321, 0x8654321, 0x876321, 0x98765324, 0xa98654213, 0x865431, 0x876421, 0x9765431, 0x98754213, 0x8754321,
  0x98654213, 0x87653214, 0x97643215, 0x98764325, 0x875431, 0x98753214
]
def childTickets := [
  0x0, 0x200, 0x402, 0x602, 0x804, 0xa06, 0xc08, 0xe08, 0x1008, 0x120a,
  0x140c, 0x160c, 0x180e, 0x1a0e, 0x1c0e, 0x1e10, 0x2010, 0x2212, 0x2412, 0x2614,
  0x2814, 0x2a17, 0x217, 0x19, 0x2c19, 0x2e1b, 0x301b, 0x21c, 0x402, 0x602,
  0x321e, 0x81e, 0x3420, 0xc08, 0xe08, 0x1008, 0x360a, 0x120a, 0x140c, 0x160c,
  0x1822, 0x1a22, 0x1c22, 0x3824, 0x3a24, 0x2212, 0x2412, 0x2814, 0x2a27, 0x227,
  0x19, 0x2c19, 0x2e29, 0x3029, 0x3d00, 0x3f2a, 0x412c, 0x432e, 0x4530, 0x4732,
  0x4932, 0x4b22, 0x4d22, 0x4f34, 0x5134, 0x5336, 0x5538, 0x5738, 0x5924, 0x5b3a,
  0x5d3c, 0x5f10, 0x613e, 0x6340, 0x6542, 0x6744, 0x6912, 0x6b14, 0x6d46, 0x6f48,
  0x7129, 0x734a, 0x751a, 0x7700, 0x7900, 0x7b2c, 0x7d4c, 0x7f08, 0x814e, 0x834e,
  0x8550, 0x8750, 0x890a, 0x8b0c, 0x8d52, 0x8f32, 0x9122, 0x9334, 0x9534, 0x9736,
  0x9938, 0x9b24, 0x9d24, 0x9f3a, 0xa13a, 0xa33c, 0xa510, 0xa73e, 0xa93e, 0xab40,
  0xad40, 0xaf42, 0xb144, 0xb312, 0xb512, 0xb714, 0xb914, 0xbb46, 0xbd48, 0xbf48,
  0xc10f, 0x3d1c, 0x3f54, 0x4156, 0x4358, 0x455a, 0x4b08, 0x4d08, 0x514e, 0x5350,
  0x570a, 0x590c, 0xc352, 0x5b52, 0x5d34, 0x5f36, 0x6138, 0x6324, 0x653a, 0x6744,
  0x6912, 0x6b14, 0x6d46, 0x6f48, 0x7119, 0x3d1c, 0x3f54, 0x4156, 0x4358, 0x455a,
  0x4732, 0x4932, 0x4b0e, 0x4d0e, 0x513c, 0x5310, 0x573e, 0x5940, 0xc342, 0x5b42,
  0x5d34, 0x5f36, 0x6138, 0x6324, 0x653a, 0x6744, 0x6912, 0x6b14, 0x6d46, 0x6f48,
  0x711b, 0x734a, 0x7528, 0xc55a, 0x7f08, 0x814e, 0x834e, 0x8550, 0x8750, 0x890a,
  0x8b0c, 0x8d52, 0x8f32, 0x910e, 0x933c, 0x9710, 0x993e, 0xc73e, 0x9b40, 0x9d40,
  0x9f42, 0xa334, 0xc934, 0xa536, 0xa738, 0xab24, 0xad24, 0xaf3a, 0xcb3a, 0xb144,
  0xb312, 0xb512, 0xb714, 0xb914, 0xbb46, 0xbd48, 0xbf48, 0xc123, 0xc300, 0x4500,
  0xcd00, 0xcf1c, 0xd11c, 0xd35c, 0xd55c, 0xd75e, 0xd922, 0xdb22, 0xdd22, 0xdf36,
  0xe136, 0xe338, 0xe524, 0x2d3a, 0xe70e, 0xe90e, 0xeb0e, 0xed10, 0xef3e, 0xf13e,
  0xf340, 0xf540, 0x2f42, 0x3142, 0xf712, 0xf914, 0xfb14, 0xfd46, 0xff46, 0x3348,
  0x10148, 0x4561, 0xcd61, 0xc329, 0x5b29, 0x651b, 0x1031b, 0x10500, 0x9f00, 0x10700,
  0x10900, 0x10b1c, 0xaf1c, 0x10d1c, 0x3d5c, 0xbd5c, 0x10f5c, 0x5108, 0x11108, 0x11308,
  0x11550, 0x5350, 0x11722, 0x5f36, 0x6138, 0x6324, 0x11924, 0x653a, 0x1033a, 0x11b0e,
  0x6910, 0x6b3e, 0x11d3e, 0x6d40, 0x11f40, 0x6f42, 0x12112, 0x12312, 0x12514, 0x12714,
  0x12946, 0xd748, 0x12b48, 0xc561, 0x12d61, 0x8d19, 0x7119, 0x9f29, 0xa129, 0xaf1b,
  0xcb1b, 0x4530, 0xcd30, 0x655a, 0xcf5a, 0xd15a, 0xd362, 0xd562, 0x12f64, 0x366,
  0xd922, 0xdb22, 0xdd22, 0xe70e, 0xe90e, 0xeb0e, 0x13144, 0xf744, 0xf912, 0xfb12,
  0xff14, 0x10146, 0x4569, 0xcd69, 0xc329, 0x5b29, 0x651b, 0x1031b, 0x10530, 0x9f30,
  0x10b5a, 0xaf5a, 0x1335a, 0x3d62, 0xbd62, 0x5108, 0x11108, 0x12144, 0x12344, 0x12512,
  0x12914, 0xd746, 0x12b46, 0xc569, 0x8d19, 0x9f29, 0xaf1b, 0x3d04, 0x3f6a, 0x416c,
  0x436e, 0x4570, 0x7129, 0x3d04, 0x3f6a, 0x416c, 0x436e, 0x4570, 0x4b0e, 0x4d0e,
  0x5144, 0x5312, 0x5714, 0x5946, 0xc348, 0x5b48, 0x731a, 0x7518, 0xc570, 0x12d70,
  0x910e, 0x9344, 0x9712, 0x13512, 0x9914, 0xc714, 0x9b46, 0x9f48, 0xa148, 0xc14d,
  0xc300, 0x4500, 0xcd00, 0xcf02, 0xd102, 0xd304, 0xd504, 0x12f06, 0x372, 0xd908,
  0xdb08, 0xdd08, 0xe150, 0xe30a, 0x1370c, 0xe50c, 0x152, 0x2d52, 0xe70e, 0xe90e,
  0xeb0e, 0x13910, 0xed10, 0xef3e, 0xf13e, 0xf540, 0x3142, 0x13112, 0xf712, 0xf914,
  0xfb14, 0xff46, 0x10148, 0x4517, 0xcd17, 0xc319, 0x5b19, 0x651b, 0x1031b, 0x10500,
  0x9f00, 0x10700, 0x10900, 0x10b02, 0xaf02, 0x10d02, 0x3d04, 0xbd04, 0x10f04, 0x5122,
  0x11122, 0x11322, 0x13b24, 0x5924, 0xc33a, 0x5b3a, 0x11708, 0x5f50, 0x13d50, 0x610a,
  0x630c, 0x6552, 0x11b0e, 0x6910, 0x6b3e, 0x11d3e, 0x6d40, 0x11f40, 0x6f42, 0x12112,
  0x12312, 0x12514, 0x12714, 0x12946, 0xd748, 0x12b48, 0xc517, 0x12d17, 0x8d29, 0x7129,
  0x9f19, 0xa119, 0xaf1b, 0xcb1b, 0x452a, 0xcd2a, 0x6574, 0xcf74, 0xd174, 0xd36a,
  0xd56a, 0x13f76, 0xd908, 0xdb08, 0xdd08, 0xe30a, 0x1370c, 0xe50c, 0x152, 0x2d52,
  0xe70e, 0xe90e, 0xeb0e, 0xef3e, 0xf13e, 0xf540, 0x3142, 0x13144, 0xf744, 0xfb14,
  0xfd46, 0xff46, 0x3348, 0x10148, 0x4579, 0xcd79, 0xc319, 0x5b19, 0x651b, 0x1031b,
  0x1052a, 0x9f2a, 0x10b74, 0xaf74, 0x13374, 0x3d6a, 0xbd6a, 0x5122, 0x11122, 0x5538,
  0x5738, 0x610a, 0x1410a, 0x630c, 0x1190c, 0x6552, 0x10352, 0x6b3e, 0x6d40, 0x6f42,
  0x14342, 0x12144, 0x12344, 0x12514, 0x12946, 0x14546, 0xd748, 0xc579, 0x8d29, 0x9f19,
  0xaf1b, 0x4530, 0xcd30, 0xcf7a, 0xd17a, 0x6f70, 0xd370, 0xd570, 0xd772, 0x37c,
  0xd908, 0xdb08, 0xdd08, 0xe70e, 0xe90e, 0xeb0e, 0x13144, 0xf744, 0xfb12, 0xff14,
  0x3346, 0x10146, 0x457f, 0xcd7f, 0xc319, 0x5b19, 0x651b, 0x1031b, 0x10530, 0x9f30,
  0x10930, 0x10b7a, 0xaf7a, 0x10d7a, 0x3d70, 0xbd70, 0x14770, 0x10f70, 0x4f22, 0x5122,
  0x11122, 0x11322, 0x11708, 0x11b0e, 0x12144, 0x12512, 0x12712, 0x12914, 0x14514, 0xd746,
  0xc57f, 0x12d7f, 0x8d29, 0x7129, 0x9f19, 0xa119, 0xaf1b, 0xcb1b, 0x451c, 0xcd1c,
  0xcf02, 0xd102, 0x6f1e, 0xd31e, 0xd51e, 0xd720, 0x380, 0xd908, 0xdb08, 0xdd08,
  0xe150, 0x1490a, 0xe30a, 0x1370c, 0xe50c, 0x2d52, 0xe722, 0xe922, 0xeb22, 0xed36,
  0xef38, 0xf138, 0xf324, 0xf524, 0x313a, 0x13112, 0xf712, 0xfb14, 0xff46, 0x3348,
  0x10148, 0x4527, 0xcd27, 0xc319, 0x5b19, 0x6529, 0x10329, 0x1051c, 0x9f1c, 0x10b02,
  0xaf02, 0x3d1e, 0xbd1e, 0x1471e, 0x4f0e, 0x510e, 0x1110e, 0x11510, 0x5310, 0xc342,
  0x5b42, 0x5f50, 0x610a, 0x1410a, 0x630c, 0x1190c, 0x6552, 0x10352, 0x6936, 0x14b36,
  0x6b38, 0x11d38, 0x6d24, 0x6f3a, 0x12112, 0x12514, 0x12946, 0x14546, 0xd748, 0xc527,
  0x8d1b, 0x9f19, 0xaf29
]

def unpackChild (bank : List W) (tag : Nat) : Bool × St :=
  decodePacket bank cell target lanes (packetFromTailTag childOutputs childCredits childTails 7 1 tag)

abbrev next := packetMoves shape frozenInputs frozenBanks 10 10

theorem combine (frame : Bool × St) (missed : isGoalW target frame.2.ws = false)
    (all : (next (7+2) frame).all (verifyState run (7+2)) = true) :
    verifyState run 10 frame = true :=
  verifiedMoves shape frozenInputs frozenBanks 10 10 7 10 frame rfl missed all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment0 :
    ((tickets.drop 0).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 0 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment1 :
    ((tickets.drop 24).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 24 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (0,0,27,[4,4,4,4,4,4,3]), (1,0,0,[]), (0,27,27,[4,4,4,4,4,4,3]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment2 :
    ((tickets.drop 48).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 48 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment3 :
    ((tickets.drop 72).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 72 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment4 :
    ((tickets.drop 96).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 96 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment5 :
    ((tickets.drop 120).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 120 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment6 :
    ((tickets.drop 144).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 144 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment7 :
    ((tickets.drop 168).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 168 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment8 :
    ((tickets.drop 192).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 192 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (0,54,27,[4,4,4,4,4,4,3]), (0,81,40,[4,4,4,4,4,4,4,4,4,4]),
    (0,121,24,[4,4,4,4,4,4]), (0,145,26,[4,4,4,4,4,4,2]), (0,171,37,[4,4,4,4,4,4,4,4,4,1]), (0,208,39,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment9 :
    ((tickets.drop 216).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 216 [(0,247,44,[4,4,4,4,4,4,4,4,4,4,4]), (0,291,27,[4,4,4,4,4,4,3]), (0,318,19,[4,4,4,4,3]), (0,337,6,[4,2]),
    (0,343,13,[4,4,4,1]), (0,356,14,[4,4,4,2]), (0,370,39,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]), (0,409,45,[4,4,4,4,4,4,4,4,4,4,4,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment10 :
    ((tickets.drop 224).take 10).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 7 10
    combine 224 [(0,454,36,[4,4,4,4,4,4,4,4,4]), (0,490,31,[4,4,4,4,4,4,4,3]), (0,521,27,[4,4,4,4,4,4,3]), (0,548,30,[4,4,4,4,4,4,4,2]),
    (0,578,39,[4,4,4,4,4,4,4,4,4,3]), (0,617,36,[4,4,4,4,4,4,4,4,4]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [24,24,24,24,24,24,24,24,24,8,10]
  repeat' refine And.intro ?_ ?_
  · exact segment0
  · exact segment1
  · exact segment2
  · exact segment3
  · exact segment4
  · exact segment5
  · exact segment6
  · exact segment7
  · exact segment8
  · exact segment9
  · exact segment10
  · change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end PlainOne

namespace FirstOmitOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1041041, 0x2082082, 0x4104104, 0x8208208, 0x10410410]
def frozenBanks : List (Nat × List Nat) := [
  (0x1f7c07df, [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1e78079e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1d74075d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1040041, 0x4100104, 0x8200208, 0x10400410]),
  (0x1b6c06db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1040041, 0x2080082, 0x8200208, 0x10400410]),
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0xf3c03cf, [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208]),
  (0x1e79e79e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2082082, 0x4104104, 0x8208208, 0x10410410]),
  (0x1d75d75d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1041041, 0x4104104, 0x8208208, 0x10410410]),
  (0x1b6db6db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1041041, 0x2082082, 0x8208208, 0x10410410]),
  (0x175d75d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1041041, 0x2082082, 0x4104104, 0x10410410])
]
def outputs := [
  0x7df, 0x7c001f, 0x1f0007c0, 0x10417c1, 0x17c1041, 0x1f01f7df, 0x7df7df, 0x1f00001f, 0x410411f, 0x1041041f,
  0x7c07c0, 0x104107d0, 0x1f7c0000, 0x47c4104, 0x107d0410, 0x1f041041, 0x1f410410, 0x11451451, 0x12492492, 0x14514514,
  0x1f7df7c0, 0x1f7df01f, 0xf3cf3cf, 0x104105f, 0x10, 0x20827c2, 0x400
]
def credits := [0x8208208a1861860, 0x860820862861860, 0x860820822861860, 0x820820861861860, 0x820820821861860]
def tickets := [
  0x10eca86200, 0x10eca86400, 0x10eca864200, 0x10eca84202, 0x10eca84602, 0x10eca846202, 0x10eca62404, 0x10eca62804, 0x10eca628404, 0x10ec862406,
  0x10ec84208, 0x10ec842608, 0x10eca8420b, 0x10eca84260b, 0x10eca6420d, 0x10eca64280d, 0x12eca86240, 0x12eca86440, 0x12eca864240, 0x12eca84242,
  0x12eca84642, 0x12eca846242, 0x12eca6424e, 0x12eca6484e, 0x12eca64824e, 0x12ca86450, 0x12ca864250, 0xeca86452, 0xeca864252, 0xeca865292,
  0xeca8652292, 0x12eca82454, 0x12eca82654, 0x12eca826454, 0x12eca62444, 0x12eca62844, 0x12eca628444, 0x12ec862446, 0xeca862456, 0xeca8632496,
  0x12eca42658, 0x12eca42858, 0x12eca428658, 0x12ca84265a, 0xeca84329c, 0xeca843269c, 0x12ec6425e, 0x12ec64285e, 0xeca64328a0, 0xec86432a2,
  0xea86432a4, 0xca86432a6, 0x12eca86469, 0x12eca864269, 0x12eca8626b, 0x12eca86246b, 0x12eca8424b, 0x12eca84264b, 0x12eca6424d, 0x12eca64284d,
  0xeca8642ad, 0x130eca862c0, 0x130eca864c0, 0x130eca8642c0, 0x130eca842c2, 0x130eca846c2, 0x130eca8462c2, 0x130ec8642ee, 0x10eca864330, 0x10eca864d2,
  0x10eca8642d2, 0x10eca865312, 0x10eca8652312, 0x130eca624c4, 0x130eca628c4, 0x130eca6284c4, 0x130ec8624c6, 0x130ea862f2, 0x130ea8624f2, 0x10eca862534,
  0x10eca8624d6, 0x10eca8632516, 0x130ec842c8, 0x130ec8426c8, 0x10ec8643322, 0x130eca842cb, 0x130eca8426cb, 0x130eca642cd, 0x130eca6428cd, 0x10eca86432d
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 5 3 t)
abbrev run := packetEval shape frozenInputs frozenBanks 15 10
def checkTicket (tag : Nat) : Bool := !run 11 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 11 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 15 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 11 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 9 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 11) shape.frontier packetsCover tagCorrect verified)

def childOutputs := [
  0x7c07df, 0x1f0007df, 0x82087df, 0x7c07c0, 0x1f0007c0, 0x10417c1, 0x82087c8, 0x1f7c0000, 0x17c1041, 0x27c2082,
  0x1f082082, 0x1f104104, 0x1f7df000, 0x1f7df01f, 0x1f01f7df, 0x7df7df, 0x7c001f, 0x1f00001f, 0x410411f, 0x820821f,
  0x1f7df7c0, 0x1f7c001f, 0x1f01f7c0, 0x1f7c07c0, 0x7df01f, 0x10417df, 0x17c17c1, 0x1f0417c1, 0x92497c9, 0x1e79e01e,
  0x17c105f, 0x1f7c1041, 0x37c30c3, 0x1e01e79e, 0x104107df, 0x104107d0, 0x47c4104, 0x107d0410, 0x1f041041, 0x1f410410,
  0x11451451, 0x12492492, 0x14514514, 0xf3cf3cf, 0x1041041f, 0x47c411f, 0x107d041f, 0x1f41041f, 0x7df7c0, 0x41047df,
  0x1f10411f, 0x1451451f, 0x1b6db6c0, 0xf3cf3c0, 0x107d07d0, 0x1f01f01f, 0x114517d1, 0x47c47c4, 0x1f7c4104, 0x147d4514,
  0x1b01b6db, 0x20827df, 0x410, 0x104105f, 0x208209f, 0x87c8208, 0x400000, 0x1f208208, 0x10000000, 0x18618618,
  0x20827c2, 0x41047c4, 0x27c209f, 0x87c821f, 0x400010, 0x1f04105f, 0x30c30df, 0x10, 0x1145145f, 0x1e79e780,
  0x7d0, 0x7c0010, 0x1f000010, 0x4104114, 0x8208218, 0x7df, 0x1861861f, 0x1249249f, 0x1f0827c2, 0x1f1047c4,
  0x1f2087c8, 0x10000400, 0x1f4107d0, 0x400, 0x41f, 0x7c0400, 0x1f000400, 0x1041441, 0x8208608, 0x117d1451
]
def childCredits := [0x8208208a1861860, 0x860820862861860, 0x860820822861860, 0x820820861861860, 0x820820821861860]
def childTails := [
  0x8765421, 0x8765423, 0x87654231, 0x8765321, 0x8765324, 0x87653241, 0x765432, 0x7654321, 0x876541, 0x8765412,
  0x8765413, 0x87654132, 0x876531, 0x8765312, 0x8765314, 0x87653142, 0x876431, 0x8764312, 0x7654312, 0x8765213,
  0x8765214, 0x87652143, 0x876421, 0x8764213, 0x875421, 0x8754213, 0x8753214, 0x8653214, 0x8765432, 0x87654321,
  0x8765431, 0x87654312, 0x87654213, 0x87653214, 0x9876532, 0x98765321, 0x98765324, 0x9876432, 0x98764321, 0x98764325,
  0x9876531, 0x98765312, 0x98765314, 0x9876431, 0x98764312, 0x98764315, 0x9765431, 0x97654312, 0x9876521, 0x98765213,
  0x98765214, 0x9876421, 0x98764213, 0x98764215, 0x9875421, 0x98754213, 0x98763214, 0x98763215, 0x9875321, 0x98753214,
  0x9865321, 0x98653214, 0x98643215, 0x97643215, 0x98765432, 0x98765431, 0x98765421, 0x8654312, 0x7654213, 0x8754312,
  0x9865421, 0x98654213, 0x9765421, 0x97654213, 0x876532, 0x8764321, 0x87643251, 0x8764315, 0x87643152, 0x765431,
  0x8764215, 0x87642153, 0x865421, 0x8654213, 0x765421, 0x8763214, 0x8763215, 0x87632154, 0x875321, 0x8743215,
  0x8643215, 0x765423, 0x7654231, 0x765321, 0x7653241, 0x764321, 0x765312, 0x765314, 0x7653142, 0x75431,
  0x754312, 0x65431, 0x654312, 0x765213, 0x765214, 0x7652143, 0x654213, 0x763214, 0x753214, 0x8754321,
  0x875431, 0x7653214, 0x7654328, 0x76543281, 0x76543182, 0x7654218, 0x76542183, 0x876321, 0x76532184, 0x7643218,
  0x7543218, 0x6543218, 0x87654329, 0x87654319, 0x87654219, 0x97653214, 0x87653219, 0x9874321, 0x98743215, 0x87543219,
  0x86543219, 0x76543219, 0x865432, 0x8654321, 0x7654318, 0x9765432, 0x97654321, 0x654321, 0x654327, 0x6543271,
  0x6543172, 0x654217, 0x6542173, 0x76321, 0x6532174, 0x643217, 0x543217, 0x7653218, 0x874321, 0x76432185,
  0x8764325, 0x9875431, 0x98754312, 0x9765321, 0x876432, 0x876542, 0x98765423, 0x9875432, 0x98754321, 0x9865432,
  0x98654321, 0x9876541, 0x98765412, 0x98765413, 0x987654132, 0x987653142, 0x9865431, 0x98654312, 0x876543192, 0x9876321,
  0x87643219, 0x987654312, 0xa9876532, 0xa98765321, 0xa98765324, 0xa9876432, 0xa98764321, 0xa98764325, 0xa9875432, 0xa98754321,
  0xa9865432, 0xa9765432, 0xa97654321, 0xa8765432, 0x98765432a, 0xa9876531, 0xa98765312, 0xa98765314, 0xa9876431, 0xa98764312,
  0xa98764315, 0xa9875431, 0xa98754312, 0xa9865431, 0xa98654312, 0xa9765431, 0xa97654312, 0xa8765431, 0xa87654312, 0x98765431a,
  0xa9876521, 0xa98765213, 0xa98765214, 0xa9876421, 0xa98764213, 0xa98764215, 0xa9875421, 0xa98754213, 0xa9865421, 0xa98654213,
  0xa9765421, 0xa97654213, 0xa8765421, 0xa87654213, 0x987654213, 0x98765421a, 0xa9875321, 0xa98753214, 0xa9865321, 0xa98653214,
  0xa97653214, 0xa87653214, 0x987653214, 0x98765321a, 0xa9874321, 0xa98743215, 0xa98643215, 0xa97643215, 0xa8764321, 0xa87643215,
  0x987643215, 0xa98765432, 0xa98765431, 0xa98765421, 0x987654321, 0xa9765321, 0x987654231, 0x987653241, 0x987643251, 0x876543291,
  0x987643152, 0x987642153, 0x876542193, 0x987632154, 0x876532194, 0x9764321, 0x87643215, 0x876432195, 0x9876542, 0xa98754326,
  0xa98654321, 0xa87654321, 0xa98754316, 0xa98754216, 0xa9854321, 0xa98543216, 0xa97543216, 0xa87543216, 0x987543216, 0x865431
]
def childTickets := [
  0x0, 0x800, 0x1000, 0x1802, 0x2002, 0x2802, 0x3004, 0x3804, 0x4006, 0x4806,
  0x5006, 0x5806, 0x6008, 0x6808, 0x7008, 0x7808, 0x800a, 0x880a, 0x900c, 0x980e,
  0xa00e, 0xa80e, 0xb010, 0xb810, 0xc012, 0xc812, 0xd014, 0xd816, 0xe019, 0xe819,
  0xf01b, 0xf81b, 0x1d, 0x1001d, 0x181f, 0x1081f, 0x11000, 0x11800, 0x12000, 0x12802,
  0x13002, 0x13802, 0xe004, 0xe804, 0x14020, 0x14820, 0x15020, 0x15822, 0x16022, 0x16822,
  0x17024, 0x17824, 0xf026, 0xf826, 0x18006, 0x18806, 0x19006, 0x19808, 0x1a008, 0x1a808,
  0x1b00a, 0x1b80a, 0xc, 0x1000c, 0x1c00e, 0x1c80e, 0x1d010, 0x1d810, 0x1e012, 0x1e812,
  0x1f014, 0x1f816, 0x20019, 0x20829, 0x2101b, 0x1181d, 0x1301f, 0x0, 0x800, 0x1000,
  0x182a, 0x202a, 0x282a, 0x6022, 0x6822, 0x7022, 0x7822, 0x21824, 0x9026, 0x9808,
  0xa008, 0xa808, 0xb80a, 0x2200c, 0xd014, 0xd816, 0xe02d, 0xe82d, 0xf029, 0xf829,
  0x1b, 0x1001b, 0x181f, 0x1081f, 0x0, 0x800, 0x1000, 0x182a, 0x202a, 0x282a,
  0x4006, 0x4806, 0x5006, 0x5806, 0x600e, 0x680e, 0x700e, 0x780e, 0x8810, 0x22812,
  0x9808, 0xa008, 0xa808, 0xb80a, 0x2200c, 0xd014, 0xd816, 0xe02d, 0xe82d, 0xf01d,
  0xf81d, 0x1b, 0x1001b, 0x181f, 0x1081f, 0x11000, 0x11800, 0x12000, 0x1282a, 0x1302a,
  0x1382a, 0x15822, 0x16022, 0x16822, 0x17024, 0x17824, 0xf026, 0xf826, 0x18006, 0x18806,
  0x19006, 0x1980e, 0x1a00e, 0x1a80e, 0x1b010, 0x1b810, 0x23012, 0x23812, 0x1c008, 0x1c808,
  0x1d80a, 0x1080c, 0x1f014, 0x1f816, 0x2002d, 0x20829, 0x2101d, 0x1181b, 0x1301f, 0x11002,
  0x11802, 0x12002, 0x1282e, 0x1302e, 0x1382e, 0x1980e, 0x1a00e, 0x1a80e, 0x23014, 0x23814,
  0x24016, 0x24816, 0x20031, 0x2081b, 0x11829, 0x1301d, 0x1032, 0x25034, 0x1834, 0x2034,
  0x2834, 0x25836, 0x26036, 0x3838, 0x8808, 0x26808, 0x27008, 0x2780c, 0x900c, 0xb822,
  0x28022, 0x28822, 0x29024, 0x29824, 0x2a026, 0x22026, 0x2a80e, 0x2b00e, 0x2b80e, 0x2c012,
  0xd012, 0x2c814, 0x2d016, 0xe03b, 0xe83b, 0xf01b, 0xf81b, 0x29, 0x10029, 0x181d,
  0x1081d, 0x383c, 0x2d834, 0x2e034, 0x2e83e, 0x2f03e, 0x2f840, 0x30022, 0x30822, 0x31022,
  0x31824, 0x32024, 0x32826, 0x33026, 0x33808, 0x34008, 0x34808, 0x3500c, 0x35814, 0x36016,
  0x3043, 0x3843, 0x27829, 0x9029, 0x2a01b, 0x2201b, 0x103c, 0x2034, 0x2834, 0x2583e,
  0x2603e, 0x36840, 0x800e, 0x880e, 0x2680e, 0x2700e, 0x37012, 0x22812, 0xb822, 0x28022,
  0x28822, 0x29024, 0x29824, 0x2a026, 0x22026, 0x2a808, 0x2b008, 0x2b808, 0x3780c, 0x2c814,
  0x2d016, 0xe043, 0xe843, 0xf01d, 0xf81d, 0x29, 0x10029, 0x181b, 0x1081b, 0x100,
  0x900, 0x1100, 0x1902, 0x2102, 0x2902, 0x3144, 0x3944, 0x38244, 0x38a44, 0x4106,
  0x4906, 0x5106, 0x5906, 0x6108, 0x6908, 0x7108, 0x7908, 0x810a, 0x890a, 0x9146,
  0x39246, 0x990e, 0xa10e, 0xa90e, 0x29948, 0x39a4a, 0x3a24a, 0x3a94c, 0x2a94c, 0x3b24e,
  0x3ba50, 0x3c252, 0x3ca54, 0xe119, 0xe919, 0xf11b, 0xf91b, 0x11d, 0x1011d, 0x191f,
  0x1091f, 0x3a57, 0x11100, 0x11900, 0x12100, 0x12902, 0x13102, 0x13902, 0xe144, 0xe944,
  0x3d244, 0x14120, 0x14920, 0x15120, 0x15922, 0x16122, 0x16922, 0x17124, 0x17924, 0xf158,
  0xf958, 0x3da58, 0x18106, 0x18906, 0x19106, 0x19908, 0x1a108, 0x1a908, 0x1b10a, 0x1b90a,
  0x146, 0x10146, 0x3e246, 0x1c10e, 0x1c90e, 0x3e948, 0x3f24a, 0x3f94c, 0x4014c, 0x40a50,
  0x41252, 0x41a54, 0x20119, 0x20929, 0x2111b, 0x1191d, 0x1311f, 0xea57, 0x100, 0x900,
  0x1100, 0x192a, 0x212a, 0x292a, 0x4215a, 0x4295a, 0x3825c, 0x38a5c, 0x4106, 0x4906,
  0x5106, 0x5906, 0x610e, 0x690e, 0x710e, 0x790e, 0x21948, 0x4324a, 0x3924a, 0x9908,
  0xa108, 0xa908, 0xb90a, 0x22146, 0x3a246, 0x3a94c, 0x2a94c, 0x3b24e, 0x3ba50, 0x3c252,
  0x3ca54, 0xe12d, 0xe92d, 0xf11d, 0xf91d, 0x11b, 0x1011b, 0x191f, 0x1091f, 0x3a57,
  0x11100, 0x11900, 0x12100, 0x1292a, 0x1312a, 0x1392a, 0x4395a, 0x4415a, 0x3d25c, 0x15922,
  0x16122, 0x16922, 0x17124, 0x17924, 0xf158, 0xf958, 0x3da58, 0x18106, 0x18906, 0x19106,
  0x1990e, 0x1a10e, 0x1a90e, 0x24148, 0x24948, 0x3e24a, 0x1c108, 0x1c908, 0x1d90a, 0x10946,
  0x3f94c, 0x4014c, 0x40a50, 0x41252, 0x41a54, 0x2012d, 0x20929, 0x2111d, 0x1191b, 0x1311f,
  0xea57, 0x102, 0x902, 0x1102, 0x192a, 0x212a, 0x292a, 0x38a5e, 0xe161, 0xe961,
  0xf129, 0xf929, 0x11b, 0x1011b, 0x191d, 0x1091d, 0x102, 0x902, 0x1102, 0x192a,
  0x212a, 0x292a, 0x3825e, 0x38a5e, 0x4108, 0x4908, 0x5108, 0x5908, 0x610e, 0x690e,
  0x710e, 0x790e, 0x894c, 0x3924e, 0xe161, 0xe961, 0x11b, 0x1011b, 0x191d, 0x1091d,
  0x11102, 0x11902, 0x12102, 0x1292a, 0x1312a, 0x1392a, 0x3d25e, 0x18108, 0x18908, 0x19108,
  0x1990e, 0x1a10e, 0x1a90e, 0x1b14c, 0x1b94c, 0x3e24e, 0x20161, 0x20929, 0x1191b, 0x1311d,
  0x27962, 0x3962, 0x2d95a, 0x2e15a, 0x2f164, 0x44966, 0x45266, 0x45a66, 0x30108, 0x30908,
  0x31108, 0x33146, 0x46246, 0x3390e, 0x3410e, 0x3490e, 0x46a4a, 0x4724a, 0x4794c, 0x3594c,
  0x4824e, 0x48a50, 0x49252, 0x3169, 0x3969, 0x2791b, 0x911b, 0x2a11d, 0x2211d, 0x44a57,
  0x162, 0x1162, 0x215a, 0x295a, 0x26164, 0x3966, 0x38266, 0x38a66, 0x8922, 0x26922,
  0x27122, 0x27958, 0x9158, 0x43258, 0x39258, 0xb908, 0x28108, 0x28908, 0x22146, 0x3a246,
  0x2a90e, 0x2b10e, 0x2b90e, 0x49a4a, 0x3b24a, 0x4a14c, 0x2c94c, 0x4aa4e, 0x3c250, 0x3ca52,
  0xe169, 0xe969, 0xf129, 0xf929, 0x11b, 0x1011b, 0x191d, 0x1091d, 0x3a57, 0x3144,
  0x3944, 0x2a15c, 0x2e15c, 0x2f15e, 0x44966, 0x30108, 0x30908, 0x31108, 0x3390e, 0x3410e,
  0x3490e, 0x4794c, 0x3594c, 0x316b, 0x396b, 0x2791b, 0x911b, 0x2a11d, 0x2211d, 0x944,
  0x1144, 0x195c, 0x295c, 0x2615e, 0x3966, 0x8922, 0x26922, 0x27122, 0xb908, 0x28108,
  0x28908, 0x2a90e, 0x2b10e, 0x2b90e, 0x4a14c, 0x2c94c, 0xe16b, 0xe96b, 0xf129, 0xf929,
  0x11b, 0x1011b, 0x191d, 0x1091d, 0xa44, 0x1244, 0x1a5c, 0x225c, 0x2a5c, 0x4b25e,
  0x2625e, 0x3266, 0x3a66, 0x5246, 0x624a, 0x724a, 0x26a4e, 0x27a54, 0xba08, 0x28208,
  0x28a08, 0x2aa0e, 0x2b20e, 0x2ba0e, 0x4a24c, 0x2ca4c, 0xe26b, 0xea6b, 0x21b, 0x1021b,
  0x1a1d, 0x10a1d, 0x11100, 0x11900, 0x12100, 0x1292e, 0x1312e, 0x1392e, 0x3d26c, 0x15908,
  0x16108, 0x16908, 0x4b90a, 0x4c10a, 0xf146, 0xf946, 0x3da46, 0x1990e, 0x1a10e, 0x1a90e,
  0x24148, 0x24948, 0x3e24a, 0x1c122, 0x1c922, 0x4c924, 0x3e924, 0x1958, 0x10958, 0x3f258,
  0x3f94c, 0x4014c, 0x40a50, 0x41252, 0x41a54, 0x2016f, 0x2091b, 0x2111d, 0x11929, 0x1311f,
  0xea57, 0x1132, 0x1934, 0x2934, 0x4d136, 0x25936, 0x4b136, 0x26136, 0x3970, 0x38270,
  0x38a70, 0x8908, 0x26908, 0x27108, 0x27946, 0x9146, 0x43246, 0x39246, 0xb922, 0x28122,
  0x28922, 0x29124, 0x29924, 0x2a158, 0x22158, 0x39a58, 0x3a258, 0x2a90e, 0x2b10e, 0x2b90e,
  0xd948, 0x49a4a, 0x3b24a, 0x4aa4e, 0x3c252, 0x3ca54, 0xe13b, 0xe93b, 0xf11b, 0xf91b,
  0x129, 0x10129, 0x191d, 0x1091d, 0x3a57, 0x4d95a, 0x15a, 0x95a, 0x115a, 0x1972,
  0x2972, 0x26174, 0x38276, 0x38a76, 0x810e, 0x890e, 0x2690e, 0x2710e, 0x4324a, 0x3924a,
  0xb922, 0x28122, 0x28922, 0x2a158, 0x22158, 0x39a58, 0x3a258, 0x2a908, 0x2b108, 0x2b908,
  0x37946, 0x3b246, 0x4a14c, 0x2c94c, 0x4aa4e, 0x3c250, 0x3ca52, 0xe179, 0xe979, 0xf11d,
  0xf91d, 0x129, 0x10129, 0x191b, 0x1091b, 0x3a57, 0x21300, 0x4e300, 0x11b02, 0x12302,
  0x13332, 0x4eb7a, 0x4f37a, 0x4fb62, 0x50362, 0x44304, 0xec7c, 0xeb44, 0x50b20, 0x51320,
  0x51b20, 0x52320, 0x14322, 0x14b22, 0x15322, 0x52b22, 0x15b7e, 0x1637e, 0x4c380, 0x53324,
  0x53b24, 0x17b26, 0xfb58, 0x54458, 0x18b0e, 0x1930e, 0x19b10, 0x1a310, 0x1b312, 0x1bb12,
  0x23b48, 0x24b82, 0x10484, 0x34a, 0x1034a, 0x3e44a, 0x54b4c, 0x1c34c, 0x1db14, 0x1eb16,
  0x4cb86, 0x3eb86, 0x10c88, 0x10b4e, 0x55450, 0x40c52, 0x41454, 0x41c8a, 0x20319, 0x20b29,
  0x55b29, 0x2131d, 0x11b1f, 0xec57, 0x21300, 0x4e300, 0x11b02, 0x12302, 0x13332, 0x4f37a,
  0x4fb62, 0x50362, 0x43b04, 0x44304, 0xec7c, 0xe344, 0xeb44, 0x3d444, 0x50b06, 0x51306,
  0x51b06, 0x52306, 0x14308, 0x14b08, 0x15308, 0x52b08, 0x15b0a, 0x1630a, 0x4c38c, 0x5338e,
  0x53b8e, 0x17b0c, 0xfb46, 0x54446, 0x18b0e, 0x1930e, 0x19b10, 0x1a310, 0x1b312, 0x1bb12,
  0x23b48, 0x24b82, 0x10484, 0x34a, 0x1034a, 0x3e44a, 0x54b4c, 0x1c34c, 0x1db14, 0x1eb16,
  0x4cb86, 0x3eb86, 0x10c88, 0x10b4e, 0x55450, 0x40c52, 0x41454, 0x41c8a, 0x20319, 0x20b1b,
  0x55b1b, 0x2131d, 0x11b1f, 0xec57, 0x56300, 0x56b00, 0x57300, 0x57b02, 0x58302, 0x58b02,
  0x59332, 0x59b32, 0x5a37a, 0x5ab62, 0x5b362, 0x5bb04, 0x2047c, 0x20344, 0x5c444, 0x5cb20,
  0x5d320, 0x5db20, 0x5e322, 0x5eb22, 0x5f322, 0x5fb7e, 0x6037e, 0x60b80, 0x61380, 0x61b24,
  0x62324, 0x62b26, 0x63326, 0x20b58, 0x55b58, 0x63c58, 0x64306, 0x64b06, 0x65306, 0x65b08,
  0x66308, 0x66b08, 0x6730a, 0x67b0a, 0x6838c, 0x68b8c, 0x6938e, 0x69b8e, 0x6a30c, 0x6ab0c,
  0x21346, 0x6b346, 0x6bc46, 0x6c310, 0x6cb10, 0x6d312, 0x6db12, 0x6e348, 0x6eb82, 0x11b4a,
  0x6f34a, 0x6fc4a, 0x7034c, 0x70b4c, 0x71314, 0x71b16, 0x72386, 0x72b86, 0x7334e, 0x73b19,
  0x74329, 0x74b1b, 0x56b1d, 0x5831f, 0x75457, 0x21300, 0x4e300, 0x11b2a, 0x1232a, 0x12b3c,
  0x1333c, 0x4eb90, 0x4f390, 0x5035a, 0x44392, 0xec94, 0xe35c, 0xeb5c, 0x3d45c, 0x14322,
  0x14b22, 0x15322, 0x52b22, 0x1637e, 0x4c380, 0x53b24, 0x17b26, 0xf358, 0xfb58, 0x3dc58,
  0x54458, 0x18b08, 0x19308, 0x1a30a, 0x1b38c, 0x1bb8c, 0x2338e, 0x23b8e, 0x24b0c, 0x10346,
  0x54b4c, 0x1c34c, 0x1db14, 0x1eb16, 0x4cb86, 0x3eb86, 0x10c88, 0x10b4e, 0x55450, 0x40c52,
  0x41454, 0x41c8a, 0x2032d, 0x20b29, 0x55b29, 0x2131b, 0x11b1f, 0xec57, 0x21300, 0x4e300,
  0x11b2a, 0x1232a, 0x1333c, 0x4f390, 0x4fb5a, 0x5035a, 0x43b92, 0x44392, 0xec94, 0xe35c,
  0xeb5c, 0x3d45c, 0x50b06, 0x51306, 0x51b06, 0x52306, 0x1430e, 0x14b0e, 0x1530e, 0x52b0e,
  0x16310, 0x4c312, 0x53b48, 0x17b82, 0xf34a, 0xfb4a, 0x3dc4a, 0x5444a, 0x18b08, 0x19308,
  0x1a30a, 0x1b38c, 0x1bb8c, 0x2338e, 0x23b8e, 0x24b0c, 0x10346, 0x54b4c, 0x1c34c, 0x1db14,
  0x1eb16, 0x4cb86, 0x3eb86, 0x10c88, 0x10b4e, 0x55450, 0x40c52, 0x41454, 0x41c8a, 0x2032d,
  0x20b1d, 0x55b1d, 0x2131b, 0x11b1f, 0xec57, 0x56300, 0x56b00, 0x57300, 0x57b2a, 0x5832a,
  0x58b2a, 0x5933c, 0x5a390, 0x5ab5a, 0x5bb92, 0x20494, 0x75494, 0x2035c, 0x7535c, 0x5c45c,
  0x5e322, 0x5eb22, 0x5f322, 0x5fb7e, 0x6037e, 0x60b80, 0x61380, 0x61b24, 0x62324, 0x62b26,
  0x63326, 0x20b58, 0x55b58, 0x63c58, 0x64306, 0x64b06, 0x65306, 0x65b0e, 0x6630e, 0x66b0e,
  0x67310, 0x67b10, 0x68312, 0x68b12, 0x69348, 0x69b48, 0x6a382, 0x6ab82, 0x2134a, 0x6b34a,
  0x6bc4a, 0x6cb0a, 0x6d38c, 0x6db8c, 0x75b8e, 0x6e38e, 0x6eb0c, 0x6f346, 0x7034c, 0x70b4c,
  0x71314, 0x71b16, 0x72386, 0x72b86, 0x7334e, 0x73b2d, 0x74329, 0x74b1d, 0x56b1b, 0x5831f,
  0x75457, 0x4e332, 0x76332, 0x1133c, 0x11b3c, 0x1233c, 0x76b3c, 0x12b96, 0x13396, 0x13b96,
  0x77396, 0x4f398, 0xec9a, 0x3d49c, 0x77c9c, 0x16322, 0x16b22, 0x78322, 0x4bb80, 0x4c380,
  0x3dc58, 0x54458, 0x1a308, 0x1ab08, 0x78b08, 0x1b38c, 0x1bb8c, 0x2338e, 0x23b8e, 0x24b0c,
  0x10346, 0x79446, 0x1c30e, 0x1cb0e, 0x79b0e, 0x1d312, 0x1db12, 0x1eb48, 0x3eb82, 0x1b4a,
  0x10b4a, 0x3f44a, 0x7a44a, 0x40314, 0x1f316, 0x7ab86, 0x1fb86, 0x7b34e, 0x7bc4e, 0x40c52,
  0x41454, 0x41c8a, 0x2039f, 0x7539f, 0x20b29, 0x55b29, 0x2131b, 0x6b31b, 0x11b1d, 0x6f31d,
  0xec57, 0x7c4a0, 0x4e4a0, 0x114a2, 0x124a2, 0x12ca4, 0x13ca4, 0x43ca6, 0xe4a8, 0x514aa,
  0x51caa, 0x14c20, 0x15420, 0x16422, 0x16c22, 0x4c47e, 0x53c80, 0x17424, 0x17c24, 0xf426,
  0xfc26, 0x18c06, 0x19406, 0x1a408, 0x1ac08, 0x1bc0a, 0x1040c, 0x1c40e, 0x1cc0e, 0x1d410,
  0x1dc10, 0x1e412, 0x1ec12, 0x1f414, 0x1fc16, 0x20c29, 0x2141b, 0x11c1d, 0x1341f, 0xe344,
  0xeb44, 0x35c, 0xb5c, 0x135c, 0x235e, 0x2b5e, 0x42b66, 0x3bac, 0x6b08, 0x7308,
  0x7b08, 0x9b0e, 0xa30e, 0xab0e, 0x3ab4c, 0x2ab4c, 0xd314, 0xdb16, 0x37b86, 0xe36b,
  0xeb6b, 0xf31b, 0xfb1b, 0x31d, 0x1031d, 0x4e344, 0x76344, 0x1135c, 0x11b5c, 0x1235c,
  0x76b5c, 0x13b5e, 0x7735e, 0x44366, 0xebac, 0x16322, 0x16b22, 0x78322, 0x1a308, 0x1ab08,
  0x78b08, 0x1c30e, 0x1cb0e, 0x79b0e, 0x3fb4c, 0x4034c, 0x1f314, 0x1fb16, 0x25b86, 0x7b386,
  0x2036b, 0x7536b, 0x20b29, 0x55b29, 0x2131b, 0x6b31b, 0x11b1d, 0x6f31d, 0x4e444, 0x76444,
  0x11c5c, 0x1245c, 0x76c5c, 0x13c5e, 0x7745e, 0x4f49c, 0x504ae, 0x43c66, 0x44466, 0xe4ac,
  0xecac, 0x51c46, 0x1444a, 0x1544a, 0x16c4e, 0x17454, 0xf48a, 0x1a408, 0x1ac08, 0x78c08,
  0x1c40e, 0x1cc0e, 0x79c0e, 0x3fc4c, 0x4044c, 0x1f414, 0x1fc16, 0x25c86, 0x7b486, 0x2046b,
  0x7546b, 0x2141b, 0x6b41b, 0x11c1d, 0x6f41d, 0x57444, 0x57c5c, 0x5845c, 0x58c5c, 0x7cc5e,
  0x5a49c, 0x7d49c, 0x5acae, 0x5b4ae, 0x5bc66, 0x7dc66, 0x204ac, 0x754ac, 0x60422, 0x7e422,
  0x65446, 0x65c4a, 0x66c4a, 0x7ec4e, 0x6a454, 0x2148a, 0x7f44c, 0x7fc4c, 0x80414, 0x80c16,
  0x4f486, 0x81486, 0x73c6b, 0x74429, 0x56c1b, 0x5841d, 0x21302, 0x4e302, 0x11b2e, 0x1232e,
  0x12b36, 0x13336, 0x4f3b0, 0x503b2, 0x43bb4, 0x443b4, 0xecb6, 0xebb8, 0x20331, 0x20b1b,
  0x55b1b, 0x21329, 0x11b1d, 0x21302, 0x4e302, 0x11b2e, 0x1232e, 0x13336, 0x4ebb0, 0x4f3b0,
  0x4fbb2, 0x503b2, 0x443b4, 0xecb6, 0xebb8, 0x1430e, 0x14b0e, 0x1530e, 0x52b0e, 0x1634c,
  0x4c314, 0x53b16, 0x17b86, 0xf34e, 0xfb4e, 0x3dc4e, 0x5444e, 0x20331, 0x21329, 0x11b1d,
  0x56302, 0x56b02, 0x57302, 0x57b2e, 0x5832e, 0x58b2e, 0x59336, 0x5a3b0, 0x5abb2, 0x5bbb4,
  0x204b6, 0x754b6, 0x203b8, 0x753b8, 0x5c4b8, 0x65b0e, 0x6630e, 0x66b0e, 0x6734c, 0x67b4c,
  0x68314, 0x68b14, 0x69316, 0x69b16, 0x6a386, 0x6ab86, 0x2134e, 0x6b34e, 0x6bc4e, 0x73b31,
  0x7431b, 0x56b29, 0x5831d, 0x4e332, 0x76332, 0x11334, 0x11b34, 0x12334, 0x76b34, 0x12b36,
  0x13336, 0x13b36, 0x77336, 0x44338, 0xecba, 0xeb70, 0x3d470, 0x77c70, 0x16308, 0x16b08,
  0x78308, 0x1730c, 0x17b0c, 0xf346, 0xfb46, 0x3dc46, 0x54446, 0x1a322, 0x1ab22, 0x78b22,
  0x1bb80, 0x23324, 0x23b24, 0x24326, 0x24b26, 0x358, 0x10358, 0x3e458, 0x79458, 0x1c30e,
  0x1cb0e, 0x79b0e, 0x1d312, 0x1db12, 0x1eb48, 0x3eb82, 0x1b4a, 0x10b4a, 0x3f44a, 0x7a44a,
  0x40314, 0x1f316, 0x7ab86, 0x1fb86, 0x7b488, 0x7b34e, 0x7bc4e, 0x40c52, 0x41454, 0x41c8a,
  0x2033b, 0x7533b, 0x20b1b, 0x55b1b, 0x21329, 0x6b329, 0x11b1d, 0x6f31d, 0xec57, 0x7c4bc,
  0x4e4bc, 0x114be, 0x124be, 0x12cc0, 0x13cc0, 0x4ecc2, 0xe4c4, 0x514aa, 0x51caa, 0x14c06,
  0x15406, 0x16408, 0x16c08, 0x4c40a, 0x5348c, 0x53c8c, 0x1748e, 0x17c8e, 0xfc0c, 0x18c20,
  0x19420, 0x1a422, 0x1ac22, 0x24424, 0x24c24, 0x426, 0x10426, 0x1c40e, 0x1cc0e, 0x1d410,
  0x1dc10, 0x1e412, 0x1ec12, 0x1f414, 0x1fc16, 0x20c1b, 0x21429, 0x11c1d, 0x1341f, 0xe33c,
  0xeb3c, 0xb34, 0x1334, 0x1b3e, 0x233e, 0x2b3e, 0x25b40, 0x3c84, 0x3bc6, 0x384c6,
  0x38cc6, 0x6b22, 0x7322, 0x7b22, 0x8b80, 0x37324, 0x22b24, 0x81b26, 0x21b26, 0x9358,
  0x43458, 0x39458, 0x9b08, 0xa308, 0xab08, 0xbb8c, 0xc38e, 0xcb8e, 0x29b0c, 0x22346,
  0x3a446, 0x2ab14, 0xd316, 0xdb86, 0x37c88, 0x37b4e, 0x3b44e, 0x3bc52, 0x3c454, 0x3cc8a,
  0xe343, 0xeb43, 0xf329, 0xfb29, 0x31b, 0x1031b, 0x3c57
]

def unpackChild (bank : List W) (tag : Nat) : Bool × St :=
  decodePacket bank cell target lanes (packetFromTailTag childOutputs childCredits childTails 7 3 tag)

abbrev next := packetMoves shape frozenInputs frozenBanks 15 10

theorem combine (frame : Bool × St) (missed : isGoalW target frame.2.ws = false)
    (all : (next (8+2) frame).all (verifyState run (8+2)) = true) :
    verifyState run 11 frame = true :=
  verifiedMoves shape frozenInputs frozenBanks 15 10 8 11 frame rfl missed all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment0 :
    ((tickets.drop 0).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 0 [(0,0,0,[]), (0,0,36,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,36,41,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,77,27,[2,2,2,2,2,2,2,2,2,2,2,2,2,1]),
    (0,104,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,135,34,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,169,0,[]), (0,169,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment1 :
    ((tickets.drop 8).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 8 [(0,169,17,[2,2,2,2,2,2,2,2,1]), (0,186,35,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,221,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,246,33,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]),
    (0,279,0,[]), (0,279,0,[]), (0,279,0,[]), (0,279,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment2 :
    ((tickets.drop 16).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 16 [(0,279,0,[]), (0,279,43,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,322,46,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,368,0,[]),
    (0,368,42,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,410,41,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,451,15,[2,2,2,2,2,2,2,1]), (0,466,24,[2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment3 :
    ((tickets.drop 24).take 14).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 24 [(0,490,20,[2,2,2,2,2,2,2,2,2,2]), (0,510,30,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,540,39,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,579,20,[2,2,2,2,2,2,2,2,2,2]),
    (0,599,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,624,28,[2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (0,652,39,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (0,691,44,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment4 :
    ((tickets.drop 38).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 38 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (0,735,41,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (0,776,0,[]), (0,776,58,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment5 :
    ((tickets.drop 62).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 62 [(0,834,60,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,894,71,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,965,53,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1018,57,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]),
    (0,1075,66,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,1141,60,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,1201,38,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,1239,26,[2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment6 :
    ((tickets.drop 70).take 7).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 70 [(0,1265,33,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1298,37,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1335,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1366,17,[2,2,2,2,2,2,2,2,1]),
    (0,1383,27,[2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1410,33,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1443,66,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

def parent77 := recoverFrame tickets decode 77
def children77 := next (8+2) parent77

def middle77_16 := children77.getD 16 (false, ⟨0, 0, []⟩)
def leaves77_16 := next (7+2) middle77_16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower77_16 : leaves77_16.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves77_16 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked77_16 :
    ((children77.drop 16).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle77_16 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 15 10 7 (8+2)
      middle77_16 rfl (by decide +kernel) lower77_16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked77 : children77.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children77 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked77_16
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split77 : ((tickets.drop 77).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent77 (by decide +kernel) childrenChecked77)

def parent78 := recoverFrame tickets decode 78
def children78 := next (8+2) parent78

def middle78_15 := children78.getD 15 (false, ⟨0, 0, []⟩)
def leaves78_15 := next (7+2) middle78_15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower78_15 : leaves78_15.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves78_15 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked78_15 :
    ((children78.drop 15).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle78_15 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 15 10 7 (8+2)
      middle78_15 rfl (by decide +kernel) lower78_15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked78 : children78.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children78 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked78_15
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split78 : ((tickets.drop 78).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent78 (by decide +kernel) childrenChecked78)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment7 :
    ((tickets.drop 79).take 4).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 79 [(0,1509,40,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (1,0,0,[]), (1,0,0,[]), (0,1549,48,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

def parent83 := recoverFrame tickets decode 83
def children83 := next (8+2) parent83

def middle83_17 := children83.getD 17 (false, ⟨0, 0, []⟩)
def leaves83_17 := next (7+2) middle83_17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower83_17 : leaves83_17.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves83_17 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked83_17 :
    ((children83.drop 17).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle83_17 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 15 10 7 (8+2)
      middle83_17 rfl (by decide +kernel) lower83_17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked83 : children83.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children83 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked83_17
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split83 : ((tickets.drop 83).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent83 (by decide +kernel) childrenChecked83)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment8 :
    ((tickets.drop 84).take 6).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 84 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [8,8,8,14,24,8,7,1,1,4,1,6]
  repeat' refine And.intro ?_ ?_
  · exact segment0
  · exact segment1
  · exact segment2
  · exact segment3
  · exact segment4
  · exact segment5
  · exact segment6
  · exact split77
  · exact split78
  · exact segment7
  · exact split83
  · exact segment8
  · change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end FirstOmitOne

namespace R5Support7df00001f
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x1f, 0x1f000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008, 0x410000010]
def frozenBanks : List (Nat × List Nat) := [
  (0x3cf00000f, [0xf, 0xf000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008])
]
def outputs := [
  0x1f00001f, 0x1, 0x4100001f, 0x2, 0x8200001f, 0x4, 0x10400001f, 0x8, 0x20800001f, 0x1000000,
  0x5f000001, 0x2000000, 0x9f000002, 0x4000000, 0x11f000004, 0x8000000, 0x21f000008, 0xc3000003, 0x145000005, 0x249000009,
  0x186000006, 0x28a00000a, 0x30c00000c, 0x7df000000, 0x7c000001f, 0x79e00001e, 0x75d00001d, 0x6db00001b, 0x5d7000017
]
def credits := [0x20]
def tickets := [
  0x32a1880, 0x32a1900, 0x32a19080, 0x32a11882, 0x32a1184, 0x32a11884, 0x3299086, 0x32992086, 0x32992088, 0x3219288a,
  0x321908c, 0x3219288c, 0x2a19308e, 0x2a19090, 0x2a193090, 0x32a09912, 0x32a09914, 0x3298a116, 0x3298918, 0x3298a118,
  0x3218a91a, 0x32189c, 0x321891c, 0x3218a9c, 0x3218a91c, 0x2a18b11e, 0x2a18b120, 0x32909a2, 0x3290a22, 0x3290a1a2,
  0x32109a4, 0x3210aa4, 0x3210a9a4, 0x2a109a6, 0x2a10b26, 0x2a10b1a6, 0x3190a28, 0x3190aa8, 0x3190aa28, 0x2990a2a,
  0x2990b2a, 0x2990b22a, 0x2190aac, 0x2190b2c, 0x2190b2ac, 0x32a192f, 0x32a190af, 0x32a18b1, 0x32a18931, 0x32a10b3,
  0x32a109b3, 0x32990b5, 0x32990a35, 0x32190b7, 0x32190ab7, 0x2a190b9, 0x2a190b39
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 5 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 7 8
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 7 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 6 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 8) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [6,6,6,6,6,6,6,6,6,3]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end R5Support7df00001f

namespace R5Support6db6c001b
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x1b, 0x6c0000, 0x1b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0x6c001b, 0x1b00001b, 0x1, 0x4104001b, 0x2, 0x8208001b, 0x8, 0x20820001b, 0x1b6c0000, 0x40000,
  0x416c0001, 0x80000, 0x826c0002, 0x200000, 0x2086c0008, 0x1000000, 0x5b040001, 0x2000000, 0x9b080002, 0x8000000,
  0x21b200008, 0xc30c0003, 0x249240009, 0x28a28000a, 0x6db6c0000, 0x6db00001b, 0x6c06c001b, 0x69a68001a, 0x659640019, 0x4d34c0013,
  0x10, 0x41040001b, 0x400000, 0x4106c0010, 0x10000000, 0x41b400010, 0x451440011, 0x492480012, 0x2cb2c000b, 0x618600018
]
def credits := [0x0]
def tickets := [
  0x6543100, 0x6543200, 0x65432100, 0x6542102, 0x6542302, 0x65423102, 0x65324104, 0x6532406, 0x65324106, 0x6432108,
  0x64325108, 0x6432510a, 0x5432610c, 0x543210e, 0x5432610e, 0x6541210, 0x6541310, 0x65413210, 0x6531412, 0x65314212,
  0x6531214, 0x65314214, 0x64315216, 0x643118, 0x6431218, 0x6431518, 0x64315218, 0x5431621a, 0x543161c, 0x5431621c,
  0x6521431e, 0x65214320, 0x64215322, 0x6421324, 0x64215324, 0x54216326, 0x54216328, 0x632142a, 0x632152a, 0x6321542a,
  0x532142c, 0x532162c, 0x5321642c, 0x432152e, 0x432162e, 0x4321652e, 0x6543231, 0x65432131, 0x6543133, 0x65431233,
  0x6542135, 0x65421335, 0x6532137, 0x65321437, 0x6432139, 0x64321539, 0x543213b, 0x5432163b, 0x7543100, 0x7543200,
  0x75432100, 0x7542102, 0x7542302, 0x75423102, 0x75324104, 0x7532406, 0x75324106, 0x74325108, 0x7432510a, 0x5432713c,
  0x54323e, 0x543213e, 0x543273e, 0x5432713e, 0x7541210, 0x7541310, 0x75413210, 0x7531412, 0x75314212, 0x75314214,
  0x74315216, 0x7431518, 0x74315218, 0x54317240, 0x5431742, 0x54317242, 0x7521431e, 0x7521320, 0x75214320, 0x74215322,
  0x74215324, 0x54217344, 0x54217346, 0x732142a, 0x732152a, 0x7321542a, 0x5321448, 0x5321748, 0x53217448, 0x432154a,
  0x432174a, 0x4321754a, 0x7543231, 0x75432131, 0x7543133, 0x75431233, 0x7542135, 0x75421335, 0x7532137, 0x75321437,
  0x7432139, 0x74321539, 0x543214d, 0x5432174d, 0x7643100, 0x7643200, 0x76432100, 0x7642102, 0x7642302, 0x76423102,
  0x76324104, 0x763206, 0x7632106, 0x7632406, 0x76324106, 0x7432610c, 0x7432610e, 0x643213c, 0x6432713c, 0x643273e,
  0x6432713e, 0x7641210, 0x7641310, 0x76413210, 0x7631412, 0x76314212, 0x7631214, 0x76314214, 0x7431621a, 0x743161c,
  0x7431621c, 0x64317240, 0x643142, 0x6431242, 0x6431742, 0x64317242, 0x7621431e, 0x76214320, 0x74216326, 0x74216328,
  0x64217344, 0x6421346, 0x64217346, 0x732142c, 0x732162c, 0x7321642c, 0x6321448, 0x6321748, 0x63217448, 0x432164e,
  0x432174e, 0x4321764e, 0x7643231, 0x76432131, 0x7643133, 0x76431233, 0x7642135, 0x76421335, 0x7632137, 0x76321437,
  0x743213b, 0x7432163b, 0x643214d, 0x6432174d, 0x7653100, 0x7653200, 0x76532100, 0x7652102, 0x7652302, 0x76523102,
  0x76325108, 0x763210a, 0x7632510a, 0x7532610c, 0x7532610e, 0x6532713c, 0x653273e, 0x6532713e, 0x7651210, 0x7651310,
  0x76513210, 0x76315216, 0x763118, 0x7631218, 0x7631518, 0x76315218, 0x7531621a, 0x753161c, 0x7531621c, 0x65317240,
  0x653142, 0x6531242, 0x6531742, 0x65317242, 0x76215322, 0x76215324, 0x75216326, 0x7521328, 0x75216328, 0x65217344,
  0x65217346, 0x732152e, 0x732162e, 0x7321652e, 0x632154a, 0x632174a, 0x6321754a, 0x532164e, 0x532174e, 0x5321764e,
  0x7653231, 0x76532131, 0x7653133, 0x76531233, 0x7652135, 0x76521335, 0x7632139, 0x76321539, 0x753213b, 0x7532163b,
  0x653214d, 0x6532174d, 0x76543100, 0x76543200, 0x76542102, 0x76542302, 0x765423102, 0x76532104, 0x7653206, 0x76532106,
  0x76532406, 0x76432108, 0x7643210a, 0x7543210c, 0x7543210e, 0x6543213c, 0x654323e, 0x6543213e, 0x6543273e, 0x76541210,
  0x76541310, 0x7653112, 0x76531212, 0x76531412, 0x76531214, 0x76431216, 0x7643118, 0x76431218, 0x76431518, 0x7543121a,
  0x754311c, 0x7543121c, 0x7543161c, 0x65431240, 0x6543142, 0x65431242, 0x65431742, 0x7652131e, 0x76521320, 0x76421322,
  0x76421324, 0x75421326, 0x75421328, 0x65421344, 0x65421346, 0x7632142a, 0x7632152a, 0x7532142c, 0x7532162c, 0x65321448,
  0x65321748, 0x7432152e, 0x7432162e, 0x6432154a, 0x6432174a, 0x5432164e, 0x5432174e, 0x76543231, 0x76543133, 0x76542135,
  0x76532137, 0x76432139, 0x7543213b, 0x6543214d
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 9 7
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 9 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 6 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 8) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end R5Support6db6c001b

namespace R5Supporte79e40039
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x39, 0xe40000, 0x39000000, 0x41040001, 0x208200008, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0xe40039, 0x39000039, 0x1, 0x41040039, 0x8, 0x10, 0x410400039, 0x41e40001, 0x1000000, 0x79040001,
  0x10000000, 0x439400010, 0x249240009, 0x451440011, 0xe79000039, 0xe40e40039, 0xc71c40031, 0xa69a40029, 0x20, 0x820800039,
  0x20000000, 0x839800020, 0x861840021, 0x659640019, 0x39e40000, 0x40000, 0x400000, 0x410e40010, 0x800000, 0x820e40020,
  0xc30c00030, 0xe79e40000, 0xe38e00038
]
def credits := [0x0]
def tickets := [
  0x6543100, 0x6543200, 0x65432100, 0x6542102, 0x6542302, 0x65423102, 0x65324104, 0x6532406, 0x65324106, 0x64325108,
  0x5432610a, 0x54320c, 0x543210c, 0x543260c, 0x5432610c, 0x653120e, 0x6531420e, 0x65214310, 0x65214312, 0x54216314,
  0x5421316, 0x54216316, 0x6321418, 0x6321518, 0x63215418, 0x532141a, 0x532161a, 0x5321641a, 0x654311d, 0x6543121d,
  0x654211f, 0x6542131f, 0x6432121, 0x64321521, 0x5432123, 0x54321623, 0x7543100, 0x7543200, 0x75432100, 0x7542102,
  0x7542302, 0x75423102, 0x75324104, 0x7532406, 0x75324106, 0x74325108, 0x54327124, 0x5432126, 0x54327126, 0x753120e,
  0x7531420e, 0x75214310, 0x75214312, 0x54217328, 0x54212a, 0x542132a, 0x542172a, 0x5421732a, 0x7321418, 0x7321518,
  0x73215418, 0x532142c, 0x532172c, 0x5321742c, 0x754311d, 0x7543121d, 0x754211f, 0x7542131f, 0x7432121, 0x74321521,
  0x543212f, 0x5432172f, 0x7643100, 0x7643200, 0x76432100, 0x7642102, 0x7642302, 0x76423102, 0x76324104, 0x7632406,
  0x76324106, 0x7432610a, 0x74320c, 0x743210c, 0x743260c, 0x7432610c, 0x64327124, 0x6432126, 0x64327126, 0x7641230,
  0x7641330, 0x76413230, 0x76314232, 0x7631420e, 0x74316234, 0x7431636, 0x74316236, 0x64317238, 0x6431723a, 0x76214310,
  0x7621312, 0x76214312, 0x74216314, 0x74216316, 0x64217328, 0x642172a, 0x6421732a, 0x732141a, 0x732161a, 0x7321641a,
  0x632142c, 0x632172c, 0x6321742c, 0x432163c, 0x432173c, 0x4321763c, 0x764323f, 0x7643213f, 0x764311d, 0x7643121d,
  0x764211f, 0x7642131f, 0x7632141, 0x76321441, 0x7432123, 0x74321623, 0x643212f, 0x6432172f, 0x76543100, 0x76543200,
  0x76542102, 0x76542302, 0x765423102, 0x76532104, 0x7653206, 0x76532106, 0x76532406, 0x76432108, 0x7543210a, 0x754320c,
  0x7543210c, 0x7543260c, 0x65432124, 0x65432126, 0x7653120e, 0x76521310, 0x76521312, 0x765214312, 0x75421314, 0x754216314,
  0x75421316, 0x754216316, 0x65421328, 0x654212a, 0x6542132a, 0x6542172a, 0x65421732a, 0x76321418, 0x76321518, 0x7532141a,
  0x7532161a, 0x6532142c, 0x6532172c, 0x5432163c, 0x5432173c, 0x7654311d, 0x7654211f, 0x76542131f, 0x76432121, 0x75432123,
  0x6543212f
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 9 7
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 9 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 6 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 8) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end R5Supporte79e40039

namespace R5Supportebae8003a
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x3a, 0xe80000, 0x3a000000, 0x82080002, 0x208200008, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0xe8003a, 0x3a00003a, 0x2, 0x8208003a, 0x8, 0x20820003a, 0x10, 0x41040003a, 0x3ae80000, 0x80000,
  0x82e80002, 0x200000, 0x208e80008, 0x400000, 0x410e80010, 0x2000000, 0xba080002, 0x8000000, 0x23a200008, 0x10000000,
  0x43a400010, 0x28a28000a, 0x492480012, 0x618600018, 0xebae80000, 0xeba00003a, 0xe80e8003a, 0xe38e00038, 0xcb2c80032, 0xaaaa8002a,
  0x20, 0x82080003a, 0x800000, 0x820e80020, 0x20000000, 0x83a800020, 0x8a2880022, 0xa28a00028, 0x69a68001a, 0xc30c00030
]
def credits := [0x0]
def tickets := [
  0x6543100, 0x6543200, 0x65432100, 0x6542102, 0x6542302, 0x65423102, 0x65324104, 0x65324106, 0x64325108, 0x643210a,
  0x6432510a, 0x5432610c, 0x54320e, 0x543210e, 0x543260e, 0x5432610e, 0x6541210, 0x6541310, 0x65413210, 0x65314212,
  0x653114, 0x6531214, 0x6531414, 0x65314214, 0x64315216, 0x6431518, 0x64315218, 0x5431621a, 0x54311c, 0x543121c,
  0x543161c, 0x5431621c, 0x6521431e, 0x6521320, 0x65214320, 0x64215322, 0x64215324, 0x54216326, 0x5421328, 0x54216328,
  0x632142a, 0x632152a, 0x6321542a, 0x532142c, 0x532162c, 0x5321642c, 0x432152e, 0x432162e, 0x4321652e, 0x6543231,
  0x65432131, 0x6543133, 0x65431233, 0x6542135, 0x65421335, 0x6532137, 0x65321437, 0x6432139, 0x64321539, 0x543213b,
  0x5432163b, 0x7543100, 0x7543200, 0x75432100, 0x7542102, 0x7542302, 0x75423102, 0x7532104, 0x75324104, 0x75324106,
  0x74325108, 0x743210a, 0x7432510a, 0x5432713c, 0x543213e, 0x5432713e, 0x7541210, 0x7541310, 0x75413210, 0x75314212,
  0x753114, 0x7531214, 0x7531414, 0x75314214, 0x74315216, 0x7431518, 0x74315218, 0x5431740, 0x54317240, 0x5431242,
  0x54317242, 0x7521431e, 0x7521320, 0x75214320, 0x74215322, 0x74215324, 0x54217344, 0x542146, 0x5421346, 0x5421746,
  0x54217346, 0x732142a, 0x732152a, 0x7321542a, 0x5321448, 0x5321748, 0x53217448, 0x432154a, 0x432174a, 0x4321754a,
  0x7543231, 0x75432131, 0x7543133, 0x75431233, 0x7542135, 0x75421335, 0x7532137, 0x75321437, 0x7432139, 0x74321539,
  0x543214d, 0x5432174d, 0x7643100, 0x7643200, 0x76432100, 0x7642102, 0x7642302, 0x76423102, 0x76324104, 0x76324106,
  0x7432610c, 0x74320e, 0x743210e, 0x743260e, 0x7432610e, 0x6432713c, 0x643213e, 0x6432713e, 0x7641210, 0x7641310,
  0x76413210, 0x76314212, 0x7631414, 0x76314214, 0x7431621a, 0x743161c, 0x7431621c, 0x6431740, 0x64317240, 0x64317242,
  0x7621431e, 0x76214320, 0x74216326, 0x74216328, 0x64217344, 0x6421746, 0x64217346, 0x732142c, 0x732162c, 0x7321642c,
  0x6321448, 0x6321748, 0x63217448, 0x432164e, 0x432174e, 0x4321764e, 0x7643231, 0x76432131, 0x7643133, 0x76431233,
  0x7642135, 0x76421335, 0x7632137, 0x76321437, 0x743213b, 0x7432163b, 0x643214d, 0x6432174d, 0x7653100, 0x7653200,
  0x76532100, 0x7652102, 0x7652302, 0x76523102, 0x76325108, 0x7632510a, 0x753210c, 0x7532610c, 0x753260e, 0x7532610e,
  0x6532713c, 0x6532713e, 0x7651210, 0x7651310, 0x76513210, 0x76315216, 0x7631518, 0x76315218, 0x7531621a, 0x75311c,
  0x753121c, 0x753161c, 0x7531621c, 0x6531740, 0x65317240, 0x6531242, 0x65317242, 0x76215322, 0x76215324, 0x75216326,
  0x7521328, 0x75216328, 0x65217344, 0x652146, 0x6521346, 0x6521746, 0x65217346, 0x732152e, 0x732162e, 0x7321652e,
  0x632154a, 0x632174a, 0x6321754a, 0x532164e, 0x532174e, 0x5321764e, 0x7653231, 0x76532131, 0x7653133, 0x76531233,
  0x7652135, 0x76521335, 0x7632139, 0x76321539, 0x753213b, 0x7532163b, 0x653214d, 0x6532174d, 0x76543100, 0x76543200,
  0x76542102, 0x76542302, 0x765423102, 0x76532104, 0x76532106, 0x76432108, 0x7643210a, 0x7543210c, 0x754320e, 0x7543210e,
  0x7543260e, 0x6543213c, 0x6543213e, 0x76541210, 0x76541310, 0x76531212, 0x7653114, 0x76531214, 0x76531414, 0x76431216,
  0x7643118, 0x76431218, 0x76431518, 0x7543121a, 0x754311c, 0x7543121c, 0x7543161c, 0x6543140, 0x65431240, 0x65431740,
  0x65431242, 0x7652131e, 0x76521320, 0x76421322, 0x76421324, 0x75421326, 0x75421328, 0x65421344, 0x6542146, 0x65421346,
  0x65421746, 0x7632142a, 0x7632152a, 0x7532142c, 0x7532162c, 0x65321448, 0x65321748, 0x7432152e, 0x7432162e, 0x6432154a,
  0x6432174a, 0x5432164e, 0x5432174e, 0x76543231, 0x76543133, 0x76542135, 0x76532137, 0x76432139, 0x7543213b, 0x6543214d
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 9 7
def checkTicket (tag : Nat) : Bool := !run 8 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 8 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 9 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 6 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 8) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end R5Supportebae8003a

namespace R5Supportdf7dc0037
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x37, 0xdc0000, 0x37000000, 0x41040001, 0x82080002, 0x104100004, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [

]
def outputs := [
  0xdc0037, 0x37000037, 0x1, 0x41040037, 0x2, 0x82080037, 0x4, 0x104100037, 0x10, 0x410400037,
  0x37dc0000, 0x40000, 0x41dc0001, 0x80000, 0x82dc0002, 0x100000, 0x104dc0004, 0x400000, 0x410dc0010, 0x1000000,
  0x77040001, 0x2000000, 0xb7080002, 0x4000000, 0x137100004, 0x10000000, 0x437400010, 0xc30c0003, 0x145140005, 0x451440011,
  0x186180006, 0x492480012, 0x514500014, 0xdf7dc0000, 0xdf7000037, 0xdc0dc0037, 0xdb6d80036, 0xd75d40035, 0xcf3cc0033, 0x9e79c0027,
  0x20, 0x820800037, 0x800000, 0x820dc0020, 0x20000000, 0x837800020, 0x861840021, 0x8a2880022, 0x924900024, 0x5d75c0017,
  0xc30c00030
]
def credits := [0x0]
def tickets := [
  0x76543100, 0x76543200, 0x765432100, 0x76542102, 0x76542302, 0x765423102, 0x765324104, 0x76532406, 0x765324106, 0x764325108,
  0x76432510a, 0x75432610c, 0x7543210e, 0x75432610e, 0x654327110, 0x6543212, 0x65432112, 0x65432712, 0x654327112, 0x76541214,
  0x76541314, 0x765413214, 0x765314216, 0x76531218, 0x765314218, 0x76431521a, 0x764311c, 0x7643121c, 0x7643151c, 0x76431521c,
  0x7543121e, 0x75431621e, 0x75431620, 0x754316220, 0x654317222, 0x6543124, 0x65431224, 0x65431724, 0x654317224, 0x765214326,
  0x765214328, 0x76421532a, 0x7642132c, 0x76421532c, 0x75421632e, 0x7542130, 0x75421330, 0x75421630, 0x754216330, 0x654217332,
  0x65421334, 0x654217334, 0x76321436, 0x76321536, 0x763215436, 0x75321438, 0x75321638, 0x753216438, 0x6532143a, 0x6532173a,
  0x65321743a, 0x7432153c, 0x7432163c, 0x74321653c, 0x6432153e, 0x6432173e, 0x64321753e, 0x54321640, 0x54321740, 0x543217640,
  0x76543243, 0x765432143, 0x76543145, 0x765431245, 0x76542147, 0x765421347, 0x76532149, 0x765321449, 0x7643214b, 0x76432154b,
  0x7543214d, 0x75432164d, 0x6543214f, 0x65432174f, 0x86543100, 0x86543200, 0x865432100, 0x86542102, 0x86542302, 0x865423102,
  0x865324104, 0x86532406, 0x865324106, 0x86432108, 0x864325108, 0x86432510a, 0x85432610c, 0x8543210e, 0x85432610e, 0x654328150,
  0x65432152, 0x654328152, 0x86541214, 0x86541314, 0x865413214, 0x865314216, 0x86531218, 0x865314218, 0x86431521a, 0x864311c,
  0x8643121c, 0x8643151c, 0x86431521c, 0x85431621e, 0x85431620, 0x854316220, 0x654318254, 0x65431256, 0x654318256, 0x865214326,
  0x865214328, 0x86421532a, 0x8642132c, 0x86421532c, 0x85421632e, 0x8542130, 0x85421330, 0x85421630, 0x854216330, 0x654218358,
  0x654215a, 0x6542135a, 0x6542185a, 0x65421835a, 0x86321436, 0x86321536, 0x863215436, 0x85321438, 0x85321638, 0x853216438,
  0x6532145c, 0x6532185c, 0x65321845c, 0x8432153c, 0x8432163c, 0x84321653c, 0x6432155e, 0x6432185e, 0x64321855e, 0x54321660,
  0x54321860, 0x543218660, 0x86543243, 0x865432143, 0x86543145, 0x865431245, 0x86542147, 0x865421347, 0x86532149, 0x865321449,
  0x8643214b, 0x86432154b, 0x8543214d, 0x85432164d, 0x65432163, 0x654321863, 0x87543100, 0x87543200, 0x875432100, 0x87542102,
  0x87542302, 0x875423102, 0x875324104, 0x87532406, 0x875324106, 0x874325108, 0x87432510a, 0x854327110, 0x8543212, 0x85432112,
  0x85432712, 0x854327112, 0x754328150, 0x75432152, 0x754328152, 0x87541214, 0x87541314, 0x875413214, 0x875314216, 0x875314218,
  0x87431521a, 0x8743151c, 0x87431521c, 0x854317222, 0x85431724, 0x854317224, 0x75431254, 0x754318254, 0x754318256, 0x875214326,
  0x875214328, 0x87421532a, 0x8742132c, 0x87421532c, 0x854217332, 0x85421334, 0x854217334, 0x754218358, 0x754215a, 0x7542135a,
  0x7542185a, 0x75421835a, 0x87321436, 0x87321536, 0x873215436, 0x8532143a, 0x8532173a, 0x85321743a, 0x7532145c, 0x7532185c,
  0x75321845c, 0x8432153e, 0x8432173e, 0x84321753e, 0x7432155e, 0x7432185e, 0x74321855e, 0x54321764, 0x54321864, 0x543218764,
  0x87543243, 0x875432143, 0x87543145, 0x875431245, 0x87542147, 0x875421347, 0x87532149, 0x875321449, 0x8743214b, 0x87432154b,
  0x8543214f, 0x85432174f, 0x75432163, 0x754321863, 0x87643100, 0x87643200, 0x876432100, 0x87642102, 0x87642302, 0x876423102,
  0x876324104, 0x8763206, 0x87632106, 0x87632406, 0x876324106, 0x87432610c, 0x87432610e, 0x86432110, 0x864327110, 0x86432712,
  0x864327112, 0x764328150, 0x764328152, 0x87641214, 0x87641314, 0x876413214, 0x876314216, 0x87631218, 0x876314218, 0x87431621e,
  0x87431620, 0x874316220, 0x864317222, 0x8643124, 0x86431224, 0x86431724, 0x864317224, 0x764318254, 0x76431256, 0x764318256,
  0x876214326, 0x876214328, 0x87421632e, 0x8742130, 0x87421330, 0x87421630, 0x874216330, 0x864217332, 0x86421334, 0x864217334,
  0x764218358, 0x764215a, 0x7642135a, 0x7642185a, 0x76421835a, 0x87321438, 0x87321638, 0x873216438, 0x8632143a, 0x8632173a,
  0x86321743a, 0x7632145c, 0x7632185c, 0x76321845c, 0x84321640, 0x84321740, 0x843217640, 0x74321660, 0x74321860, 0x743218660,
  0x64321764, 0x64321864, 0x643218764, 0x87643243, 0x876432143, 0x87643145, 0x876431245, 0x87642147, 0x876421347, 0x87632149,
  0x876321449, 0x8743214d, 0x87432164d, 0x8643214f, 0x86432174f, 0x76432163, 0x764321863, 0x87653100, 0x87653200, 0x876532100,
  0x87652102, 0x87652302, 0x876523102, 0x876325108, 0x8763210a, 0x87632510a, 0x87532610c, 0x87532610e, 0x865327110, 0x86532712,
  0x865327112, 0x765328150, 0x765328152, 0x87651214, 0x87651314, 0x876513214, 0x87631521a, 0x876311c, 0x8763121c, 0x8763151c,
  0x87631521c, 0x87531621e, 0x87531620, 0x875316220, 0x865317222, 0x8653124, 0x86531224, 0x86531724, 0x865317224, 0x765318254,
  0x76531256, 0x765318256, 0x87621532a, 0x87621532c, 0x87521632e, 0x87521630, 0x875216330, 0x865217332, 0x865217334, 0x765218358,
  0x7652185a, 0x76521835a, 0x8732153c, 0x8732163c, 0x87321653c, 0x8632153e, 0x8632173e, 0x86321753e, 0x7632155e, 0x7632185e,
  0x76321855e, 0x85321640, 0x85321740, 0x853217640, 0x75321660, 0x75321860, 0x753218660, 0x65321764, 0x65321864, 0x653218764,
  0x87653243, 0x876532143, 0x87653145, 0x876531245, 0x87652147, 0x876521347, 0x8763214b, 0x87632154b, 0x8753214d, 0x87532164d,
  0x8653214f, 0x86532174f, 0x76532163, 0x765321863, 0x876543100, 0x876543200, 0x876542102, 0x876542302, 0x8765423102, 0x876532104,
  0x87653206, 0x876532106, 0x876532406, 0x876432108, 0x87643210a, 0x87543210c, 0x87543210e, 0x865432110, 0x86543212, 0x865432112,
  0x865432712, 0x765432150, 0x765432152, 0x876541214, 0x876541314, 0x876531216, 0x876531218, 0x87643121a, 0x8764311c, 0x87643121c,
  0x87643151c, 0x87543121e, 0x87543120, 0x875431220, 0x875431620, 0x865431222, 0x86543124, 0x865431224, 0x865431724, 0x765431254,
  0x765431256, 0x876521326, 0x876521328, 0x87642132a, 0x87642132c, 0x87542132e, 0x87542130, 0x875421330, 0x875421630, 0x865421332,
  0x865421334, 0x765421358, 0x7654215a, 0x76542135a, 0x76542185a, 0x876321436, 0x876321536, 0x875321438, 0x875321638, 0x86532143a,
  0x86532173a, 0x76532145c, 0x76532185c, 0x87432153c, 0x87432163c, 0x86432153e, 0x86432173e, 0x76432155e, 0x76432185e, 0x854321640,
  0x854321740, 0x754321660, 0x754321860, 0x654321764, 0x654321864, 0x876543243, 0x876543145, 0x876542147, 0x876532149, 0x87643214b,
  0x87543214d, 0x86543214f, 0x765432163
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 6 1 t)
abbrev run := packetEval shape frozenInputs frozenBanks 10 10
def checkTicket (tag : Nat) : Bool := !run 9 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 9 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 10 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 9 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 7 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 9) shape.frontier packetsCover tagCorrect verified)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,
    4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,
    1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,
    4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end R5Supportdf7dc0037

namespace SecondOmitOne
open PEqualNP.Outside.V_meta_125030__k15_aux

def frozenInputs : List Nat := [0x3f, 0xfc0000, 0x3f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [
  (0xefbec003b, [0x3b, 0xec0000, 0x3b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010, 0x820800020]),
  (0xdf7dc0037, [0x37, 0xdc0000, 0x37000000, 0x41040001, 0x82080002, 0x104100004, 0x410400010, 0x820800020]),
  (0xbefbc002f, [0x2f, 0xbc0000, 0x2f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x820800020]),
  (0x7df7c001f, [0x1f, 0x7c0000, 0x1f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x410400010]),
  (0xebae8003a, [0x3a, 0xe80000, 0x3a000000, 0x82080002, 0x208200008, 0x410400010, 0x820800020]),
  (0xe79e40039, [0x39, 0xe40000, 0x39000000, 0x41040001, 0x208200008, 0x410400010, 0x820800020]),
  (0xaebac002b, [0x2b, 0xac0000, 0x2b000000, 0x41040001, 0x82080002, 0x208200008, 0x820800020]),
  (0x6db6c001b, [0x1b, 0x6c0000, 0x1b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010]),
  (0x3cf3c000f, [0xf, 0x3c0000, 0xf000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008]),
  (0xefb00003b, [0x3b, 0x3b000000, 0x41000001, 0x82000002, 0x208000008, 0x410000010, 0x820000020]),
  (0x7df00001f, [0x1f, 0x1f000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008, 0x410000010]),
  (0xaeb00002b, [0x2b, 0x2b000000, 0x41000001, 0x82000002, 0x208000008, 0x820000020]),
  (0x3cf00000f, [0xf, 0xf000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008]),
  (0xaeba40029, [0x29, 0xa40000, 0x2b000000, 0x41040001, 0x82000000, 0x208200008, 0x820800020]),
  (0x8eba4002b, [0x2b, 0xa40000, 0x2b000000, 0x41040001, 0x82000002, 0x8200008, 0x820800020])
]
def outputs := [
  0xfc003f, 0x3f00003f, 0x10410003f, 0x20820003f, 0x41040003f, 0x3ffc0000, 0x82fc0002, 0x410fc0010, 0xbf080002, 0x13f100004,
  0x43f400010, 0xffffc0000, 0xfc0fc003f, 0x82080003f, 0x83f800020, 0x104fc0004, 0x7f040001, 0x4104003f, 0x8208003f, 0x208fc0008,
  0xc30c0003, 0x249240009, 0x451440011, 0x861840021, 0x28a28000a, 0x492480012, 0x8a2880022, 0xfbef8003e, 0xf7df4003d, 0x23f200008
]
def credits := [(Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820)]
def tickets := [
  0x21d950c400, 0x21d9508402, 0x21d9508c02, 0x21d9508c402, 0x21d50c8404, 0x21950c8406, 0x1d950c808, 0x1d950c8408, 0x21d9504c0a, 0x21d90c40c,
  0x1d950c40e, 0x21d9084c10, 0x21d508412, 0x21d5084c12, 0x1d95084c14, 0x21d950c817, 0x21d950c8417, 0x21d9508419, 0x21d95084c19, 0x25d950c440,
  0x25d9508442, 0x25d9508c42, 0x25d9508c442, 0x25d50c8444, 0x25950c8446, 0x1d950c845a, 0x25d9504c4a, 0x25d90c44c, 0x25d9084c50, 0x25d508452,
  0x25d5084c52, 0x1d950845c, 0x1d95084c5c, 0x25d950c857, 0x25d950c8457, 0x25d9508459, 0x25d95084c59, 0x261950c480, 0x2619508482, 0x2619508c82,
  0x2619508c482, 0x26150c8484, 0x25950c888, 0x25950c8488, 0x21950c849a, 0x2619504c8a, 0x26150c49e, 0x2619484ca0, 0x261950c897, 0x261950c8497,
  0x2619508499, 0x26195084c99, 0x261d50c4c0, 0x261d5084c2, 0x261d508cc2, 0x261d508c4c2, 0x261d4c9122, 0x261d4c90522, 0x261d0c94564, 0x26150c84c6,
  0x25d50c8c8, 0x25d50c84c8, 0x21d50c84da, 0x261d504cca, 0x261d0c554c, 0x26150c4e6, 0x261d4850d20, 0x261d084cd0, 0x261d0854d50, 0x25d5084cd4,
  0x21d5084dc, 0x21d5084cdc, 0x261cc85128, 0x261cc85568, 0x261cc8551a8, 0x2614c8512a, 0x25d4c8512c, 0x21d4c8512e, 0x2610c85570, 0x25d0c85572,
  0x21d0c85574, 0x261d50c8d7, 0x261d50c84d7, 0x261d5084d9, 0x261d5084cd9, 0x261d4c8537, 0x261d0c8579, 0x261d90c5c0, 0x261d9085c2, 0x261d908dc2,
  0x261d908c5c2, 0x261d8c9e2, 0x261d8c85e2, 0x261d904dca, 0x25d90c5ce, 0x261d085d2, 0x261d084dd2, 0x25d9084dd4, 0x21d9085dc, 0x21d9084ddc,
  0x261d90c9d7, 0x261d90c85d7, 0x261d9085d9, 0x261d9084dd9, 0x261d94c600, 0x261d948602, 0x261d948e02, 0x261d948c602, 0x261d8c8624, 0x261d944e0a,
  0x261d8c60c, 0x25d94c60e, 0x2619484e3a, 0x261d94ca17, 0x261d94c8617, 0x261d948619, 0x261d9484e19, 0x261d950c640, 0x261d9508642, 0x261d9508e42,
  0x261d9508c642, 0x261d94ca62, 0x261d94c8662, 0x261d90c8664, 0x261d50c8644, 0x261950c8646, 0x25d950ca48, 0x25d950c8648, 0x21d950c865a, 0x261d9504e4a,
  0x261d90c64c, 0x261d50c65e, 0x261950c666, 0x25d950c64e, 0x261d9484e60, 0x261d9084e50, 0x261d508652, 0x261d5084e52, 0x26195084e7a, 0x25d95084e54,
  0x21d950865c, 0x21d95084e5c, 0x261d950ca57, 0x261d950c8657, 0x261d9508659, 0x261d95084e59
]
def decode (t : Nat) : Bool × St :=
  decodePacket shape.inputs cell target lanes (packetFromTag outputs credits 5 4 t)
abbrev run := packetEval shape frozenInputs frozenBanks 12 12
def checkTicket (tag : Nat) : Bool := !run 11 (decode tag).1 (decode tag).2

lemma tagCorrect (tag : Nat) : checkTicket tag = shape.reject 11 (decode tag) :=
  packetEval_eq shape frozenInputs frozenBanks 12 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 11 (decode tag)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packetsCover : tickets.map decode = shape.frontier := by decide +kernel

theorem completeFromTickets (verified : tickets.all checkTicket = true) :
    roots.all shape.refuted = true :=
  ShapeConfig.certify shape 9 rfl labelCheck
    (checkedMap tickets decode checkTicket (shape.reject 11) shape.frontier packetsCover tagCorrect verified)

def childOutputs := [
  0x3ffc003f, 0x410fc003f, 0x3f00003f, 0x10410003f, 0x20820003f, 0x41040003f, 0xbf080002, 0x13f100004, 0x43f400010, 0xfff000000,
  0xffffc0000, 0xfc0fc003f, 0x13f10003f, 0x43f40003f, 0x82fc0002, 0x410fc0010, 0xfc0fc0000, 0x3ffc0000, 0x104fc003f, 0x30c30003f,
  0x51450003f, 0xefbec0000, 0x208fc003f, 0x23f20003f, 0x61860003f, 0xdf7dc0000, 0xbefbc0000, 0xbffc0002, 0x43ffc0010, 0xfc000003f,
  0x82fc003f, 0xc3fc0003, 0x492fc0012, 0xf7d00003d, 0xbf08003f, 0x1bf180006, 0x4bf480012, 0xf40f4003d, 0x41fc003f, 0x4104003f,
  0x8208003f, 0x82080003f, 0x7f040001, 0x83f800020, 0xc30c0003, 0x249240009, 0x451440011, 0x861840021, 0x28a28000a, 0x492480012,
  0x8a2880022, 0xfbef8003e, 0xf7df4003d, 0x7f04003f, 0x83f80003f, 0x208fc0008, 0xc30c003f, 0x24924003f, 0x45144003f, 0x86184003f,
  0xfbef80000, 0x28a28003f, 0x49248003f, 0x8a288003f, 0xf7df40000, 0xa28a0003f, 0xc30c0003f, 0x7df7c0000, 0x7ffc0001, 0x28afc000a,
  0xff0c0003, 0x47f440011, 0x87f840021, 0xf80f8003e, 0x8bf880022, 0xc3fc00030, 0xbc0bc002f, 0x7c07c001f, 0x3, 0x3000000,
  0x2cb2c000b, 0x4d34c0013, 0x8e38c0023, 0xf3cf0003c, 0x9, 0x9000000, 0x27f240009, 0x659640019, 0xa69a40029, 0xdb6d80036,
  0x11, 0x11000000, 0xc71c40031, 0xbaeb8002e, 0x21, 0x21000000, 0x79e78001e, 0xa, 0xa000000, 0x2bf28000a,
  0x69a68001a, 0xaaaa8002a, 0xd75d40035, 0x12, 0x12000000, 0xcb2c80032, 0xb6db4002d, 0x820fc003f, 0x23f200008, 0x104fc0004,
  0x92490003f, 0x13ffc0004, 0x23ffc0008, 0x83ffc0020, 0x8a2fc0022, 0x30cfc000c, 0xdf7000037, 0x53f500014, 0x93f900024, 0xec0ec003b,
  0xdc0dc0037
]
def childCredits := [(Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), (Nat.lor (Nat.shiftLeft 0x2282086 64) 0x860861821820821), (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820)]
def childTails := [
  0x8765421, 0x8765423, 0x87654231, 0x765432, 0x7654321, 0x876541, 0x8765412, 0x8765413, 0x87654132, 0x8754312,
  0x8654312, 0x765431, 0x7654312, 0x8764213, 0x875421, 0x8754213, 0x7654213, 0x8765432, 0x87654321, 0x8765431,
  0x87654312, 0x87654213, 0x875432, 0x8754321, 0x865431, 0x876421, 0x765421, 0x876431, 0x8764312, 0x9876532,
  0x98765321, 0x9865432, 0x98654321, 0x9865431, 0x98654312, 0x9765431, 0x97654312, 0x9876521, 0x98765213, 0x9875421,
  0x98754213, 0x9865421, 0x98654213, 0x9875321, 0x8765321, 0x98765432, 0x98765431, 0x98765421, 0x876532, 0x8765324,
  0x87653241, 0x8654321, 0x7653214, 0x87653214, 0x765423, 0x7654231, 0x754321, 0x654321, 0x876542, 0x876432,
  0x8764321, 0x875431, 0x8654213, 0x765321, 0x764312, 0x754312, 0x654312, 0x76421, 0x764213, 0x654213,
  0x8764325, 0x87643251, 0x87653142, 0x87643152, 0x87652143, 0x87642153, 0x8763214, 0x8763215, 0x87632154, 0x8753214,
  0x8653214, 0x8743215, 0x8643215, 0x7643215, 0x8764315, 0x8764215, 0x865432, 0x98764325, 0x98754326, 0x9765432,
  0x97654321, 0x98764315, 0x98754316, 0x98764215, 0x98754216, 0x9765421, 0x97654213, 0x98753216, 0x9865321, 0x98743215,
  0x98743216, 0x987432165, 0x98643215, 0x97643215, 0x87643215, 0x98543216, 0x97543216, 0x87543216, 0x98764321, 0x98754321,
  0x8765314, 0x8754326, 0x87543261, 0x8543216, 0x7543216, 0x765324, 0x7653241, 0x7643251, 0x653214, 0x643215,
  0x764321, 0x8765214, 0x865421, 0x98765324, 0x9875432, 0x9875431, 0x98754312, 0x987532164, 0x98653214, 0x9765321,
  0x97653214, 0x9864321, 0x9876432, 0x875321, 0x98765423, 0x9876541, 0x98765412, 0x98765413, 0x987654132, 0x98765312,
  0x98764312, 0x98764213, 0xa9876532, 0xa98765321, 0xa9876432, 0xa9875432, 0xa98754321, 0xa9865432, 0xa9765432, 0xa97654321,
  0xa8765432, 0xa9876431, 0xa98764312, 0xa9875431, 0xa98754312, 0xa9865431, 0xa98654312, 0xa9765431, 0xa97654312, 0xa8765431,
  0xa87654312, 0x987654312, 0xa9876521, 0xa98765213, 0xa9876421, 0xa98764213, 0xa9875421, 0xa98754213, 0xa9865421, 0xa98654213,
  0xa9765421, 0xa97654213, 0xa8765421, 0xa87654213, 0x987654213, 0xa9875321, 0xa9865321, 0xa9765321, 0xa8765321, 0xa98765432,
  0xa987654321, 0xa98765431, 0xa98765421, 0x8765213, 0x987653241, 0x9876431, 0x9876421, 0x98763214, 0x98753214, 0x987653214,
  0x9876542, 0x9876531, 0x987654231, 0x9876321
]
def childTickets := [
  0x0, 0x800, 0x1000, 0x1802, 0x2002, 0x2804, 0x3004, 0x3804, 0x4004, 0x4806,
  0x5008, 0x580a, 0x600a, 0x680c, 0x700e, 0x780e, 0x8010, 0x8813, 0x9013, 0x9815,
  0xa015, 0x17, 0xa817, 0x0, 0xb018, 0xb818, 0x201a, 0x4806, 0xc008, 0x5008,
  0x600a, 0xc81c, 0xd01e, 0x8821, 0x9021, 0x9815, 0xa015, 0x0, 0xb818, 0x181a,
  0x201a, 0x2822, 0x3022, 0xd80c, 0xe00c, 0x480e, 0x6010, 0xc81c, 0xd01e, 0x8821,
  0x9021, 0x9817, 0xa017, 0xe800, 0xf000, 0xf818, 0x10018, 0x881a, 0x901a, 0x10806,
  0x11006, 0x11808, 0x12008, 0x980a, 0xa00a, 0x12822, 0x13022, 0x1380c, 0x1400c, 0x1480e,
  0x1500e, 0x10, 0xa810, 0x1581c, 0x1601e, 0x16821, 0x17015, 0x17817, 0x24, 0x18018,
  0x16018, 0x18818, 0x19018, 0x19826, 0x2028, 0xc008, 0x5008, 0x580a, 0x600a, 0xd01e,
  0x1a010, 0x882b, 0x902b, 0x9815, 0xa015, 0x16017, 0x1a817, 0x2c, 0x1902e, 0x19826,
  0x2030, 0x580a, 0x600a, 0xd01e, 0x1a010, 0x8833, 0x9033, 0x9815, 0xa015, 0x16017,
  0x1a817, 0x5802, 0x1b01a, 0x1b81a, 0x1c028, 0x1c830, 0x1835, 0x2035, 0xd017, 0x8017,
  0x1d002, 0x2, 0x1881a, 0x1901a, 0x19828, 0x2030, 0x8835, 0x9035, 0x9815, 0xa015,
  0x16017, 0x1a817, 0x0, 0x800, 0x1000, 0x1d836, 0x1e036, 0x1838, 0x2038, 0xe00c,
  0x1e80e, 0x480e, 0x6010, 0x7806, 0x1f008, 0xd00a, 0x800a, 0x883b, 0x903b, 0x9817,
  0xa017, 0x15, 0xa815, 0x203c, 0x1b036, 0x1b836, 0x1f83e, 0x1c840, 0x20006, 0x20808,
  0x2100a, 0x2180e, 0x2200e, 0x22810, 0x1843, 0x2043, 0x5815, 0x6015, 0xd017, 0x8017,
  0x1044, 0x18036, 0x16036, 0xb846, 0x2048, 0x1e80e, 0x480e, 0x5810, 0x6010, 0x7806,
  0x1f008, 0xd00a, 0x800a, 0x1f81e, 0x884b, 0x904b, 0x9817, 0xa017, 0x15, 0xa815,
  0x100, 0x900, 0x1100, 0x1924c, 0x2333c, 0x23b3c, 0xb12c, 0xb92c, 0x2904, 0x3104,
  0x3904, 0x4104, 0x2424e, 0x24b50, 0x4908, 0xc10a, 0x510a, 0x5952, 0x6152, 0x25254,
  0x690c, 0x25b0c, 0x1f110, 0xd156, 0x8156, 0x26258, 0x26b58, 0x27458, 0x27a5a, 0x2825c,
  0x1a25e, 0x28b60, 0x29362, 0x29b64, 0x8913, 0x9113, 0x9915, 0xa115, 0x117, 0xa917,
  0x16267, 0x1e369, 0x100, 0x1926a, 0x23b44, 0x1991a, 0x196c, 0x216c, 0x2424e, 0x2a350,
  0x24b50, 0x1e908, 0x4908, 0x510a, 0x6152, 0x2ab1c, 0x716e, 0x26258, 0x26b58, 0x27458,
  0x27a5a, 0x2825c, 0x1a25e, 0x28b60, 0x29362, 0x29b64, 0x8921, 0x9121, 0x9915, 0xa115,
  0x16267, 0x1e369, 0x100, 0x18a6a, 0x1926a, 0x23b44, 0x2b11a, 0x1991a, 0x216c, 0x2922,
  0x3122, 0x24254, 0xd90c, 0xe10c, 0x2a30c, 0x24b0c, 0x5110, 0x6156, 0x2ab1c, 0x716e,
  0x26258, 0x26b58, 0x27458, 0x27a5a, 0x2825c, 0x1a25e, 0x28b60, 0x29362, 0x29b64, 0x8921,
  0x9121, 0x9917, 0xa117, 0x16267, 0x1e369, 0xe900, 0xf100, 0x2ba6a, 0x2c344, 0x2c91a,
  0x2d11a, 0x896c, 0x916c, 0x2da4e, 0x2e350, 0x10908, 0x11108, 0x1190a, 0x1210a, 0x9952,
  0xa152, 0x12922, 0x13122, 0x2ea54, 0x1390c, 0x1410c, 0x2f30c, 0x2f910, 0x30110, 0x156,
  0xa956, 0x30b1c, 0x3116e, 0x31a58, 0x32358, 0x32c58, 0x3325a, 0x33a5c, 0x3425e, 0x34b60,
  0x35362, 0x35b64, 0x16921, 0x17115, 0x17917, 0x36267, 0x36b69, 0x18a6a, 0x1926a, 0x23c70,
  0xba72, 0x2b274, 0x19a74, 0x2276, 0x37254, 0xda58, 0x2a458, 0x2ac1c, 0x726e, 0x2620c,
  0x2740c, 0x28210, 0x1fa56, 0x1a256, 0x28c60, 0x29462, 0x29c64, 0x8a79, 0x9279, 0x16217,
  0x1aa17, 0x1e469, 0x2ba6a, 0x2c470, 0xfa72, 0x10272, 0x2ca74, 0x2d274, 0x8a76, 0x9276,
  0x2e450, 0x10a08, 0x11208, 0x11a0a, 0x1220a, 0x9a52, 0xa252, 0x2ea54, 0x13a58, 0x2f458,
  0x30c1c, 0x3126e, 0x31a0c, 0x32c0c, 0x33a10, 0x1e256, 0x34256, 0x34c60, 0x35462, 0x35c64,
  0x16a79, 0x17215, 0x36217, 0x36c69, 0xeb3c, 0xf33c, 0x2bb44, 0x2c470, 0xfb7a, 0x1037a,
  0x2cb7c, 0x2d37c, 0x8b7e, 0x937e, 0x10b08, 0x11308, 0x11b0a, 0x1230a, 0x9b52, 0xa352,
  0x12b1c, 0x2eb0c, 0x13b58, 0x2f458, 0x3136e, 0x33b10, 0x1e356, 0x34356, 0x34c5a, 0x3545c,
  0x35c5e, 0x16b81, 0x17315, 0x36317, 0x36c67, 0x1d12c, 0x12c, 0x1912e, 0x23272, 0x23a72,
  0x37b7a, 0x3837a, 0x19930, 0x2182, 0xc10a, 0x510a, 0x5952, 0x6152, 0x28110, 0x1f956,
  0x1a156, 0x2925c, 0x29a5e, 0x38b62, 0x39364, 0x8933, 0x9133, 0x9915, 0xa115, 0x16117,
  0x1a917, 0x1e267, 0xbb69, 0x5902, 0x1b11a, 0x1b91a, 0x39a74, 0x3a274, 0x3ab7c, 0x1c130,
  0x1c984, 0x22956, 0x3b25e, 0x3bb64, 0x1935, 0x2135, 0xd117, 0x8117, 0x1fa67, 0x3c369,
  0x102, 0x1891a, 0x1911a, 0x23274, 0x23a74, 0x37b7c, 0x3837c, 0x19930, 0x2184, 0x5952,
  0x6152, 0x1f956, 0x1a156, 0x29a5e, 0x39364, 0x8935, 0x9135, 0x9915, 0xa115, 0x16117,
  0x1a917, 0x1e267, 0xbb69, 0x1816c, 0x1616c, 0x1896c, 0x1916c, 0x23276, 0x23a76, 0x37b7e,
  0x3837e, 0x19982, 0x2184, 0x8987, 0x9187, 0x9915, 0xa115, 0x16117, 0x1a917, 0x1e267,
  0xbb69, 0x100, 0x900, 0x1100, 0x19288, 0x23336, 0x23b36, 0x37254, 0x24254, 0xe10c,
  0x24b0c, 0x5110, 0x6156, 0x3ca4e, 0x2524e, 0x25b50, 0x7908, 0x3d10a, 0x1f10a, 0x8152,
  0x26258, 0x26b58, 0x27458, 0x27a5a, 0x2825c, 0x1a25e, 0x28b60, 0x29362, 0x29b64, 0x893b,
  0x913b, 0x9917, 0xa117, 0x115, 0xa915, 0x16267, 0x1e369, 0xb3c, 0x133c, 0x18b36,
  0x19336, 0x23c3e, 0xb38a, 0xbb8a, 0x3730c, 0xdb58, 0x2a458, 0xc362, 0x5b64, 0x7b08,
  0x3d30a, 0x1f30a, 0x8352, 0x28310, 0x1fb56, 0x1a356, 0x28c5a, 0x2945c, 0x29c5e, 0x8b43,
  0x9343, 0x315, 0xab15, 0x16317, 0x1ab17, 0x1e467, 0xea6a, 0xf26a, 0x3da6a, 0x3e28c,
  0x36a8c, 0x2c48c, 0x2ca8e, 0x2d28e, 0x8a90, 0x9290, 0x3ea0c, 0x3f20c, 0x2e40c, 0x11a10,
  0x12210, 0x9a56, 0xa256, 0x2f458, 0x14a5a, 0x3fc50, 0x40208, 0x40a0a, 0x4120a, 0x1aa52,
  0x3241c, 0x41a6e, 0x34c60, 0x35462, 0x35c64, 0x16a93, 0x17217, 0xf215, 0x36c69, 0x3db44,
  0x42336, 0x36336, 0x2c48c, 0x2cb48, 0x2d348, 0x8b94, 0x9394, 0x11b10, 0x12310, 0x9b56,
  0xa356, 0x2f458, 0x2fb62, 0x364, 0x40308, 0x40b0a, 0x4130a, 0x1ab52, 0x41b6e, 0x34c5a,
  0x3545c, 0x35c5e, 0x16b4b, 0x17317, 0xf315, 0x36c67, 0x1d11a, 0x11a, 0x91a, 0x111a,
  0x16138, 0x2328e, 0x23a8e, 0xb948, 0x37b48, 0x38348, 0x2196, 0x5956, 0x6156, 0x8152,
  0x29a5e, 0x39364, 0x8999, 0x9199, 0x9917, 0xa117, 0x115, 0xa915, 0x1e267, 0xbb69,
  0x196c, 0x216c, 0x3a290, 0x3c194, 0x3ab94, 0x1c996, 0x199b, 0x219b, 0x5915, 0x6115,
  0x1fa67, 0x3c369, 0x96c, 0x116c, 0x23290, 0x23a90, 0xb994, 0x37b94, 0x38394, 0x2196,
  0x899b, 0x919b, 0x9917, 0xa117, 0x115, 0xa915, 0x1e267, 0xbb69, 0x129c, 0x1270,
  0x23a9e, 0x2328c, 0x23a8c, 0xbaa0, 0x19aa2, 0x22a4, 0x1ea5a, 0xc25c, 0x5a5e, 0x7a08,
  0x3d20a, 0x1f20a, 0x8252, 0x42a6e, 0x29210, 0x3c256, 0x29a56, 0x8aa7, 0x92a7, 0x215,
  0xaa15, 0x1e217, 0x34217, 0x3dc9c, 0x3dc70, 0x2c49e, 0x2c48c, 0xfca0, 0x104a0, 0x2cca2,
  0x2d4a2, 0x8ca4, 0x94a4, 0x10c5a, 0x11c5c, 0x9c5e, 0x14c60, 0x2fc62, 0x464, 0x40408,
  0x40c0a, 0x4140a, 0x1ac52, 0x41c6e, 0x35410, 0xbc56, 0x35c56, 0x16ca7, 0xf415, 0x36c17,
  0x12a8, 0xa72, 0x1272, 0x232aa, 0x23aaa, 0x23aac, 0xbaa0, 0x37ca0, 0x384a0, 0x19aae,
  0x22b0, 0xc25c, 0x5a5e, 0x3d20a, 0x1f20a, 0x8252, 0x29210, 0x3c256, 0x29a56, 0x38c62,
  0x39464, 0x8ab3, 0x92b3, 0x215, 0xaa15, 0x1e217, 0x34217, 0xbc69, 0x12b4, 0x1d274,
  0x274, 0xa74, 0x1274, 0x23ab6, 0x2328e, 0x23a8e, 0xbaa2, 0x37ca2, 0x384a2, 0x19aae,
  0x22b8, 0x5a5e, 0x8252, 0x3c256, 0x29a56, 0x39464, 0x8abb, 0x92bb, 0x215, 0xaa15,
  0x1e217, 0x34217, 0xbc69, 0x12bc, 0xa76, 0x1276, 0x23abe, 0x23290, 0x23a90, 0xbaa4,
  0x37ca4, 0x384a4, 0x19ab0, 0x22b8, 0x8ac1, 0x92c1, 0x215, 0xaa15, 0x1e217, 0x34217,
  0xbc69, 0x13c2, 0xb7a, 0x137a, 0x1838a, 0x1638a, 0x233c4, 0x23bc4, 0x23bc6, 0xbba0,
  0x37ca0, 0x384a0, 0x19bc8, 0x23ca, 0xc362, 0x5b64, 0x3d30a, 0x1f30a, 0x8352, 0x29310,
  0x3c356, 0x29b56, 0x38c5c, 0x3945e, 0x8bcd, 0x93cd, 0x315, 0xab15, 0x1e317, 0x34317,
  0xbc67, 0x15ce, 0xb7c, 0x137c, 0x16340, 0x23bd0, 0x23348, 0x23b48, 0xbba2, 0x37ca2,
  0x384a2, 0x19bc8, 0x23d2, 0x5b64, 0x8352, 0x3c356, 0x29b56, 0x3945e, 0x8bd5, 0x93d5,
  0x315, 0xab15, 0x1e317, 0x34317, 0xbc67, 0x17e00, 0x43600, 0xf64c, 0x4263c, 0x3663c,
  0x3e624, 0x36e24, 0xfe2c, 0x1062c, 0x2ce02, 0x2d602, 0x96d6, 0x43e04, 0x44604, 0x44e04,
  0x45604, 0x45e4e, 0x46650, 0x3f606, 0x11608, 0x11e0a, 0x1260a, 0x9e52, 0xa652, 0x13654,
  0x46e0c, 0x13e0e, 0x1460e, 0x156d8, 0x30610, 0x656, 0xae56, 0x16e13, 0x17615, 0x17e17,
  0x47600, 0x47e00, 0x4866a, 0x48e44, 0x49644, 0x49e18, 0x4a62e, 0x4ae2e, 0x4b61a, 0x16e6c,
  0x4be4e, 0x4c64e, 0x4ce50, 0x4d650, 0x4de06, 0x4e606, 0x4ee08, 0x4f608, 0x4fe0a, 0x5060a,
  0x17652, 0x50e52, 0x51622, 0x51e22, 0x52654, 0x52e54, 0x5360c, 0x53e0c, 0x5460e, 0x54e0e,
  0x556d8, 0x55ed8, 0x56610, 0x56e10, 0x17e56, 0x57656, 0x57e1c, 0x586da, 0x58e6e, 0x5961e,
  0x59e21, 0x5a621, 0x5ae15, 0x5b617, 0xe6a, 0x166a, 0x16670, 0xdeda, 0x1ee6e, 0xc61e,
  0x5be0c, 0xce0e, 0x6e0e, 0x7ed8, 0x1f610, 0xd656, 0x8656, 0x8e79, 0x9679, 0x617,
  0xae17, 0x3de6a, 0x5c66a, 0x36670, 0x5ce50, 0x46650, 0x5d61c, 0x13eda, 0x14e6e, 0x2fe1e,
  0x5de0c, 0x15e0e, 0x5e60e, 0x406d8, 0x41610, 0x16656, 0x1ae56, 0x16e79, 0x17615, 0xf617,
  0x5ee17, 0x5f63c, 0x17e3c, 0x3de44, 0x5c644, 0x36670, 0x13eda, 0x14e6e, 0x2fe1e, 0x15e0e,
  0x5e60e, 0x406d8, 0x41610, 0x16656, 0x1ae56, 0x16e81, 0x17615, 0xf617, 0x5ee17, 0x5f624,
  0x17e24, 0xee18, 0xf618, 0x3de18, 0x5c618, 0x10626, 0x2d628, 0x96dc, 0x10e08, 0x11608,
  0x11e0a, 0x1260a, 0x9e52, 0xa652, 0x14e6e, 0x2fe1e, 0x406d8, 0x41610, 0x16656, 0x1ae56,
  0x16e2b, 0x17615, 0xf617, 0x5ee17, 0x5f62c, 0x17e2c, 0x3de2e, 0x5c62e, 0x10626, 0x2d630,
  0x9682, 0x11e0a, 0x1260a, 0x9e52, 0xa652, 0x2fe1e, 0x41610, 0x16656, 0x1ae56, 0x16e33,
  0x17615, 0xf617, 0x5ee17, 0x9e02, 0xe1a, 0x161a, 0xbe28, 0x19e30, 0x2684, 0x8656,
  0x8e35, 0x9635, 0x617, 0xae17, 0x5f602, 0x17e02, 0x3de1a, 0x5c61a, 0x10628, 0x2d630,
  0x9684, 0x9e52, 0xa652, 0x16656, 0x1ae56, 0x16e35, 0x17615, 0xf617, 0x5ee17, 0xee6c,
  0xf66c, 0x3de6c, 0x5c66c, 0x106dc, 0x2d682, 0x9684, 0x16e87, 0x17615, 0xf617, 0x5ee17,
  0x17e00, 0x43600, 0xf688, 0x42636, 0x36636, 0x3e6de, 0x36ede, 0xfee0, 0x106e0, 0x2ce38,
  0x2d638, 0x96e2, 0x5fe54, 0x45e54, 0x4660c, 0x3ee0e, 0x3f60e, 0x116d8, 0x12610, 0xa656,
  0x12e4e, 0x1364e, 0x46e50, 0x14606, 0x15608, 0x2fe0a, 0x3060a, 0xae52, 0x16e3b, 0x17617,
  0x17e15, 0x8e3c, 0x963c, 0xe36, 0x1636, 0x1663e, 0x19e40, 0x26e4, 0xe606, 0x4e08,
  0x560a, 0x6652, 0xce0e, 0x6e0e, 0x7ed8, 0x1f610, 0x8656, 0x8e43, 0x9643, 0x9e15,
  0xa615, 0x617, 0xae17, 0x8e24, 0xede, 0x4e08, 0xc60a, 0x560a, 0x6652, 0x7ed8,
  0x1f610, 0x8656, 0x9e15, 0xa615, 0x617, 0xae17, 0x8e2c, 0x962c, 0xee0, 0x16e0,
  0xbee6, 0xc60a, 0x560a, 0x6652, 0x1f610, 0xd656, 0x8656, 0x8ee9, 0x96e9, 0x9e15,
  0xa615, 0x617, 0xae17, 0x8e02, 0xe38, 0x6652, 0x8656, 0x9e15, 0xa615, 0x617,
  0xae17, 0x5f66a, 0x17e6a, 0x4366a, 0x6066a, 0x106ac, 0x10ed8, 0x116d8, 0x46e50, 0x14606,
  0x15608, 0x2fe0a, 0x3060a, 0xae52, 0x60e1c, 0x15eda, 0x3166e, 0x40e1e, 0x16e93, 0x17617,
  0x17e15, 0x57615, 0x43644, 0x60644, 0xee36, 0xf636, 0x36e46, 0x2d648, 0x9694, 0x3ee0e,
  0x3f60e, 0x11e10, 0x12610, 0x9e56, 0xa656, 0x14606, 0x15608, 0x2fe0a, 0x3060a, 0xae52,
  0x15eda, 0x3166e, 0x40e1e, 0x16e4b, 0x17617, 0x17e15, 0x57615, 0x8e18, 0x9618, 0x6de,
  0x1e646, 0x19eea, 0x26ec, 0x4e08, 0x560a, 0x6652, 0x3d61e, 0x8eef, 0x96ef, 0x9e15,
  0xa615, 0x43618, 0x60618, 0xeede, 0xf6de, 0x36e46, 0x2d6ea, 0x96ec, 0x11e10, 0x12610,
  0x9e56, 0xa656, 0x15608, 0x2fe0a, 0x3060a, 0xae52, 0x3166e, 0x40e1e, 0x16eef, 0x17617,
  0x17e15, 0x57615, 0x4362e, 0x6062e, 0xeee0, 0xf6e0, 0x366ac, 0x2fe0a, 0x3060a, 0xae52,
  0x40e1e, 0x16ef1, 0x17617, 0x17e15, 0x57615, 0x5f61a, 0x17e1a, 0x4361a, 0x6061a, 0xee38,
  0xf638, 0x36e48, 0x106ea, 0x9696, 0x9e56, 0xa656, 0xae52, 0x16e99, 0x17617, 0x17e15,
  0x57615
]

def unpackChild (bank : List W) (tag : Nat) : Bool × St :=
  decodePacket bank cell target lanes (packetFromTailTag childOutputs childCredits childTails 7 3 tag)

abbrev next := packetMoves shape frozenInputs frozenBanks 12 12

theorem combine (frame : Bool × St) (missed : isGoalW target frame.2.ws = false)
    (all : (next (8+2) frame).all (verifyState run (8+2)) = true) :
    verifyState run 11 frame = true :=
  verifiedMoves shape frozenInputs frozenBanks 12 12 8 11 frame rfl missed all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment0 :
    ((tickets.drop 0).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 0 [(0,0,23,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]), (0,23,14,[2,2,2,2,2,2,2]), (0,37,16,[2,2,2,2,2,2,2,2]), (0,53,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]),
    (0,78,19,[2,2,2,2,2,2,2,2,2,1]), (0,97,14,[2,2,2,2,2,2,2]), (0,111,9,[2,2,2,2,1]), (0,120,12,[2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment1 :
    ((tickets.drop 8).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 8 [(0,132,21,[2,2,2,2,2,2,2,2,2,2,1]), (0,153,17,[2,2,2,2,2,2,2,2,1]), (1,0,0,[]), (0,170,20,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment2 :
    ((tickets.drop 32).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 32 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (0,190,0,[]), (0,190,0,[]),
    (0,190,42,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]), (0,232,30,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,262,33,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]), (0,295,42,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment3 :
    ((tickets.drop 56).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 56 [(0,337,25,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]), (0,362,32,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,394,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,425,28,[2,2,2,2,2,2,2,2,2,2,2,2,2,2]),
    (0,453,17,[2,2,2,2,2,2,2,2,1]), (0,470,23,[2,2,2,2,2,2,2,2,2,2,2,1]), (0,493,18,[2,2,2,2,2,2,2,2,2]), (0,511,36,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment4 :
    ((tickets.drop 64).take 1).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 64 [(0,547,29,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

def parent65 := recoverFrame tickets decode 65
def children65 := next (8+2) parent65

def middle65_6 := children65.getD 6 (false, ⟨0, 0, []⟩)
def leaves65_6 := next (7+2) middle65_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower65_6 : leaves65_6.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves65_6 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked65_6 :
    ((children65.drop 6).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle65_6 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 12 12 7 (8+2)
      middle65_6 rfl (by decide +kernel) lower65_6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked65 : children65.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children65 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked65_6
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split65 : ((tickets.drop 65).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent65 (by decide +kernel) childrenChecked65)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment5 :
    ((tickets.drop 66).take 1).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 66 [(0,576,33,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

def parent67 := recoverFrame tickets decode 67
def children67 := next (8+2) parent67

def middle67_14 := children67.getD 14 (false, ⟨0, 0, []⟩)
def leaves67_14 := next (7+2) middle67_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower67_14 : leaves67_14.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves67_14 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked67_14 :
    ((children67.drop 14).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle67_14 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 12 12 7 (8+2)
      middle67_14 rfl (by decide +kernel) lower67_14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked67 : children67.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children67 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked67_14
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split67 : ((tickets.drop 67).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent67 (by decide +kernel) childrenChecked67)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment6 :
    ((tickets.drop 68).take 5).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 68 [(0,609,27,[2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,636,24,[2,2,2,2,2,2,2,2,2,2,2,2]), (0,660,12,[2,2,2,2,2,2]), (0,672,16,[2,2,2,2,2,2,2,2]),
    (0,688,25,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

def parent73 := recoverFrame tickets decode 73
def children73 := next (8+2) parent73

def middle73_14 := children73.getD 14 (false, ⟨0, 0, []⟩)
def leaves73_14 := next (7+2) middle73_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower73_14 : leaves73_14.all (verifyState run (7+2)) = true := by
  apply coveredByWindows leaves73_14 (verifyState run (7+2)) [2,2,2,2,2,2,2,2,2,2,2,2]
  repeat' refine And.intro ?_ ?_
  all_goals change (_ : Bool) = true; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middleChecked73_14 :
    ((children73.drop 14).take 1).all (verifyState run (8+2)) = true :=
  certifiedSingleton _ _ middle73_14 (by decide +kernel)
    (verifiedMoves shape frozenInputs frozenBanks 12 12 7 (8+2)
      middle73_14 rfl (by decide +kernel) lower73_14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childrenChecked73 : children73.all (verifyState run (8+2)) = true := by
  apply coveredByWindows children73 (verifyState run (8+2)) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  repeat' refine And.intro ?_ ?_
  case refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_2.refine_1 => exact middleChecked73_14
  all_goals first | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma split73 : ((tickets.drop 73).take 1).all checkTicket = true :=
  certifiedSingleton _ checkTicket _ (by decide +kernel)
    (combine parent73 (by decide +kernel) childrenChecked73)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment7 :
    ((tickets.drop 74).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 74 [(0,713,27,[2,2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,740,28,[2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,768,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,793,18,[2,2,2,2,2,2,2,2,2]),
    (0,811,30,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,841,24,[2,2,2,2,2,2,2,2,2,2,2,2]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment8 :
    ((tickets.drop 98).take 24).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 98 [(1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (0,865,35,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]),
    (1,0,0,[]), (1,0,0,[]), (0,900,44,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]), (0,944,17,[2,2,2,2,2,2,2,2,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment9 :
    ((tickets.drop 122).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 122 [(0,961,20,[2,2,2,2,2,2,2,2,2,2]), (0,981,18,[2,2,2,2,2,2,2,2,2]), (0,999,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1024,19,[2,2,2,2,2,2,2,2,2,1]),
    (0,1043,11,[2,2,2,2,2,1]), (0,1054,15,[2,2,2,2,2,2,2,1]), (0,1069,11,[2,2,2,2,2,1]), (0,1080,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment10 :
    ((tickets.drop 130).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 130 [(0,1111,22,[2,2,2,2,2,2,2,2,2,2,2]), (0,1133,13,[2,2,2,2,2,2,1]), (0,1146,17,[2,2,2,2,2,2,2,2,1]), (0,1163,8,[2,2,2,2]),
    (0,1171,21,[2,2,2,2,2,2,2,2,2,2,1]), (0,1192,25,[2,2,2,2,2,2,2,2,2,2,2,2,1]), (0,1217,14,[2,2,2,2,2,2,2]), (0,1231,21,[2,2,2,2,2,2,2,2,2,2,1])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segment11 :
    ((tickets.drop 138).take 8).all checkTicket = true := by
  apply windowCertificate_sound tickets childTickets decode unpackChild run next target 8 11
    combine 138 [(0,1252,13,[2,2,2,2,2,2,1]), (0,1265,16,[2,2,2,2,2,2,2,2]), (1,0,0,[]), (1,0,0,[]),
    (1,0,0,[]), (1,0,0,[]), (1,0,0,[]), (1,0,0,[])]
  repeat' refine And.intro ?_ ?_
  all_goals first | exact True.intro | decide +kernel | (change (_ : Bool) = true; decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numericTickets : tickets.all checkTicket = true := by
  apply coveredByWindows tickets checkTicket [8,24,24,8,1,1,1,1,5,1,24,24,8,8,8]
  repeat' refine And.intro ?_ ?_
  · exact segment0
  · exact segment1
  · exact segment2
  · exact segment3
  · exact segment4
  · exact split65
  · exact segment5
  · exact split67
  · exact segment6
  · exact split73
  · exact segment7
  · exact segment8
  · exact segment9
  · exact segment10
  · exact segment11
  · change (_ : Bool) = true; decide +kernel

lemma ready : roots.all shape.refuted = true := completeFromTickets numericTickets

end SecondOmitOne

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ReplaysCore135805d7 : Prop :=
  Core135805d7.roots.all Core135805d7.shape.refuted = true

def ReplaysCore175805d6 : Prop :=
  Core175805d6.roots.all Core175805d6.shape.refuted = true

def ReplaysCored3403cf : Prop :=
  Cored3403cf.roots.all Cored3403cf.shape.refuted = true

theorem boundb3c03cb (known : SubRefuteOneOf INP_ALL 0xd3403cf 8) :
    SubRefuteOneOf INP_ALL 0xb3c03cb 8 :=
  transfer_b3c03cb known

def ReplaysCycle10 : Prop :=
  Cycle10.roots.all Cycle10.shape.refuted = true

def ReplaysDiagonal10 : Prop :=
  Diagonal10.roots.all Diagonal10.shape.refuted = true

theorem bound1e78079e (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1e78079e 9 :=
  transport_restricted_bound [(31,34), (31,32), (30,33), (25,28), (25,26), (24,27), (13,16), (13,14), (12,15), (5,11), (5,23), (4,8), (4,19), (2,7), (2,22), (1,10), (1,20), (0,9), (0,18), (0,3), (0,6), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1d74075d (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1d74075d 9 :=
  transport_restricted_bound [(31,33), (30,32), (13,15), (12,14), (11,29), (10,28), (9,25), (8,24), (7,27), (6,26), (5,23), (4,22), (3,19), (2,18), (1,21), (0,20)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1b6c06db (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1b6c06db 9 :=
  transport_restricted_bound [(32,33), (30,31), (20,21), (18,19), (14,15), (12,13), (11,29), (10,28), (9,26), (8,27), (7,24), (6,25), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysDiagonal11 : Prop :=
  Diagonal11.roots.all Diagonal11.shape.refuted = true

theorem bound1e79e79eNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1e79e79e 10 :=
  transport_restricted_bound [(31,34), (31,32), (30,33), (25,28), (25,26), (24,27), (13,16), (13,14), (12,15), (5,11), (5,23), (4,8), (4,19), (2,7), (2,22), (1,10), (1,20), (0,9), (0,18), (0,3), (0,6), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1d75d75dNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1d75d75d 10 :=
  transport_restricted_bound [(31,33), (30,32), (13,15), (12,14), (11,29), (10,28), (9,25), (8,24), (7,27), (6,26), (5,23), (4,22), (3,19), (2,18), (1,21), (0,20)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1b6db6dbNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1b6db6db 10 :=
  transport_restricted_bound [(32,33), (30,31), (20,21), (18,19), (14,15), (12,13), (11,29), (10,28), (9,26), (8,27), (7,24), (6,25), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysPlainOne : Prop :=
  PlainOne.roots.all PlainOne.shape.refuted = true

def ReplaysFirstOmitOne : Prop :=
  FirstOmitOne.roots.all FirstOmitOne.shape.refuted = true

def ReplaysCore3cf00000f : Prop :=
  Core3cf00000f.roots.all Core3cf00000f.shape.refuted = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedCore3cf00000f : ReplaysCore3cf00000f :=
  ShapeConfig.certify Core3cf00000f.shape 5 rfl Core3cf00000f.labelCheck (by decide +kernel)

theorem boundaeb00002bNoRowFive (known : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0xaeb00002b 8 :=
  transfer_aeb00002b known

theorem boundaebac002b (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0xaebac002b 9 :=
  transfer_aebac002b known

theorem boundaeba40029 (known : SubRefuteOneOf INP_ALL 0x175805d6 8) :
    SubRefuteOneOf INP_ALL 0xaeba40029 8 :=
  transfer_aeba40029 known

theorem bound8eba4002b (known : SubRefuteOneOf INP_ALL 0x135805d7 8) :
    SubRefuteOneOf INP_ALL 0x8eba4002b 8 :=
  transfer_8eba4002b known

def ReplaysR5Support3cf3c000f : Prop :=
  R5Support3cf3c000f.roots.all R5Support3cf3c000f.shape.refuted = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Support3cf3c000f : ReplaysR5Support3cf3c000f :=
  ShapeConfig.certify R5Support3cf3c000f.shape 6 rfl R5Support3cf3c000f.labelCheck (by decide +kernel)

def ReplaysR5Support7df00001f : Prop :=
  R5Support7df00001f.roots.all R5Support7df00001f.shape.refuted = true

theorem boundefb00003bNoRowFive (known : SubRefuteOneOf rawNoR5 0x7df00001f 9) :
    SubRefuteOneOf rawNoR5 0xefb00003b 9 :=
  transport_restricted_bound [(32,35), (26,29), (20,23), (14,17), (8,11), (2,5)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysR5Support6db6c001b : Prop :=
  R5Support6db6c001b.roots.all R5Support6db6c001b.shape.refuted = true

def ReplaysR5Supporte79e40039 : Prop :=
  R5Supporte79e40039.roots.all R5Supporte79e40039.shape.refuted = true

def ReplaysR5Supportebae8003a : Prop :=
  R5Supportebae8003a.roots.all R5Supportebae8003a.shape.refuted = true

def ReplaysR5Supportdf7dc0037 : Prop :=
  R5Supportdf7dc0037.roots.all R5Supportdf7dc0037.shape.refuted = true

def ReplaysR5Supportefbec003b : Prop :=
  R5Supportefbec003b.roots.all R5Supportefbec003b.shape.refuted = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Supportefbec003b : ReplaysR5Supportefbec003b :=
  ShapeConfig.certify R5Supportefbec003b.shape 7 rfl R5Supportefbec003b.labelCheck (by decide +kernel)

def ReplaysR5Supportbefbc002f : Prop :=
  R5Supportbefbc002f.roots.all R5Supportbefbc002f.shape.refuted = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Supportbefbc002f : ReplaysR5Supportbefbc002f :=
  ShapeConfig.certify R5Supportbefbc002f.shape 7 rfl R5Supportbefbc002f.labelCheck (by decide +kernel)

def ReplaysR5Support7df7c001f : Prop :=
  R5Support7df7c001f.roots.all R5Support7df7c001f.shape.refuted = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Support7df7c001f : ReplaysR5Support7df7c001f :=
  ShapeConfig.certify R5Support7df7c001f.shape 7 rfl R5Support7df7c001f.labelCheck (by decide +kernel)

def ReplaysSecondOmitOne : Prop :=
  SecondOmitOne.roots.all SecondOmitOne.shape.refuted = true

set_option maxHeartbeats 0 in
theorem checkedLowerCompact :
    ∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C →
      15 ≤ C.size := by
  intro C basis reads one valid
  have verified_bound135805d7 :=
    shapeCertified Core135805d7.shape Core135805d7.Core135805d7_valid Core135805d7.symmetryCheck
      True.intro Core135805d7.ready
  have verified_bound175805d6 :=
    shapeCertified Core175805d6.shape Core175805d6.Core175805d6_valid Core175805d6.symmetryCheck
      True.intro Core175805d6.ready
  have verified_boundd3403cf :=
    shapeCertified Cored3403cf.shape Cored3403cf.Cored3403cf_valid Cored3403cf.symmetryCheck
      True.intro Cored3403cf.ready
  have verified_boundb3c03cb := boundb3c03cb (verified_boundd3403cf)
  have verified_boundf3c03cf :=
    shapeCertified Cycle10.shape Cycle10.Cycle10_valid Cycle10.symmetryCheck
      ⟨(verified_boundd3403cf), (verified_boundb3c03cb), True.intro⟩ Cycle10.ready
  have verified_bound175c05d7 :=
    shapeCertified Diagonal10.shape Diagonal10.Diagonal10_valid Diagonal10.symmetryCheck
      ⟨(verified_bound135805d7), (verified_bound175805d6), True.intro⟩ Diagonal10.ready
  have verified_bound1e78079e := bound1e78079e (verified_bound175c05d7)
  have verified_bound1d74075d := bound1d74075d (verified_bound175c05d7)
  have verified_bound1b6c06db := bound1b6c06db (verified_bound175c05d7)
  have verified_bound175d75d7NoRowTwo :=
    shapeCertified Diagonal11.shape Diagonal11.Diagonal11_valid Diagonal11.symmetryCheck
      ⟨(remove_row_two_bound (verified_bound175c05d7)), (remove_row_two_bound (verified_bound175805d6)), (remove_row_two_bound (verified_bound135805d7)), True.intro⟩ Diagonal11.ready
  have verified_bound1e79e79eNoRowTwo := bound1e79e79eNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1d75d75dNoRowTwo := bound1d75d75dNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1b6db6dbNoRowTwo := bound1b6db6dbNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1f7c07df :=
    shapeCertified PlainOne.shape PlainOne.PlainOne_valid PlainOne.symmetryCheck
      ⟨(verified_bound1e78079e), (verified_bound1d74075d), (verified_bound1b6c06db), (verified_bound175c05d7), (verified_boundf3c03cf), True.intro⟩ PlainOne.ready
  have verified_bound1f7df7dfNoRowTwo :=
    shapeCertified FirstOmitOne.shape FirstOmitOne.FirstOmitOne_valid FirstOmitOne.symmetryCheck
      ⟨(remove_row_two_bound (verified_bound1f7c07df)), (remove_row_two_bound (verified_bound1e78079e)), (remove_row_two_bound (verified_bound1d74075d)), (remove_row_two_bound (verified_bound1b6c06db)), (remove_row_two_bound (verified_bound175c05d7)), (remove_row_two_bound (verified_boundf3c03cf)), (verified_bound1e79e79eNoRowTwo), (verified_bound1d75d75dNoRowTwo), (verified_bound1b6db6dbNoRowTwo), (verified_bound175d75d7NoRowTwo), True.intro⟩ FirstOmitOne.ready
  have verified_bound3cf00000fNoRowFive :=
    shapeCertified Core3cf00000f.shape Core3cf00000f.Core3cf00000f_valid Core3cf00000f.symmetryCheck
      True.intro certifiedCore3cf00000f
  have verified_boundaeb00002bNoRowFive := boundaeb00002bNoRowFive (verified_bound3cf00000fNoRowFive)
  have verified_boundaebac002b := boundaebac002b (verified_bound175c05d7)
  have verified_boundaeba40029 := boundaeba40029 (verified_bound175805d6)
  have verified_bound8eba4002b := bound8eba4002b (verified_bound135805d7)
  have verified_bound3cf3c000fNoRowFive :=
    shapeCertified R5Support3cf3c000f.shape R5Support3cf3c000f.R5Support3cf3c000f_valid R5Support3cf3c000f.symmetryCheck
      ⟨(verified_bound3cf00000fNoRowFive), True.intro⟩ certifiedR5Support3cf3c000f
  have verified_bound7df00001fNoRowFive :=
    shapeCertified R5Support7df00001f.shape R5Support7df00001f.R5Support7df00001f_valid R5Support7df00001f.symmetryCheck
      ⟨(verified_bound3cf00000fNoRowFive), True.intro⟩ R5Support7df00001f.ready
  have verified_boundefb00003bNoRowFive := boundefb00003bNoRowFive (verified_bound7df00001fNoRowFive)
  have verified_bound6db6c001bNoRowFive :=
    shapeCertified R5Support6db6c001b.shape R5Support6db6c001b.R5Support6db6c001b_valid R5Support6db6c001b.symmetryCheck
      True.intro R5Support6db6c001b.ready
  have verified_bounde79e40039NoRowFive :=
    shapeCertified R5Supporte79e40039.shape R5Supporte79e40039.R5Supporte79e40039_valid R5Supporte79e40039.symmetryCheck
      True.intro R5Supporte79e40039.ready
  have verified_boundebae8003aNoRowFive :=
    shapeCertified R5Supportebae8003a.shape R5Supportebae8003a.R5Supportebae8003a_valid R5Supportebae8003a.symmetryCheck
      True.intro R5Supportebae8003a.ready
  have verified_bounddf7dc0037NoRowFive :=
    shapeCertified R5Supportdf7dc0037.shape R5Supportdf7dc0037.R5Supportdf7dc0037_valid R5Supportdf7dc0037.symmetryCheck
      True.intro R5Supportdf7dc0037.ready
  have verified_boundefbec003bNoRowFive :=
    shapeCertified R5Supportefbec003b.shape R5Supportefbec003b.R5Supportefbec003b_valid R5Supportefbec003b.symmetryCheck
      ⟨(verified_boundebae8003aNoRowFive), (verified_bounde79e40039NoRowFive), (remove_row_five_bound (verified_boundaebac002b)), (verified_bound6db6c001bNoRowFive), (verified_boundefb00003bNoRowFive), (verified_boundaeb00002bNoRowFive), (remove_row_five_bound (verified_boundaeba40029)), (remove_row_five_bound (verified_bound8eba4002b)), True.intro⟩ certifiedR5Supportefbec003b
  have verified_boundbefbc002fNoRowFive :=
    shapeCertified R5Supportbefbc002f.shape R5Supportbefbc002f.R5Supportbefbc002f_valid R5Supportbefbc002f.symmetryCheck
      ⟨(remove_row_five_bound (verified_boundaebac002b)), (verified_bound3cf3c000fNoRowFive), (verified_boundaeb00002bNoRowFive), (verified_bound3cf00000fNoRowFive), (remove_row_five_bound (verified_boundaeba40029)), (remove_row_five_bound (verified_bound8eba4002b)), True.intro⟩ certifiedR5Supportbefbc002f
  have verified_bound7df7c001fNoRowFive :=
    shapeCertified R5Support7df7c001f.shape R5Support7df7c001f.R5Support7df7c001f_valid R5Support7df7c001f.symmetryCheck
      ⟨(verified_bound6db6c001bNoRowFive), (verified_bound3cf3c000fNoRowFive), (verified_bound7df00001fNoRowFive), (verified_bound3cf00000fNoRowFive), True.intro⟩ certifiedR5Support7df7c001f
  have verified_boundffffc003fNoRowFive :=
    shapeCertified SecondOmitOne.shape SecondOmitOne.SecondOmitOne_valid SecondOmitOne.symmetryCheck
      ⟨(verified_boundefbec003bNoRowFive), (verified_bounddf7dc0037NoRowFive), (verified_boundbefbc002fNoRowFive), (verified_bound7df7c001fNoRowFive), (verified_boundebae8003aNoRowFive), (verified_bounde79e40039NoRowFive), (remove_row_five_bound (verified_boundaebac002b)), (verified_bound6db6c001bNoRowFive), (verified_bound3cf3c000fNoRowFive), (verified_boundefb00003bNoRowFive), (verified_bound7df00001fNoRowFive), (verified_boundaeb00002bNoRowFive), (verified_bound3cf00000fNoRowFive), (remove_row_five_bound (verified_boundaeba40029)), (remove_row_five_bound (verified_bound8eba4002b)), True.intro⟩ SecondOmitOne.ready
  exact lower_from_restricted_cases verified_bound1f7c07df verified_bound1f7df7dfNoRowTwo verified_boundffffc003fNoRowFive C basis one valid

end PEqualNP.Outside.V_meta_125030__k15_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_125030__k15_aux

theorem PEqualNP.Outside.V_meta_125030__k15 :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C → 15 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_125030__k15_aux.Witness.upper, PEqualNP.Outside.V_meta_125030__k15_aux.checkedLowerCompact⟩
