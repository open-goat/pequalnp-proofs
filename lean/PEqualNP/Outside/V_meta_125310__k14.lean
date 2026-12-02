import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_125310__k14_aux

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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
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

abbrev W := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w : W) : ℕ := w.1
abbrev W.lo (w : W) : ℕ := w.2.1
abbrev W.hi (w : W) : ℕ := w.2.2.1
abbrev W.s0 (w : W) : ℕ := w.2.2.2.1
abbrev W.s1 (w : W) : ℕ := w.2.2.2.2.1
abbrev W.a (w : W) : ℕ := w.2.2.2.2.2.1
abbrev W.b (w : W) : ℕ := w.2.2.2.2.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2.2.2.2.2

abbrev St := ℕ × ℕ × List W
abbrev St.ls (w : St) : ℕ := w.1
abbrev St.pz (w : St) : ℕ := w.2.1
abbrev St.ws (w : St) : List W := w.2.2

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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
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

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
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

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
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

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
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
  unfold bOne bOneL bOneG kidsBOne rOfW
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
  unfold uOne uOneL uOneG kidsUOne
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
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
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

def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
lemma WWF.hlo {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
lemma WWF.hhi {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
lemma WWF.hs1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
lemma WWF.hs0 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
lemma WWF.ha {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
lemma WWF.hb {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
lemma WWF.hc {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2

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
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1, ha.hlo, ha.hhi]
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
    exact ⟨Nat.pow_pos (by decide : 0 < 64), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 4969973070

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (4969973070 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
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

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)


end CircP

structure SearchData where
  dom : ℕ
  target : ℕ
  other : ℕ
  pairs : ℕ
  guard : ℕ
  start : ℕ
  budget : ℕ
  lanes : List (ℕ × ℕ)
  inputs : List ℕ

def searchDataSound (d : SearchData) : Bool :=
  checkNodeS d.dom d.target d.other d.pairs d.guard d.start d.budget d.lanes

def checkSearch (d : SearchData) (root : Bool) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  let roots := if root then input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)
    else input.sublists.filter good
  let starts := roots.map (fun l => (⟨0, d.start - sumC l, l⟩ : St))
  starts.all (fun (s : St) => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactSub {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d false) = true) :
    SubRefuteFrom d.dom d.inputs d.budget := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_submatAS h.1 hs h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d true) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_rootFreeS h.1 hs h.2
def searchStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  (input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))

def searchKids (d : SearchData) : List St :=
  (searchStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

def searchLeaf (d : SearchData) (s : St) : Bool :=
  !noptF d.dom d.target d.other d.pairs d.guard 12 s.ls s.pz s.ws

theorem stagedRoot {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (searchStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (searchKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws) = true
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (searchStarts d) ng children

def singleStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  if okRoot d.pairs d.guard d.start d.budget input then
    [⟨0, d.start - sumC input, input⟩]
  else []

theorem starts_single_subset (d : SearchData) : searchStarts d ⊆ singleStarts d := by
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  intro s hs
  change s ∈ ((input.sublists.filter (fun l => reqIn d.dom d.inputs l &&
    okRoot d.pairs d.guard d.start d.budget l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))) at hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl, hgood⟩ := List.mem_filter.mp hl
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true_iff.mp hgood
  have sub : l.Sublist input := List.mem_sublists.mp hl
  have hn : (input.map W.tt).Nodup := by
    dsimp only [input]
    rw [mkInpwA_tt]
    exact dedupNat_nodup _ _ List.nodup_nil
  have covered : input.map W.tt ⊆ l.map W.tt := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
  have same : l = input := sub.eq_of_length_le (by
    simpa only [List.length_map] using hn.length_le_of_subset covered)
  subst l
  change _ ∈ (if okRoot d.pairs d.guard d.start d.budget input then [_] else [])
  simp [hok] <;> exact ⟨rfl, rfl⟩

def singleCheck (d : SearchData) : Bool :=
  (singleStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

def singleKids (d : SearchData) : List St :=
  (singleStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

theorem singleRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true) (h : singleCheck d = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all _ = true
  exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp h s (starts_single_subset d hs))

theorem singleCompact {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && singleCheck d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs :=
  singleRoot hs (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

theorem singleStaged {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (singleStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (singleKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply singleRoot hs hc
  unfold singleCheck
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (singleStarts d) ng children

abbrev packedFrontWire (t lo hi a b : ℕ) : W := ⟨t, lo, hi, Nat.land lo (Nat.xor lo hi), Nat.xor lo hi, a, b, Nat.lor a b⟩
abbrev wordForm0 := packedFrontWire 0xfc003f 0xfffffffffffffff00000000000000000000000000000000000fffffffffffffff 0x707007070070700707007070070700707007070070700707007070070700707007070070700707
abbrev wordForm1 := packedFrontWire 4032 0xfffffffffffffff000000000000000 0x38000380003800038000380003800038000380003800038000380003800038000380003800038
abbrev wordForm2 := packedFrontWire 0x3f000 0xffffffffffffffffffff000000000000000000000000000000 0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0
abbrev wordForm3 := packedFrontWire 0x3f000000 0xffffffffff00000000000000000000000000000000000000000000000000000000000000000 0x7800078000780007800078000780007800078000780007800078000780007800078000780007800
abbrev wordForm4 := packedFrontWire 0x41041041 0xfffff000000000000000 0x8941089410894108941089410894108941089410894108941089410894108941089410894108941
abbrev wordForm5 := packedFrontWire 0x82082082 0xfffff000000000000000000000000000000000000000000000fffff 0x11088110881108811088110881108811088110881108811088110881108811088110881108811088
abbrev wordForm6 := packedFrontWire 0x104104104 0xfffff000000000000000fffff00000000000000000000fffff00000fffff0000000000fffff00000 0x2000020000200002000020000200002000020000200002000020000200002000020000200002000
abbrev wordForm7 := packedFrontWire 0x208208208 0xffffffffff00000000000000000000fffff00000000000000000000fffff0000000000 0x20010200102001020010200102001020010200102001020010200102001020010200102001020010
abbrev wordForm8 := packedFrontWire 0x820820820 0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000 0x80424804248042480424804248042480424804248042480424804248042480424804248042480424
abbrev wordForm9 := packedFrontWire 0x4104107f 0xffffffffffffffffffff 0x8947089470894708947089470894708947089470894708947089470894708947089470894708947
abbrev wordForm10 := packedFrontWire 0xfc0000 0xfffffffffffffff00000000000000000000000000000000000000000000000000 0x700007000070000700007000070000700007000070000700007000070000700007000070000700
abbrev wordForm11 := packedFrontWire 0x82082083f 0xfffff00000000000000000000fffff000000000000000000000000000000fffffffffffffff 0x80427804278042780427804278042780427804278042780427804278042780427804278042780427
abbrev wordForm12 := packedFrontWire 0x104104fc4 0xfffff000000000000000fffff00000000000000000000ffffffffffffffffffff00000fffff00000 0x2038020380203802038020380203802038020380203802038020380203802038020380203802038
abbrev wordForm13 := packedFrontWire 63 0xfffffffffffffff 0x7000070000700007000070000700007000070000700007000070000700007000070000700007
abbrev wordForm14 := packedFrontWire 0x10413f104 0xfffff000000000000000fffff00000ffffffffffffffffffff00000fffff0000000000fffff00000 0x20c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0020c0
abbrev wordForm15 := packedFrontWire 0x41fc1041 0xfffffffffffffff000000000000000000000000000000fffff000000000000000 0x8f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f4108f41
abbrev wordForm16 := packedFrontWire 0x820fe0820 0xfffff00000ffffffffffffffffffff000000000000000000000000000000000000000000000 0x80724807248072480724807248072480724807248072480724807248072480724807248072480724
abbrev wordForm17 := packedFrontWire 0x7f041041 0xffffffffff000000000000000000000000000000000000000000000fffff000000000000000 0xf9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f9410f941
abbrev wordForm18 := packedFrontWire 0xbf082082 0xffffffffff0000000000fffff000000000000000000000000000000000000000000000fffff 0x17888178881788817888178881788817888178881788817888178881788817888178881788817888
abbrev wordForm19 := packedFrontWire 0x3ffc0 0xfffffffffffffffffffffffffffffffffff000000000000000 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8
abbrev wordForm20 := packedFrontWire 0xfc0000000 0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000
abbrev wordForm21 := packedFrontWire 0x3f000fc0 0xffffffffff00000000000000000000000000000000000fffffffffffffff000000000000000 0x7838078380783807838078380783807838078380783807838078380783807838078380783807838
abbrev wordForm22 := packedFrontWire 0xfc0000fc0 0xfffff000000000000000000000000000000000000000000000fffffffffffffff000000000000000 0xf8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038f8038
abbrev wordForm23 := packedFrontWire 0x41041fc1 0xfffffffffffffff000000000000000 0x8979089790897908979089790897908979089790897908979089790897908979089790897908979
abbrev wordForm24 := packedFrontWire 0x20823f208 0xffffffffff0000000000ffffffffffffffffffff000000000000000fffff0000000000 0x200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0200d0
abbrev wordForm25 := packedFrontWire 0xfc1041041 0xfffff0000000000000000000000000000000000000000000000000000000fffff000000000000000 0xf8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941f8941
abbrev wordForm26 := packedFrontWire 0xfe0820820 0xffffffffff00000000000000000000fffff000000000000000000000000000000000000000000000 0xf8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424f8424
abbrev wordForm27 := packedFrontWire 0xffffff03f 0xffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffff 0xfffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7fffc7
abbrev wordForm28 := packedFrontWire 0x410410410 0xfffff0000000000fffff0000000000000000000000000 0x44202442024420244202442024420244202442024420244202442024420244202442024420244202
abbrev wordForm29 := packedFrontWire 0x820820fe0 0xfffff00000000000000000000fffff000000000000000fffffffffffffff000000000000000 0x8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c8043c
abbrev wordForm30 := packedFrontWire 0x3f03f000 0xffffffffff000000000000000ffffffffffffffffffff000000000000000000000000000000 0x78c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0078c0
abbrev wordForm31 := packedFrontWire 0xfc003f000 0xfffff0000000000000000000000000ffffffffffffffffffff000000000000000000000000000000 0xf80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0f80c0
abbrev wordForm32 := packedFrontWire 0x4107f041 0xffffffffffffffffffff0000000000fffff000000000000000 0x89c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1089c1
abbrev wordForm33 := packedFrontWire 0x43f410410 0xffffffffff00000000000000000000fffff0000000000fffff0000000000000000000000000 0x47a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a0247a02
abbrev wordForm34 := packedFrontWire 0xfd0410410 0xfffff000000000000000000000000000000fffff0000000000fffff0000000000000000000000000 0xfc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202fc202
abbrev wordForm35 := packedFrontWire 0xffffc0fff 0xffffffffffffffffffffffffffffff00000000000000000000ffffffffffffffffffffffffffffff 0xfff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3f
abbrev wordForm36 := packedFrontWire 0x410410fd0 0xfffff0000000000fffffffffffffff000000000000000 0x4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a4423a
abbrev wordForm37 := packedFrontWire 0x3f00003f 0xffffffffff00000000000000000000000000000000000000000000000000fffffffffffffff 0x7807078070780707807078070780707807078070780707807078070780707807078070780707807
abbrev wordForm38 := packedFrontWire 0x10410413f 0xfffff000000000000000fffff00000000000000000000fffff00000fffff00000fffffffffffffff 0x2007020070200702007020070200702007020070200702007020070200702007020070200702007
abbrev wordForm39 := packedFrontWire 0x41041043f 0xfffff0000000000fffff0000000000fffffffffffffff 0x44207442074420744207442074420744207442074420744207442074420744207442074420744207
abbrev wordForm40 := packedFrontWire 0x82082fc2 0xfffff00000000000000000000fffffffffffffff0000000000fffff 0x110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8110b8
abbrev wordForm41 := packedFrontWire 0x208208fc8 0xffffffffff00000000000000000000fffff00000ffffffffffffffffffff0000000000 0x20038200382003820038200382003820038200382003820038200382003820038200382003820038
abbrev wordForm42 := packedFrontWire 0x820bf082 0xfffffffffffffffffffffffff0000000000000000000000000fffff 0x110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8110c8
abbrev wordForm43 := packedFrontWire 0x3ffc0000 0xfffffffffffffffffffffffff00000000000000000000000000000000000000000000000000 0x7f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f00
abbrev wordForm44 := packedFrontWire 0x104fc4104 0xfffff0000000000fffffffffffffff000000000000000fffff00000fffff0000000000fffff00000 0x2700027000270002700027000270002700027000270002700027000270002700027000270002700
abbrev wordForm45 := packedFrontWire 0x410fd0410 0xfffffffffffffff00000fffff0000000000fffff0000000000000000000000000 0x44702447024470244702447024470244702447024470244702447024470244702447024470244702
abbrev wordForm46 := packedFrontWire 0x13f104104 0xfffffffffffffff00000fffff00000000000000000000fffff00000fffff0000000000fffff00000 0x7800078000780007800078000780007800078000780007800078000780007800078000780007800
abbrev wordForm47 := packedFrontWire 0x23f208208 0xfffffffffffffff00000000000000000000fffff00000000000000000000fffff0000000000 0x27810278102781027810278102781027810278102781027810278102781027810278102781027810
abbrev wordForm48 := packedFrontWire 0x83f820820 0xffffffffff000000000000000fffff000000000000000000000000000000000000000000000 0x87c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c2487c24
abbrev wordForm49 := packedFrontWire 0x145145145 0xfffff000000000000000fffff00000000000000000000fffff00000ffffffffff00000fffff00000 0xa9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a9410a941
abbrev wordForm50 := packedFrontWire 0x249249249 0xffffffffff00000000000000000000fffff000000000000000ffffffffff0000000000 0x28951289512895128951289512895128951289512895128951289512895128951289512895128951
abbrev wordForm51 := packedFrontWire 0x186186186 0xfffff000000000000000ffffffffff000000000000000fffff00000fffff0000000000ffffffffff 0x13088130881308813088130881308813088130881308813088130881308813088130881308813088
abbrev wordForm52 := packedFrontWire 0x28a28a28a 0xffffffffff00000fffff0000000000fffff00000000000000000000fffff00000fffff 0x31098310983109831098310983109831098310983109831098310983109831098310983109831098
abbrev wordForm53 := packedFrontWire 0x30c30c30c 0xfffff00000fffffffffffffff000000000000000ffffffffff00000fffff00000ffffffffff00000 0x22010220102201022010220102201022010220102201022010220102201022010220102201022010
abbrev wordForm54 := packedFrontWire 0x514514514 0xfffff000000000000000fffff0000000000fffff00000fffffffffffffff0000000000fffff00000 0x46202462024620246202462024620246202462024620246202462024620246202462024620246202
abbrev wordForm55 := packedFrontWire 0x924924924 0xffffffffff0000000000fffff00000fffff0000000000fffff00000fffff0000000000fffff00000 0x82424824248242482424824248242482424824248242482424824248242482424824248242482424
abbrev wordForm56 := packedFrontWire 0x618618618 0xffffffffff000000000000000ffffffffff00000fffff0000000000fffff0000000000 0x64212642126421264212642126421264212642126421264212642126421264212642126421264212
abbrev wordForm57 := packedFrontWire 0xa28a28a28 0xfffffffffffffff0000000000fffff00000fffff00000000000000000000fffff0000000000 0xa0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434a0434
abbrev wordForm58 := packedFrontWire 0xfc0ffffff 0xfffff0000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87fff87ff
abbrev wordForm59 := packedFrontWire 0xefbefbefb 0xfffffffffffffff00000ffffffffffffffffffff00000fffff00000ffffffffff00000fffff 0xfdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdffffdfff
abbrev wordForm60 := packedFrontWire 0xdf7df7df7 0xffffffffff0000000000ffffffffffffffffffff00000ffffffffffffffffffff00000ffffffffff 0xdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffefdffef
abbrev wordForm61 := packedFrontWire 0x41043f410 0xfffffffffffffffffffffffff0000000000000000000000000 0x442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2442c2
abbrev wordForm62 := packedFrontWire 0x82083f820 0xfffff00000000000000000000ffffffffffffffffffff000000000000000000000000000000 0x804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4804e4
abbrev wordForm63 := packedFrontWire 0xfc4104104 0xfffff000000000000000fffff00000000000000000000fffff00000fffff0000000000fffff00000 0xfa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000fa000
abbrev wordForm64 := packedFrontWire 0xc30c30c3 0xfffff000000000000000000000000000000fffff0000000000fffff 0x199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9199c9
abbrev wordForm65 := packedFrontWire 0x492492492 0xfffff00000fffff0000000000fffff00000000000000000000fffff 0x5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a5528a
abbrev wordForm66 := packedFrontWire 0x8a28a28a2 0xfffff000000000000000ffffffffff0000000000000000000000000000000000000000fffff 0x914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac914ac
abbrev wordForm67 := packedFrontWire 0xf7df7df7d 0xfffffffffffffffffffffffff00000fffffffffffffffffffffffffffffffffffffffffffff00000 0xeef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77eef77
abbrev wordForm68 := packedFrontWire 0x20820823f 0xffffffffff00000000000000000000fffff00000000000000000000fffffffffffffff 0x20017200172001720017200172001720017200172001720017200172001720017200172001720017
abbrev wordForm69 := packedFrontWire 0x208fc8208 0xffffffffffffffffffff0000000000fffff00000000000000000000fffff0000000000 0x20710207102071020710207102071020710207102071020710207102071020710207102071020710
abbrev wordForm70 := packedFrontWire 0xfc2082082 0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000fffff 0xf9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088f9088
abbrev wordForm71 := packedFrontWire 0x820820bf 0xfffff00000000000000000000000000000000000fffffffffffffff 0x1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f1108f
abbrev wordForm72 := packedFrontWire 512 0 0x10000100001000010000100001000010000100001000010000100001000010000100001000010
abbrev wordForm73 := packedFrontWire 8192 0 0x80000800008000080000800008000080000800008000080000800008000080000800008000080
abbrev wordForm74 := packedFrontWire 0x82fc2082 0xfffffffffffffff000000000000000000000000000000000000000000000fffff 0x11788117881178811788117881178811788117881178811788117881178811788117881178811788
abbrev wordForm75 := packedFrontWire 0x4000000 0 0x2000020000200002000020000200002000020000200002000020000200002000020000200002000
abbrev wordForm76 := packedFrontWire 0x20000000 0xfffff0000000000000000000000000000000000000000000000000000000000000000000000 0
abbrev wordForm77 := packedFrontWire 0xfc8208208 0xfffff00000ffffffffff00000000000000000000fffff00000000000000000000fffff0000000000 0xf8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010f8010

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'

abbrev allMasks : List ℕ := [2015, 2031, 2038, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3062, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3574, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3830, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3958, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4022, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4086, 4087, 4091, 4093, 4094, 4095]
abbrev allRootW := mkInpwA 68719476735 4969973070 [] INP_ALL
abbrev validRoots := allRootW.sublists.filter
  (fun l => reqIn 68719476735 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered :
    validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper :
  INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 4969973070 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RootFree 68719476735 (inpA m) 13 (inpA m)) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 4969973070 63749503665 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp

abbrev cfg4086_C0 : SearchData := ⟨786627, 524354, 262273, 511, 0, 0, 3, [], (inpA 4086)⟩
abbrev cfg3551_C1 : SearchData := ⟨13086228480, 4429185024, 8657043456, 15, 0, 0, 3, [], (inpA 3551)⟩
abbrev cfg2047_C2 : SearchData := ⟨137280, 131136, 6144, 15, 0, 0, 3, [], (inpA 2047)⟩
abbrev cfg4086_C3 : SearchData := ⟨1835463, 1573190, 262273, 262143, 0, 0, 4, [], (inpA 4086)⟩
abbrev cfg3579_C4 : SearchData := ⟨13086277632, 4429234176, 8657043456, 255, 0, 0, 4, [], (inpA 3579)⟩
abbrev cfg2047_C5 : SearchData := ⟨613564416, 538066944, 75497472, 255, 0, 0, 4, [], (inpA 2047)⟩
abbrev cfg4063_C6 : SearchData := ⟨26843649600, 99392, 26843550208, 1048575, 0, 0, 4, [], (inpA 4063)⟩
abbrev cfg4091_C7 : SearchData := ⟨9663713856, 32832, 9663681024, 255, 0, 0, 4, [], (inpA 4091)⟩
abbrev cfg4095_C8 : SearchData := ⟨637692288, 537018624, 100673664, 1048575, 0, 0, 4, [], (inpA 4095)⟩
abbrev cfg4086_C9 : SearchData := ⟨10918505, 2261064, 8657441, 34359738367, 0, 0, 5, [], (inpA 4086)⟩
abbrev cfg3039_C10 : SearchData := ⟨30534534912, 4429186304, 26105348608, 1048575, 0, 0, 5, [], (inpA 3039)⟩
abbrev cfg3071_C11 : SearchData := ⟨839065650, 537067522, 301998128, 1048575, 0, 0, 5, [], (inpA 3071)⟩
abbrev cfg4091_C12 : SearchData := ⟨852172800, 537591808, 314580992, 1048575, 0, 0, 5, [], (inpA 4091)⟩
abbrev cfg3839_C13 : SearchData := ⟨218104653, 134218060, 83886593, 1048575, 0, 0, 5, [], (inpA 3839)⟩
abbrev cfg4095_C14 : SearchData := ⟨45771, 32842, 12929, 1048575, 0, 0, 5, [], (inpA 4095)⟩
abbrev cfg4095_C15 : SearchData := ⟨104025, 99400, 4625, 1048575, 0, 0, 5, [], (inpA 4095)⟩
abbrev cfg3062_C16 : SearchData := ⟨954207800, 673186824, 281020976, 34359738367, 0, 0, 6, [], (inpA 3062)⟩
abbrev cfg3958_C17 : SearchData := ⟨647651366, 538591238, 109060128, 34359738367, 0, 0, 6, [], (inpA 3958)⟩
abbrev cfg3574_C18 : SearchData := ⟨6923930, 2720778, 4203152, 34359738367, 0, 0, 6, [], (inpA 3574)⟩
abbrev cfg4086_C19 : SearchData := ⟨865491, 590914, 274577, 1073741823, 0, 0, 6, [], (inpA 4086)⟩
abbrev cfg4086_C20 : SearchData := ⟨58902183990, 4833411078, 54068772912, 0xfffffffffffffff, 0, 0, 6, [], (inpA 4086)⟩
abbrev cfg4086_C21 : SearchData := ⟨5059795, 590914, 4468881, 34359738367, 0, 0, 6, [], (inpA 4086)⟩
abbrev cfg4086_C22 : SearchData := ⟨6923930, 2720778, 4203152, 34359738367, 0, 0, 6, [], (inpA 4086)⟩
abbrev cfg4086_C23 : SearchData := ⟨835132529, 537068608, 298063921, 1125899906842623, 0, 0, 6, [], (inpA 4086)⟩
abbrev cfg3039_C24 : SearchData := ⟨32723435520, 4432855040, 28290580480, 34359738367, 0, 0, 6, [], (inpA 3039)⟩
abbrev cfg2015_C25 : SearchData := ⟨54526160000, 537068544, 53989091456, 4294967295, 0, 0, 6, [], (inpA 2015)⟩
abbrev cfg2015_C26 : SearchData := ⟨54526156850, 537067522, 53989089328, 4294967295, 0, 0, 6, [], (inpA 2015)⟩
abbrev cfg3039_C27 : SearchData := ⟨27263080000, 134317120, 27128762880, 34359738367, 0, 0, 6, [], (inpA 3039)⟩
abbrev cfg2015_C28 : SearchData := ⟨40349206848, 4831838528, 35517368320, 1048575, 0, 0, 6, [], (inpA 2015)⟩
abbrev cfg3823_C29 : SearchData := ⟨872418612, 536872196, 335546416, 1048575, 0, 0, 6, [], (inpA 3823)⟩
abbrev cfg3039_C30 : SearchData := ⟨28991141568, 99392, 28991042176, 4294967295, 0, 0, 6, [], (inpA 3039)⟩
abbrev cfg3574_C31 : SearchData := ⟨104025, 99400, 4625, 1048575, 0, 0, 6, [], (inpA 3574)⟩
abbrev cfg3067_C32 : SearchData := ⟨104025, 99400, 4625, 1048575, 0, 0, 6, [], (inpA 3067)⟩
abbrev cfg3067_C33 : SearchData := ⟨108186, 99338, 8848, 1048575, 0, 0, 6, [], (inpA 3067)⟩
abbrev cfg4079_C34 : SearchData := ⟨855850176, 537068608, 318781568, 34359738367, 0, 0, 6, [], (inpA 4079)⟩
abbrev cfg3071_C35 : SearchData := ⟨27263080000, 134317120, 27128762880, 34359738367, 0, 0, 6, [], (inpA 3071)⟩
abbrev cfg2047_C36 : SearchData := ⟨596379875, 537395266, 58984609, 4294967295, 0, 0, 6, [], (inpA 2047)⟩
abbrev cfg4063_C37 : SearchData := ⟨49073359680, 4966056256, 44107303424, 34359738367, 0, 0, 6, [], (inpA 4063)⟩
abbrev cfg2047_C38 : SearchData := ⟨630458688, 537919808, 92538880, 1048575, 0, 0, 6, [], (inpA 2047)⟩
abbrev cfg2047_C39 : SearchData := ⟨637689894, 537018374, 100671520, 1048575, 0, 0, 6, [], (inpA 2047)⟩
abbrev cfg3071_C40 : SearchData := ⟨32723435520, 4432855040, 28290580480, 34359738367, 0, 0, 6, [], (inpA 3071)⟩
abbrev cfg4063_C41 : SearchData := ⟨27917395610, 99338, 27917296272, 34359738367, 32, 33, 6, [(27917393946,5)], (inpA 4063)⟩
abbrev cfg4063_C42 : SearchData := ⟨14176748365, 4429185356, 9747563009, 68719476735, 0, 0, 6, [], (inpA 4063)⟩
abbrev cfg3839_C43 : SearchData := ⟨31138633536, 4295083328, 26843550208, 34359738367, 0, 0, 6, [], (inpA 3839)⟩
abbrev cfg4091_C44 : SearchData := ⟨939757112, 671319048, 268438064, 34359738367, 0, 0, 6, [], (inpA 4091)⟩
abbrev cfg4095_C45 : SearchData := ⟨654473664, 537018688, 117454976, 34359738367, 2080, 2144, 6, [(620910912,6), (637692288,5)], (inpA 4095)⟩
abbrev cfg4095_C46 : SearchData := ⟨62415, 49486, 12929, 34359738367, 0, 0, 6, [], (inpA 4095)⟩
abbrev cfg2038_C47 : SearchData := ⟨851971250, 537396226, 314575024, 4294967295, 0, 0, 7, [], (inpA 2038)⟩
abbrev cfg3958_C48 : SearchData := ⟨13315250, 721922, 12593328, 34359738367, 0, 0, 7, [], (inpA 3958)⟩
abbrev cfg4086_C49 : SearchData := ⟨9387251, 721986, 8665265, 0x3fffffffffffff, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg4086_C50 : SearchData := ⟨1930711, 1656134, 274577, 0x3fffffffffffff, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg4086_C51 : SearchData := ⟨766774125, 674234700, 92539425, 0xffffffffffffffff, 8521760, 9054305, 7, [(630458725,6), (698616425,6), (749731884,5), (3408717,5)], (inpA 4086)⟩
abbrev cfg4086_C52 : SearchData := ⟨7190235, 2720842, 4469393, 0xffffffffffffffff, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg4086_C53 : SearchData := ⟨7989150, 3785998, 4203152, 0x7fffffffffffff, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg4086_C54 : SearchData := ⟨307049683, 590914, 306458769, 35184372088831, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg4086_C55 : SearchData := ⟨443131546, 136938506, 306193040, 0xffffffffffffff, 0, 0, 7, [], (inpA 4086)⟩
abbrev cfg2015_C56 : SearchData := ⟨53435636800, 537068608, 52898568192, 34359738367, 0, 0, 7, [], (inpA 2015)⟩
abbrev cfg2038_C57 : SearchData := ⟨9320640, 655424, 8665216, 262143, 0, 0, 7, [], (inpA 2038)⟩
abbrev cfg3551_C58 : SearchData := ⟨14176748365, 4429185356, 9747563009, 68719476735, 0, 0, 7, [], (inpA 3551)⟩
abbrev cfg3062_C59 : SearchData := ⟨988520448, 673939456, 314580992, 34359738367, 0, 0, 7, [], (inpA 3062)⟩
abbrev cfg3581_C60 : SearchData := ⟨419534400, 134317120, 285217280, 1048575, 0, 0, 7, [], (inpA 3581)⟩
abbrev cfg4029_C61 : SearchData := ⟨2929344, 2654272, 275072, 1048575, 0, 0, 7, [], (inpA 4029)⟩
abbrev cfg3807_C62 : SearchData := ⟨31625170944, 4429299712, 27195871232, 34359738367, 0, 0, 7, [], (inpA 3807)⟩
abbrev cfg3835_C63 : SearchData := ⟨251720640, 134267200, 117453440, 34359738367, 0, 0, 7, [], (inpA 3835)⟩
abbrev cfg3579_C64 : SearchData := ⟨27263080000, 134317120, 27128762880, 34359738367, 0, 0, 7, [], (inpA 3579)⟩
abbrev cfg3574_C65 : SearchData := ⟨721423083, 671088714, 50334369, 34359738367, 0, 0, 7, [], (inpA 3574)⟩
abbrev cfg3807_C66 : SearchData := ⟨49392312366, 4295147534, 45097164832, 34359738367, 0, 0, 7, [], (inpA 3807)⟩
abbrev cfg3579_C67 : SearchData := ⟨30534647836, 4429299724, 26105348112, 34359738367, 32, 34, 7, [(13086277632,5)], (inpA 3579)⟩
abbrev cfg3835_C68 : SearchData := ⟨224694, 214278, 10416, 34359738367, 2080, 2210, 7, [(155686,5), (90134,5)], (inpA 3835)⟩
abbrev cfg3831_C69 : SearchData := ⟨7989120, 3785984, 4203136, 4294967295, 0, 0, 7, [], (inpA 3831)⟩
abbrev cfg4086_C70 : SearchData := ⟨1006636860, 671089932, 335546928, 68719476735, 8521760, 8788130, 7, [(738197548,5), (1820,5), (939527736,6), (872418612,6)], (inpA 4086)⟩
abbrev cfg4063_C71 : SearchData := ⟨63265546240, 673939456, 62591606784, 0x7fffffffffffffff, 32, 32, 7, [(28360417280,7)], (inpA 4063)⟩
abbrev cfg4063_C72 : SearchData := ⟨62159822400, 671319104, 61488503296, 0x7fffffffffffffff, 32, 32, 7, [(27263080000,7)], (inpA 4063)⟩
abbrev cfg4063_C73 : SearchData := ⟨31625172800, 4429301056, 27195871744, 0xffffffffffffffff, 0, 0, 7, [], (inpA 4063)⟩
abbrev cfg4063_C74 : SearchData := ⟨31146235712, 4298229056, 26848006656, 0x7fffffffffffffff, 0, 0, 7, [], (inpA 4063)⟩
abbrev cfg3839_C75 : SearchData := ⟨664537536, 538444096, 126093440, 34359738367, 2080, 2275, 7, [(613416960,4), (603982080,4)], (inpA 3839)⟩
abbrev cfg4031_C76 : SearchData := ⟨11983680, 3326272, 8657408, 34359738367, 32, 32, 7, [(10918464,7)], (inpA 4031)⟩
abbrev cfg4093_C77 : SearchData := ⟨27263080000, 134317120, 27128762880, 34359738367, 32, 32, 7, [(419534400,7)], (inpA 4093)⟩
abbrev cfg3839_C78 : SearchData := ⟨162279, 147782, 14497, 68719476735, 0, 0, 7, [], (inpA 3839)⟩
abbrev cfg4095_C79 : SearchData := ⟨766774080, 674234688, 92539392, 68719476735, 8521760, 8788065, 7, [(630458688,6), (749734656,6), (698616384,6), (221512512,6)], (inpA 4095)⟩
abbrev cfg3062_C80 : SearchData := ⟨1022365500, 674235660, 348129840, 0xffffffffffffffff, 32, 33, 8, [(954207800,7)], (inpA 3062)⟩
abbrev cfg3830_C81 : SearchData := ⟨920346678, 538656774, 381689904, 0xffffffffffffffff, 32, 33, 8, [(647651366,7)], (inpA 3830)⟩
abbrev cfg3830_C82 : SearchData := ⟨6125015, 1656134, 4468881, 0x7fffffffffffffff, 0, 0, 8, [], (inpA 3830)⟩
abbrev cfg3958_C83 : SearchData := ⟨647653798, 538591494, 109062304, 0xffffffffffffff, 32, 33, 8, [(647651366,7)], (inpA 3958)⟩
abbrev cfg4086_C84 : SearchData := ⟨58902187446, 4833412358, 54068775088, 0xffffffffffffffffffffffff, 34905131040, 39217936674, 8, [(886050100,6), (579338274,4), (5768598,5), (4719762,4), (58902183990,7), (613416996,4)], (inpA 4086)⟩
abbrev cfg4086_C85 : SearchData := ⟨971480697, 673416264, 298064433, 0x7ffffffffffffffffffffffff, 545392672, 613034084, 8, [(2359881,4), (835132529,7), (954207800,6), (10918505,6), (6293016,4)], (inpA 4086)⟩
abbrev cfg4022_C86 : SearchData := ⟨251659215, 134218062, 117441153, 68719476735, 32, 33, 8, [(184550091,7)], (inpA 4022)⟩
abbrev cfg3574_C87 : SearchData := ⟨237177, 230472, 6705, 68719476735, 32, 33, 8, [(104025,7)], (inpA 3574)⟩
abbrev cfg3067_C88 : SearchData := ⟨112347, 99402, 12945, 68719476735, 2080, 2145, 8, [(108186,7), (104025,7)], (inpA 3067)⟩
abbrev cfg3574_C89 : SearchData := ⟨30541874944, 4432332032, 26109542912, 68719476735, 32, 33, 8, [(477103872,7)], (inpA 3574)⟩
abbrev cfg3830_C90 : SearchData := ⟨10385856, 1720640, 8665216, 68719476735, 0, 0, 8, [], (inpA 3830)⟩
abbrev cfg3830_C91 : SearchData := ⟨14380416, 1787136, 12593280, 34359738367, 0, 0, 8, [], (inpA 3830)⟩
abbrev cfg4094_C92 : SearchData := ⟨212211, 197698, 14513, 34359738367, 2080, 2145, 8, [(79059,7), (208050,7)], (inpA 4094)⟩
abbrev cfg3551_C93 : SearchData := ⟨63265312384, 673711104, 62591601280, 0x7fffffffffffff, 133152, 137313, 8, [(61083749888,7), (28360312448,7), (63265308672,7)], (inpA 3551)⟩
abbrev cfg3039_C94 : SearchData := ⟨63250108090, 671089674, 62579018416, 0x7fffffffffffff, 0, 0, 8, [], (inpA 3039)⟩
abbrev cfg3935_C95 : SearchData := ⟨63250341946, 671318026, 62579023920, 0x7fffffffffffffff, 0, 0, 8, [], (inpA 3935)⟩
abbrev cfg3935_C96 : SearchData := ⟨58888249398, 4832051206, 54056198192, 0x7fffffffffffffff, 0, 0, 8, [], (inpA 3935)⟩
abbrev cfg3999_C97 : SearchData := ⟨49073359725, 4966056268, 44107303457, 0x7fffffffffffffff, 0, 0, 8, [], (inpA 3999)⟩
abbrev cfg3039_C98 : SearchData := ⟨32723558400, 4432969728, 28290588672, 0xffffffffffffffff, 2080, 2145, 8, [(28360417280,7), (32723435520,7)], (inpA 3039)⟩
abbrev cfg3039_C99 : SearchData := ⟨58888252800, 4832052480, 54056200320, 0x7fffffffffffffff, 2080, 2146, 8, [(56706993408,6), (54526160000,7)], (inpA 3039)⟩
abbrev cfg3039_C100 : SearchData := ⟨31625172800, 4429301056, 27195871744, 0xffffffffffffffff, 2080, 2146, 8, [(30534534912,6), (27263080000,7)], (inpA 3039)⟩
abbrev cfg3551_C101 : SearchData := ⟨31632773120, 4432445440, 27200327680, 0x7fffffffffffffff, 32, 36, 8, [(13086228480,4)], (inpA 3551)⟩
abbrev cfg3958_C102 : SearchData := ⟨32715573150, 4429186318, 28286386832, 0x7fffffffffffffff, 32, 32, 8, [(23991420310,8)], (inpA 3958)⟩
abbrev cfg3958_C103 : SearchData := ⟨32723558400, 4432969728, 28290588672, 0xffffffffffffffff, 32, 32, 8, [(23997276160,8)], (inpA 3958)⟩
abbrev cfg3830_C104 : SearchData := ⟨42530245095, 4831838534, 37698406561, 0xfffffffffffffff, 0, 0, 8, [], (inpA 3830)⟩
abbrev cfg3831_C105 : SearchData := ⟨41886316992, 4296687936, 37589629056, 0x7fffffffffffffff, 0, 0, 8, [], (inpA 3831)⟩
abbrev cfg4079_C106 : SearchData := ⟨869219520, 537592896, 331626624, 0xfffffffffffffff, 34905131040, 39267477793, 8, [(869010624,7), (805309440,4), (852172800,6), (855850176,7), (579338240,4), (553650240,4)], (inpA 4079)⟩
abbrev cfg4063_C107 : SearchData := ⟨49073359725, 4966056268, 44107303457, 0x7fffffffffffffff, 34905131040, 39217932449, 8, [(49073359680,7), (40349206848,6), (14176748352,6), (39258685440,4), (49073356845,7), (13086228480,4)], (inpA 4063)⟩
abbrev cfg4063_C108 : SearchData := ⟨32723558400, 4432969728, 28290588672, 0xffffffffffffffff, 2080, 2337, 8, [(28360417280,7), (13086228480,4)], (inpA 4063)⟩
abbrev cfg4091_C109 : SearchData := ⟨654473703, 537018694, 117455009, 0x7fffffffffffffff, 34905131040, 39217928419, 8, [(155686,5), (153920,5), (654471207,7), (139298,4), (654473664,7), (137280,4)], (inpA 4091)⟩
abbrev cfg4086_C110 : SearchData := ⟨16361718720, 4432855360, 11928863360, 0x7fffffffffffffff, 8521760, 9586914, 8, [(221512512,6), (1835456,5), (2359872,4), (786624,4)], (inpA 4086)⟩
abbrev cfg3839_C111 : SearchData := ⟨57797729600, 4832052544, 52965677056, 0xffffffffffffffff, 545392672, 580008225, 8, [(56908537152,7), (39258685440,4), (39258832896,5), (603982080,4), (620910912,6)], (inpA 3839)⟩
abbrev cfg4091_C112 : SearchData := ⟨31625172800, 4429301056, 27195871744, 0xffffffffffffffff, 133152, 145633, 8, [(30534649600,7), (54080,5), (104000,5)], (inpA 4091)⟩
abbrev cfg4091_C113 : SearchData := ⟨956538489, 671319112, 285219377, 0xffffffffffffffff, 545392672, 579487844, 8, [(137280,4), (939757112,7), (37440,4), (104025,6), (822287424,6)], (inpA 4091)⟩
abbrev cfg2047_C114 : SearchData := ⟨664537536, 538444096, 126093440, 34359738367, 2080, 2145, 8, [(647498112,7), (630458688,7)], (inpA 2047)⟩
abbrev cfg4063_C115 : SearchData := ⟨31146235741, 4298229068, 26848006673, 0x7ffffffffffffffffffffffff, 32, 32, 8, [(31146235712,8)], (inpA 4063)⟩
abbrev cfg4086_C116 : SearchData := ⟨10452471, 1787206, 8665265, 0x3ffffffffffffffffffffff, 545392672, 562698401, 9, [(1930711,8), (9120946,7), (9387251,8), (865491,7), (10186166,8)], (inpA 4086)⟩
abbrev cfg4086_C117 : SearchData := ⟨443397851, 136938570, 306459281, 0x3ffffffffffffffffffffff, 545392672, 562698401, 9, [(443131546,8), (6923930,7), (7190235,8), (5059795,7), (307049683,8)], (inpA 4086)⟩
abbrev cfg4086_C118 : SearchData := ⟨50176122926, 4969906190, 45206216736, 0xffffffffffffffffffffffff, 2080, 2209, 9, [(783999022,8), (647651366,7)], (inpA 4086)⟩
abbrev cfg2015_C119 : SearchData := ⟨42540468672, 4833411392, 37707057280, 0xfffffffffffffff, 2080, 2210, 9, [(40349206848,7), (41449684992,7)], (inpA 2015)⟩
abbrev cfg3583_C120 : SearchData := ⟨245499, 230474, 15025, 0xffffffffffffff, 2080, 2209, 9, [(178923,8), (104025,7)], (inpA 3583)⟩
abbrev cfg3999_C121 : SearchData := ⟨51254397935, 4966056270, 46288341665, 0xffffffffffffffffffffffff, 133152, 137313, 10, [(49073359725,9), (46892321515,9), (16357786575,9)], (inpA 3999)⟩
abbrev cfg3935_C122 : SearchData := ⟨67612434494, 4966301710, 62646132784, 0xfffffffffffffffffffffffff, 133152, 137313, 10, [(58888249398,9), (63250341946,9), (32715694110,9)], (inpA 3935)⟩
abbrev cfg2015_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 35, 13, [(42540468672,10)], (inpA 2015)⟩
abbrev cfg2031_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(41439723558,8)], (inpA 2031)⟩
abbrev cfg2038_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853284, 13, [(1022365500,9), (851971250,8), (9320640,8), (637689894,8)], (inpA 2038)⟩
abbrev cfg2039_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(9320640,8)], (inpA 2039)⟩
abbrev cfg2043_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(886263040,9)], (inpA 2043)⟩
abbrev cfg2045_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(145635,8)], (inpA 2045)⟩
abbrev cfg2046_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(838864050,8)], (inpA 2046)⟩
abbrev cfg2047_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(664537536,9)], (inpA 2047)⟩
abbrev cfg3039_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 545392672, 613828900, 13, [(31625172800,9), (63265312384,9), (58888252800,9), (27917395610,8), (32723558400,9)], (inpA 3039)⟩
abbrev w3039x0 : W := wordForm0 4097 0
abbrev w3039x1 : W := wordForm1 0x1000000 0
abbrev w3039x2 : W := wordForm2 64 0
abbrev w3039x3 : W := wordForm3 0x40000 0
abbrev w3039x4 : W := wordForm4 0x1041040 0
abbrev w3039x5 : W := wordForm5 1 0
abbrev w3039x6 : W := wordForm6 0x40040 0
abbrev w3039x7 : W := wordForm7 4096 0
abbrev w3039x8 : W := wordForm8 0x1040001 0
abbrev w3039x9 : W := wordForm9 0x1001040 0
abbrev w3039x10 : W := wordForm10 0x41001 0
abbrev w3039x11 : W := wordForm11 0x1000001 0
abbrev w3039x12 : W := wordForm12 0 0
abbrev w3039x13 : W := wordForm13 0x1001041 0
abbrev w3039x14 : W := wordForm14 64 0
abbrev w3039x15 : W := wordForm15 0x41000 0
abbrev w3039x16 : W := wordForm16 0x40001 0
abbrev w3039x17 : W := wordForm17 0x40000 0
abbrev w3039x18 : W := wordForm18 0 0
abbrev frontier3039 : List St := [⟨0xfc003f, 0x20820820, [w3039x0, w3039x1, w3039x2, w3039x3, w3039x4, w3039x5, w3039x6, w3039x7, w3039x8]⟩,
  ⟨0x4104107f, 0x20820820, [w3039x9, w3039x1, w3039x2, w3039x10, w3039x3, w3039x5, w3039x6, w3039x7, w3039x8]⟩,
  ⟨0x82082083f, 0x20820820, [w3039x11, w3039x1, w3039x2, w3039x10, w3039x3, w3039x4, w3039x5, w3039x6, w3039x7]⟩,
  ⟨0x104104fc4, 0x20820820, [w3039x12, w3039x13, w3039x2, w3039x10, w3039x3, w3039x4, w3039x5, w3039x7, w3039x8]⟩,
  ⟨0x10413f104, 0x20820820, [w3039x14, w3039x13, w3039x1, w3039x10, w3039x3, w3039x4, w3039x5, w3039x7, w3039x8]⟩,
  ⟨0x41fc1041, 0x20820820, [w3039x15, w3039x13, w3039x1, w3039x2, w3039x3, w3039x5, w3039x6, w3039x7, w3039x8]⟩,
  ⟨0x820fe0820, 0x20820820, [w3039x16, w3039x13, w3039x1, w3039x2, w3039x3, w3039x4, w3039x5, w3039x6, w3039x7]⟩,
  ⟨0x7f041041, 0x20820820, [w3039x17, w3039x13, w3039x1, w3039x2, w3039x10, w3039x5, w3039x6, w3039x7, w3039x8]⟩,
  ⟨0xbf082082, 0x20820820, [w3039x18, w3039x13, w3039x1, w3039x2, w3039x10, w3039x4, w3039x6, w3039x7, w3039x8]⟩]
abbrev cfg3055_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(851971200,8)], (inpA 3055)⟩
abbrev cfg3062_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9849189, 13, [(108186,8), (851971250,8), (1022365500,9), (988520448,8)], (inpA 3062)⟩
abbrev w3062x0 : W := wordForm19 0 0
abbrev w3062x1 : W := wordForm1 0x40000 0
abbrev w3062x2 : W := wordForm3 1 0
abbrev w3062x3 : W := wordForm20 0x41041 0
abbrev w3062x4 : W := wordForm4 0x41041 0
abbrev w3062x5 : W := wordForm5 4096 0
abbrev w3062x6 : W := wordForm6 0x40041 0
abbrev w3062x7 : W := wordForm7 64 0
abbrev w3062x8 : W := wordForm8 1 0
abbrev w3062x9 : W := wordForm21 0 0
abbrev w3062x10 : W := wordForm2 4160 0
abbrev w3062x11 : W := wordForm22 0x40000 0
abbrev w3062x12 : W := wordForm23 0x40000 0
abbrev w3062x13 : W := wordForm12 0x40000 0
abbrev w3062x14 : W := wordForm14 64 0
abbrev w3062x15 : W := wordForm24 64 0
abbrev w3062x16 : W := wordForm17 1 0
abbrev w3062x17 : W := wordForm25 0x41041 0
abbrev w3062x18 : W := wordForm26 1 0
abbrev w3062x19 : W := wordForm27 0 0x40000
abbrev frontier3062 : List St := [⟨0x3ffc0, 0x820820, [w3062x0, w3062x1, w3062x2, w3062x3, w3062x4, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0x3f000fc0, 0x820820, [w3062x9, w3062x1, w3062x10, w3062x3, w3062x4, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0xfc0000fc0, 0x820820, [w3062x11, w3062x1, w3062x10, w3062x2, w3062x4, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0x41041fc1, 0x820820, [w3062x12, w3062x1, w3062x10, w3062x2, w3062x3, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0x104104fc4, 0x860820, [w3062x13, w3062x10, w3062x2, w3062x3, w3062x4, w3062x5, w3062x7, w3062x8]⟩,
  ⟨0x104104fc4, 0x820820, [w3062x13, w3062x1, w3062x10, w3062x2, w3062x3, w3062x4, w3062x5, w3062x7, w3062x8]⟩,
  ⟨0x10413f104, 0x860820, [w3062x14, w3062x1, w3062x2, w3062x3, w3062x4, w3062x5, w3062x7, w3062x8]⟩,
  ⟨0x20823f208, 0x860820, [w3062x15, w3062x1, w3062x2, w3062x3, w3062x4, w3062x5, w3062x6, w3062x8]⟩,
  ⟨0x7f041041, 0x860820, [w3062x16, w3062x1, w3062x10, w3062x3, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0xfc1041041, 0x860820, [w3062x17, w3062x1, w3062x10, w3062x2, w3062x5, w3062x6, w3062x7, w3062x8]⟩,
  ⟨0xfe0820820, 0x860820, [w3062x18, w3062x1, w3062x10, w3062x2, w3062x4, w3062x5, w3062x6, w3062x7]⟩,
  ⟨0xffffff03f, 0x820820, [w3062x19, w3062x10, w3062x2, w3062x3, w3062x4, w3062x5, w3062x6, w3062x7, w3062x8]⟩]
abbrev cfg3063_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(851971200,8)], (inpA 3063)⟩
abbrev cfg3067_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(112347,9)], (inpA 3067)⟩
abbrev cfg3069_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(954207744,8)], (inpA 3069)⟩
abbrev cfg3070_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(838864050,8)], (inpA 3070)⟩
abbrev cfg3071_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(988286592,9)], (inpA 3071)⟩
abbrev cfg3551_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 545392672, 630348069, 13, [(27263080000,8), (31632773120,9), (14176748365,8), (63265312384,9), (26850203200,8)], (inpA 3551)⟩
abbrev cfg3567_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(30534534912,8)], (inpA 3567)⟩
abbrev cfg3574_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 2233928386592, 2651698907428, 13, [(237177,9), (30541874944,9), (754977645,9), (988520506,9), (503439390,8), (988286592,8), (218104653,7)], (inpA 3574)⟩
abbrev cfg3575_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853350, 13, [(221512512,7), (6923904,7), (732695232,8), (15270993920,8)], (inpA 3575)⟩
abbrev cfg3579_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 10115430, 13, [(218157888,7), (27263080000,8), (30534647836,8), (108186,7)], (inpA 3579)⟩
abbrev cfg3581_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(419534400,8)], (inpA 3581)⟩
abbrev cfg3582_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853350, 13, [(218104653,7), (108186,7), (721423083,8), (15267323918,8)], (inpA 3582)⟩
abbrev cfg3583_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 35, 13, [(245499,10)], (inpA 3583)⟩
abbrev cfg3807_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853349, 13, [(56908537152,8), (47994372096,7), (31625170944,8), (49392312366,8)], (inpA 3807)⟩
abbrev cfg3823_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 10119590, 13, [(41449684992,7), (14176748352,7), (40349206848,7), (872418612,7)], (inpA 3823)⟩
abbrev cfg3830_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 34905131040, 39268272420, 13, [(920346678,9), (10385856,9), (14380416,9), (6125015,9), (766774080,9), (42530245095,9)], (inpA 3830)⟩
abbrev cfg3831_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853222, 13, [(47994372096,7), (41886316992,9), (7989120,8), (664537536,8)], (inpA 3831)⟩
abbrev cfg3835_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853349, 13, [(56908537152,8), (637689894,7), (224694,8), (251720640,8)], (inpA 3835)⟩
abbrev cfg3837_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 10115494, 13, [(477103872,7), (221512512,7), (7722816,8), (620910912,7)], (inpA 3837)⟩
abbrev cfg3838_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9853222, 13, [(47982837804,7), (41876093415,9), (124830,8), (654313959,8)], (inpA 3838)⟩
abbrev cfg3839_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 545392672, 647383396, 13, [(57797729600,9), (10385856,8), (16357786575,9), (664537536,8), (47994372096,7)], (inpA 3839)⟩
abbrev cfg3935_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 34, 13, [(67612434494,11)], (inpA 3935)⟩
abbrev cfg3951_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(587204835,8)], (inpA 3951)⟩
abbrev cfg3958_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 34905131040, 39268534629, 13, [(852172850,8), (79059,8), (647653798,9), (208050,8), (32723558400,9), (32715573150,9)], (inpA 3958)⟩
abbrev w3958x0 : W := wordForm19 0 0
abbrev w3958x1 : W := wordForm2 0x40000000 0
abbrev w3958x2 : W := wordForm3 0x40040 0
abbrev w3958x3 : W := wordForm20 0x41041 0
abbrev w3958x4 : W := wordForm4 0x41041001 0
abbrev w3958x5 : W := wordForm6 0x40041 0
abbrev w3958x6 : W := wordForm7 0x41041 0
abbrev w3958x7 : W := wordForm28 4096 0
abbrev w3958x8 : W := wordForm8 0x41000040 0
abbrev w3958x9 : W := wordForm29 0x1000000 0
abbrev w3958x10 : W := wordForm30 0 0
abbrev w3958x11 : W := wordForm1 0x1000001 0
abbrev w3958x12 : W := wordForm31 0 0
abbrev w3958x13 : W := wordForm32 0x40000000 0
abbrev w3958x14 : W := wordForm17 0x40000 0
abbrev w3958x15 : W := wordForm33 0 0
abbrev w3958x16 : W := wordForm25 0x41001 0
abbrev w3958x17 : W := wordForm34 4096 0
abbrev w3958x18 : W := wordForm26 64 0
abbrev w3958x19 : W := wordForm35 0 0x40000000
abbrev frontier3958 : List St := [⟨0x3ffc0, 0x821820820, [w3958x0, w3958x1, w3958x2, w3958x3, w3958x4, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0x820820fe0, 0x861820820, [w3958x9, w3958x1, w3958x2, w3958x3, w3958x4, w3958x5, w3958x6, w3958x7]⟩,
  ⟨0x3f03f000, 0x821820820, [w3958x10, w3958x1, w3958x11, w3958x3, w3958x4, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0xfc003f000, 0x821820820, [w3958x12, w3958x1, w3958x11, w3958x2, w3958x4, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0x4107f041, 0x861820820, [w3958x13, w3958x11, w3958x2, w3958x3, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0x4107f041, 0x821820820, [w3958x13, w3958x1, w3958x11, w3958x2, w3958x3, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0x7f041041, 0x861820820, [w3958x14, w3958x11, w3958x1, w3958x3, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0x43f410410, 0x861820820, [w3958x15, w3958x11, w3958x1, w3958x3, w3958x4, w3958x5, w3958x6, w3958x8]⟩,
  ⟨0xfc1041041, 0x861820820, [w3958x16, w3958x11, w3958x1, w3958x2, w3958x5, w3958x6, w3958x7, w3958x8]⟩,
  ⟨0xfd0410410, 0x861820820, [w3958x17, w3958x11, w3958x1, w3958x2, w3958x4, w3958x5, w3958x6, w3958x8]⟩,
  ⟨0xfe0820820, 0x861820820, [w3958x18, w3958x11, w3958x1, w3958x2, w3958x4, w3958x5, w3958x6, w3958x7]⟩,
  ⟨0xffffc0fff, 0x821820820, [w3958x19, w3958x11, w3958x2, w3958x3, w3958x4, w3958x5, w3958x6, w3958x7, w3958x8]⟩]
abbrev cfg3959_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(13315200,8)], (inpA 3959)⟩
abbrev cfg3963_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(145635,8)], (inpA 3963)⟩
abbrev cfg3965_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(9320640,8)], (inpA 3965)⟩
abbrev cfg3966_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(208050,8)], (inpA 3966)⟩
abbrev cfg3967_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(13581504,9)], (inpA 3967)⟩
abbrev cfg3999_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 34, 13, [(51254397935,11)], (inpA 3999)⟩
abbrev cfg4015_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(596379840,8)], (inpA 4015)⟩
abbrev cfg4022_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8521760, 9849188, 13, [(766774125,9), (9320675,8), (251659215,9), (654471207,8)], (inpA 4022)⟩
abbrev w4022x0 : W := wordForm19 0 0
abbrev w4022x1 : W := wordForm1 0x40000 0
abbrev w4022x2 : W := wordForm3 64 0
abbrev w4022x3 : W := wordForm20 0x41041 0
abbrev w4022x4 : W := wordForm5 1 0
abbrev w4022x5 : W := wordForm6 64 0
abbrev w4022x6 : W := wordForm7 0x40040 0
abbrev w4022x7 : W := wordForm28 0x41041 0
abbrev w4022x8 : W := wordForm8 4096 0
abbrev w4022x9 : W := wordForm21 0 0
abbrev w4022x10 : W := wordForm2 4097 0
abbrev w4022x11 : W := wordForm22 0x40000 0
abbrev w4022x12 : W := wordForm12 0 0
abbrev w4022x13 : W := wordForm36 0x40000 0
abbrev w4022x14 : W := wordForm33 64 0
abbrev w4022x15 : W := wordForm34 0x41041 0
abbrev w4022x16 : W := wordForm26 4096 0
abbrev w4022x17 : W := wordForm27 0 0x40000
abbrev frontier4022 : List St := [⟨0x3ffc0, 0x820820, [w4022x0, w4022x1, w4022x2, w4022x3, w4022x4, w4022x5, w4022x6, w4022x7, w4022x8]⟩,
  ⟨0x3f000fc0, 0x820820, [w4022x9, w4022x1, w4022x10, w4022x3, w4022x4, w4022x5, w4022x6, w4022x7, w4022x8]⟩,
  ⟨0xfc0000fc0, 0x820820, [w4022x11, w4022x1, w4022x10, w4022x2, w4022x4, w4022x5, w4022x6, w4022x7, w4022x8]⟩,
  ⟨0x104104fc4, 0x860820, [w4022x12, w4022x10, w4022x2, w4022x3, w4022x4, w4022x6, w4022x7, w4022x8]⟩,
  ⟨0x104104fc4, 0x820820, [w4022x12, w4022x1, w4022x10, w4022x2, w4022x3, w4022x4, w4022x6, w4022x7, w4022x8]⟩,
  ⟨0x410410fd0, 0x820820, [w4022x13, w4022x1, w4022x10, w4022x2, w4022x3, w4022x4, w4022x5, w4022x6, w4022x8]⟩,
  ⟨0x43f410410, 0x860820, [w4022x14, w4022x1, w4022x10, w4022x3, w4022x4, w4022x5, w4022x6, w4022x8]⟩,
  ⟨0xfd0410410, 0x860820, [w4022x15, w4022x1, w4022x10, w4022x2, w4022x4, w4022x5, w4022x6, w4022x8]⟩,
  ⟨0xfe0820820, 0x860820, [w4022x16, w4022x1, w4022x10, w4022x2, w4022x4, w4022x5, w4022x6, w4022x7]⟩,
  ⟨0xffffff03f, 0x820820, [w4022x17, w4022x10, w4022x2, w4022x3, w4022x4, w4022x5, w4022x6, w4022x7, w4022x8]⟩]
abbrev cfg4023_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(596379840,8)], (inpA 4023)⟩
abbrev cfg4027_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(9320640,8)], (inpA 4027)⟩
abbrev cfg4029_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(2929344,8)], (inpA 4029)⟩
abbrev cfg4030_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 37, 13, [(587204835,8)], (inpA 4030)⟩
abbrev cfg4031_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(178923,9)], (inpA 4031)⟩
abbrev cfg4063_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x820820820820820820820, 0x9699299e59669a4924924, 13, [(49073359725,9), (32723558400,9), (65446874880,9), (32715694110,9), (49085156160,9), (27917395610,7), (14176801600,7), (63265546240,8), (31625172800,8), (41449684992,6), (13086228480,4), (31146235741,9), (39258685440,4), (62159822400,8)], (inpA 4063)⟩
abbrev w4063x0 : W := wordForm0 0x41001001001000000000 0
abbrev w4063x1 : W := wordForm1 0x1001040040000040040 0
abbrev w4063x2 : W := wordForm2 0x1001040000001001001 0
abbrev w4063x3 : W := wordForm3 0x40000000040000000 0
abbrev w4063x4 : W := wordForm4 0x1001040040040041040 0
abbrev w4063x5 : W := wordForm5 0x41041001001001001001 0
abbrev w4063x6 : W := wordForm6 0x40000000040040000000 0
abbrev w4063x7 : W := wordForm7 0x1000040000000000000 0
abbrev w4063x8 : W := wordForm28 0x1001040001001000001 0
abbrev w4063x9 : W := wordForm8 0x41001001040040040 0
abbrev w4063x10 : W := wordForm37 0 0
abbrev w4063x11 : W := wordForm10 0x41001001001040040001 0
abbrev w4063x12 : W := wordForm9 0x1001040040000001040 0
abbrev w4063x13 : W := wordForm38 0x40000000040000000000 0
abbrev w4063x14 : W := wordForm39 0x1001040001001000000 0
abbrev w4063x15 : W := wordForm11 0x1001001000000040 0
abbrev w4063x16 : W := wordForm21 0 0
abbrev w4063x17 : W := wordForm13 0x41001041041001001040 0
abbrev w4063x18 : W := wordForm40 0x1001000000000000000 0
abbrev w4063x19 : W := wordForm12 0x40000000000 0
abbrev w4063x20 : W := wordForm41 0x1000040000000000000 0
abbrev w4063x21 : W := wordForm29 0x1000000000040040 0
abbrev w4063x22 : W := wordForm30 0 0
abbrev w4063x23 : W := wordForm32 0x1001040000000001000 0
abbrev w4063x24 : W := wordForm42 0x1001000000001001001 0
abbrev w4063x25 : W := wordForm14 0 0
abbrev w4063x26 : W := wordForm43 0x40000000 0
abbrev w4063x27 : W := wordForm15 0x1001000000040040000 0
abbrev w4063x28 : W := wordForm44 0x40000000000040000000 0
abbrev w4063x29 : W := wordForm45 0x1001000001000000001 0
abbrev w4063x30 : W := wordForm16 0x1001001040040000 0
abbrev w4063x31 : W := wordForm17 0x40000000 0
abbrev w4063x32 : W := wordForm18 0x40000000000000000 0
abbrev w4063x33 : W := wordForm46 0x40000000 0
abbrev w4063x34 : W := wordForm47 0 0
abbrev w4063x35 : W := wordForm33 0 0
abbrev w4063x36 : W := wordForm48 0x40000000040000000 0
abbrev w4063x37 : W := wordForm49 0x40040000000 0
abbrev w4063x38 : W := wordForm50 0x1000040000000000000 0
abbrev w4063x39 : W := wordForm51 0x40000000000000000000 0
abbrev w4063x40 : W := wordForm52 0x1000000000000000000 0
abbrev w4063x41 : W := wordForm53 0 0
abbrev w4063x42 : W := wordForm54 0 0
abbrev w4063x43 : W := wordForm55 0x40000000 0
abbrev w4063x44 : W := wordForm56 0x1000040000000000000 0
abbrev w4063x45 : W := wordForm57 0 0
abbrev w4063x46 : W := wordForm58 0 0x40000000040000000
abbrev w4063x47 : W := wordForm59 0 0x40000000040040000000
abbrev w4063x48 : W := wordForm60 0 0x1000040000000000000
abbrev frontier4063 : List St := [⟨0xfc003f, 0x861861861861860820820, [w4063x0, w4063x1, w4063x2, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x3f00003f, 0x861821861861820820820, [w4063x10, w4063x3, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x4104107f, 0x861861861861860820820, [w4063x12, w4063x1, w4063x2, w4063x11, w4063x3, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x10410413f, 0x861861861861860820820, [w4063x13, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x10410413f, 0x821861861821820820820, [w4063x13, w4063x6, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x41041043f, 0x861861861861860820820, [w4063x14, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x9]⟩,
  ⟨0x82082083f, 0x861861861861860820820, [w4063x15, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8]⟩,
  ⟨0x3f000fc0, 0x861821861861820820820, [w4063x16, w4063x3, w4063x17, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x82082fc2, 0x861861861861860820820, [w4063x18, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x104104fc4, 0x861861861861860820820, [w4063x19, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x104104fc4, 0x821861861821820820820, [w4063x19, w4063x6, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x208208fc8, 0x861861861861860820820, [w4063x20, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x208208fc8, 0x860861821861860820820, [w4063x20, w4063x7, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x820820fe0, 0x861861861861860820820, [w4063x21, w4063x17, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8]⟩,
  ⟨0x3f03f000, 0x861821861861820820820, [w4063x22, w4063x3, w4063x17, w4063x1, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x4107f041, 0x861861861861860820820, [w4063x23, w4063x17, w4063x1, w4063x11, w4063x3, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x820bf082, 0x861861861861860820820, [w4063x24, w4063x17, w4063x1, w4063x11, w4063x3, w4063x4, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x10413f104, 0x861861861861860820820, [w4063x25, w4063x17, w4063x1, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x10413f104, 0x821861861821820820820, [w4063x25, w4063x6, w4063x17, w4063x1, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x3ffc0000, 0x861821861861820820820, [w4063x26, w4063x3, w4063x17, w4063x1, w4063x2, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x41fc1041, 0x861861861861860820820, [w4063x27, w4063x17, w4063x1, w4063x2, w4063x3, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x104fc4104, 0x861861861861860820820, [w4063x28, w4063x17, w4063x1, w4063x2, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x104fc4104, 0x821861861821820820820, [w4063x28, w4063x6, w4063x17, w4063x1, w4063x2, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x410fd0410, 0x861861861861860820820, [w4063x29, w4063x17, w4063x1, w4063x2, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x9]⟩,
  ⟨0x820fe0820, 0x861861861861860820820, [w4063x30, w4063x17, w4063x1, w4063x2, w4063x3, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8]⟩,
  ⟨0x7f041041, 0x861861861861860820820, [w4063x31, w4063x17, w4063x1, w4063x2, w4063x11, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x7f041041, 0x861821861861820820820, [w4063x31, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0xbf082082, 0x861861861861860820820, [w4063x32, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0xbf082082, 0x861821861861820820820, [w4063x32, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x13f104104, 0x861821861861820820820, [w4063x33, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x23f208208, 0x861821861861820820820, [w4063x34, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x23f208208, 0x860821821861820820820, [w4063x34, w4063x3, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x43f410410, 0x861861861861860820820, [w4063x35, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x9]⟩,
  ⟨0x43f410410, 0x861821861861820820820, [w4063x35, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x9]⟩,
  ⟨0x83f820820, 0x861821861861820820820, [w4063x36, w4063x3, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8]⟩,
  ⟨0x145145145, 0x821861861821820820820, [w4063x37, w4063x6, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x249249249, 0x860861821861860820820, [w4063x38, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x5, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x186186186, 0x821861861821820820820, [w4063x39, w4063x6, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0x28a28a28a, 0x860861821861860820820, [w4063x40, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x6, w4063x8, w4063x9]⟩,
  ⟨0x30c30c30c, 0x821861861821820820820, [w4063x41, w4063x6, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x8, w4063x9]⟩,
  ⟨0x30c30c30c, 0x860861821861860820820, [w4063x41, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x8, w4063x9]⟩,
  ⟨0x514514514, 0x821861861821820820820, [w4063x42, w4063x6, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x9]⟩,
  ⟨0x924924924, 0x821861861821820820820, [w4063x43, w4063x6, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8]⟩,
  ⟨0x618618618, 0x860861821861860820820, [w4063x44, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x9]⟩,
  ⟨0xa28a28a28, 0x860861821861860820820, [w4063x45, w4063x7, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x8]⟩,
  ⟨0xfc0ffffff, 0x861821861861820820820, [w4063x46, w4063x17, w4063x1, w4063x2, w4063x11, w4063x4, w4063x5, w4063x6, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0xefbefbefb, 0x821861861821820820820, [w4063x47, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x7, w4063x8, w4063x9]⟩,
  ⟨0xdf7df7df7, 0x860861821861860820820, [w4063x48, w4063x17, w4063x1, w4063x2, w4063x11, w4063x3, w4063x4, w4063x5, w4063x6, w4063x8, w4063x9]⟩]
abbrev cfg4079_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 34905131040, 40376093094, 13, [(14176748352,7), (47994372096,7), (869219520,9), (749734656,7), (40349206848,7), (30534649600,8)], (inpA 4079)⟩
abbrev cfg4086_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x820820820820820, 0x9a59668e38e3924, 13, [(58902187446,9), (971480697,9), (50176122926,10), (784001966,10), (443397851,10), (10452471,10), (6923904,7), (1006636860,8), (766774125,8), (852172818,7)], (inpA 4086)⟩
abbrev w4086x0 : W := wordForm19 0 0
abbrev w4086x1 : W := wordForm2 0x1040000000001 0
abbrev w4086x2 : W := wordForm3 0x1040000000 0
abbrev w4086x3 : W := wordForm20 0x41041041040040 0
abbrev w4086x4 : W := wordForm4 0x40041000041001 0
abbrev w4086x5 : W := wordForm5 0x1040000000040 0
abbrev w4086x6 : W := wordForm6 0x40001001000040 0
abbrev w4086x7 : W := wordForm7 0x40000040000001 0
abbrev w4086x8 : W := wordForm28 0x1000000041000 0
abbrev w4086x9 : W := wordForm8 0x1001000000 0
abbrev w4086x10 : W := wordForm12 0x40000000000000 0
abbrev w4086x11 : W := wordForm29 0 0
abbrev w4086x12 : W := wordForm30 0 0
abbrev w4086x13 : W := wordForm1 0x40000000001000 0
abbrev w4086x14 : W := wordForm31 0x1040000000000 0
abbrev w4086x15 : W := wordForm32 0x40000000001 0
abbrev w4086x16 : W := wordForm42 0x1040000000000 0
abbrev w4086x17 : W := wordForm14 0 0
abbrev w4086x18 : W := wordForm24 1 0
abbrev w4086x19 : W := wordForm61 0x1000000000000 0
abbrev w4086x20 : W := wordForm62 0 0
abbrev w4086x21 : W := wordForm17 0x1000000000 0
abbrev w4086x22 : W := wordForm47 0x40000000 0
abbrev w4086x23 : W := wordForm33 0 0
abbrev w4086x24 : W := wordForm25 0x40041000040000 0
abbrev w4086x25 : W := wordForm63 0x40001001000040 0
abbrev w4086x26 : W := wordForm34 0x1000000040000 0
abbrev w4086x27 : W := wordForm26 0x1001000000 0
abbrev w4086x28 : W := wordForm64 0x40000000000 0
abbrev w4086x29 : W := wordForm51 64 0
abbrev w4086x30 : W := wordForm52 0 0
abbrev w4086x31 : W := wordForm65 0x1000000000000 0
abbrev w4086x32 : W := wordForm66 0 0
abbrev w4086x33 : W := wordForm35 0 0x1040000000001
abbrev w4086x34 : W := wordForm67 0 0x1040000000040
abbrev frontier4086 : List St := [⟨0x3ffc0, 0x860821820820860, [w4086x0, w4086x1, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x104104fc4, 0x861861820820861, [w4086x10, w4086x1, w4086x2, w4086x3, w4086x4, w4086x5, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x820820fe0, 0x861861820820861, [w4086x11, w4086x1, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8]⟩,
  ⟨0x3f03f000, 0x860821820820860, [w4086x12, w4086x1, w4086x13, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0xfc003f000, 0x860821820820860, [w4086x14, w4086x1, w4086x13, w4086x2, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x4107f041, 0x861861820820861, [w4086x15, w4086x13, w4086x2, w4086x3, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x4107f041, 0x860821820820860, [w4086x15, w4086x1, w4086x13, w4086x2, w4086x3, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x820bf082, 0x860821820820860, [w4086x16, w4086x1, w4086x13, w4086x2, w4086x3, w4086x4, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x10413f104, 0x861861820820861, [w4086x17, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x10413f104, 0x860821820820860, [w4086x17, w4086x1, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x20823f208, 0x861861820820861, [w4086x18, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x8, w4086x9]⟩,
  ⟨0x20823f208, 0x860821820820860, [w4086x18, w4086x1, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x8, w4086x9]⟩,
  ⟨0x41043f410, 0x860821820820860, [w4086x19, w4086x1, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x9]⟩,
  ⟨0x82083f820, 0x860821820820860, [w4086x20, w4086x1, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8]⟩,
  ⟨0x7f041041, 0x861861820820861, [w4086x21, w4086x13, w4086x1, w4086x3, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x23f208208, 0x861861820820861, [w4086x22, w4086x13, w4086x1, w4086x3, w4086x4, w4086x5, w4086x6, w4086x8, w4086x9]⟩,
  ⟨0x43f410410, 0x861861820820861, [w4086x23, w4086x13, w4086x1, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x9]⟩,
  ⟨0xfc1041041, 0x861861820820861, [w4086x24, w4086x13, w4086x1, w4086x2, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0xfc4104104, 0x861861820820861, [w4086x25, w4086x13, w4086x1, w4086x2, w4086x4, w4086x5, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0xfd0410410, 0x861861820820861, [w4086x26, w4086x13, w4086x1, w4086x2, w4086x4, w4086x5, w4086x6, w4086x7, w4086x9]⟩,
  ⟨0xfe0820820, 0x861861820820861, [w4086x27, w4086x13, w4086x1, w4086x2, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8]⟩,
  ⟨0xc30c30c3, 0x860821820820821, [w4086x28, w4086x5, w4086x13, w4086x1, w4086x2, w4086x3, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x186186186, 0x860821820820821, [w4086x29, w4086x5, w4086x13, w4086x1, w4086x2, w4086x3, w4086x4, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0x28a28a28a, 0x860821820820821, [w4086x30, w4086x5, w4086x13, w4086x1, w4086x2, w4086x3, w4086x4, w4086x6, w4086x8, w4086x9]⟩,
  ⟨0x492492492, 0x860821820820821, [w4086x31, w4086x5, w4086x13, w4086x1, w4086x2, w4086x3, w4086x4, w4086x6, w4086x7, w4086x9]⟩,
  ⟨0x8a28a28a2, 0x860821820820821, [w4086x32, w4086x5, w4086x13, w4086x1, w4086x2, w4086x3, w4086x4, w4086x6, w4086x7, w4086x8]⟩,
  ⟨0xffffc0fff, 0x860821820820860, [w4086x33, w4086x13, w4086x2, w4086x3, w4086x4, w4086x5, w4086x6, w4086x7, w4086x8, w4086x9]⟩,
  ⟨0xf7df7df7d, 0x860821820820821, [w4086x34, w4086x13, w4086x1, w4086x2, w4086x3, w4086x4, w4086x6, w4086x7, w4086x8, w4086x9]⟩]
abbrev cfg4087_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(852176000,9)], (inpA 4087)⟩
abbrev cfg4091_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x20820820820820820, 0x27a28a24925964925, 13, [(839068850,8), (956538489,9), (57797729600,9), (112347,8), (852176000,8), (58902405120,9), (654473703,9), (9663713856,5), (35433617472,5), (10117120,5), (852172800,6)], (inpA 4091)⟩
abbrev w4091x0 : W := wordForm0 0x1040000001000 0
abbrev w4091x1 : W := wordForm1 0x1040000040000000 0
abbrev w4091x2 : W := wordForm3 0x41040000040000 0
abbrev w4091x3 : W := wordForm20 0x1040001001040041 0
abbrev w4091x4 : W := wordForm4 0x1040000041000001 0
abbrev w4091x5 : W := wordForm5 0x1040000001040 0
abbrev w4091x6 : W := wordForm6 0x1001040001040041 0
abbrev w4091x7 : W := wordForm7 0x1041001041001001 0
abbrev w4091x8 : W := wordForm28 0x41041000000000 0
abbrev w4091x9 : W := wordForm8 0x40000040000 0
abbrev w4091x10 : W := wordForm9 0x1040000041000000 0
abbrev w4091x11 : W := wordForm10 0x1041000041041 0
abbrev w4091x12 : W := wordForm38 0x1001040001000000 0
abbrev w4091x13 : W := wordForm68 0x1041000041001000 0
abbrev w4091x14 : W := wordForm40 0 0
abbrev w4091x15 : W := wordForm13 0x1041040041001000 0
abbrev w4091x16 : W := wordForm12 0x1000000000000000 0
abbrev w4091x17 : W := wordForm36 0x40000000000000 0
abbrev w4091x18 : W := wordForm15 1 0
abbrev w4091x19 : W := wordForm44 0x1040000040041 0
abbrev w4091x20 : W := wordForm69 0x1001000001001 0
abbrev w4091x21 : W := wordForm17 0x40000000000000 0
abbrev w4091x22 : W := wordForm18 0x1040000000000 0
abbrev w4091x23 : W := wordForm47 0x41000000000000 0
abbrev w4091x24 : W := wordForm48 0x40000040000 0
abbrev w4091x25 : W := wordForm25 0x1040000001000001 0
abbrev w4091x26 : W := wordForm70 64 0
abbrev w4091x27 : W := wordForm63 0x1000000001040041 0
abbrev frontier4091 : List St := [⟨0xfc003f, 0x21861860820820820, [w4091x0, w4091x1, w4091x2, w4091x3, w4091x4, w4091x5, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x4104107f, 0x21861860820820820, [w4091x10, w4091x1, w4091x11, w4091x2, w4091x3, w4091x5, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x10410413f, 0x21861860820820820, [w4091x12, w4091x1, w4091x11, w4091x2, w4091x3, w4091x4, w4091x5, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x20820823f, 0x21861860820820820, [w4091x13, w4091x1, w4091x11, w4091x2, w4091x3, w4091x4, w4091x5, w4091x6, w4091x8, w4091x9]⟩,
  ⟨0x82082fc2, 0x21861860820820820, [w4091x14, w4091x15, w4091x11, w4091x2, w4091x3, w4091x4, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x104104fc4, 0x21861860820820820, [w4091x16, w4091x15, w4091x11, w4091x2, w4091x3, w4091x4, w4091x5, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x410410fd0, 0x21861860820820820, [w4091x17, w4091x15, w4091x11, w4091x2, w4091x3, w4091x4, w4091x5, w4091x6, w4091x7, w4091x9]⟩,
  ⟨0x41fc1041, 0x21861860820820820, [w4091x18, w4091x15, w4091x1, w4091x2, w4091x3, w4091x5, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x104fc4104, 0x21861860820820820, [w4091x19, w4091x15, w4091x1, w4091x2, w4091x3, w4091x4, w4091x5, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x208fc8208, 0x21861860820820820, [w4091x20, w4091x15, w4091x1, w4091x2, w4091x3, w4091x4, w4091x5, w4091x6, w4091x8, w4091x9]⟩,
  ⟨0x7f041041, 0x21861860820820820, [w4091x21, w4091x15, w4091x1, w4091x11, w4091x3, w4091x5, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0xbf082082, 0x21861860820820820, [w4091x22, w4091x15, w4091x1, w4091x11, w4091x3, w4091x4, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0x23f208208, 0x21861860820820820, [w4091x23, w4091x15, w4091x1, w4091x11, w4091x3, w4091x4, w4091x5, w4091x6, w4091x8, w4091x9]⟩,
  ⟨0x83f820820, 0x21861860820820820, [w4091x24, w4091x15, w4091x1, w4091x11, w4091x3, w4091x4, w4091x5, w4091x6, w4091x7, w4091x8]⟩,
  ⟨0xfc1041041, 0x21861860820820820, [w4091x25, w4091x15, w4091x1, w4091x11, w4091x2, w4091x5, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0xfc2082082, 0x21861860820820820, [w4091x26, w4091x15, w4091x1, w4091x11, w4091x2, w4091x4, w4091x6, w4091x7, w4091x8, w4091x9]⟩,
  ⟨0xfc4104104, 0x21861860820820820, [w4091x27, w4091x15, w4091x1, w4091x11, w4091x2, w4091x4, w4091x5, w4091x7, w4091x8, w4091x9]⟩]
abbrev cfg4093_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 545392672, 630876582, 13, [(469763868,7), (698616384,7), (822287424,7), (104025,7), (27263080000,8)], (inpA 4093)⟩
abbrev cfg4094_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 32, 36, 13, [(212211,9)], (inpA 4094)⟩
abbrev cfg4095_Root : SearchData := ⟨68719476735, 4969973070, 63749503665, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x820820820820820820820, 0x9e79a79a69e7965965965, 13, [(1006636860,8), (754977645,8), (7190208,8), (1022365440,8), (112347,8), (766774080,8), (2929344,6), (852172800,6), (654473664,7), (224694,7), (6657600,6), (65446871040,7), (419534400,6), (56706993408,6)], (inpA 4095)⟩
abbrev w4095x0 : W := wordForm0 0x41000001000000000000 0
abbrev w4095x1 : W := wordForm1 0x40000040000000000 0
abbrev w4095x2 : W := wordForm2 0x40040000000040040041 0
abbrev w4095x3 : W := wordForm3 0x1040001001001000 0
abbrev w4095x4 : W := wordForm20 0x1001041041041041041 0
abbrev w4095x5 : W := wordForm4 0x40040040040000040001 0
abbrev w4095x6 : W := wordForm5 0x41041000000040040041 0
abbrev w4095x7 : W := wordForm6 0x1001000041001001000 0
abbrev w4095x8 : W := wordForm7 0x40000041040000000000 0
abbrev w4095x9 : W := wordForm28 0x1001040000040 0
abbrev w4095x10 : W := wordForm8 0x1001000001001001000 0
abbrev w4095x11 : W := wordForm9 0x40040000040000040000 0
abbrev w4095x12 : W := wordForm10 0x41000041000001000041 0
abbrev w4095x13 : W := wordForm71 0x41041000000040040000 0
abbrev w4095x14 : W := wordForm38 0x1001000041000001000 0
abbrev w4095x15 : W := wordForm68 0x40000001040000000000 0
abbrev w4095x16 : W := wordForm39 0x1001040000000 0
abbrev w4095x17 : W := wordForm11 0x1001000001000001000 0
abbrev w4095x18 : W := wordForm22 0x40000000000 0
abbrev w4095x19 : W := wordForm13 0x41041001041040041000 0
abbrev w4095x20 : W := wordForm23 0x40000040000000000 0
abbrev w4095x21 : W := wordForm40 0x40000000000000000 0
abbrev w4095x22 : W := wordForm12 0x40000000000 0
abbrev w4095x23 : W := wordForm72 0x40040041040000000000 0
abbrev w4095x24 : W := wordForm41 0x40000000000 0
abbrev w4095x25 : W := wordForm36 0 0
abbrev w4095x26 : W := wordForm29 0 0
abbrev w4095x27 : W := wordForm32 0x40040000000000040001 0
abbrev w4095x28 : W := wordForm73 0x41041000000040040041 0
abbrev w4095x29 : W := wordForm42 0x40040000000040040041 0
abbrev w4095x30 : W := wordForm14 0 0
abbrev w4095x31 : W := wordForm24 0x40000000000000000000 0
abbrev w4095x32 : W := wordForm61 0x40000040 0
abbrev w4095x33 : W := wordForm62 0 0
abbrev w4095x34 : W := wordForm15 0x40000040000000000001 0
abbrev w4095x35 : W := wordForm74 0x41000000000000000041 0
abbrev w4095x36 : W := wordForm44 0x1000000000001000000 0
abbrev w4095x37 : W := wordForm69 0x40000041000000000000 0
abbrev w4095x38 : W := wordForm45 0x1000000000040 0
abbrev w4095x39 : W := wordForm16 0x1000000000001000000 0
abbrev w4095x40 : W := wordForm17 0x40000000000000 0
abbrev w4095x41 : W := wordForm18 0x1000000000000000 0
abbrev w4095x42 : W := wordForm75 0x1001040041001001000 0
abbrev w4095x43 : W := wordForm46 0x1000001001001000 0
abbrev w4095x44 : W := wordForm47 0x40000000000000 0
abbrev w4095x45 : W := wordForm33 0x1000000000 0
abbrev w4095x46 : W := wordForm76 0x1001040001001001000 0
abbrev w4095x47 : W := wordForm48 0x1000001001001000 0
abbrev w4095x48 : W := wordForm25 0x40040000040001 0
abbrev w4095x49 : W := wordForm70 0x1001000000040040041 0
abbrev w4095x50 : W := wordForm63 0x1001000041001001000 0
abbrev w4095x51 : W := wordForm77 0x41040000000000 0
abbrev w4095x52 : W := wordForm34 0x1001040000040 0
abbrev w4095x53 : W := wordForm26 0x1001000001001001000 0
abbrev w4095x54 : W := wordForm52 0x40000000000000000000 0
abbrev w4095x55 : W := wordForm57 0 0
abbrev w4095x56 : W := wordForm27 0 0x40000040000000000
abbrev w4095x57 : W := wordForm60 0 0x40000041040000000000
abbrev frontier4095 : List St := [⟨0xfc003f, 0x861861861861820820820, [w4095x0, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x4104107f, 0x861861861861820820820, [w4095x11, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x820820bf, 0x861861861861820820820, [w4095x13, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x10410413f, 0x861861861861820820820, [w4095x14, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x20820823f, 0x861861861861820820820, [w4095x15, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x20820823f, 0x821861820821820820820, [w4095x15, w4095x8, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x41041043f, 0x861861861861820820820, [w4095x16, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x82082083f, 0x861861861861820820820, [w4095x17, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0xfc0000fc0, 0x861821861821820820820, [w4095x18, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x41041fc1, 0x861861861861820820820, [w4095x20, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x41041fc1, 0x861821861821820820820, [w4095x20, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x82082fc2, 0x861861861861820820820, [w4095x21, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x82082fc2, 0x861821861821820820820, [w4095x21, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x104104fc4, 0x861861861861820820820, [w4095x22, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x104104fc4, 0x861821861821820820820, [w4095x22, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨512, 0x821821820861820820820, [w4095x23, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x208208fc8, 0x861861861861820820820, [w4095x24, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x208208fc8, 0x861821861821820820820, [w4095x24, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x208208fc8, 0x821861820821820820820, [w4095x24, w4095x8, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x410410fd0, 0x861861861861820820820, [w4095x25, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x410410fd0, 0x861821861821820820820, [w4095x25, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x820820fe0, 0x861861861861820820820, [w4095x26, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x820820fe0, 0x861821861821820820820, [w4095x26, w4095x1, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x4107f041, 0x861861861861820820820, [w4095x27, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨8192, 0x860860861861820820820, [w4095x28, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x820bf082, 0x861861861861820820820, [w4095x29, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x10413f104, 0x861861861861820820820, [w4095x30, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x20823f208, 0x861861861861820820820, [w4095x31, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x20823f208, 0x821861820821820820820, [w4095x31, w4095x8, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x41043f410, 0x861861861861820820820, [w4095x32, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x82083f820, 0x861861861861820820820, [w4095x33, w4095x19, w4095x1, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x41fc1041, 0x861861861861820820820, [w4095x34, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x82fc2082, 0x861861861861820820820, [w4095x35, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x104fc4104, 0x861861861861820820820, [w4095x36, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x208fc8208, 0x861861861861820820820, [w4095x37, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x208fc8208, 0x821861820821820820820, [w4095x37, w4095x8, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x410fd0410, 0x861861861861820820820, [w4095x38, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x820fe0820, 0x861861861861820820820, [w4095x39, w4095x19, w4095x1, w4095x2, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x7f041041, 0x861861861861820820820, [w4095x40, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0xbf082082, 0x861861861861820820820, [w4095x41, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x4000000, 0x860861821821820820820, [w4095x42, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x13f104104, 0x861861861861820820820, [w4095x43, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0x23f208208, 0x861861861861820820820, [w4095x44, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x23f208208, 0x821861820821820820820, [w4095x44, w4095x8, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0x43f410410, 0x861861861861820820820, [w4095x45, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0x20000000, 0x860861821861820820820, [w4095x46, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x83f820820, 0x861861861861820820820, [w4095x47, w4095x19, w4095x1, w4095x2, w4095x12, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0xfc1041041, 0x861861861861820820820, [w4095x48, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0xfc2082082, 0x861861861861820820820, [w4095x49, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0xfc4104104, 0x861861861861820820820, [w4095x50, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0xfc8208208, 0x861861861861820820820, [w4095x51, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0xfc8208208, 0x821861820821820820820, [w4095x51, w4095x8, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0xfd0410410, 0x861861861861820820820, [w4095x52, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x7, w4095x8, w4095x10]⟩,
  ⟨0xfe0820820, 0x861861861861820820820, [w4095x53, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9]⟩,
  ⟨0x28a28a28a, 0x821861820821820820820, [w4095x54, w4095x8, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x7, w4095x9, w4095x10]⟩,
  ⟨0xa28a28a28, 0x821861820821820820820, [w4095x55, w4095x8, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9]⟩,
  ⟨0xffffff03f, 0x861821861821820820820, [w4095x56, w4095x19, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x8, w4095x9, w4095x10]⟩,
  ⟨0xdf7df7df7, 0x821861820821820820820, [w4095x57, w4095x19, w4095x1, w4095x2, w4095x12, w4095x3, w4095x4, w4095x5, w4095x6, w4095x7, w4095x9, w4095x10]⟩]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := by
  have c4086_C0 : SubRefuteFrom 786627 (inpA 4086) 3 := compactSub (d := cfg4086_C0) ball_nil (by decide +kernel)
  have c3551_C1 : SubRefuteFrom 13086228480 (inpA 3551) 3 := compactSub (d := cfg3551_C1) ball_nil (by decide +kernel)
  have c2047_C2 : SubRefuteFrom 137280 (inpA 2047) 3 := compactSub (d := cfg2047_C2) ball_nil (by decide +kernel)
  have c4086_C3 : SubRefuteFrom 1835463 (inpA 4086) 4 := compactSub (d := cfg4086_C3) ball_nil (by decide +kernel)
  have c3579_C4 : SubRefuteFrom 13086277632 (inpA 3579) 4 := compactSub (d := cfg3579_C4) ball_nil (by decide +kernel)
  have c2047_C5 : SubRefuteFrom 613564416 (inpA 2047) 4 := compactSub (d := cfg2047_C5) ball_nil (by decide +kernel)
  have c4063_C6 : SubRefuteFrom 26843649600 (inpA 4063) 4 := compactSub (d := cfg4063_C6) ball_nil (by decide +kernel)
  have c4091_C7 : SubRefuteFrom 9663713856 (inpA 4091) 4 := compactSub (d := cfg4091_C7) ball_nil (by decide +kernel)
  have c4095_C8 : SubRefuteFrom 637692288 (inpA 4095) 4 := compactSub (d := cfg4095_C8) ball_nil (by decide +kernel)
  have c4086_C9 : SubRefuteFrom 10918505 (inpA 4086) 5 := compactSub (d := cfg4086_C9) ball_nil (by decide +kernel)
  have c3039_C10 : SubRefuteFrom 30534534912 (inpA 3039) 5 := compactSub (d := cfg3039_C10) ball_nil (by decide +kernel)
  have c3071_C11 : SubRefuteFrom 839065650 (inpA 3071) 5 := compactSub (d := cfg3071_C11) ball_nil (by decide +kernel)
  have c4091_C12 : SubRefuteFrom 852172800 (inpA 4091) 5 := compactSub (d := cfg4091_C12) ball_nil (by decide +kernel)
  have c3839_C13 : SubRefuteFrom 218104653 (inpA 3839) 5 := compactSub (d := cfg3839_C13) ball_nil (by decide +kernel)
  have c4095_C14 : SubRefuteFrom 45771 (inpA 4095) 5 := compactSub (d := cfg4095_C14) ball_nil (by decide +kernel)
  have c4095_C15 : SubRefuteFrom 104025 (inpA 4095) 5 := compactSub (d := cfg4095_C15) ball_nil (by decide +kernel)
  have c3062_C16 : SubRefuteFrom 954207800 (inpA 3062) 6 := compactSub (d := cfg3062_C16) ball_nil (by decide +kernel)
  have c3958_C17 : SubRefuteFrom 647651366 (inpA 3958) 6 := compactSub (d := cfg3958_C17) ball_nil (by decide +kernel)
  have c3574_C18 : SubRefuteFrom 6923930 (inpA 3574) 6 := compactSub (d := cfg3574_C18) ball_nil (by decide +kernel)
  have c4086_C19 : SubRefuteFrom 865491 (inpA 4086) 6 := compactSub (d := cfg4086_C19) ball_nil (by decide +kernel)
  have c4086_C20 : SubRefuteFrom 58902183990 (inpA 4086) 6 := compactSub (d := cfg4086_C20) ball_nil (by decide +kernel)
  have c4086_C21 : SubRefuteFrom 5059795 (inpA 4086) 6 := compactSub (d := cfg4086_C21) ball_nil (by decide +kernel)
  have c4086_C22 : SubRefuteFrom 6923930 (inpA 4086) 6 := compactSub (d := cfg4086_C22) ball_nil (by decide +kernel)
  have c4086_C23 : SubRefuteFrom 835132529 (inpA 4086) 6 := compactSub (d := cfg4086_C23) ball_nil (by decide +kernel)
  have c3039_C24 : SubRefuteFrom 32723435520 (inpA 3039) 6 := compactSub (d := cfg3039_C24) ball_nil (by decide +kernel)
  have c2015_C25 : SubRefuteFrom 54526160000 (inpA 2015) 6 := compactSub (d := cfg2015_C25) ball_nil (by decide +kernel)
  have c2015_C26 : SubRefuteFrom 54526156850 (inpA 2015) 6 := compactSub (d := cfg2015_C26) ball_nil (by decide +kernel)
  have c3039_C27 : SubRefuteFrom 27263080000 (inpA 3039) 6 := compactSub (d := cfg3039_C27) ball_nil (by decide +kernel)
  have c2015_C28 : SubRefuteFrom 40349206848 (inpA 2015) 6 := compactSub (d := cfg2015_C28) ball_nil (by decide +kernel)
  have c3823_C29 : SubRefuteFrom 872418612 (inpA 3823) 6 := compactSub (d := cfg3823_C29) ball_nil (by decide +kernel)
  have c3039_C30 : SubRefuteFrom 28991141568 (inpA 3039) 6 := compactSub (d := cfg3039_C30) ball_nil (by decide +kernel)
  have c3574_C31 : SubRefuteFrom 104025 (inpA 3574) 6 := compactSub (d := cfg3574_C31) ball_nil (by decide +kernel)
  have c3067_C32 : SubRefuteFrom 104025 (inpA 3067) 6 := compactSub (d := cfg3067_C32) ball_nil (by decide +kernel)
  have c3067_C33 : SubRefuteFrom 108186 (inpA 3067) 6 := compactSub (d := cfg3067_C33) ball_nil (by decide +kernel)
  have c4079_C34 : SubRefuteFrom 855850176 (inpA 4079) 6 := compactSub (d := cfg4079_C34) ball_nil (by decide +kernel)
  have c3071_C35 : SubRefuteFrom 27263080000 (inpA 3071) 6 := compactSub (d := cfg3071_C35) ball_nil (by decide +kernel)
  have c2047_C36 : SubRefuteFrom 596379875 (inpA 2047) 6 := compactSub (d := cfg2047_C36) ball_nil (by decide +kernel)
  have c4063_C37 : SubRefuteFrom 49073359680 (inpA 4063) 6 := compactSub (d := cfg4063_C37) ball_nil (by decide +kernel)
  have c2047_C38 : SubRefuteFrom 630458688 (inpA 2047) 6 := compactSub (d := cfg2047_C38) ball_nil (by decide +kernel)
  have c2047_C39 : SubRefuteFrom 637689894 (inpA 2047) 6 := compactSub (d := cfg2047_C39) ball_nil (by decide +kernel)
  have c3071_C40 : SubRefuteFrom 32723435520 (inpA 3071) 6 := compactSub (d := cfg3071_C40) ball_nil (by decide +kernel)
  have c4063_C41 : SubRefuteFrom 27917395610 (inpA 4063) 6 := by
    have c4063_N41_0 : SubRefuteFrom 27917393946 (inpA 4063) 4 := transportA (M' := 26843649600) (A' := inpA 4063) [(13,12), (16,15), (3,10), (1,6), (4,9), (31,30), (34,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C6
    exact compactSub (d := cfg4063_C41) (bc c4063_N41_0 ball_nil) (by decide +kernel)
  have c4063_C42 : SubRefuteFrom 14176748365 (inpA 4063) 6 := compactSub (d := cfg4063_C42) ball_nil (by decide +kernel)
  have c3839_C43 : SubRefuteFrom 31138633536 (inpA 3839) 6 := compactSub (d := cfg3839_C43) ball_nil (by decide +kernel)
  have c4091_C44 : SubRefuteFrom 939757112 (inpA 4091) 6 := compactSub (d := cfg4091_C44) ball_nil (by decide +kernel)
  have c4095_C45 : SubRefuteFrom 654473664 (inpA 4095) 6 := by
    have c4095_N45_0 : SubRefuteFrom 620910912 (inpA 4095) 5 := transportA (M' := 104025) (A' := inpA 4095) [(11,9), (8,10), (17,15), (14,16), (29,3), (26,4), (24,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C15
    have c4095_N45_1 : SubRefuteFrom 637692288 (inpA 4095) 4 := c4095_C8
    exact compactSub (d := cfg4095_C45) (bc c4095_N45_0 (bc c4095_N45_1 ball_nil)) (by decide +kernel)
  have c4095_C46 : SubRefuteFrom 62415 (inpA 4095) 6 := compactSub (d := cfg4095_C46) ball_nil (by decide +kernel)
  have c2038_C47 : SubRefuteFrom 851971250 (inpA 2038) 7 := compactSub (d := cfg2038_C47) ball_nil (by decide +kernel)
  have c3958_C48 : SubRefuteFrom 13315250 (inpA 3958) 7 := compactSub (d := cfg3958_C48) ball_nil (by decide +kernel)
  have c4086_C49 : SubRefuteFrom 9387251 (inpA 4086) 7 := compactSub (d := cfg4086_C49) ball_nil (by decide +kernel)
  have c4086_C50 : SubRefuteFrom 1930711 (inpA 4086) 7 := compactSub (d := cfg4086_C50) ball_nil (by decide +kernel)
  have c4086_C51 : SubRefuteFrom 766774125 (inpA 4086) 7 := by
    have c4086_N51_0 : SubRefuteFrom 630458725 (inpA 4086) 5 := transportA (M' := 10918505) (A' := inpA 4086) [(8,15), (24,12), (29,17), (26,9), (29,6), (24,11), (20,21), (18,23), (2,3), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C9
    have c4086_N51_1 : SubRefuteFrom 698616425 (inpA 4086) 5 := transportA (M' := 10918505) (A' := inpA 4086) [(27,15), (24,12), (29,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C9
    have c4086_N51_2 : SubRefuteFrom 749731884 (inpA 4086) 4 := transportA (M' := 1835463) (A' := inpA 4086) [(27,8), (26,7), (29,6), (21,20), (20,19), (23,18), (3,2), (2,1), (5,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C3
    have c4086_N51_3 : SubRefuteFrom 3408717 (inpA 4086) 4 := transportA (M' := 1835463) (A' := inpA 4086) [(9,7), (21,19), (3,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C3
    exact compactSub (d := cfg4086_C51) (bc c4086_N51_0 (bc c4086_N51_1 (bc c4086_N51_2 (bc c4086_N51_3 ball_nil)))) (by decide +kernel)
  have c4086_C52 : SubRefuteFrom 7190235 (inpA 4086) 7 := compactSub (d := cfg4086_C52) ball_nil (by decide +kernel)
  have c4086_C53 : SubRefuteFrom 7989150 (inpA 4086) 7 := compactSub (d := cfg4086_C53) ball_nil (by decide +kernel)
  have c4086_C54 : SubRefuteFrom 307049683 (inpA 4086) 7 := compactSub (d := cfg4086_C54) ball_nil (by decide +kernel)
  have c4086_C55 : SubRefuteFrom 443131546 (inpA 4086) 7 := compactSub (d := cfg4086_C55) ball_nil (by decide +kernel)
  have c2015_C56 : SubRefuteFrom 53435636800 (inpA 2015) 7 := compactSub (d := cfg2015_C56) ball_nil (by decide +kernel)
  have c2038_C57 : SubRefuteFrom 9320640 (inpA 2038) 7 := compactSub (d := cfg2038_C57) ball_nil (by decide +kernel)
  have c3551_C58 : SubRefuteFrom 14176748365 (inpA 3551) 7 := compactSub (d := cfg3551_C58) ball_nil (by decide +kernel)
  have c3062_C59 : SubRefuteFrom 988520448 (inpA 3062) 7 := compactSub (d := cfg3062_C59) ball_nil (by decide +kernel)
  have c3581_C60 : SubRefuteFrom 419534400 (inpA 3581) 7 := compactSub (d := cfg3581_C60) ball_nil (by decide +kernel)
  have c4029_C61 : SubRefuteFrom 2929344 (inpA 4029) 7 := compactSub (d := cfg4029_C61) ball_nil (by decide +kernel)
  have c3807_C62 : SubRefuteFrom 31625170944 (inpA 3807) 7 := compactSub (d := cfg3807_C62) ball_nil (by decide +kernel)
  have c3835_C63 : SubRefuteFrom 251720640 (inpA 3835) 7 := compactSub (d := cfg3835_C63) ball_nil (by decide +kernel)
  have c3579_C64 : SubRefuteFrom 27263080000 (inpA 3579) 7 := compactSub (d := cfg3579_C64) ball_nil (by decide +kernel)
  have c3574_C65 : SubRefuteFrom 721423083 (inpA 3574) 7 := compactSub (d := cfg3574_C65) ball_nil (by decide +kernel)
  have c3807_C66 : SubRefuteFrom 49392312366 (inpA 3807) 7 := compactSub (d := cfg3807_C66) ball_nil (by decide +kernel)
  have c3579_C67 : SubRefuteFrom 30534647836 (inpA 3579) 7 := by
    have c3579_N67_0 : SubRefuteFrom 13086277632 (inpA 3579) 4 := c3579_C4
    exact compactSub (d := cfg3579_C67) (bc c3579_N67_0 ball_nil) (by decide +kernel)
  have c3835_C68 : SubRefuteFrom 224694 (inpA 3835) 7 := by
    have c3835_N68_0 : SubRefuteFrom 155686 (inpA 3835) 4 := transportA (M' := 13086277632) (A' := inpA 3579) [(5,26), (1,32), (2,14), (17,27), (13,33), (14,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C4
    have c3835_N68_1 : SubRefuteFrom 90134 (inpA 3835) 4 := transportA (M' := 13086277632) (A' := inpA 3579) [(4,26), (1,32), (2,14), (16,27), (13,33), (14,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C4
    exact compactSub (d := cfg3835_C68) (bc c3835_N68_0 (bc c3835_N68_1 ball_nil)) (by decide +kernel)
  have c3831_C69 : SubRefuteFrom 7989120 (inpA 3831) 7 := compactSub (d := cfg3831_C69) ball_nil (by decide +kernel)
  have c4086_C70 : SubRefuteFrom 1006636860 (inpA 4086) 7 := by
    have c4086_N70_0 : SubRefuteFrom 738197548 (inpA 4086) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(27,14), (2,20), (3,17), (2,29), (5,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4086_N70_1 : SubRefuteFrom 1820 (inpA 4086) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(8,14), (9,26), (10,20), (2,17), (3,29), (4,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4086_N70_2 : SubRefuteFrom 939527736 (inpA 4086) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(27,17), (9,13), (10,1), (11,25), (3,16), (5,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    have c4086_N70_3 : SubRefuteFrom 872418612 (inpA 4086) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(8,17), (11,5), (10,29), (26,13), (29,1), (5,25), (2,16), (5,4), (4,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    exact compactSub (d := cfg4086_C70) (bc c4086_N70_0 (bc c4086_N70_1 (bc c4086_N70_2 (bc c4086_N70_3 ball_nil)))) (by decide +kernel)
  have c4063_C71 : SubRefuteFrom 63265546240 (inpA 4063) 7 := by
    have c4063_N71_0 : SubRefuteFrom 28360417280 (inpA 4063) 6 := transportA (M' := 32723435520) (A' := inpA 3071) [(15,20), (16,32), (13,26), (27,19), (33,22), (31,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C40
    exact compactSub (d := cfg4063_C71) (bc c4063_N71_0 ball_nil) (by decide +kernel)
  have c4063_C72 : SubRefuteFrom 62159822400 (inpA 4063) 7 := by
    have c4063_N72_0 : SubRefuteFrom 27263080000 (inpA 4063) 6 := transportA (M' := 27917395610) (A' := inpA 4063) [(28,4), (27,3), (6,1), (16,15), (12,13), (27,10), (28,9), (24,7), (34,33), (30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C41
    exact compactSub (d := cfg4063_C72) (bc c4063_N72_0 ball_nil) (by decide +kernel)
  have c4063_C73 : SubRefuteFrom 31625172800 (inpA 4063) 7 := compactSub (d := cfg4063_C73) ball_nil (by decide +kernel)
  have c4063_C74 : SubRefuteFrom 31146235712 (inpA 4063) 7 := compactSub (d := cfg4063_C74) ball_nil (by decide +kernel)
  have c3839_C75 : SubRefuteFrom 664537536 (inpA 3839) 7 := by
    have c3839_N75_0 : SubRefuteFrom 613416960 (inpA 3839) 3 := transportA (M' := 137280) (A' := inpA 2047) [(23,12), (29,6), (20,17), (26,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c3839_N75_1 : SubRefuteFrom 603982080 (inpA 3839) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (29,6), (8,17), (26,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg3839_C75) (bc c3839_N75_0 (bc c3839_N75_1 ball_nil)) (by decide +kernel)
  have c4031_C76 : SubRefuteFrom 11983680 (inpA 4031) 7 := by
    have c4031_N76_0 : SubRefuteFrom 10918464 (inpA 4031) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(9,26), (15,8), (21,20), (12,24), (17,6), (6,29), (12,11), (18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    exact compactSub (d := cfg4031_C76) (bc c4031_N76_0 ball_nil) (by decide +kernel)
  have c4093_C77 : SubRefuteFrom 27263080000 (inpA 4093) 7 := by
    have c4093_N77_0 : SubRefuteFrom 419534400 (inpA 4093) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(16,14), (12,26), (15,2), (28,13), (24,25), (27,1), (10,17), (6,29), (9,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    exact compactSub (d := cfg4093_C77) (bc c4093_N77_0 ball_nil) (by decide +kernel)
  have c3839_C78 : SubRefuteFrom 162279 (inpA 3839) 7 := compactSub (d := cfg3839_C78) ball_nil (by decide +kernel)
  have c4095_C79 : SubRefuteFrom 766774080 (inpA 4095) 7 := by
    have c4095_N79_0 : SubRefuteFrom 630458688 (inpA 4095) 5 := transportA (M' := 45771) (A' := inpA 4095) [(8,3), (11,0), (29,1), (26,9), (29,6), (24,7), (20,15), (23,12), (18,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C14
    have c4095_N79_1 : SubRefuteFrom 749734656 (inpA 4095) 5 := transportA (M' := 104025) (A' := inpA 4095) [(26,9), (27,10), (29,6), (20,15), (21,16), (23,12), (8,3), (9,4), (11,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C15
    have c4095_N79_2 : SubRefuteFrom 698616384 (inpA 4095) 5 := transportA (M' := 45771) (A' := inpA 4095) [(27,3), (24,0), (29,1), (11,7), (21,15), (18,12), (23,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C14
    have c4095_N79_3 : SubRefuteFrom 221512512 (inpA 4095) 5 := transportA (M' := 104025) (A' := inpA 4095) [(8,10), (21,15), (20,16), (18,12), (27,3), (26,4), (24,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C15
    exact compactSub (d := cfg4095_C79) (bc c4095_N79_0 (bc c4095_N79_1 (bc c4095_N79_2 (bc c4095_N79_3 ball_nil)))) (by decide +kernel)
  have c3062_C80 : SubRefuteFrom 1022365500 (inpA 3062) 8 := by
    have c3062_N80_0 : SubRefuteFrom 954207800 (inpA 3062) 6 := c3062_C16
    exact compactSub (d := cfg3062_C80) (bc c3062_N80_0 ball_nil) (by decide +kernel)
  have c3830_C81 : SubRefuteFrom 920346678 (inpA 3830) 8 := by
    have c3830_N81_0 : SubRefuteFrom 647651366 (inpA 3830) 6 := transportA (M' := 6923930) (A' := inpA 3574) [(17,16), (14,15), (25,7), (29,10), (26,9), (23,22), (20,21), (5,4), (2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C18
    exact compactSub (d := cfg3830_C81) (bc c3830_N81_0 ball_nil) (by decide +kernel)
  have c3830_C82 : SubRefuteFrom 6125015 (inpA 3830) 8 := compactSub (d := cfg3830_C82) ball_nil (by decide +kernel)
  have c3958_C83 : SubRefuteFrom 647653798 (inpA 3958) 8 := by
    have c3958_N83_0 : SubRefuteFrom 647651366 (inpA 3958) 6 := c3958_C17
    exact compactSub (d := cfg3958_C83) (bc c3958_N83_0 ball_nil) (by decide +kernel)
  have c4086_C84 : SubRefuteFrom 58902187446 (inpA 4086) 8 := by
    have c4086_N84_0 : SubRefuteFrom 886050100 (inpA 4086) 5 := transportA (M' := 10918505) (A' := inpA 4086) [(8,15), (28,12), (10,17), (26,9), (29,6), (28,11), (20,21), (22,18), (22,23), (2,3), (4,0), (4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C9
    have c4086_N84_1 : SubRefuteFrom 579338274 (inpA 4086) 3 := transportA (M' := 786627) (A' := inpA 4086) [(25,7), (29,6), (23,18), (5,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C0
    have c4086_N84_2 : SubRefuteFrom 5768598 (inpA 4086) 4 := transportA (M' := 1835463) (A' := inpA 4086) [(10,6), (22,18), (4,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C3
    have c4086_N84_3 : SubRefuteFrom 4719762 (inpA 4086) 3 := transportA (M' := 786627) (A' := inpA 4086) [(10,6), (22,18), (4,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C0
    have c4086_N84_4 : SubRefuteFrom 58902183990 (inpA 4086) 6 := c4086_C20
    have c4086_N84_5 : SubRefuteFrom 613416996 (inpA 4086) 3 := transportA (M' := 786627) (A' := inpA 4086) [(26,7), (29,6), (20,19), (23,18), (2,1), (5,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C0
    exact compactSub (d := cfg4086_C84) (bc c4086_N84_0 (bc c4086_N84_1 (bc c4086_N84_2 (bc c4086_N84_3 (bc c4086_N84_4 (bc c4086_N84_5 ball_nil)))))) (by decide +kernel)
  have c4086_C85 : SubRefuteFrom 971480697 (inpA 4086) 8 := by
    have c4086_N85_0 : SubRefuteFrom 2359881 (inpA 4086) 3 := transportA (M' := 786627) (A' := inpA 4086) [(9,7), (21,19), (3,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C0
    have c4086_N85_1 : SubRefuteFrom 835132529 (inpA 4086) 6 := c4086_C23
    have c4086_N85_2 : SubRefuteFrom 954207800 (inpA 4086) 5 := transportA (M' := 10918505) (A' := inpA 4086) [(27,15), (28,12), (29,17), (10,6), (22,18), (4,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C9
    have c4086_N85_3 : SubRefuteFrom 10918505 (inpA 4086) 5 := c4086_C9
    have c4086_N85_4 : SubRefuteFrom 6293016 (inpA 4086) 3 := transportA (M' := 786627) (A' := inpA 4086) [(9,7), (10,6), (21,19), (22,18), (3,1), (4,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C0
    exact compactSub (d := cfg4086_C85) (bc c4086_N85_0 (bc c4086_N85_1 (bc c4086_N85_2 (bc c4086_N85_3 (bc c4086_N85_4 ball_nil))))) (by decide +kernel)
  have c4022_C86 : SubRefuteFrom 251659215 (inpA 4022) 8 := by
    have c4022_N86_0 : SubRefuteFrom 184550091 (inpA 4022) 6 := transportA (M' := 872418612) (A' := inpA 3823) [(9,11), (7,5), (6,29), (27,10), (25,4), (24,28), (3,8), (1,2), (0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3823_C29
    exact compactSub (d := cfg4022_C86) (bc c4022_N86_0 ball_nil) (by decide +kernel)
  have c3574_C87 : SubRefuteFrom 237177 (inpA 3574) 8 := by
    have c3574_N87_0 : SubRefuteFrom 104025 (inpA 3574) 6 := c3574_C31
    exact compactSub (d := cfg3574_C87) (bc c3574_N87_0 ball_nil) (by decide +kernel)
  have c3067_C88 : SubRefuteFrom 112347 (inpA 3067) 8 := by
    have c3067_N88_0 : SubRefuteFrom 108186 (inpA 3067) 6 := c3067_C33
    have c3067_N88_1 : SubRefuteFrom 104025 (inpA 3067) 6 := c3067_C32
    exact compactSub (d := cfg3067_C88) (bc c3067_N88_0 (bc c3067_N88_1 ball_nil)) (by decide +kernel)
  have c3574_C89 : SubRefuteFrom 30541874944 (inpA 3574) 8 := by
    have c3574_N89_0 : SubRefuteFrom 477103872 (inpA 3574) 6 := transportA (M' := 108186) (A' := inpA 3067) [(26,9), (28,7), (27,10), (8,3), (10,1), (9,4), (20,15), (22,13), (21,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    exact compactSub (d := cfg3574_C89) (bc c3574_N89_0 ball_nil) (by decide +kernel)
  have c3830_C90 : SubRefuteFrom 10385856 (inpA 3830) 8 := compactSub (d := cfg3830_C90) ball_nil (by decide +kernel)
  have c3830_C91 : SubRefuteFrom 14380416 (inpA 3830) 8 := compactSub (d := cfg3830_C91) ball_nil (by decide +kernel)
  have c4094_C92 : SubRefuteFrom 212211 (inpA 4094) 8 := by
    have c4094_N92_0 : SubRefuteFrom 79059 (inpA 4094) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(7,26), (10,8), (16,20), (13,24), (16,6), (12,18), (1,29), (4,11), (0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    have c4094_N92_1 : SubRefuteFrom 208050 (inpA 4094) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(13,26), (16,8), (17,20), (7,24), (10,6), (4,18), (1,29), (4,11), (5,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    exact compactSub (d := cfg4094_C92) (bc c4094_N92_0 (bc c4094_N92_1 ball_nil)) (by decide +kernel)
  have c3551_C93 : SubRefuteFrom 63265312384 (inpA 3551) 8 := by
    have c3551_N93_0 : SubRefuteFrom 61083749888 (inpA 3551) 6 := transportA (M' := 54526156850) (A' := inpA 2015) [(23,13), (22,25), (10,1), (33,31), (21,16), (23,28), (11,4), (33,34), (27,17), (21,29), (9,5), (33,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C26
    have c3551_N93_1 : SubRefuteFrom 28360312448 (inpA 3551) 6 := transportA (M' := 54526156850) (A' := inpA 2015) [(22,13), (10,1), (19,16), (25,28), (7,4), (31,34), (21,17), (27,29), (9,5), (33,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C26
    have c3551_N93_2 : SubRefuteFrom 63265308672 (inpA 3551) 6 := transportA (M' := 28991141568) (A' := inpA 3039) [(25,12), (29,15), (28,13), (27,16), (19,6), (23,9), (22,7), (21,10), (35,30), (35,33), (33,31), (33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C30
    exact compactSub (d := cfg3551_C93) (bc c3551_N93_0 (bc c3551_N93_1 (bc c3551_N93_2 ball_nil))) (by decide +kernel)
  have c3039_C94 : SubRefuteFrom 63250108090 (inpA 3039) 8 := compactSub (d := cfg3039_C94) ball_nil (by decide +kernel)
  have c3935_C95 : SubRefuteFrom 63250341946 (inpA 3935) 8 := compactSub (d := cfg3935_C95) ball_nil (by decide +kernel)
  have c3935_C96 : SubRefuteFrom 58888249398 (inpA 3935) 8 := compactSub (d := cfg3935_C96) ball_nil (by decide +kernel)
  have c3999_C97 : SubRefuteFrom 49073359725 (inpA 3999) 8 := compactSub (d := cfg3999_C97) ball_nil (by decide +kernel)
  have c3039_C98 : SubRefuteFrom 32723558400 (inpA 3039) 8 := by
    have c3039_N98_0 : SubRefuteFrom 28360417280 (inpA 3039) 6 := transportA (M' := 32723435520) (A' := inpA 3039) [(15,20), (13,26), (19,27), (16,32), (22,33), (28,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C24
    have c3039_N98_1 : SubRefuteFrom 32723435520 (inpA 3039) 6 := c3039_C24
    exact compactSub (d := cfg3039_C98) (bc c3039_N98_0 (bc c3039_N98_1 ball_nil)) (by decide +kernel)
  have c3039_C99 : SubRefuteFrom 58888252800 (inpA 3039) 8 := by
    have c3039_N99_0 : SubRefuteFrom 56706993408 (inpA 3039) 5 := transportA (M' := 30534534912) (A' := inpA 3039) [(11,9), (29,27), (35,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C10
    have c3039_N99_1 : SubRefuteFrom 54526160000 (inpA 3039) 6 := transportA (M' := 54526160000) (A' := inpA 2015) [(25,7), (16,17), (10,29), (28,11), (34,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C25
    exact compactSub (d := cfg3039_C99) (bc c3039_N99_0 (bc c3039_N99_1 ball_nil)) (by decide +kernel)
  have c3039_C100 : SubRefuteFrom 31625172800 (inpA 3039) 8 := by
    have c3039_N100_0 : SubRefuteFrom 30534534912 (inpA 3039) 5 := c3039_C10
    have c3039_N100_1 : SubRefuteFrom 27263080000 (inpA 3039) 6 := c3039_C27
    exact compactSub (d := cfg3039_C100) (bc c3039_N100_0 (bc c3039_N100_1 ball_nil)) (by decide +kernel)
  have c3551_C101 : SubRefuteFrom 31632773120 (inpA 3551) 8 := by
    have c3551_N101_0 : SubRefuteFrom 13086228480 (inpA 3551) 3 := c3551_C1
    exact compactSub (d := cfg3551_C101) (bc c3551_N101_0 ball_nil) (by decide +kernel)
  have c3958_C102 : SubRefuteFrom 32715573150 (inpA 3958) 8 := by
    have c3958_N102_0 : SubRefuteFrom 23991420310 (inpA 3958) 7 := transportA (M' := 31625170944) (A' := inpA 3807) [(8,15), (1,16), (4,12), (2,14), (10,27), (31,28), (28,24), (4,26), (7,33), (31,34), (25,30), (1,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3807_C62
    exact compactSub (d := cfg3958_C102) (bc c3958_N102_0 ball_nil) (by decide +kernel)
  have c3958_C103 : SubRefuteFrom 32723558400 (inpA 3958) 8 := by
    have c3958_N103_0 : SubRefuteFrom 23997276160 (inpA 3958) 7 := transportA (M' := 31625170944) (A' := inpA 3807) [(20,15), (19,16), (22,12), (20,14), (16,27), (31,28), (28,24), (22,26), (13,33), (31,34), (25,30), (19,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3807_C62
    exact compactSub (d := cfg3958_C103) (bc c3958_N103_0 ball_nil) (by decide +kernel)
  have c3830_C104 : SubRefuteFrom 42530245095 (inpA 3830) 8 := compactSub (d := cfg3830_C104) ball_nil (by decide +kernel)
  have c3831_C105 : SubRefuteFrom 41886316992 (inpA 3831) 8 := compactSub (d := cfg3831_C105) ball_nil (by decide +kernel)
  have c4079_C106 : SubRefuteFrom 869219520 (inpA 4079) 8 := by
    have c4079_N106_0 : SubRefuteFrom 869010624 (inpA 4079) 6 := transportA (M' := 596379875) (A' := inpA 2047) [(10,19), (19,1), (28,24), (19,6), (22,18), (18,0), (25,11), (28,23), (24,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C36
    have c4079_N106_1 : SubRefuteFrom 805309440 (inpA 4079) 3 := transportA (M' := 137280) (A' := inpA 2047) [(28,12), (10,6), (29,17), (28,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4079_N106_2 : SubRefuteFrom 852172800 (inpA 4079) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(23,5), (23,13), (19,1), (22,25), (29,16), (25,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    have c4079_N106_3 : SubRefuteFrom 855850176 (inpA 4079) 6 := c4079_C34
    have c4079_N106_4 : SubRefuteFrom 579338240 (inpA 4079) 3 := transportA (M' := 137280) (A' := inpA 2047) [(23,12), (19,6), (29,17), (25,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4079_N106_5 : SubRefuteFrom 553650240 (inpA 4079) 3 := transportA (M' := 137280) (A' := inpA 2047) [(24,12), (29,17), (24,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg4079_C106) (bc c4079_N106_0 (bc c4079_N106_1 (bc c4079_N106_2 (bc c4079_N106_3 (bc c4079_N106_4 (bc c4079_N106_5 ball_nil)))))) (by decide +kernel)
  have c4063_C107 : SubRefuteFrom 49073359725 (inpA 4063) 8 := by
    have c4063_N107_0 : SubRefuteFrom 49073359680 (inpA 4063) 6 := c4063_C37
    have c4063_N107_1 : SubRefuteFrom 40349206848 (inpA 4063) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(8,17), (11,5), (6,29), (26,13), (29,1), (24,25), (32,16), (35,4), (30,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    have c4063_N107_2 : SubRefuteFrom 14176748352 (inpA 4063) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(8,17), (9,5), (6,29), (26,13), (27,1), (24,25), (32,16), (33,4), (30,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    have c4063_N107_3 : SubRefuteFrom 39258685440 (inpA 4063) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (29,6), (32,17), (35,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4063_N107_4 : SubRefuteFrom 49073356845 (inpA 4063) 6 := transportA (M' := 855850176) (A' := inpA 4079) [(26,11), (27,10), (32,6), (35,7), (2,17), (3,16), (5,12), (0,13), (32,29), (33,28), (35,24), (30,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4079_C34
    have c4063_N107_5 : SubRefuteFrom 13086228480 (inpA 4063) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (27,6), (32,17), (33,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg4063_C107) (bc c4063_N107_0 (bc c4063_N107_1 (bc c4063_N107_2 (bc c4063_N107_3 (bc c4063_N107_4 (bc c4063_N107_5 ball_nil)))))) (by decide +kernel)
  have c4063_C108 : SubRefuteFrom 32723558400 (inpA 4063) 8 := by
    have c4063_N108_0 : SubRefuteFrom 28360417280 (inpA 4063) 6 := transportA (M' := 32723435520) (A' := inpA 3071) [(15,20), (16,32), (13,26), (27,19), (33,22), (31,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C40
    have c4063_N108_1 : SubRefuteFrom 13086228480 (inpA 4063) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (27,6), (32,17), (33,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg4063_C108) (bc c4063_N108_0 (bc c4063_N108_1 ball_nil)) (by decide +kernel)
  have c4091_C109 : SubRefuteFrom 654473703 (inpA 4091) 8 := by
    have c4091_N109_0 : SubRefuteFrom 155686 (inpA 4091) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(2,14), (5,26), (1,20), (14,17), (17,29), (13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4091_N109_1 : SubRefuteFrom 153920 (inpA 4091) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(8,14), (11,26), (6,20), (14,17), (17,29), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4091_N109_2 : SubRefuteFrom 654471207 (inpA 4091) 6 := transportA (M' := 27263080000) (A' := inpA 3071) [(5,9), (2,15), (1,27), (0,33), (29,6), (26,12), (25,24), (24,30), (17,10), (14,16), (13,28), (12,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C35
    have c4091_N109_3 : SubRefuteFrom 139298 (inpA 4091) 3 := transportA (M' := 137280) (A' := inpA 2047) [(5,12), (1,6), (13,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4091_N109_4 : SubRefuteFrom 654473664 (inpA 4091) 6 := transportA (M' := 27263080000) (A' := inpA 3071) [(11,9), (8,15), (29,27), (7,33), (29,6), (26,12), (25,30), (17,10), (14,16), (12,28), (13,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C35
    have c4091_N109_5 : SubRefuteFrom 137280 (inpA 4091) 3 := transportA (M' := 137280) (A' := inpA 2047) [(12,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg4091_C109) (bc c4091_N109_0 (bc c4091_N109_1 (bc c4091_N109_2 (bc c4091_N109_3 (bc c4091_N109_4 (bc c4091_N109_5 ball_nil)))))) (by decide +kernel)
  have c4086_C110 : SubRefuteFrom 16361718720 (inpA 4086) 8 := by
    have c4086_N110_0 : SubRefuteFrom 221512512 (inpA 4086) 5 := transportA (M' := 218104653) (A' := inpA 3839) [(21,3), (27,6), (18,0), (21,8), (20,2), (18,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C13
    have c4086_N110_1 : SubRefuteFrom 1835456 (inpA 4086) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(8,14), (7,26), (6,20), (20,17), (19,29), (18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4086_N110_2 : SubRefuteFrom 2359872 (inpA 4086) 3 := transportA (M' := 137280) (A' := inpA 2047) [(9,12), (21,17), (18,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4086_N110_3 : SubRefuteFrom 786624 (inpA 4086) 3 := transportA (M' := 137280) (A' := inpA 2047) [(7,12), (19,17), (18,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    exact compactSub (d := cfg4086_C110) (bc c4086_N110_0 (bc c4086_N110_1 (bc c4086_N110_2 (bc c4086_N110_3 ball_nil)))) (by decide +kernel)
  have c3839_C111 : SubRefuteFrom 57797729600 (inpA 3839) 8 := by
    have c3839_N111_0 : SubRefuteFrom 56908537152 (inpA 3839) 6 := transportA (M' := 31138633536) (A' := inpA 3839) [(11,9), (17,15), (35,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C43
    have c3839_N111_1 : SubRefuteFrom 39258685440 (inpA 3839) 3 := transportA (M' := 137280) (A' := inpA 2047) [(35,12), (29,6), (32,17), (26,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c3839_N111_2 : SubRefuteFrom 39258832896 (inpA 3839) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(35,26), (32,20), (14,17), (32,29), (26,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c3839_N111_3 : SubRefuteFrom 603982080 (inpA 3839) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (29,6), (8,17), (26,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c3839_N111_4 : SubRefuteFrom 620910912 (inpA 3839) 5 := transportA (M' := 218104653) (A' := inpA 3839) [(11,9), (17,3), (29,27), (12,0), (14,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C13
    exact compactSub (d := cfg3839_C111) (bc c3839_N111_0 (bc c3839_N111_1 (bc c3839_N111_2 (bc c3839_N111_3 (bc c3839_N111_4 ball_nil))))) (by decide +kernel)
  have c4091_C112 : SubRefuteFrom 31625172800 (inpA 4091) 8 := by
    have c4091_N112_0 : SubRefuteFrom 30534649600 (inpA 4091) 6 := transportA (M' := 939757112) (A' := inpA 4091) [(8,27), (26,28), (27,29), (26,9), (27,10), (28,11), (32,3), (33,4), (34,5), (14,15), (15,16), (16,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4091_C44
    have c4091_N112_1 : SubRefuteFrom 54080 (inpA 4091) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(8,14), (9,26), (6,20), (14,17), (15,29), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4091_N112_2 : SubRefuteFrom 104000 (inpA 4091) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(10,14), (9,26), (6,20), (16,17), (15,29), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    exact compactSub (d := cfg4091_C112) (bc c4091_N112_0 (bc c4091_N112_1 (bc c4091_N112_2 ball_nil))) (by decide +kernel)
  have c4091_C113 : SubRefuteFrom 956538489 (inpA 4091) 8 := by
    have c4091_N113_0 : SubRefuteFrom 137280 (inpA 4091) 3 := transportA (M' := 137280) (A' := inpA 2047) [(12,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4091_N113_1 : SubRefuteFrom 939757112 (inpA 4091) 6 := c4091_C44
    have c4091_N113_2 : SubRefuteFrom 37440 (inpA 4091) 3 := transportA (M' := 137280) (A' := inpA 2047) [(9,12), (15,17), (12,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4091_N113_3 : SubRefuteFrom 104025 (inpA 4091) 5 := transportA (M' := 218104653) (A' := inpA 3839) [(10,3), (3,27), (3,6), (4,0), (0,24), (15,8), (16,2), (12,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C13
    have c4091_N113_4 : SubRefuteFrom 822287424 (inpA 4091) 5 := transportA (M' := 218104653) (A' := inpA 3839) [(11,9), (10,3), (29,27), (29,6), (28,0), (17,8), (16,2), (12,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C13
    exact compactSub (d := cfg4091_C113) (bc c4091_N113_0 (bc c4091_N113_1 (bc c4091_N113_2 (bc c4091_N113_3 (bc c4091_N113_4 ball_nil))))) (by decide +kernel)
  have c2047_C114 : SubRefuteFrom 664537536 (inpA 2047) 8 := by
    have c2047_N114_0 : SubRefuteFrom 647498112 (inpA 2047) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(8,20), (25,24), (19,6), (7,18), (11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    have c2047_N114_1 : SubRefuteFrom 630458688 (inpA 2047) 6 := c2047_C38
    exact compactSub (d := cfg2047_C114) (bc c2047_N114_0 (bc c2047_N114_1 ball_nil)) (by decide +kernel)
  have c4063_C115 : SubRefuteFrom 31146235741 (inpA 4063) 8 := by
    have c4063_N115_0 : SubRefuteFrom 31146235712 (inpA 4063) 7 := c4063_C74
    exact compactSub (d := cfg4063_C115) (bc c4063_N115_0 ball_nil) (by decide +kernel)
  have c4086_C116 : SubRefuteFrom 10452471 (inpA 4086) 9 := by
    have c4086_N116_0 : SubRefuteFrom 1930711 (inpA 4086) 7 := c4086_C50
    have c4086_N116_1 : SubRefuteFrom 9120946 (inpA 4086) 6 := transportA (M' := 865491) (A' := inpA 4086) [(17,6), (7,13), (11,12), (10,16), (5,0), (23,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C19
    have c4086_N116_2 : SubRefuteFrom 9387251 (inpA 4086) 7 := c4086_C49
    have c4086_N116_3 : SubRefuteFrom 865491 (inpA 4086) 6 := c4086_C19
    have c4086_N116_4 : SubRefuteFrom 10186166 (inpA 4086) 7 := transportA (M' := 1930711) (A' := inpA 4086) [(17,6), (8,14), (7,13), (11,12), (10,16), (5,0), (23,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C50
    exact compactSub (d := cfg4086_C116) (bc c4086_N116_0 (bc c4086_N116_1 (bc c4086_N116_2 (bc c4086_N116_3 (bc c4086_N116_4 ball_nil))))) (by decide +kernel)
  have c4086_C117 : SubRefuteFrom 443397851 (inpA 4086) 9 := by
    have c4086_N117_0 : SubRefuteFrom 443131546 (inpA 4086) 7 := c4086_C55
    have c4086_N117_1 : SubRefuteFrom 6923930 (inpA 4086) 6 := c4086_C22
    have c4086_N117_2 : SubRefuteFrom 7190235 (inpA 4086) 7 := c4086_C52
    have c4086_N117_3 : SubRefuteFrom 5059795 (inpA 4086) 6 := c4086_C21
    have c4086_N117_4 : SubRefuteFrom 307049683 (inpA 4086) 7 := c4086_C54
    exact compactSub (d := cfg4086_C117) (bc c4086_N117_0 (bc c4086_N117_1 (bc c4086_N117_2 (bc c4086_N117_3 (bc c4086_N117_4 ball_nil))))) (by decide +kernel)
  have c4086_C118 : SubRefuteFrom 50176122926 (inpA 4086) 9 := by
    have c4086_N118_0 : SubRefuteFrom 783999022 (inpA 4086) 7 := transportA (M' := 7989150) (A' := inpA 4086) [(14,15), (17,16), (27,8), (26,9), (25,7), (29,10), (20,21), (23,22), (2,3), (5,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C53
    have c4086_N118_1 : SubRefuteFrom 647651366 (inpA 4086) 6 := transportA (M' := 6923930) (A' := inpA 4086) [(14,15), (17,16), (26,9), (25,7), (29,10), (20,21), (23,22), (2,3), (5,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C22
    exact compactSub (d := cfg4086_C118) (bc c4086_N118_0 (bc c4086_N118_1 ball_nil)) (by decide +kernel)
  have c2015_C119 : SubRefuteFrom 42540468672 (inpA 2015) 9 := by
    have c2015_N119_0 : SubRefuteFrom 40349206848 (inpA 2015) 6 := c2015_C28
    have c2015_N119_1 : SubRefuteFrom 41449684992 (inpA 2015) 6 := transportA (M' := 40349206848) (A' := inpA 2015) [(25,24), (20,8), (19,6), (23,11), (31,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C28
    exact compactSub (d := cfg2015_C119) (bc c2015_N119_0 (bc c2015_N119_1 ball_nil)) (by decide +kernel)
  have c3583_C120 : SubRefuteFrom 245499 (inpA 3583) 9 := by
    have c3583_N120_0 : SubRefuteFrom 178923 (inpA 3583) 7 := transportA (M' := 664537536) (A' := inpA 3839) [(0,11), (12,23), (1,29), (5,7), (17,19), (11,25), (1,6), (13,18), (7,24), (3,8), (15,20), (9,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C75
    have c3583_N120_1 : SubRefuteFrom 104025 (inpA 3583) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(16,14), (4,26), (10,2), (12,13), (0,25), (6,1), (15,17), (3,29), (9,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    exact compactSub (d := cfg3583_C120) (bc c3583_N120_0 (bc c3583_N120_1 ball_nil)) (by decide +kernel)
  have c3999_C121 : SubRefuteFrom 51254397935 (inpA 3999) 10 := by
    have c3999_N121_0 : SubRefuteFrom 49073359725 (inpA 3999) 8 := c3999_C97
    have c3999_N121_1 : SubRefuteFrom 46892321515 (inpA 3999) 8 := transportA (M' := 63250108090) (A' := inpA 3039) [(6,10), (0,4), (24,28), (30,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C94
    have c3999_N121_2 : SubRefuteFrom 16357786575 (inpA 3999) 8 := transportA (M' := 58888249398) (A' := inpA 3935) [(8,2), (9,5), (7,4), (6,1), (2,14), (3,17), (1,16), (0,13), (27,29), (24,28), (24,25), (33,35), (30,34), (30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3935_C96
    exact compactSub (d := cfg3999_C121) (bc c3999_N121_0 (bc c3999_N121_1 (bc c3999_N121_2 ball_nil))) (by decide +kernel)
  have c3935_C122 : SubRefuteFrom 67612434494 (inpA 3935) 10 := by
    have c3935_N122_0 : SubRefuteFrom 58888249398 (inpA 3935) 8 := c3935_C96
    have c3935_N122_1 : SubRefuteFrom 63250341946 (inpA 3935) 8 := c3935_C95
    have c3935_N122_2 : SubRefuteFrom 32715694110 (inpA 3935) 8 := transportA (M' := 32723558400) (A' := inpA 3039) [(2,14), (3,15), (4,13), (1,16), (14,20), (15,21), (16,19), (13,22), (25,28), (31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C98
    exact compactSub (d := cfg3935_C122) (bc c3935_N122_0 (bc c3935_N122_1 (bc c3935_N122_2 ball_nil))) (by decide +kernel)
  have c2015_Root : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := by
    have c2015_0 : SubRefuteFrom 42540468672 (inpA 2015) 9 := c2015_C119
    exact singleCompact (d := cfg2015_Root) (bc c2015_0 ball_nil) (by decide +kernel)
  have c2031_Root : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := by
    have c2031_0 : SubRefuteFrom 41439723558 (inpA 2031) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(2,21), (1,19), (5,18), (32,15), (31,13), (35,12), (26,9), (25,7), (29,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    exact singleCompact (d := cfg2031_Root) (bc c2031_0 ball_nil) (by decide +kernel)
  have c2038_Root : RootFree 68719476735 (inpA 2038) 13 (inpA 2038) := by
    have c2038_0 : SubRefuteFrom 1022365500 (inpA 2038) 8 := transportA (M' := 1022365500) (A' := inpA 3062) [(8,27), (9,26), (10,29), (11,28), (21,20), (23,22), (3,2), (5,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3062_C80
    have c2038_1 : SubRefuteFrom 851971250 (inpA 2038) 7 := c2038_C47
    have c2038_2 : SubRefuteFrom 9320640 (inpA 2038) 7 := c2038_C57
    have c2038_3 : SubRefuteFrom 637689894 (inpA 2038) 7 := transportA (M' := 419534400) (A' := inpA 3581) [(14,16), (13,12), (17,15), (26,28), (25,24), (29,27), (2,10), (1,6), (5,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3581_C60
    exact singleCompact (d := cfg2038_Root) (bc c2038_0 (bc c2038_1 (bc c2038_2 (bc c2038_3 ball_nil)))) (by decide +kernel)
  have c2039_Root : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := by
    have c2039_0 : SubRefuteFrom 9320640 (inpA 2039) 7 := transportA (M' := 9320640) (A' := inpA 2038) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg2039_Root) (bc c2039_0 ball_nil) (by decide +kernel)
  have c2043_Root : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := by
    have c2043_0 : SubRefuteFrom 886263040 (inpA 2043) 8 := transportA (M' := 14380416) (A' := inpA 3830) [(26,13), (28,7), (16,8), (29,19), (11,22), (17,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3830_C91
    exact singleCompact (d := cfg2043_Root) (bc c2043_0 ball_nil) (by decide +kernel)
  have c2045_Root : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := by
    have c2045_0 : SubRefuteFrom 145635 (inpA 2045) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(13,12), (0,7), (1,6), (5,11), (6,19), (7,18), (11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg2045_Root) (bc c2045_0 ball_nil) (by decide +kernel)
  have c2046_Root : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := by
    have c2046_0 : SubRefuteFrom 838864050 (inpA 2046) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (28,12), (29,17), (10,6), (1,19), (4,18), (5,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg2046_Root) (bc c2046_0 ball_nil) (by decide +kernel)
  have c2047_Root : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := by
    have c2047_0 : SubRefuteFrom 664537536 (inpA 2047) 8 := c2047_C114
    exact singleCompact (d := cfg2047_Root) (bc c2047_0 ball_nil) (by decide +kernel)
  have c3039_Root : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := by
    have c3039_0 : SubRefuteFrom 31625172800 (inpA 3039) 8 := c3039_C100
    have c3039_1 : SubRefuteFrom 63265312384 (inpA 3039) 8 := transportA (M' := 63250108090) (A' := inpA 3039) [(21,3), (23,5), (19,1), (22,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3039_C94
    have c3039_2 : SubRefuteFrom 58888252800 (inpA 3039) 8 := c3039_C99
    have c3039_3 : SubRefuteFrom 27917395610 (inpA 3039) 7 := transportA (M' := 53435636800) (A' := inpA 2015) [(15,16), (9,28), (3,10), (33,34), (13,12), (7,24), (1,6), (31,30), (16,17), (10,29), (4,11), (34,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C56
    have c3039_4 : SubRefuteFrom 32723558400 (inpA 3039) 8 := c3039_C98
    have exactFrontier3039 : singleKids cfg3039_Root = frontier3039 := eq_of_beq (by decide +kernel : (singleKids cfg3039_Root == frontier3039) = true)
    have part3039_0 : (frontier3039.take 3).all (searchLeaf cfg3039_Root) = true := by decide +kernel
    have part3039_3 : ((frontier3039.drop 3).take 3).all (searchLeaf cfg3039_Root) = true := by decide +kernel
    have part3039_6 : (frontier3039.drop 6).all (searchLeaf cfg3039_Root) = true := by decide +kernel
    exact singleStaged (d := cfg3039_Root) rfl (bc c3039_0 (bc c3039_1 (bc c3039_2 (bc c3039_3 (bc c3039_4 ball_nil))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier3039]; exact (all_first frontier3039 (searchLeaf cfg3039_Root) 3 part3039_0 (all_next frontier3039 (searchLeaf cfg3039_Root) 3 3 part3039_3 part3039_6)))
  have c3055_Root : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := by
    have c3055_0 : SubRefuteFrom 851971200 (inpA 3055) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(22,13), (28,12), (10,17), (28,7), (29,6), (22,11), (29,19), (25,18), (28,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3055_Root) (bc c3055_0 ball_nil) (by decide +kernel)
  have c3062_Root : RootFree 68719476735 (inpA 3062) 13 (inpA 3062) := by
    have c3062_0 : SubRefuteFrom 108186 (inpA 3062) 7 := transportA (M' := 419534400) (A' := inpA 3581) [(13,12), (16,15), (4,28), (7,24), (3,27), (3,10), (1,6), (4,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3581_C60
    have c3062_1 : SubRefuteFrom 851971250 (inpA 3062) 7 := transportA (M' := 851971250) (A' := inpA 2038) [(25,7), (29,10), (28,11), (22,23), (4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C47
    have c3062_2 : SubRefuteFrom 1022365500 (inpA 3062) 8 := c3062_C80
    have c3062_3 : SubRefuteFrom 988520448 (inpA 3062) 7 := c3062_C59
    have exactFrontier3062 : singleKids cfg3062_Root = frontier3062 := eq_of_beq (by decide +kernel : (singleKids cfg3062_Root == frontier3062) = true)
    have part3062_0 : (frontier3062.take 3).all (searchLeaf cfg3062_Root) = true := by decide +kernel
    have part3062_3 : ((frontier3062.drop 3).take 3).all (searchLeaf cfg3062_Root) = true := by decide +kernel
    have part3062_6 : ((frontier3062.drop 6).take 3).all (searchLeaf cfg3062_Root) = true := by decide +kernel
    have part3062_9 : (frontier3062.drop 9).all (searchLeaf cfg3062_Root) = true := by decide +kernel
    exact singleStaged (d := cfg3062_Root) rfl (bc c3062_0 (bc c3062_1 (bc c3062_2 (bc c3062_3 ball_nil)))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier3062]; exact (all_first frontier3062 (searchLeaf cfg3062_Root) 3 part3062_0 (all_next frontier3062 (searchLeaf cfg3062_Root) 3 3 part3062_3 (all_next frontier3062 (searchLeaf cfg3062_Root) 6 3 part3062_6 part3062_9))))
  have c3063_Root : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := by
    have c3063_0 : SubRefuteFrom 851971200 (inpA 3063) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (28,12), (10,17), (25,7), (29,6), (28,11), (22,18), (22,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3063_Root) (bc c3063_0 ball_nil) (by decide +kernel)
  have c3067_Root : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := by
    have c3067_0 : SubRefuteFrom 112347 (inpA 3067) 8 := c3067_C88
    exact singleCompact (d := cfg3067_Root) (bc c3067_0 ball_nil) (by decide +kernel)
  have c3069_Root : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := by
    have c3069_0 : SubRefuteFrom 954207744 (inpA 3069) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(27,21), (29,19), (28,18), (21,15), (23,13), (22,12), (11,7), (10,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    exact singleCompact (d := cfg3069_Root) (bc c3069_0 ball_nil) (by decide +kernel)
  have c3070_Root : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := by
    have c3070_0 : SubRefuteFrom 838864050 (inpA 3070) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (28,12), (10,17), (25,7), (29,6), (28,11), (1,19), (5,18), (4,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3070_Root) (bc c3070_0 ball_nil) (by decide +kernel)
  have c3071_Root : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := by
    have c3071_0 : SubRefuteFrom 988286592 (inpA 3071) 8 := transportA (M' := 664537536) (A' := inpA 2047) [(9,26), (21,8), (27,20), (22,25), (28,7), (10,19), (7,24), (19,6), (25,18), (10,29), (22,11), (28,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C114
    exact singleCompact (d := cfg3071_Root) (bc c3071_0 ball_nil) (by decide +kernel)
  have c3551_Root : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := by
    have c3551_0 : SubRefuteFrom 27263080000 (inpA 3551) 7 := transportA (M' := 53435636800) (A' := inpA 2015) [(15,17), (27,29), (9,11), (33,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C56
    have c3551_1 : SubRefuteFrom 31632773120 (inpA 3551) 8 := c3551_C101
    have c3551_2 : SubRefuteFrom 14176748365 (inpA 3551) 7 := c3551_C58
    have c3551_3 : SubRefuteFrom 63265312384 (inpA 3551) 8 := c3551_C93
    have c3551_4 : SubRefuteFrom 26850203200 (inpA 3551) 7 := transportA (M' := 53435636800) (A' := inpA 2015) [(22,28), (18,24), (15,17), (21,29), (9,11), (33,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C56
    exact singleCompact (d := cfg3551_Root) (bc c3551_0 (bc c3551_1 (bc c3551_2 (bc c3551_3 (bc c3551_4 ball_nil))))) (by decide +kernel)
  have c3567_Root : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := by
    have c3567_0 : SubRefuteFrom 30534534912 (inpA 3567) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(8,21), (10,19), (26,18), (32,15), (34,13), (33,12), (26,9), (28,7), (27,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    exact singleCompact (d := cfg3567_Root) (bc c3567_0 ball_nil) (by decide +kernel)
  have c3574_Root : RootFree 68719476735 (inpA 3574) 13 (inpA 3574) := by
    have c3574_0 : SubRefuteFrom 237177 (inpA 3574) 8 := c3574_C87
    have c3574_1 : SubRefuteFrom 30541874944 (inpA 3574) 8 := c3574_C89
    have c3574_2 : SubRefuteFrom 754977645 (inpA 3574) 8 := transportA (M' := 112347) (A' := inpA 3067) [(26,9), (24,7), (29,6), (27,10), (8,3), (6,1), (11,0), (9,4), (2,15), (0,13), (5,12), (3,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C88
    have c3574_3 : SubRefuteFrom 988520506 (inpA 3574) 8 := transportA (M' := 6125015) (A' := inpA 3830) [(25,7), (17,10), (29,6), (15,8), (25,13), (29,16), (28,12), (27,14), (23,22), (22,18), (21,20), (5,4), (4,0), (3,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3830_C82
    have c3574_4 : SubRefuteFrom 503439390 (inpA 3574) 7 := transportA (M' := 30534647836) (A' := inpA 3579) [(13,26), (1,32), (2,14), (26,4), (25,28), (28,34), (1,16), (2,3), (1,27), (4,33), (3,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C67
    have c3574_5 : SubRefuteFrom 988286592 (inpA 3574) 7 := transportA (M' := 721423083) (A' := inpA 3574) [(28,24), (10,6), (19,1), (22,0), (23,5), (21,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C65
    have c3574_6 : SubRefuteFrom 218104653 (inpA 3574) 6 := transportA (M' := 108186) (A' := inpA 3067) [(26,9), (24,7), (27,10), (8,3), (6,1), (9,4), (2,15), (0,13), (3,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    exact singleCompact (d := cfg3574_Root) (bc c3574_0 (bc c3574_1 (bc c3574_2 (bc c3574_3 (bc c3574_4 (bc c3574_5 (bc c3574_6 ball_nil))))))) (by decide +kernel)
  have c3575_Root : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := by
    have c3575_0 : SubRefuteFrom 221512512 (inpA 3575) 6 := transportA (M' := 108186) (A' := inpA 3067) [(26,9), (24,7), (27,10), (8,3), (6,1), (9,4), (20,15), (18,13), (21,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3575_1 : SubRefuteFrom 6923904 (inpA 3575) 6 := transportA (M' := 108186) (A' := inpA 3067) [(19,10), (21,3), (10,1), (22,4), (9,13), (21,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3575_2 : SubRefuteFrom 732695232 (inpA 3575) 7 := transportA (M' := 721423083) (A' := inpA 3574) [(19,1), (18,0), (23,5), (21,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C65
    have c3575_3 : SubRefuteFrom 15270993920 (inpA 3575) 7 := transportA (M' := 30534647836) (A' := inpA 3579) [(20,2), (20,14), (13,4), (25,28), (31,34), (19,16), (21,3), (21,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C67
    exact singleCompact (d := cfg3575_Root) (bc c3575_0 (bc c3575_1 (bc c3575_2 (bc c3575_3 ball_nil)))) (by decide +kernel)
  have c3579_Root : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := by
    have c3579_0 : SubRefuteFrom 218157888 (inpA 3579) 6 := transportA (M' := 108186) (A' := inpA 3067) [(26,9), (24,7), (27,10), (8,3), (6,1), (9,4), (14,15), (12,13), (15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3579_1 : SubRefuteFrom 27263080000 (inpA 3579) 7 := c3579_C64
    have c3579_2 : SubRefuteFrom 30534647836 (inpA 3579) 7 := c3579_C67
    have c3579_3 : SubRefuteFrom 108186 (inpA 3579) 6 := transportA (M' := 104025) (A' := inpA 3067) [(1,6), (10,3), (7,0), (9,4), (13,12), (15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C32
    exact singleCompact (d := cfg3579_Root) (bc c3579_0 (bc c3579_1 (bc c3579_2 (bc c3579_3 ball_nil)))) (by decide +kernel)
  have c3581_Root : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := by
    have c3581_0 : SubRefuteFrom 419534400 (inpA 3581) 7 := c3581_C60
    exact singleCompact (d := cfg3581_Root) (bc c3581_0 ball_nil) (by decide +kernel)
  have c3582_Root : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := by
    have c3582_0 : SubRefuteFrom 218104653 (inpA 3582) 6 := transportA (M' := 108186) (A' := inpA 3067) [(26,9), (24,7), (27,10), (8,3), (6,1), (9,4), (2,15), (0,13), (3,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3582_1 : SubRefuteFrom 108186 (inpA 3582) 6 := transportA (M' := 108186) (A' := inpA 3067) [(10,1), (9,13), (3,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3582_2 : SubRefuteFrom 721423083 (inpA 3582) 7 := transportA (M' := 721423083) (A' := inpA 3574) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C65
    have c3582_3 : SubRefuteFrom 15267323918 (inpA 3582) 7 := transportA (M' := 30534647836) (A' := inpA 3579) [(2,14), (13,4), (25,28), (31,34), (1,16), (3,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C67
    exact singleCompact (d := cfg3582_Root) (bc c3582_0 (bc c3582_1 (bc c3582_2 (bc c3582_3 ball_nil)))) (by decide +kernel)
  have c3583_Root : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := by
    have c3583_0 : SubRefuteFrom 245499 (inpA 3583) 9 := c3583_C120
    exact singleCompact (d := cfg3583_Root) (bc c3583_0 ball_nil) (by decide +kernel)
  have c3807_Root : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := by
    have c3807_0 : SubRefuteFrom 56908537152 (inpA 3807) 7 := transportA (M' := 49392312366) (A' := inpA 3807) [(16,15), (12,13), (10,3), (6,1), (11,5), (8,2), (34,33), (30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3807_C66
    have c3807_1 : SubRefuteFrom 47994372096 (inpA 3807) 6 := transportA (M' := 104025) (A' := inpA 3574) [(21,16), (27,10), (33,4), (23,12), (29,6), (35,0), (20,15), (26,9), (32,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C31
    have c3807_2 : SubRefuteFrom 31625170944 (inpA 3807) 7 := c3807_C62
    have c3807_3 : SubRefuteFrom 49392312366 (inpA 3807) 7 := c3807_C66
    exact singleCompact (d := cfg3807_Root) (bc c3807_0 (bc c3807_1 (bc c3807_2 (bc c3807_3 ball_nil)))) (by decide +kernel)
  have c3823_Root : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := by
    have c3823_0 : SubRefuteFrom 41449684992 (inpA 3823) 6 := transportA (M' := 872418612) (A' := inpA 3823) [(23,11), (35,5), (19,10), (31,4), (25,28), (20,8), (32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3823_C29
    have c3823_1 : SubRefuteFrom 14176748352 (inpA 3823) 6 := transportA (M' := 872418612) (A' := inpA 3823) [(9,11), (33,5), (27,29), (6,10), (30,4), (24,28), (32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3823_C29
    have c3823_2 : SubRefuteFrom 40349206848 (inpA 3823) 6 := transportA (M' := 872418612) (A' := inpA 3823) [(35,5), (6,10), (30,4), (24,28), (32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3823_C29
    have c3823_3 : SubRefuteFrom 872418612 (inpA 3823) 6 := c3823_C29
    exact singleCompact (d := cfg3823_Root) (bc c3823_0 (bc c3823_1 (bc c3823_2 (bc c3823_3 ball_nil)))) (by decide +kernel)
  have c3830_Root : RootFree 68719476735 (inpA 3830) 13 (inpA 3830) := by
    have c3830_0 : SubRefuteFrom 920346678 (inpA 3830) 8 := c3830_C81
    have c3830_1 : SubRefuteFrom 10385856 (inpA 3830) 8 := c3830_C90
    have c3830_2 : SubRefuteFrom 14380416 (inpA 3830) 8 := c3830_C91
    have c3830_3 : SubRefuteFrom 6125015 (inpA 3830) 8 := c3830_C82
    have c3830_4 : SubRefuteFrom 766774080 (inpA 3830) 8 := transportA (M' := 112347) (A' := inpA 3067) [(11,7), (8,10), (27,3), (29,1), (24,0), (26,4), (21,15), (23,13), (18,12), (20,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C88
    have c3830_5 : SubRefuteFrom 42530245095 (inpA 3830) 8 := c3830_C104
    exact singleCompact (d := cfg3830_Root) (bc c3830_0 (bc c3830_1 (bc c3830_2 (bc c3830_3 (bc c3830_4 (bc c3830_5 ball_nil)))))) (by decide +kernel)
  have c3831_Root : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := by
    have c3831_0 : SubRefuteFrom 47994372096 (inpA 3831) 6 := transportA (M' := 108186) (A' := inpA 3067) [(33,9), (35,7), (32,10), (27,3), (29,1), (26,4), (21,15), (23,13), (20,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3831_1 : SubRefuteFrom 41886316992 (inpA 3831) 8 := c3831_C105
    have c3831_2 : SubRefuteFrom 7989120 (inpA 3831) 7 := c3831_C69
    have c3831_3 : SubRefuteFrom 664537536 (inpA 3831) 7 := transportA (M' := 721423083) (A' := inpA 3574) [(8,27), (25,7), (29,6), (24,11), (26,9), (19,1), (23,0), (18,5), (20,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C65
    exact singleCompact (d := cfg3831_Root) (bc c3831_0 (bc c3831_1 (bc c3831_2 (bc c3831_3 ball_nil)))) (by decide +kernel)
  have c3835_Root : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := by
    have c3835_0 : SubRefuteFrom 56908537152 (inpA 3835) 7 := transportA (M' := 30534647836) (A' := inpA 3579) [(10,2), (11,26), (6,32), (8,14), (30,4), (35,28), (30,34), (32,16), (16,3), (17,27), (12,33), (14,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3579_C67
    have c3835_1 : SubRefuteFrom 637689894 (inpA 3835) 6 := transportA (M' := 104025) (A' := inpA 3067) [(5,9), (1,6), (2,10), (29,3), (25,0), (26,4), (17,15), (13,12), (14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C32
    have c3835_2 : SubRefuteFrom 224694 (inpA 3835) 7 := c3835_C68
    have c3835_3 : SubRefuteFrom 251720640 (inpA 3835) 7 := c3835_C63
    exact singleCompact (d := cfg3835_Root) (bc c3835_0 (bc c3835_1 (bc c3835_2 (bc c3835_3 ball_nil)))) (by decide +kernel)
  have c3837_Root : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := by
    have c3837_0 : SubRefuteFrom 477103872 (inpA 3837) 6 := transportA (M' := 108186) (A' := inpA 3067) [(22,9), (28,7), (21,3), (27,1), (9,4), (20,15), (26,13), (8,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3837_1 : SubRefuteFrom 221512512 (inpA 3837) 6 := transportA (M' := 108186) (A' := inpA 3067) [(18,9), (24,7), (6,10), (21,3), (27,1), (9,4), (20,15), (26,13), (8,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3837_2 : SubRefuteFrom 7722816 (inpA 3837) 7 := transportA (M' := 7989120) (A' := inpA 3831) [(12,13), (15,16), (18,7), (10,21), (6,19), (9,22), (8,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3831_C69
    have c3837_3 : SubRefuteFrom 620910912 (inpA 3837) 6 := transportA (M' := 108186) (A' := inpA 3067) [(12,9), (24,7), (6,10), (17,3), (29,1), (11,4), (14,15), (26,13), (8,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    exact singleCompact (d := cfg3837_Root) (bc c3837_0 (bc c3837_1 (bc c3837_2 (bc c3837_3 ball_nil)))) (by decide +kernel)
  have c3838_Root : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := by
    have c3838_0 : SubRefuteFrom 47982837804 (inpA 3838) 6 := transportA (M' := 108186) (A' := inpA 3067) [(33,9), (35,7), (32,10), (27,3), (29,1), (26,4), (3,15), (5,13), (2,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3067_C33
    have c3838_1 : SubRefuteFrom 41876093415 (inpA 3838) 8 := transportA (M' := 41886316992) (A' := inpA 3831) [(1,19), (5,23), (0,18), (2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3831_C105
    have c3838_2 : SubRefuteFrom 124830 (inpA 3838) 7 := transportA (M' := 7989120) (A' := inpA 3831) [(3,21), (1,19), (4,22), (2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3831_C69
    have c3838_3 : SubRefuteFrom 654313959 (inpA 3838) 7 := transportA (M' := 721423083) (A' := inpA 3574) [(8,27), (25,7), (29,6), (24,11), (26,9), (0,5), (2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3574_C65
    exact singleCompact (d := cfg3838_Root) (bc c3838_0 (bc c3838_1 (bc c3838_2 (bc c3838_3 ball_nil)))) (by decide +kernel)
  have c3839_Root : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := by
    have c3839_0 : SubRefuteFrom 57797729600 (inpA 3839) 8 := c3839_C111
    have c3839_1 : SubRefuteFrom 10385856 (inpA 3839) 7 := transportA (M' := 162279) (A' := inpA 3839) [(23,5), (19,1), (18,0), (20,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C78
    have c3839_2 : SubRefuteFrom 16357786575 (inpA 3839) 8 := transportA (M' := 16361718720) (A' := inpA 4086) [(3,8), (0,26), (6,27), (1,32), (7,33), (25,30), (2,20), (8,21), (32,19), (26,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C110
    have c3839_3 : SubRefuteFrom 664537536 (inpA 3839) 7 := c3839_C75
    have c3839_4 : SubRefuteFrom 47994372096 (inpA 3839) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(21,14), (33,26), (27,2), (23,13), (35,25), (32,1), (20,17), (32,29), (26,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    exact singleCompact (d := cfg3839_Root) (bc c3839_0 (bc c3839_1 (bc c3839_2 (bc c3839_3 (bc c3839_4 ball_nil))))) (by decide +kernel)
  have c3935_Root : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := by
    have c3935_0 : SubRefuteFrom 67612434494 (inpA 3935) 10 := c3935_C122
    exact singleCompact (d := cfg3935_Root) (bc c3935_0 ball_nil) (by decide +kernel)
  have c3951_Root : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := by
    have c3951_0 : SubRefuteFrom 587204835 (inpA 3951) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(5,13), (0,12), (1,17), (7,11), (29,19), (24,18), (25,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3951_Root) (bc c3951_0 ball_nil) (by decide +kernel)
  have c3958_Root : RootFree 68719476735 (inpA 3958) 13 (inpA 3958) := by
    have c3958_0 : SubRefuteFrom 852172850 (inpA 3958) 7 := transportA (M' := 13315250) (A' := inpA 3958) [(16,17), (29,10), (28,11), (25,7), (22,23), (4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3958_C48
    have c3958_1 : SubRefuteFrom 79059 (inpA 3958) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(10,21), (1,19), (0,18), (16,15), (13,12), (4,9), (0,7), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    have c3958_2 : SubRefuteFrom 647653798 (inpA 3958) 8 := c3958_C83
    have c3958_3 : SubRefuteFrom 208050 (inpA 3958) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(16,21), (17,19), (11,18), (10,15), (11,13), (5,12), (4,9), (5,7), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    have c3958_4 : SubRefuteFrom 32723558400 (inpA 3958) 8 := c3958_C103
    have c3958_5 : SubRefuteFrom 32715573150 (inpA 3958) 8 := c3958_C102
    have exactFrontier3958 : singleKids cfg3958_Root = frontier3958 := eq_of_beq (by decide +kernel : (singleKids cfg3958_Root == frontier3958) = true)
    have part3958_0 : (frontier3958.take 3).all (searchLeaf cfg3958_Root) = true := by decide +kernel
    have part3958_3 : ((frontier3958.drop 3).take 3).all (searchLeaf cfg3958_Root) = true := by decide +kernel
    have part3958_6 : ((frontier3958.drop 6).take 3).all (searchLeaf cfg3958_Root) = true := by decide +kernel
    have part3958_9 : (frontier3958.drop 9).all (searchLeaf cfg3958_Root) = true := by decide +kernel
    exact singleStaged (d := cfg3958_Root) rfl (bc c3958_0 (bc c3958_1 (bc c3958_2 (bc c3958_3 (bc c3958_4 (bc c3958_5 ball_nil)))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier3958]; exact (all_first frontier3958 (searchLeaf cfg3958_Root) 3 part3958_0 (all_next frontier3958 (searchLeaf cfg3958_Root) 3 3 part3958_3 (all_next frontier3958 (searchLeaf cfg3958_Root) 6 3 part3958_6 part3958_9))))
  have c3959_Root : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := by
    have c3959_0 : SubRefuteFrom 13315200 (inpA 3959) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(16,21), (17,19), (11,18), (10,15), (11,13), (23,12), (22,9), (23,7), (19,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    exact singleCompact (d := cfg3959_Root) (bc c3959_0 ball_nil) (by decide +kernel)
  have c3963_Root : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := by
    have c3963_0 : SubRefuteFrom 145635 (inpA 3963) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(5,13), (0,12), (1,17), (7,11), (17,19), (12,18), (13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3963_Root) (bc c3963_0 ball_nil) (by decide +kernel)
  have c3965_Root : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := by
    have c3965_0 : SubRefuteFrom 9320640 (inpA 3965) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(12,7), (17,6), (13,11), (6,19), (11,18), (7,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg3965_Root) (bc c3965_0 ball_nil) (by decide +kernel)
  have c3966_Root : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := by
    have c3966_0 : SubRefuteFrom 208050 (inpA 3966) 7 := transportA (M' := 2929344) (A' := inpA 4029) [(16,21), (17,19), (11,18), (10,15), (11,13), (5,12), (4,9), (5,7), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4029_C61
    exact singleCompact (d := cfg3966_Root) (bc c3966_0 ball_nil) (by decide +kernel)
  have c3967_Root : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := by
    have c3967_0 : SubRefuteFrom 13581504 (inpA 3967) 8 := transportA (M' := 664537536) (A' := inpA 2047) [(22,26), (10,8), (16,20), (13,25), (17,19), (12,24), (12,18), (19,29), (7,11), (13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C114
    exact singleCompact (d := cfg3967_Root) (bc c3967_0 ball_nil) (by decide +kernel)
  have c3999_Root : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := by
    have c3999_0 : SubRefuteFrom 51254397935 (inpA 3999) 10 := c3999_C121
    exact singleCompact (d := cfg3999_Root) (bc c3999_0 ball_nil) (by decide +kernel)
  have c4015_Root : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := by
    have c4015_0 : SubRefuteFrom 596379840 (inpA 4015) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (24,12), (29,17), (24,7), (29,6), (25,11), (29,19), (25,18), (24,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg4015_Root) (bc c4015_0 ball_nil) (by decide +kernel)
  have c4022_Root : RootFree 68719476735 (inpA 4022) 13 (inpA 4022) := by
    have c4022_0 : SubRefuteFrom 766774125 (inpA 4022) 8 := transportA (M' := 1022365500) (A' := inpA 3062) [(6,10), (24,28), (18,22), (0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3062_C80
    have c4022_1 : SubRefuteFrom 9320675 (inpA 4022) 7 := transportA (M' := 851971250) (A' := inpA 2038) [(13,25), (12,28), (6,29), (13,7), (17,10), (12,11), (18,22), (18,23), (0,4), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C47
    have c4022_2 : SubRefuteFrom 251659215 (inpA 4022) 8 := c4022_C86
    have c4022_3 : SubRefuteFrom 654471207 (inpA 4022) 7 := transportA (M' := 53435636800) (A' := inpA 2015) [(14,16), (13,28), (2,10), (26,34), (26,12), (25,24), (1,6), (24,30), (2,17), (1,29), (5,11), (0,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2015_C56
    have exactFrontier4022 : singleKids cfg4022_Root = frontier4022 := eq_of_beq (by decide +kernel : (singleKids cfg4022_Root == frontier4022) = true)
    have part4022_0 : (frontier4022.take 3).all (searchLeaf cfg4022_Root) = true := by decide +kernel
    have part4022_3 : ((frontier4022.drop 3).take 3).all (searchLeaf cfg4022_Root) = true := by decide +kernel
    have part4022_6 : ((frontier4022.drop 6).take 3).all (searchLeaf cfg4022_Root) = true := by decide +kernel
    have part4022_9 : (frontier4022.drop 9).all (searchLeaf cfg4022_Root) = true := by decide +kernel
    exact singleStaged (d := cfg4022_Root) rfl (bc c4022_0 (bc c4022_1 (bc c4022_2 (bc c4022_3 ball_nil)))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier4022]; exact (all_first frontier4022 (searchLeaf cfg4022_Root) 3 part4022_0 (all_next frontier4022 (searchLeaf cfg4022_Root) 3 3 part4022_3 (all_next frontier4022 (searchLeaf cfg4022_Root) 6 3 part4022_6 part4022_9))))
  have c4023_Root : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := by
    have c4023_0 : SubRefuteFrom 596379840 (inpA 4023) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (24,12), (29,17), (25,7), (29,6), (24,11), (18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg4023_Root) (bc c4023_0 ball_nil) (by decide +kernel)
  have c4027_Root : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := by
    have c4027_0 : SubRefuteFrom 9320640 (inpA 4027) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(12,7), (17,6), (13,11), (17,19), (13,18), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg4027_Root) (bc c4027_0 ball_nil) (by decide +kernel)
  have c4029_Root : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := by
    have c4029_0 : SubRefuteFrom 2929344 (inpA 4029) 7 := c4029_C61
    exact singleCompact (d := cfg4029_Root) (bc c4029_0 ball_nil) (by decide +kernel)
  have c4030_Root : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := by
    have c4030_0 : SubRefuteFrom 587204835 (inpA 4030) 7 := transportA (M' := 9320640) (A' := inpA 2038) [(25,13), (24,12), (29,17), (25,7), (29,6), (24,11), (1,19), (5,18), (0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2038_C57
    exact singleCompact (d := cfg4030_Root) (bc c4030_0 ball_nil) (by decide +kernel)
  have c4031_Root : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := by
    have c4031_0 : SubRefuteFrom 178923 (inpA 4031) 8 := transportA (M' := 664537536) (A' := inpA 2047) [(9,26), (3,8), (15,20), (0,25), (5,7), (17,19), (7,24), (1,6), (13,18), (6,29), (0,11), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C114
    exact singleCompact (d := cfg4031_Root) (bc c4031_0 ball_nil) (by decide +kernel)
  have c4063_Root : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := by
    have c4063_0 : SubRefuteFrom 49073359725 (inpA 4063) 8 := c4063_C107
    have c4063_1 : SubRefuteFrom 32723558400 (inpA 4063) 8 := c4063_C108
    have c4063_2 : SubRefuteFrom 65446874880 (inpA 4063) 8 := transportA (M' := 49073359725) (A' := inpA 4063) [(28,24), (10,6), (20,2), (21,3), (22,0), (23,5), (34,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C107
    have c4063_3 : SubRefuteFrom 32715694110 (inpA 4063) 8 := transportA (M' := 32723558400) (A' := inpA 4063) [(2,20), (3,21), (4,22), (1,19), (2,14), (3,15), (1,16), (4,13), (28,25), (34,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C108
    have c4063_4 : SubRefuteFrom 49085156160 (inpA 4063) 8 := transportA (M' := 49073359725) (A' := inpA 4063) [(20,2), (21,3), (18,0), (23,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C107
    have c4063_5 : SubRefuteFrom 27917395610 (inpA 4063) 6 := c4063_C41
    have c4063_6 : SubRefuteFrom 14176801600 (inpA 4063) 6 := transportA (M' := 14176748365) (A' := inpA 4063) [(14,2), (15,3), (12,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4063_C42
    have c4063_7 : SubRefuteFrom 63265546240 (inpA 4063) 7 := c4063_C71
    have c4063_8 : SubRefuteFrom 31625172800 (inpA 4063) 7 := c4063_C73
    have c4063_9 : SubRefuteFrom 41449684992 (inpA 4063) 5 := transportA (M' := 839065650) (A' := inpA 3071) [(20,17), (23,5), (19,29), (26,13), (29,1), (32,16), (35,4), (31,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3071_C11
    have c4063_10 : SubRefuteFrom 13086228480 (inpA 4063) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (27,6), (32,17), (33,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4063_11 : SubRefuteFrom 31146235741 (inpA 4063) 8 := c4063_C115
    have c4063_12 : SubRefuteFrom 39258685440 (inpA 4063) 3 := transportA (M' := 137280) (A' := inpA 2047) [(26,12), (29,6), (32,17), (35,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C2
    have c4063_13 : SubRefuteFrom 62159822400 (inpA 4063) 7 := c4063_C72
    have exactFrontier4063 : singleKids cfg4063_Root = frontier4063 := eq_of_beq (by decide +kernel : (singleKids cfg4063_Root == frontier4063) = true)
    have part4063_0 : (frontier4063.take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_2 : ((frontier4063.drop 2).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_4 : ((frontier4063.drop 4).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_6 : ((frontier4063.drop 6).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_8 : ((frontier4063.drop 8).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_10 : ((frontier4063.drop 10).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_12 : ((frontier4063.drop 12).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_14 : ((frontier4063.drop 14).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_16 : ((frontier4063.drop 16).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_18 : ((frontier4063.drop 18).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_20 : ((frontier4063.drop 20).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_22 : ((frontier4063.drop 22).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_24 : ((frontier4063.drop 24).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_26 : ((frontier4063.drop 26).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_28 : ((frontier4063.drop 28).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_30 : ((frontier4063.drop 30).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_32 : ((frontier4063.drop 32).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_34 : ((frontier4063.drop 34).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_36 : ((frontier4063.drop 36).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_38 : ((frontier4063.drop 38).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_40 : ((frontier4063.drop 40).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_42 : ((frontier4063.drop 42).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_44 : ((frontier4063.drop 44).take 2).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    have part4063_46 : (frontier4063.drop 46).all (searchLeaf cfg4063_Root) = true := by decide +kernel
    exact singleStaged (d := cfg4063_Root) rfl (bc c4063_0 (bc c4063_1 (bc c4063_2 (bc c4063_3 (bc c4063_4 (bc c4063_5 (bc c4063_6 (bc c4063_7 (bc c4063_8 (bc c4063_9 (bc c4063_10 (bc c4063_11 (bc c4063_12 (bc c4063_13 ball_nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier4063]; exact (all_first frontier4063 (searchLeaf cfg4063_Root) 2 part4063_0 (all_next frontier4063 (searchLeaf cfg4063_Root) 2 2 part4063_2 (all_next frontier4063 (searchLeaf cfg4063_Root) 4 2 part4063_4 (all_next frontier4063 (searchLeaf cfg4063_Root) 6 2 part4063_6 (all_next frontier4063 (searchLeaf cfg4063_Root) 8 2 part4063_8 (all_next frontier4063 (searchLeaf cfg4063_Root) 10 2 part4063_10 (all_next frontier4063 (searchLeaf cfg4063_Root) 12 2 part4063_12 (all_next frontier4063 (searchLeaf cfg4063_Root) 14 2 part4063_14 (all_next frontier4063 (searchLeaf cfg4063_Root) 16 2 part4063_16 (all_next frontier4063 (searchLeaf cfg4063_Root) 18 2 part4063_18 (all_next frontier4063 (searchLeaf cfg4063_Root) 20 2 part4063_20 (all_next frontier4063 (searchLeaf cfg4063_Root) 22 2 part4063_22 (all_next frontier4063 (searchLeaf cfg4063_Root) 24 2 part4063_24 (all_next frontier4063 (searchLeaf cfg4063_Root) 26 2 part4063_26 (all_next frontier4063 (searchLeaf cfg4063_Root) 28 2 part4063_28 (all_next frontier4063 (searchLeaf cfg4063_Root) 30 2 part4063_30 (all_next frontier4063 (searchLeaf cfg4063_Root) 32 2 part4063_32 (all_next frontier4063 (searchLeaf cfg4063_Root) 34 2 part4063_34 (all_next frontier4063 (searchLeaf cfg4063_Root) 36 2 part4063_36 (all_next frontier4063 (searchLeaf cfg4063_Root) 38 2 part4063_38 (all_next frontier4063 (searchLeaf cfg4063_Root) 40 2 part4063_40 (all_next frontier4063 (searchLeaf cfg4063_Root) 42 2 part4063_42 (all_next frontier4063 (searchLeaf cfg4063_Root) 44 2 part4063_44 part4063_46))))))))))))))))))))))))
  have c4079_Root : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := by
    have c4079_0 : SubRefuteFrom 14176748352 (inpA 4079) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(9,26), (32,20), (33,24), (32,6), (30,18), (27,29), (26,11), (24,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    have c4079_1 : SubRefuteFrom 47994372096 (inpA 4079) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(21,14), (23,26), (20,2), (33,13), (35,25), (32,1), (27,17), (26,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4079_2 : SubRefuteFrom 869219520 (inpA 4079) 8 := c4079_C106
    have c4079_3 : SubRefuteFrom 749734656 (inpA 4079) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(21,14), (23,26), (20,2), (9,13), (11,25), (8,1), (27,17), (26,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4079_4 : SubRefuteFrom 40349206848 (inpA 4079) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(32,20), (35,24), (32,6), (30,18), (26,11), (24,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    have c4079_5 : SubRefuteFrom 30534649600 (inpA 4079) 7 := transportA (M' := 11983680) (A' := inpA 4031) [(16,20), (8,15), (10,21), (33,11), (32,17), (34,23), (27,6), (26,12), (28,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4031_C76
    exact singleCompact (d := cfg4079_Root) (bc c4079_0 (bc c4079_1 (bc c4079_2 (bc c4079_3 (bc c4079_4 (bc c4079_5 ball_nil)))))) (by decide +kernel)
  have c4086_Root : RootFree 68719476735 (inpA 4086) 13 (inpA 4086) := by
    have c4086_0 : SubRefuteFrom 58902187446 (inpA 4086) 8 := c4086_C84
    have c4086_1 : SubRefuteFrom 971480697 (inpA 4086) 8 := c4086_C85
    have c4086_2 : SubRefuteFrom 50176122926 (inpA 4086) 9 := c4086_C118
    have c4086_3 : SubRefuteFrom 784001966 (inpA 4086) 9 := transportA (M' := 50176122926) (A' := inpA 4086) [(8,32), (9,33), (7,31), (11,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C118
    have c4086_4 : SubRefuteFrom 443397851 (inpA 4086) 9 := c4086_C117
    have c4086_5 : SubRefuteFrom 10452471 (inpA 4086) 9 := c4086_C116
    have c4086_6 : SubRefuteFrom 6923904 (inpA 4086) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(15,14), (9,26), (16,2), (9,13), (7,25), (10,1), (21,17), (19,29), (22,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4086_7 : SubRefuteFrom 1006636860 (inpA 4086) 7 := c4086_C70
    have c4086_8 : SubRefuteFrom 766774125 (inpA 4086) 7 := c4086_C51
    have c4086_9 : SubRefuteFrom 852172818 (inpA 4086) 6 := transportA (M' := 865491) (A' := inpA 4086) [(25,7), (29,6), (17,10), (25,13), (28,12), (29,16), (22,0), (23,4), (1,19), (4,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C19
    have exactFrontier4086 : singleKids cfg4086_Root = frontier4086 := eq_of_beq (by decide +kernel : (singleKids cfg4086_Root == frontier4086) = true)
    have part4086_0 : (frontier4086.take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_2 : ((frontier4086.drop 2).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_4 : ((frontier4086.drop 4).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_6 : ((frontier4086.drop 6).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_8 : ((frontier4086.drop 8).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_10 : ((frontier4086.drop 10).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_12 : ((frontier4086.drop 12).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_14 : ((frontier4086.drop 14).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_16 : ((frontier4086.drop 16).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_18 : ((frontier4086.drop 18).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_20 : ((frontier4086.drop 20).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_22 : ((frontier4086.drop 22).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_24 : ((frontier4086.drop 24).take 2).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    have part4086_26 : (frontier4086.drop 26).all (searchLeaf cfg4086_Root) = true := by decide +kernel
    exact singleStaged (d := cfg4086_Root) rfl (bc c4086_0 (bc c4086_1 (bc c4086_2 (bc c4086_3 (bc c4086_4 (bc c4086_5 (bc c4086_6 (bc c4086_7 (bc c4086_8 (bc c4086_9 ball_nil)))))))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier4086]; exact (all_first frontier4086 (searchLeaf cfg4086_Root) 2 part4086_0 (all_next frontier4086 (searchLeaf cfg4086_Root) 2 2 part4086_2 (all_next frontier4086 (searchLeaf cfg4086_Root) 4 2 part4086_4 (all_next frontier4086 (searchLeaf cfg4086_Root) 6 2 part4086_6 (all_next frontier4086 (searchLeaf cfg4086_Root) 8 2 part4086_8 (all_next frontier4086 (searchLeaf cfg4086_Root) 10 2 part4086_10 (all_next frontier4086 (searchLeaf cfg4086_Root) 12 2 part4086_12 (all_next frontier4086 (searchLeaf cfg4086_Root) 14 2 part4086_14 (all_next frontier4086 (searchLeaf cfg4086_Root) 16 2 part4086_16 (all_next frontier4086 (searchLeaf cfg4086_Root) 18 2 part4086_18 (all_next frontier4086 (searchLeaf cfg4086_Root) 20 2 part4086_20 (all_next frontier4086 (searchLeaf cfg4086_Root) 22 2 part4086_22 (all_next frontier4086 (searchLeaf cfg4086_Root) 24 2 part4086_24 part4086_26))))))))))))))
  have c4087_Root : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := by
    have c4087_0 : SubRefuteFrom 852176000 (inpA 4087) 8 := transportA (M' := 664537536) (A' := inpA 2047) [(13,26), (16,8), (17,20), (28,7), (7,24), (10,6), (22,18), (19,29), (22,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C114
    exact singleCompact (d := cfg4087_Root) (bc c4087_0 ball_nil) (by decide +kernel)
  have c4091_Root : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := by
    have c4091_0 : SubRefuteFrom 839068850 (inpA 4091) 7 := transportA (M' := 664537536) (A' := inpA 3839) [(4,11), (5,23), (1,29), (28,7), (29,19), (10,6), (11,18), (7,24), (16,8), (17,20), (13,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C75
    have c4091_1 : SubRefuteFrom 956538489 (inpA 4091) 8 := c4091_C113
    have c4091_2 : SubRefuteFrom 57797729600 (inpA 4091) 8 := transportA (M' := 31625172800) (A' := inpA 4091) [(11,9), (29,27), (35,33), (17,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4091_C112
    have c4091_3 : SubRefuteFrom 112347 (inpA 4091) 7 := transportA (M' := 1006636860) (A' := inpA 4086) [(13,26), (1,27), (7,28), (6,29), (16,8), (13,9), (1,10), (0,11), (15,2), (16,3), (13,4), (12,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C70
    have c4091_4 : SubRefuteFrom 852176000 (inpA 4091) 7 := transportA (M' := 664537536) (A' := inpA 3839) [(22,11), (28,7), (29,19), (10,6), (11,18), (7,24), (16,8), (17,20), (13,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c3839_C75
    have c4091_5 : SubRefuteFrom 58902405120 (inpA 4091) 8 := transportA (M' := 16361718720) (A' := inpA 4086) [(14,8), (23,9), (22,7), (16,6), (29,27), (28,25), (25,24), (35,33), (34,31), (31,30), (14,20), (17,21), (16,19), (13,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4086_C110
    have c4091_6 : SubRefuteFrom 654473703 (inpA 4091) 8 := c4091_C109
    have c4091_7 : SubRefuteFrom 9663713856 (inpA 4091) 4 := c4091_C7
    have c4091_8 : SubRefuteFrom 35433617472 (inpA 4091) 4 := transportA (M' := 9663713856) (A' := inpA 4091) [(11,9), (35,33), (17,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4091_C7
    have c4091_9 : SubRefuteFrom 10117120 (inpA 4091) 4 := transportA (M' := 613564416) (A' := inpA 2047) [(19,14), (13,26), (19,20), (14,17), (17,29), (13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C5
    have c4091_10 : SubRefuteFrom 852172800 (inpA 4091) 5 := c4091_C12
    have exactFrontier4091 : singleKids cfg4091_Root = frontier4091 := eq_of_beq (by decide +kernel : (singleKids cfg4091_Root == frontier4091) = true)
    have part4091_0 : (frontier4091.take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_2 : ((frontier4091.drop 2).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_4 : ((frontier4091.drop 4).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_6 : ((frontier4091.drop 6).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_8 : ((frontier4091.drop 8).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_10 : ((frontier4091.drop 10).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_12 : ((frontier4091.drop 12).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_14 : ((frontier4091.drop 14).take 2).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    have part4091_16 : (frontier4091.drop 16).all (searchLeaf cfg4091_Root) = true := by decide +kernel
    exact singleStaged (d := cfg4091_Root) rfl (bc c4091_0 (bc c4091_1 (bc c4091_2 (bc c4091_3 (bc c4091_4 (bc c4091_5 (bc c4091_6 (bc c4091_7 (bc c4091_8 (bc c4091_9 (bc c4091_10 ball_nil))))))))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier4091]; exact (all_first frontier4091 (searchLeaf cfg4091_Root) 2 part4091_0 (all_next frontier4091 (searchLeaf cfg4091_Root) 2 2 part4091_2 (all_next frontier4091 (searchLeaf cfg4091_Root) 4 2 part4091_4 (all_next frontier4091 (searchLeaf cfg4091_Root) 6 2 part4091_6 (all_next frontier4091 (searchLeaf cfg4091_Root) 8 2 part4091_8 (all_next frontier4091 (searchLeaf cfg4091_Root) 10 2 part4091_10 (all_next frontier4091 (searchLeaf cfg4091_Root) 12 2 part4091_12 (all_next frontier4091 (searchLeaf cfg4091_Root) 14 2 part4091_14 part4091_16)))))))))
  have c4093_Root : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := by
    have c4093_0 : SubRefuteFrom 469763868 (inpA 4093) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(3,14), (4,26), (3,2), (26,13), (28,25), (27,1), (8,17), (10,29), (9,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4093_1 : SubRefuteFrom 698616384 (inpA 4093) 6 := transportA (M' := 630458688) (A' := inpA 2047) [(9,26), (27,8), (21,20), (9,24), (21,6), (9,18), (6,29), (9,11), (11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C38
    have c4093_2 : SubRefuteFrom 822287424 (inpA 4093) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(16,14), (12,26), (10,2), (28,13), (24,25), (6,1), (10,17), (6,29), (11,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4093_3 : SubRefuteFrom 104025 (inpA 4093) 6 := transportA (M' := 637689894) (A' := inpA 2047) [(16,14), (12,26), (15,2), (4,13), (0,25), (3,1), (10,17), (6,29), (9,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c2047_C39
    have c4093_4 : SubRefuteFrom 27263080000 (inpA 4093) 7 := c4093_C77
    exact singleCompact (d := cfg4093_Root) (bc c4093_0 (bc c4093_1 (bc c4093_2 (bc c4093_3 (bc c4093_4 ball_nil))))) (by decide +kernel)
  have c4094_Root : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := by
    have c4094_0 : SubRefuteFrom 212211 (inpA 4094) 8 := c4094_C92
    exact singleCompact (d := cfg4094_Root) (bc c4094_0 ball_nil) (by decide +kernel)
  have c4095_Root : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := by
    have c4095_0 : SubRefuteFrom 1006636860 (inpA 4095) 7 := transportA (M' := 766774080) (A' := inpA 4095) [(28,24), (10,6), (2,20), (3,21), (4,18), (5,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C79
    have c4095_1 : SubRefuteFrom 754977645 (inpA 4095) 7 := transportA (M' := 766774080) (A' := inpA 4095) [(2,20), (3,21), (0,18), (5,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C79
    have c4095_2 : SubRefuteFrom 7190208 (inpA 4095) 7 := transportA (M' := 766774080) (A' := inpA 4095) [(22,26), (15,27), (12,24), (19,29), (10,8), (7,11), (16,20), (15,21), (12,18), (13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C79
    have c4095_3 : SubRefuteFrom 1022365440 (inpA 4095) 7 := transportA (M' := 766774080) (A' := inpA 4095) [(28,24), (10,6), (22,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C79
    have c4095_4 : SubRefuteFrom 112347 (inpA 4095) 7 := transportA (M' := 766774080) (A' := inpA 4095) [(4,26), (10,27), (7,24), (1,29), (3,8), (4,9), (1,6), (0,11), (15,20), (16,21), (13,18), (12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C79
    have c4095_5 : SubRefuteFrom 766774080 (inpA 4095) 7 := c4095_C79
    have c4095_6 : SubRefuteFrom 2929344 (inpA 4095) 5 := transportA (M' := 45771) (A' := inpA 4095) [(21,3), (18,0), (19,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C14
    have c4095_7 : SubRefuteFrom 852172800 (inpA 4095) 5 := transportA (M' := 45771) (A' := inpA 4095) [(17,3), (28,0), (16,1), (23,9), (19,6), (22,7), (29,15), (25,12), (28,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C14
    have c4095_8 : SubRefuteFrom 654473664 (inpA 4095) 6 := c4095_C45
    have c4095_9 : SubRefuteFrom 224694 (inpA 4095) 6 := transportA (M' := 62415) (A' := inpA 4095) [(16,3), (11,0), (17,1), (2,8), (4,9), (1,6), (5,7), (8,14), (10,15), (7,12), (11,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C46
    have c4095_10 : SubRefuteFrom 6657600 (inpA 4095) 5 := transportA (M' := 104025) (A' := inpA 4095) [(21,3), (22,4), (18,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C15
    have c4095_11 : SubRefuteFrom 65446871040 (inpA 4095) 6 := transportA (M' := 654473664) (A' := inpA 4095) [(33,11), (27,8), (32,6), (28,7), (20,17), (21,14), (23,12), (22,13), (32,29), (33,26), (35,24), (34,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C45
    have c4095_12 : SubRefuteFrom 419534400 (inpA 4095) 5 := transportA (M' := 104025) (A' := inpA 4095) [(27,3), (28,4), (24,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C15
    have c4095_13 : SubRefuteFrom 56706993408 (inpA 4095) 5 := transportA (M' := 45771) (A' := inpA 4095) [(8,3), (11,0), (10,1), (26,9), (29,6), (28,7), (32,15), (35,12), (34,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c4095_C14
    have exactFrontier4095 : singleKids cfg4095_Root = frontier4095 := eq_of_beq (by decide +kernel : (singleKids cfg4095_Root == frontier4095) = true)
    have part4095_0 : (frontier4095.take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_2 : ((frontier4095.drop 2).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_4 : ((frontier4095.drop 4).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_6 : ((frontier4095.drop 6).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_8 : ((frontier4095.drop 8).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_10 : ((frontier4095.drop 10).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_12 : ((frontier4095.drop 12).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_14 : ((frontier4095.drop 14).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_16 : ((frontier4095.drop 16).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_18 : ((frontier4095.drop 18).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_20 : ((frontier4095.drop 20).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_22 : ((frontier4095.drop 22).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_24 : ((frontier4095.drop 24).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_26 : ((frontier4095.drop 26).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_28 : ((frontier4095.drop 28).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_30 : ((frontier4095.drop 30).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_32 : ((frontier4095.drop 32).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_34 : ((frontier4095.drop 34).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_36 : ((frontier4095.drop 36).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_38 : ((frontier4095.drop 38).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_40 : ((frontier4095.drop 40).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_42 : ((frontier4095.drop 42).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_44 : ((frontier4095.drop 44).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_46 : ((frontier4095.drop 46).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_48 : ((frontier4095.drop 48).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_50 : ((frontier4095.drop 50).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_52 : ((frontier4095.drop 52).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_54 : ((frontier4095.drop 54).take 2).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    have part4095_56 : (frontier4095.drop 56).all (searchLeaf cfg4095_Root) = true := by decide +kernel
    exact singleStaged (d := cfg4095_Root) rfl (bc c4095_0 (bc c4095_1 (bc c4095_2 (bc c4095_3 (bc c4095_4 (bc c4095_5 (bc c4095_6 (bc c4095_7 (bc c4095_8 (bc c4095_9 (bc c4095_10 (bc c4095_11 (bc c4095_12 (bc c4095_13 ball_nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by rw [exactFrontier4095]; exact (all_first frontier4095 (searchLeaf cfg4095_Root) 2 part4095_0 (all_next frontier4095 (searchLeaf cfg4095_Root) 2 2 part4095_2 (all_next frontier4095 (searchLeaf cfg4095_Root) 4 2 part4095_4 (all_next frontier4095 (searchLeaf cfg4095_Root) 6 2 part4095_6 (all_next frontier4095 (searchLeaf cfg4095_Root) 8 2 part4095_8 (all_next frontier4095 (searchLeaf cfg4095_Root) 10 2 part4095_10 (all_next frontier4095 (searchLeaf cfg4095_Root) 12 2 part4095_12 (all_next frontier4095 (searchLeaf cfg4095_Root) 14 2 part4095_14 (all_next frontier4095 (searchLeaf cfg4095_Root) 16 2 part4095_16 (all_next frontier4095 (searchLeaf cfg4095_Root) 18 2 part4095_18 (all_next frontier4095 (searchLeaf cfg4095_Root) 20 2 part4095_20 (all_next frontier4095 (searchLeaf cfg4095_Root) 22 2 part4095_22 (all_next frontier4095 (searchLeaf cfg4095_Root) 24 2 part4095_24 (all_next frontier4095 (searchLeaf cfg4095_Root) 26 2 part4095_26 (all_next frontier4095 (searchLeaf cfg4095_Root) 28 2 part4095_28 (all_next frontier4095 (searchLeaf cfg4095_Root) 30 2 part4095_30 (all_next frontier4095 (searchLeaf cfg4095_Root) 32 2 part4095_32 (all_next frontier4095 (searchLeaf cfg4095_Root) 34 2 part4095_34 (all_next frontier4095 (searchLeaf cfg4095_Root) 36 2 part4095_36 (all_next frontier4095 (searchLeaf cfg4095_Root) 38 2 part4095_38 (all_next frontier4095 (searchLeaf cfg4095_Root) 40 2 part4095_40 (all_next frontier4095 (searchLeaf cfg4095_Root) 42 2 part4095_42 (all_next frontier4095 (searchLeaf cfg4095_Root) 44 2 part4095_44 (all_next frontier4095 (searchLeaf cfg4095_Root) 46 2 part4095_46 (all_next frontier4095 (searchLeaf cfg4095_Root) 48 2 part4095_48 (all_next frontier4095 (searchLeaf cfg4095_Root) 50 2 part4095_50 (all_next frontier4095 (searchLeaf cfg4095_Root) 52 2 part4095_52 (all_next frontier4095 (searchLeaf cfg4095_Root) 54 2 part4095_54 part4095_56)))))))))))))))))))))))))))))
  apply fullRefute
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2015_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2031_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2038_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2039_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2043_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2045_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2046_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c2047_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3039_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3055_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3062_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3063_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3067_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3069_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3070_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3071_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3551_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3567_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3574_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3575_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3579_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3581_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3582_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3583_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3807_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3823_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3830_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3831_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3835_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3837_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3838_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3839_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3935_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3951_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3958_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3959_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3963_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3965_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3966_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3967_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c3999_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4015_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4022_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4023_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4027_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4029_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4030_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4031_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4063_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4079_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4086_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4087_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4091_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4093_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4094_Root
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) c4095_Root
  exact ball_nil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4969973070 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (4969973070 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125310__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
    ⟨.or, [1, 9]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [17, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [18, 22]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4969973070 (6*i.val+j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_125310__k14_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125310__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4969973070 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4969973070 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_125310__k14_aux.upper, PEqualNP.Outside.V_meta_125310__k14_aux.lower⟩
