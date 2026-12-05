import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139317_aux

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

section Enc

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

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

end Enc

section LWords

def B64 : ℕ := 18446744073709551616
def FULL : ℕ := 18446744073709551615
def B65 : ℕ := 36893488147419103232

lemma hB64 : B64 = 2 ^ 64 := by decide
lemma hFULL : FULL = 2 ^ 64 - 1 := by decide
lemma B64_pos : 0 < B64 := by decide
lemma B65_pos : 0 < B65 := by decide
lemma FULL_lt : FULL < B64 := by decide
lemma B64_lt_B65 : B64 < B65 := by decide

lemma testBit_FULL (r : ℕ) : FULL.testBit r = decide (r < 64) := by
  rw [hFULL, Nat.testBit_two_pow_sub_one]

lemma lt_B64_of_testBit {x : ℕ} (h : ∀ r, 64 ≤ r → x.testBit r = false) : x < B64 := by
  rw [hB64]; exact Nat.lt_pow_two_of_testBit x h

lemma testBit_of_lt_B64 {x : ℕ} (h : x < B64) (r : ℕ) (hr : 64 ≤ r) : x.testBit r = false := by
  rw [hB64] at h
  exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hr))

lemma land_lt {x y : ℕ} (hy : y < B64) : x &&& y < B64 := by
  rw [hB64] at *; exact Nat.and_lt_two_pow x hy

lemma lor_lt {x y : ℕ} (hx : x < B64) (hy : y < B64) : x ||| y < B64 := by
  rw [hB64] at *; exact Nat.or_lt_two_pow hx hy

lemma xor_lt {x y : ℕ} (hx : x < B64) (hy : y < B64) : x ^^^ y < B64 := by
  rw [hB64] at *; exact Nat.xor_lt_two_pow hx hy

/-- a word: its table t and its label code c -/
def encW (t c : ℕ) : ℕ := t + c * B64
def ttOf (z : ℕ) : ℕ := z % B64
def lbOf (z : ℕ) : ℕ := z / B64

lemma ttOf_encW {t : ℕ} (c : ℕ) (ht : t < B64) : ttOf (encW t c) = t := by
  unfold ttOf encW; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

lemma lbOf_encW {t : ℕ} (c : ℕ) (ht : t < B64) : lbOf (encW t c) = c := by
  unfold lbOf encW; rw [Nat.add_mul_div_right _ _ B64_pos, Nat.div_eq_of_lt ht, Nat.zero_add]

lemma ttOf_lt (z : ℕ) : ttOf z < B64 := Nat.mod_lt _ B64_pos

lemma encW_inj {t t' c c' : ℕ} (ht : t < B64) (ht' : t' < B64) (h : encW t c = encW t' c') : t = t' ∧ c = c' := by
  have h1 := congrArg ttOf h; have h2 := congrArg lbOf h
  rw [ttOf_encW _ ht, ttOf_encW _ ht'] at h1; rw [lbOf_encW _ ht, lbOf_encW _ ht'] at h2
  exact ⟨h1, h2⟩

/-! Label codes: slot 1 and slot 2, each 0 (empty) or (input table of that NOT gate) + 1. -/

def lcode (x y : ℕ) : ℕ := x + y * B65
def sl1 (c : ℕ) : ℕ := c % B65
def sl2 (c : ℕ) : ℕ := c / B65

lemma sl1_lcode {x : ℕ} (y : ℕ) (hx : x < B65) : sl1 (lcode x y) = x := by
  unfold sl1 lcode; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

lemma sl2_lcode {x : ℕ} (y : ℕ) (hx : x < B65) : sl2 (lcode x y) = y := by
  unfold sl2 lcode; rw [Nat.add_mul_div_right _ _ B65_pos, Nat.div_eq_of_lt hx, Nat.zero_add]

lemma lcode_sl (c : ℕ) : lcode (sl1 c) (sl2 c) = c := by
  unfold lcode sl1 sl2; rw [Nat.mul_comm]; exact Nat.mod_add_div c B65

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def andB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
theorem andB_eq (x y : Bool) : andB x y = (x && y) := by cases x <;> rfl

def iteN (c : Bool) (t f : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) f t c
lemma iteN_eq (c : Bool) (t f : ℕ) : iteN c t f = if c = true then t else f := by cases c <;> rfl

/-- slot union and slot agreement -/
def sU (x y : ℕ) : ℕ := iteN (Nat.beq x 0) y x
def sOk (x y : ℕ) : Bool := orB (Nat.beq x 0) (orB (Nat.beq y 0) (Nat.beq x y))

lemma sU_eq (x y : ℕ) : sU x y = if x = 0 then y else x := by
  unfold sU; rw [iteN_eq]
  by_cases h : x = 0
  · simp [h]
  · have : Nat.beq x 0 = false := by
      cases hb : Nat.beq x 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
    simp [this, h]

lemma sOk_iff (x y : ℕ) : sOk x y = true ↔ (x = 0 ∨ y = 0 ∨ x = y) := by
  unfold sOk; rw [orB_eq, orB_eq]
  simp only [Bool.or_eq_true]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Nat.beq_eq.mp h)
    · exact Or.inr (Or.inl (Nat.beq_eq.mp h))
    · exact Or.inr (Or.inr (Nat.beq_eq.mp h))
  · rintro (h | h | h)
    · exact Or.inl (Nat.beq_eq.mpr h)
    · exact Or.inr (Or.inl (Nat.beq_eq.mpr h))
    · exact Or.inr (Or.inr (Nat.beq_eq.mpr h))

/-- label union of two codes (slotwise) -/
def luni (c d : ℕ) : ℕ := lcode (sU (sl1 c) (sl1 d)) (sU (sl2 c) (sl2 d))
/-- the labels agree on every slot -/
def lok (c d : ℕ) : Bool := andB (sOk (sl1 c) (sl1 d)) (sOk (sl2 c) (sl2 d))

/-- c' is a sublabel of c: each used slot of c' carries the value of c -/
def subL (c' c : ℕ) : Prop := (sl1 c' = 0 ∨ sl1 c' = sl1 c) ∧ (sl2 c' = 0 ∨ sl2 c' = sl2 c)

/-- a binary gate: AND or OR of the tables, the union of the labels; the labels must agree -/
def bopL (a b : ℕ) : Finset ℕ :=
  if lok (lbOf a) (lbOf b) = true then
    ({encW (ttOf a &&& ttOf b) (luni (lbOf a) (lbOf b)),
      encW (ttOf a ||| ttOf b) (luni (lbOf a) (lbOf b))} : Finset ℕ).filter
      (fun z => ttOf z ≠ 0 ∧ ttOf z ≠ FULL)
  else ∅

/-- a NOT gate: it takes slot 1 when the label is empty, or slot 2 when slot 2 is empty (NB = 2) -/
def uopL (NB : ℕ) (a : ℕ) : Finset ℕ :=
  ((if 1 ≤ NB ∧ sl1 (lbOf a) = 0 ∧ sl2 (lbOf a) = 0 then
      ({encW (FULL ^^^ ttOf a) (lcode (ttOf a + 1) 0)} : Finset ℕ) else ∅) ∪
    (if 2 ≤ NB ∧ sl2 (lbOf a) = 0 then
      ({encW (FULL ^^^ ttOf a) (lcode (sl1 (lbOf a)) (ttOf a + 1))} : Finset ℕ) else ∅)).filter
    (fun z => ttOf z ≠ 0 ∧ ttOf z ≠ FULL)

lemma and_ttOf_lt (a b : ℕ) : ttOf a &&& ttOf b < B64 := land_lt (ttOf_lt b)
lemma or_ttOf_lt (a b : ℕ) : ttOf a ||| ttOf b < B64 := lor_lt (ttOf_lt a) (ttOf_lt b)
lemma not_ttOf_lt (a : ℕ) : FULL ^^^ ttOf a < B64 := xor_lt FULL_lt (ttOf_lt a)

lemma bopL_cases {a b z : ℕ} (hz : z ∈ bopL a b) :
    lok (lbOf a) (lbOf b) = true ∧ ∃ isOr : Bool,
      ttOf z = (if isOr then ttOf a ||| ttOf b else ttOf a &&& ttOf b) ∧
      lbOf z = luni (lbOf a) (lbOf b) ∧
      z = encW (if isOr then ttOf a ||| ttOf b else ttOf a &&& ttOf b) (luni (lbOf a) (lbOf b)) ∧
      ttOf z ≠ 0 ∧ ttOf z ≠ FULL := by
  unfold bopL at hz
  split_ifs at hz with hok
  · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨h | h, h0, h1⟩ := hz
    · exact ⟨hok, false, by rw [h, ttOf_encW _ (and_ttOf_lt a b)]; rfl,
        by rw [h, lbOf_encW _ (and_ttOf_lt a b)], h, h0, h1⟩
    · exact ⟨hok, true, by rw [h, ttOf_encW _ (or_ttOf_lt a b)]; rfl,
        by rw [h, lbOf_encW _ (or_ttOf_lt a b)], h, h0, h1⟩
  · simp at hz

lemma uopL_cases {NB a z : ℕ} (hz : z ∈ uopL NB a) :
    ttOf z = FULL ^^^ ttOf a ∧ ttOf z ≠ 0 ∧ ttOf z ≠ FULL ∧
      ((1 ≤ NB ∧ sl1 (lbOf a) = 0 ∧ sl2 (lbOf a) = 0 ∧ z = encW (FULL ^^^ ttOf a) (lcode (ttOf a + 1) 0)) ∨
       (2 ≤ NB ∧ sl2 (lbOf a) = 0 ∧ z = encW (FULL ^^^ ttOf a) (lcode (sl1 (lbOf a)) (ttOf a + 1)))) := by
  unfold uopL at hz
  simp only [Finset.mem_filter, Finset.mem_union] at hz
  obtain ⟨h, h0, h1⟩ := hz
  rcases h with h | h
  · split_ifs at h with hc
    · rw [Finset.mem_singleton] at h
      exact ⟨by rw [h, ttOf_encW _ (not_ttOf_lt a)], h0, h1, Or.inl ⟨hc.1, hc.2.1, hc.2.2, h⟩⟩
    · simp at h
  · split_ifs at h with hc
    · rw [Finset.mem_singleton] at h
      exact ⟨by rw [h, ttOf_encW _ (not_ttOf_lt a)], h0, h1, Or.inr ⟨hc.1, hc.2, h⟩⟩
    · simp at h

def SepPQ (p q : ℕ) (z : ℕ) : Prop := (ttOf z).testBit p ≠ (ttOf z).testBit q
def DirPQ (p q : ℕ) (z : ℕ) : Prop := (ttOf z).testBit p = true ∧ (ttOf z).testBit q = false
def AntiPQ (p q : ℕ) (z : ℕ) : Prop := (ttOf z).testBit p = false ∧ (ttOf z).testBit q = true

lemma bopL_sep (p q : ℕ) (a b : ℕ) : ∀ z ∈ bopL a b, SepPQ p q z → SepPQ p q a ∨ SepPQ p q b := by
  intro z hz hs
  obtain ⟨_, isOr, ht, _⟩ := bopL_cases hz
  unfold SepPQ at *
  rw [ht] at hs
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2⟩ := hn
  cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_land, Nat.testBit_lor] at hs <;>
    rw [h1, h2] at hs <;> exact hs rfl

lemma uopL_sep {p q : ℕ} (hp : p < 64) (hq : q < 64) (NB a : ℕ) :
    ∀ z ∈ uopL NB a, SepPQ p q z → SepPQ p q a := by
  intro z hz hs
  unfold SepPQ at *
  rw [(uopL_cases hz).1, Nat.testBit_xor, Nat.testBit_xor, testBit_FULL, testBit_FULL] at hs
  simp only [hp, hq, decide_true, Bool.true_xor] at hs
  intro he; apply hs; rw [he]

lemma bopL_dir (p q : ℕ) (a b : ℕ) : ∀ z ∈ bopL a b, DirPQ p q z → DirPQ p q a ∨ DirPQ p q b := by
  intro z hz hs
  obtain ⟨_, isOr, ht, _⟩ := bopL_cases hz
  unfold DirPQ at *
  rw [ht] at hs
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_false_iff] at hs
    obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hs
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h2, h3⟩
  · simp only [↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_false_iff] at hs
    obtain ⟨h1 | h1, h2, h3⟩ := hs
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h3⟩

lemma bopL_anti (p q : ℕ) (a b : ℕ) : ∀ z ∈ bopL a b, AntiPQ p q z → AntiPQ p q a ∨ AntiPQ p q b := by
  intro z hz hs
  obtain ⟨_, isOr, ht, _⟩ := bopL_cases hz
  unfold AntiPQ at *
  rw [ht] at hs
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_false_iff] at hs
    obtain ⟨h1 | h1, h2, h3⟩ := hs
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h3⟩
  · simp only [↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_false_iff] at hs
    obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hs
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h2, h3⟩

lemma uopL_flip {p q : ℕ} (hp : p < 64) (hq : q < 64) (NB a : ℕ) :
    ∀ z ∈ uopL NB a, DirPQ p q z → AntiPQ p q a := by
  intro z hz hs
  unfold DirPQ at hs; unfold AntiPQ
  rw [(uopL_cases hz).1, Nat.testBit_xor, Nat.testBit_xor, testBit_FULL, testBit_FULL] at hs
  simp only [hp, hq, decide_true, Bool.true_xor] at hs
  obtain ⟨h1, h2⟩ := hs
  constructor
  · cases h : (ttOf a).testBit p <;> simp_all
  · cases h : (ttOf a).testBit q <;> simp_all

end LWords

section LiveMore

variable {α : Type} [DecidableEq α] {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}

/-- a property that every operand inherits from its gate holds for every live word -/
theorem liveTrace_all (P : α → Prop) (hg : P goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, P z → P a ∧ P b) (huop : ∀ a, ∀ z ∈ uop a, P z → P a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∀ w ∈ s, P w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; subst h; intro w hw; rw [Finset.mem_singleton.mp hw]; exact hg
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    have hP := ih htl
    have hz : P z := hP z (Finset.mem_insert_self _ _)
    intro w hw
    rcases Finset.mem_union.mp hw with hA | hr
    · rcases hok with ⟨a, b, _, rfl, hzab⟩ | ⟨a, rfl, hza⟩
      · have := hbop a b z hzab hz
        rcases Finset.mem_insert.mp hA with rfl | hb
        · exact this.1
        · rw [Finset.mem_singleton.mp hb]; exact this.2
      · rw [Finset.mem_singleton.mp hA]; exact huop a z hza hz
    · exact hP w (Finset.mem_insert_of_mem hr)

/-- a direction that binary gates pass to an operand and NOT gates either pass on or escape through E -/
theorem liveTrace_dir_esc (P D : α → Prop) (E : Prop) (hPg : P goal)
    (hPbop : ∀ a b, ∀ z ∈ bop a b, P z → P a ∧ P b) (hPuop : ∀ a, ∀ z ∈ uop a, P z → P a)
    (hd : D goal) (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, P z → D z → D a ∨ E)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : (∃ w ∈ s, D w) ∨ E := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact Or.inl ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    have hPz : P z := liveTrace_all P hPg hPbop hPuop htl z (Finset.mem_insert_self _ _)
    rcases ih htl with ⟨w, hw, hD⟩ | hE
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
        · rcases hbop a b w hz hD with ha | hb
          · exact Or.inl ⟨a, Finset.mem_union_left _ (by simp), ha⟩
          · exact Or.inl ⟨b, Finset.mem_union_left _ (by simp), hb⟩
        · rcases huop a w hz hPz hD with ha | hE
          · exact Or.inl ⟨a, Finset.mem_union_left _ (by simp), ha⟩
          · exact Or.inr hE
      · exact Or.inl ⟨w, Finset.mem_union_right _ hw, hD⟩
    · exact Or.inr hE

end LiveMore

section NKernel

structure W where
  e : ℕ
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  l1 : ℕ
  l2 : ℕ
  am : ℕ

def st {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq {α : Type} (n : ℕ) (f : ℕ → α) : st n f = f n := by cases n <;> rfl

/-- lazy binding: the bound term stays unevaluated (no literal keys in the kernel caches) -/
def lzb {α : Type} (n : ℕ) (f : ℕ → α) : α := f n

theorem lzb_eq {α : Type} (n : ℕ) (f : ℕ → α) : lzb n f = f n := rfl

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

def wsep (dir : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 dir

def ncuts (dir : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep dir w) ih) ws

theorem testBit_ncuts (dir : Bool) (ws : List W) (r : ℕ) :
    (ncuts dir ws).testBit r = ws.any (fun w => (wsep dir w).testBit r) := by
  induction ws with
  | nil => simp [ncuts]
  | cons w ws ih =>
    change (Nat.lor (wsep dir w) (ncuts dir ws)).testBit r = _
    rw [lor_eq, Nat.testBit_lor, ih]; simp

def memE (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.e)) ws

theorem memE_eq (z : ℕ) (ws : List W) : memE z ws = true ↔ ∃ w ∈ ws, w.e = z := by
  induction ws with
  | nil => simp [memE]
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memE z xs) true (Nat.beq z x.e) = true ↔ _
    rw [brec]
    by_cases h : z = x.e
    · have : Nat.beq z x.e = true := Nat.beq_eq.mpr h
      simp only [this, ↓reduceIte, List.mem_cons, true_iff]
      exact ⟨x, Or.inl rfl, h.symm⟩
    · have : Nat.beq z x.e = false := by
        cases hb : Nat.beq z x.e
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) h
      simp only [this, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨w, hw, he⟩; exact ⟨w, Or.inr hw, he⟩
      · rintro ⟨w, rfl | hw, he⟩
        · exact absurd he.symm h
        · exact ⟨w, hw, he⟩

def isGoal (T : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt T) (fun _ _ _ => false) t) ws

/-- slack-1 sign cover: each word goes to the s0 side or the hi &&& s1 side; together they cut every pair -/
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      lzb (Nat.land w.hi w.s1) (fun wA =>
      lzb (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (lzb (Nat.lor r0 w.s0) (fun r1 =>
           lzb (Nat.lor sA wA) (fun s1 =>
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

def cutAm (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor w.am ih) ws

def uR (f : W → ℕ) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => sU (f w) ih) ws

def okR (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun w t ih => andB (sOk w.l1 (uR W.l1 t)) (andB (sOk w.l2 (uR W.l2 t)) ih)) ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

/-- aggregates of a list (right fold, in CPS): s0 cut, s1 cut, anti masks, slot unions, slot agreement, length -/
def aggR {α : Type} (ws : List W) : (ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → α) → α :=
  List.rec (motive := fun _ => (ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → α) → α)
    (fun k => k 0 0 0 0 0 true 0)
    (fun w _ ih k => ih (fun c0 c1 am u1 u2 ok n =>
      lzb (Nat.lor w.s0 c0) fun c0' =>
      lzb (Nat.lor w.s1 c1) fun c1' =>
      lzb (Nat.lor w.am am) fun am' =>
        k c0' c1' am' (sU w.l1 u1) (sU w.l2 u2) (andB (sOk w.l1 u1) (andB (sOk w.l2 u2) ok)) (Nat.succ n)))
    ws

theorem aggR_eq {α : Type} (ws : List W) : ∀ (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → α),
    aggR ws k = k (ncuts false ws) (ncuts true ws) (cutAm ws) (uR W.l1 ws) (uR W.l2 ws) (okR ws) (lenW ws) := by
  induction ws with
  | nil => intro k; rfl
  | cons w t ih =>
    intro k
    show aggR t _ = _
    rw [ih]; rfl

/-- when every slot is used, the s0 cut plus the anti masks of the NOT inputs must cut every pair -/
def satOk (NB m60 c0 am u1 u2 : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Nat.beq (Nat.lor c0 am) m60)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.beq u2 0)))
      (Nat.beq (Nat.lor c0 am) m60) (Nat.beq NB 1))
    (Bool.rec (motive := fun _ => Bool) true false (Nat.beq u1 0))

/-- one child v (size sz, aggregates given); k gates remain after it -/
def chk (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ze : ℕ) (v : List W)
    (sz c0 c1 am u1 u2 : ℕ) : Bool :=
  orB (andB (Nat.beq sz 1) (isGoal T v))
    (andB (Nat.ble sz (Nat.succ k))
      (andB (Nat.beq (iteN (Nat.beq sz (Nat.succ k)) c0 c1) m60)
        (andB (satOk NB m60 c0 am u1 u2)
          (andB (Bool.rec (motive := fun _ => Bool) true (disjPair m60 v) (Nat.beq sz k))
            (go ze v)))))

def revApp (xs ys : List W) : List W :=
  List.rec (motive := fun _ => List W → List W) (fun ys => ys) (fun x _ ih ys => ih (x :: ys)) xs ys

theorem revApp_eq (xs : List W) : ∀ ys, revApp xs ys = xs.reverse ++ ys := by
  induction xs with
  | nil => intro ys; rfl
  | cons x xs ih => intro ys; change revApp xs (x :: ys) = _; rw [ih]; simp

def mkZ (tt lo hi l1 l2 am : ℕ) : W :=
  lzb (Nat.xor lo hi) fun s1 =>
  lzb (Nat.land lo s1) fun s0 =>
  st (Nat.add tt (Nat.mul (Nat.add l1 (Nat.mul l2 B65)) B64)) fun e =>
    ⟨e, tt, lo, hi, s0, s1, l1, l2, am⟩

/-- the four children of a binary gate z over a, b with rest r (r's aggregates given) -/
def kids4b (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (z a b : W) (r : List W)
    (c0 c1 am u1 u2 n : ℕ) (a0 a1 aam b0 b1 bam ab0 ab1 abam : ℕ) : Bool :=
   orB (chk T m60 NB k go z.e (z :: r) (Nat.succ n) (Nat.lor z.s0 c0) (Nat.lor z.s1 c1) (Nat.lor z.am am)
          (sU z.l1 u1) (sU z.l2 u2))
   (orB (chk T m60 NB k go z.e (z :: a :: r) (Nat.succ (Nat.succ n)) (Nat.lor z.s0 a0) (Nat.lor z.s1 a1)
          (Nat.lor z.am aam) (sU z.l1 (sU a.l1 u1)) (sU z.l2 (sU a.l2 u2)))
   (orB (chk T m60 NB k go z.e (z :: b :: r) (Nat.succ (Nat.succ n)) (Nat.lor z.s0 b0) (Nat.lor z.s1 b1)
          (Nat.lor z.am bam) (sU z.l1 (sU b.l1 u1)) (sU z.l2 (sU b.l2 u2)))
        (chk T m60 NB k go z.e (z :: a :: b :: r) (Nat.succ (Nat.succ (Nat.succ n)))
          (Nat.lor z.s0 ab0) (Nat.lor z.s1 ab1) (Nat.lor z.am abam)
          (sU z.l1 (sU a.l1 (sU b.l1 u1))) (sU z.l2 (sU a.l2 (sU b.l2 u2))))))

def kids4 (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (z a b : W) (r : List W)
    (c0 c1 am u1 u2 n : ℕ) : Bool :=
  kids4b T m60 NB k go z a b r c0 c1 am u1 u2 n (Nat.lor a.s0 c0) (Nat.lor a.s1 c1) (Nat.lor a.am am)
    (Nat.lor b.s0 c0) (Nat.lor b.s1 c1) (Nat.lor b.am am)
    (Nat.lor a.s0 (Nat.lor b.s0 c0)) (Nat.lor a.s1 (Nat.lor b.s1 c1)) (Nat.lor a.am (Nat.lor b.am am))

/-- aggregates of a list: s0 cut, s1 cut, anti masks, slot unions, length -/
structure Ag where
  c0 : ℕ
  c1 : ℕ
  am : ℕ
  u1 : ℕ
  u2 : ℕ
  n : ℕ

def ag0 : Ag := ⟨0, 0, 0, 0, 0, 0⟩

/-- the aggregate of l ++ [w] from that of l -/
def agSnoc (x : Ag) (w : W) : Ag :=
  ⟨Nat.lor x.c0 w.s0, Nat.lor x.c1 w.s1, Nat.lor x.am w.am, sU x.u1 w.l1, sU x.u2 w.l2, Nat.succ x.n⟩

/-- the aggregate of w :: l from that of l -/
def agCons (w : W) (x : Ag) : Ag :=
  ⟨Nat.lor w.s0 x.c0, Nat.lor w.s1 x.c1, Nat.lor w.am x.am, sU w.l1 x.u1, sU w.l2 x.u2, Nat.succ x.n⟩

/-- the aggregate of l ++ l' -/
def agJ (x y : Ag) : Ag :=
  ⟨Nat.lor x.c0 y.c0, Nat.lor x.c1 y.c1, Nat.lor x.am y.am, sU x.u1 y.u1, sU x.u2 y.u2, Nat.add x.n y.n⟩

/-- a word with the aggregate of the words after it -/
structure WS where
  w : W
  sf : Ag

def sfOf (l : List WS) : Ag :=
  List.rec (motive := fun _ => Ag) ag0 (fun x _ _ => agCons x.w x.sf) l

def mkWS (ws : List W) : List WS :=
  List.rec (motive := fun _ => List WS) [] (fun w _ ih => ⟨w, sfOf ih⟩ :: ih) ws

def wsOf (l : List WS) : List W :=
  List.rec (motive := fun _ => List W) [] (fun x _ ih => x.w :: ih) l

def newZ2 (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W)
    (r : List W) (R : Ag) (z : W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (kids4 T m60 NB k go z a b r R.c0 R.c1 R.am R.u1 R.u2 R.n)
    (andB (porOk ls a.e b.e z.e) (Bool.rec (motive := fun _ => Bool) true false (memE z.e ws)))

def mkB (isOr : Bool) (x y : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) (Nat.land x y) (Nat.lor x y) isOr

def opOne (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W)
    (r : List W) (R : Ag) (isOr : Bool) : Bool :=
  st (mkB isOr a.tt b.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
    (lzb (mkB isOr a.lo b.lo) fun lo =>
     lzb (mkB isOr a.hi b.hi) fun hi =>
     st (sU a.l1 b.l1) fun l1 =>
     st (sU a.l2 b.l2) fun l2 =>
     lzb (Nat.lor a.am b.am) fun zam =>
       newZ2 T m60 NB k go ls ws a b r R (mkZ tt lo hi l1 l2 zam))
    (andB (Bool.rec (motive := fun _ => Bool) true false (Nat.beq tt 0))
      (andB (Bool.rec (motive := fun _ => Bool) true false (Nat.beq tt FULL))
        (andB (sOk a.l1 b.l1) (sOk a.l2 b.l2))))

def pairAt (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W)
    (pre mid post : List W) (R : Ag) : Bool :=
  orB (opOne T m60 NB k go ls ws a b (revApp pre (revApp mid post)) R false)
      (opOne T m60 NB k go ls ws a b (revApp pre (revApp mid post)) R true)

def loopB (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W) (pre : List W)
    (P : Ag) : List WS → List W → Ag → Bool :=
  List.rec (motive := fun _ => List W → Ag → Bool) (fun _ _ => false)
    (fun B post ih mid M =>
      orB (pairAt T m60 NB k go ls ws a B.w pre mid (wsOf post) (agJ P (agJ M B.sf))) (ih (B.w :: mid) (agSnoc M B.w)))

def loopA (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) : List WS → List W → Ag → Bool :=
  List.rec (motive := fun _ => List W → Ag → Bool) (fun _ _ => false)
    (fun A rest ih pre P => orB (loopB T m60 NB k go ls ws A.w pre P rest [] ag0) (ih (A.w :: pre) (agSnoc P A.w)))

/-- the two children of a NOT gate z over a with rest r (r's aggregates given) -/
def kids2b (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (z a : W) (r : List W)
    (c0 c1 am u1 u2 n : ℕ) (a0 a1 aam : ℕ) : Bool :=
  andB (andB (sOk z.l1 u1) (sOk z.l2 u2))
   (orB (chk T m60 NB k go z.e (z :: r) (Nat.succ n) (Nat.lor z.s0 c0) (Nat.lor z.s1 c1) (Nat.lor z.am am)
          (sU z.l1 u1) (sU z.l2 u2))
       (chk T m60 NB k go z.e (z :: a :: r) (Nat.succ (Nat.succ n)) (Nat.lor z.s0 a0) (Nat.lor z.s1 a1)
          (Nat.lor z.am aam) (sU z.l1 (sU a.l1 u1)) (sU z.l2 (sU a.l2 u2))))

def kids2 (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (z a : W) (r : List W)
    (c0 c1 am u1 u2 n : ℕ) : Bool :=
  kids2b T m60 NB k go z a r c0 c1 am u1 u2 n (Nat.lor a.s0 c0) (Nat.lor a.s1 c1) (Nat.lor a.am am)

def newZ1 (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W)
    (r : List W) (R : Ag) (z : W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (kids2 T m60 NB k go z a r R.c0 R.c1 R.am R.u1 R.u2 R.n)
    (andB (porOk1 ls a.e z.e) (Bool.rec (motive := fun _ => Bool) true false (memE z.e ws)))

def notAt (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W)
    (pre post : List W) (R : Ag) : Bool :=
  st (Nat.xor FULL a.tt) fun tt =>
  lzb (Nat.xor m60 a.lo) fun lo =>
  lzb (Nat.xor m60 a.hi) fun hi =>
  st (Nat.succ a.tt) fun t1 =>
  lzb (Nat.lor a.am (Nat.land a.hi a.s1)) fun zam =>
  orB
    (Bool.rec (motive := fun _ => Bool) false
      (newZ1 T m60 NB k go ls ws a (revApp pre post) R (mkZ tt lo hi t1 0 zam))
      (andB (Nat.ble 1 NB) (andB (Nat.beq a.l1 0) (Nat.beq a.l2 0))))
    (Bool.rec (motive := fun _ => Bool) false
      (newZ1 T m60 NB k go ls ws a (revApp pre post) R (mkZ tt lo hi a.l1 t1 zam))
      (andB (Nat.ble 2 NB) (Nat.beq a.l2 0)))

def loopN (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) : List WS → List W → Ag → Bool :=
  List.rec (motive := fun _ => List W → Ag → Bool) (fun _ _ => false)
    (fun A post ih pre P => orB (notAt T m60 NB k go ls ws A.w pre (wsOf post) (agJ P A.sf)) (ih (A.w :: pre) (agSnoc P A.w)))

def goW (T m60 NB k : ℕ) (go : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (wl : List WS) : Bool :=
  orB (loopA T m60 NB k go ls ws wl [] ag0) (loopN T m60 NB k go ls ws wl [] ag0)

/-- go k ls ws: the state ws (already checked) has k gates left -/
def go (T m60 NB : ℕ) : ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → List W → Bool) (fun _ _ => false)
    (fun k ih ls ws => goW T m60 NB k ih ls ws (mkWS ws))

def mkPairs (T : ℕ) : List (ℕ × ℕ) :=
  ((List.range 64).filter fun b => T.testBit b).flatMap fun p =>
    ((List.range 64).filter fun b => !T.testBit b).map fun q => (p, q)

lemma valid_mkPairs (T : ℕ) : ∀ pq ∈ mkPairs T,
    pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨hp, htp⟩, q, ⟨hq, htq⟩, rfl⟩
  exact ⟨hp, hq, htp, htq⟩

def VARS : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520,
  18374966859414961920, 18446462603027742720, 18446744069414584320]

def mkV (pairs : List (ℕ × ℕ)) (tt : ℕ) : W :=
  lzb (loOf pairs tt) fun lo => lzb (hiOf pairs tt) fun hi => mkZ tt lo hi 0 0 0

/-- one start list: its own check with K gates left -/
def rootRun (T m60 NB K : ℕ) (ws : List W) : Bool :=
  aggR ws (fun c0 c1 am u1 u2 _ n => chk T m60 NB K (go T m60 NB K) 0 ws n c0 c1 am u1 u2)

def runNB (T NB K : ℕ) : Bool :=
  (VARS.map (mkV (mkPairs T))).sublists.all
    (fun l => !rootRun T (2 ^ (mkPairs T).length - 1) NB K l)

end NKernel

section NSound

variable {pairs : List (ℕ × ℕ)}

/-- the anti mask of a slot value (input table + 1); 0 for an empty slot -/
def antiM (pairs : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  if l = 0 then 0 else hiOf pairs (l - 1) &&& (loOf pairs (l - 1) ^^^ hiOf pairs (l - 1))

def amOf (pairs : List (ℕ × ℕ)) (l1 l2 : ℕ) : ℕ := antiM pairs l1 ||| antiM pairs l2

abbrev WF (pairs : List (ℕ × ℕ)) (w : W) : Prop :=
  w.e = encW w.tt (lcode w.l1 w.l2) ∧ w.tt < B64 ∧ w.lo = loOf pairs w.tt ∧ w.hi = hiOf pairs w.tt ∧
    w.s1 = w.lo ^^^ w.hi ∧ w.s0 = w.lo &&& w.s1 ∧ w.l1 < B65 ∧ w.am = amOf pairs w.l1 w.l2

lemma WF.he {w : W} (h : WF pairs w) : w.e = encW w.tt (lcode w.l1 w.l2) := h.1
lemma WF.htt {w : W} (h : WF pairs w) : w.tt < B64 := h.2.1
lemma WF.hlo {w : W} (h : WF pairs w) : w.lo = loOf pairs w.tt := h.2.2.1
lemma WF.hhi {w : W} (h : WF pairs w) : w.hi = hiOf pairs w.tt := h.2.2.2.1
lemma WF.hs1 {w : W} (h : WF pairs w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.2.1
lemma WF.hs0 {w : W} (h : WF pairs w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.2.1
lemma WF.hl1 {w : W} (h : WF pairs w) : w.l1 < B65 := h.2.2.2.2.2.2.1
lemma WF.ham {w : W} (h : WF pairs w) : w.am = amOf pairs w.l1 w.l2 := h.2.2.2.2.2.2.2

lemma WF.tt_e {w : W} (h : WF pairs w) : ttOf w.e = w.tt := by rw [h.he, ttOf_encW _ h.htt]
lemma WF.lb_e {w : W} (h : WF pairs w) : lbOf w.e = lcode w.l1 w.l2 := by rw [h.he, lbOf_encW _ h.htt]
lemma WF.sl1_e {w : W} (h : WF pairs w) : sl1 (lbOf w.e) = w.l1 := by rw [h.lb_e, sl1_lcode _ h.hl1]
lemma WF.sl2_e {w : W} (h : WF pairs w) : sl2 (lbOf w.e) = w.l2 := by rw [h.lb_e, sl2_lcode _ h.hl1]

lemma WF.s1_bit {w : W} (h : WF pairs w) (r : ℕ) :
    w.s1.testBit r = if hr : r < pairs.length then
      Bool.xor (w.tt.testBit (pairs[r]).1) (w.tt.testBit (pairs[r]).2) else false := by
  rw [h.hs1, Nat.testBit_xor, h.hlo, h.hhi, testBit_loOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp only [hr, dite_true]
  · simp only [hr, dite_false]; rfl

lemma WF.s0_bit {w : W} (h : WF pairs w) (r : ℕ) :
    w.s0.testBit r = if hr : r < pairs.length then
      (w.tt.testBit (pairs[r]).1 && !w.tt.testBit (pairs[r]).2) else false := by
  rw [h.hs0, h.hs1, Nat.testBit_land, Nat.testBit_xor, h.hlo, h.hhi, testBit_loOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp only [hr, dite_true]
    cases w.tt.testBit (pairs[r]).1 <;> cases w.tt.testBit (pairs[r]).2 <;> rfl
  · simp only [hr, dite_false]; rfl

lemma mkZ_eq (tt lo hi l1 l2 am : ℕ) : mkZ tt lo hi l1 l2 am =
    ⟨encW tt (lcode l1 l2), tt, lo, hi, lo &&& (lo ^^^ hi), lo ^^^ hi, l1, l2, am⟩ := by
  simp only [mkZ, st_eq, lzb_eq] <;> rfl

lemma mkZ_WF {tt lo hi l1 l2 am : ℕ} (htt : tt < B64) (hlo : lo = loOf pairs tt) (hhi : hi = hiOf pairs tt)
    (hl1 : l1 < B65) (ham : am = amOf pairs l1 l2) : WF pairs (mkZ tt lo hi l1 l2 am) := by
  rw [mkZ_eq]; exact ⟨rfl, htt, hlo, hhi, rfl, rfl, hl1, ham⟩

lemma mkZ_e (tt lo hi l1 l2 am : ℕ) : (mkZ tt lo hi l1 l2 am).e = encW tt (lcode l1 l2) := by
  rw [mkZ_eq]

def Rep (pairs : List (ℕ × ℕ)) (ws : List W) (s : Finset ℕ) : Prop :=
  (ws.map W.e).Nodup ∧ (∀ w ∈ ws, WF pairs w) ∧ (ws.map W.e).toFinset = s

lemma Rep.mem {ws : List W} {s : Finset ℕ} (h : Rep pairs ws s) (z : ℕ) : z ∈ s ↔ ∃ w ∈ ws, w.e = z := by
  rw [← h.2.2, List.mem_toFinset, List.mem_map]

lemma Rep.card {ws : List W} {s : Finset ℕ} (h : Rep pairs ws s) : s.card = ws.length := by
  rw [← h.2.2, List.toFinset_card_of_nodup h.1, List.length_map]

lemma isGoal_of_rep {T g : ℕ} (hT : T < B64) {ws : List W} (h : Rep pairs ws {encW T g}) :
    isGoal T ws = true := by
  have hc := h.card
  rw [Finset.card_singleton] at hc
  match ws, hc, h with
  | [w], _, h =>
    have hm : w.e = encW T g := by
      have := (h.mem w.e).mpr ⟨w, by simp, rfl⟩
      simpa using this
    have hwf := h.2.1 w (by simp)
    have htt : w.tt = T := by rw [← hwf.tt_e, hm, ttOf_encW _ hT]
    show Nat.beq w.tt T = true
    rw [htt]; exact Nat.beq_eq.mpr rfl

lemma WF.dir_s0 {w : W} (h : WF pairs w) {r : ℕ} (hr : r < pairs.length)
    (hd : DirPQ (pairs[r]).1 (pairs[r]).2 w.e) : w.s0.testBit r = true := by
  unfold DirPQ at hd; rw [h.tt_e] at hd
  rw [h.s0_bit, dif_pos hr, hd.1, hd.2]; rfl

lemma WF.dir_s1 {w : W} (h : WF pairs w) {r : ℕ} (hr : r < pairs.length)
    (hd : DirPQ (pairs[r]).1 (pairs[r]).2 w.e) : w.s1.testBit r = true := by
  unfold DirPQ at hd; rw [h.tt_e] at hd
  rw [h.s1_bit, dif_pos hr, hd.1, hd.2]; rfl

lemma WF.sA_bit {w : W} (h : WF pairs w) (r : ℕ) :
    (Nat.land w.hi w.s1).testBit r = if hr : r < pairs.length then
      (!w.tt.testBit (pairs[r]).1 && w.tt.testBit (pairs[r]).2) else false := by
  rw [land_eq, Nat.testBit_land, h.hs1, Nat.testBit_xor, h.hlo, h.hhi, testBit_loOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp only [hr, dite_true]
    cases w.tt.testBit (pairs[r]).1 <;> cases w.tt.testBit (pairs[r]).2 <;> rfl
  · simp only [hr, dite_false]; rfl

lemma WF.anti_sA {w : W} (h : WF pairs w) {r : ℕ} (hr : r < pairs.length)
    (hd : AntiPQ (pairs[r]).1 (pairs[r]).2 w.e) : (Nat.land w.hi w.s1).testBit r = true := by
  unfold AntiPQ at hd; rw [h.tt_e] at hd
  rw [h.sA_bit, dif_pos hr, hd.1, hd.2]; rfl

lemma WF.anti_s1 {w : W} (h : WF pairs w) {r : ℕ} (hr : r < pairs.length)
    (hd : AntiPQ (pairs[r]).1 (pairs[r]).2 w.e) : w.s1.testBit r = true := by
  unfold AntiPQ at hd; rw [h.tt_e] at hd
  rw [h.s1_bit, dif_pos hr, hd.1, hd.2]; rfl

lemma WF.s0_hi {w : W} (h : WF pairs w) {r : ℕ} (hr : pairs.length ≤ r) : w.s0.testBit r = false := by
  rw [h.s0_bit, dif_neg (by omega)]

lemma WF.s1_hi {w : W} (h : WF pairs w) {r : ℕ} (hr : pairs.length ≤ r) : w.s1.testBit r = false := by
  rw [h.s1_bit, dif_neg (by omega)]

lemma WF.sA_hi {w : W} (h : WF pairs w) {r : ℕ} (hr : pairs.length ≤ r) :
    (Nat.land w.hi w.s1).testBit r = false := by
  rw [h.sA_bit, dif_neg (by omega)]

lemma antiM_zero : antiM pairs 0 = 0 := by simp [antiM]

lemma antiM_hi (l r : ℕ) (hr : pairs.length ≤ r) : (antiM pairs l).testBit r = false := by
  unfold antiM
  split_ifs
  · exact Nat.zero_testBit r
  · rw [Nat.testBit_land, testBit_hiOf, dif_neg (by omega)]; rfl

lemma antiM_succ_bit (t r : ℕ) (hr : r < pairs.length) :
    (antiM pairs (t + 1)).testBit r = (!t.testBit (pairs[r]).1 && t.testBit (pairs[r]).2) := by
  unfold antiM
  rw [if_neg (Nat.add_one_ne_zero t), Nat.add_sub_cancel, Nat.testBit_land, Nat.testBit_xor, testBit_loOf,
    testBit_hiOf]
  simp only [hr, dite_true]
  cases t.testBit (pairs[r]).1 <;> cases t.testBit (pairs[r]).2 <;> rfl

lemma antiM_succ (t : ℕ) : antiM pairs (t + 1) = hiOf pairs t &&& (loOf pairs t ^^^ hiOf pairs t) := by
  unfold antiM; rw [if_neg (Nat.add_one_ne_zero t), Nat.add_sub_cancel]

lemma antiM_sU {x y : ℕ} (h : sOk x y = true) : antiM pairs (sU x y) = antiM pairs x ||| antiM pairs y := by
  rw [sOk_iff] at h
  rw [sU_eq]
  by_cases hx : x = 0
  · subst hx; rw [if_pos rfl, antiM_zero, Nat.zero_or]
  · rw [if_neg hx]
    rcases h with h | h | h
    · exact absurd h hx
    · subst h; rw [antiM_zero, Nat.or_zero]
    · subst h; rw [Nat.or_self]

lemma WF.am_hi {w : W} (h : WF pairs w) {r : ℕ} (hr : pairs.length ≤ r) : w.am.testBit r = false := by
  rw [h.ham, amOf, Nat.testBit_lor, antiM_hi _ _ hr, antiM_hi _ _ hr]; rfl

lemma WF.am_l1 {w : W} (h : WF pairs w) {t r : ℕ} (hl : w.l1 = t + 1) (hr : r < pairs.length)
    (hA : t.testBit (pairs[r]).1 = false ∧ t.testBit (pairs[r]).2 = true) : w.am.testBit r = true := by
  rw [h.ham, amOf, Nat.testBit_lor, hl, antiM_succ_bit t r hr, hA.1, hA.2] <;> rfl

lemma WF.am_l2 {w : W} (h : WF pairs w) {t r : ℕ} (hl : w.l2 = t + 1) (hr : r < pairs.length)
    (hA : t.testBit (pairs[r]).1 = false ∧ t.testBit (pairs[r]).2 = true) : w.am.testBit r = true := by
  rw [h.ham, amOf, Nat.testBit_lor, hl, antiM_succ_bit t r hr, hA.1, hA.2] <;> simp

theorem liveTrace_slack1_splitL {NB T g : ℕ} (hT : T < B64)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace bopL (uopL NB) (encW T g) zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, DirPQ (pairs[r]).1 (pairs[r]).2 w) ∨ (∃ w ∈ S, AntiPQ (pairs[r]).1 (pairs[r]).2 w) := by
  have hgoal : ∀ r (hr : r < pairs.length), DirPQ (pairs[r]).1 (pairs[r]).2 (encW T g) := by
    intro r hr
    obtain ⟨_, _, htp, htq⟩ := hpairs _ (List.getElem_mem hr)
    unfold DirPQ; rw [ttOf_encW _ hT]; exact ⟨htp, htq⟩
  intro zs; induction zs with
  | nil => intro s h hc; change s = {encW T g} at h; simp [h] at hc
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
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (DirPQ (pairs[r]).1 (pairs[r]).2)
          (hgoal r hr) (fun a b => bopL_dir _ _ a b) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopL_dir _ _ a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push_neg at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]
          have hsc : s.card = rest.card + 2 := by
            rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
          simp only [List.length_cons] at hc; omega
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
                rcases bopL_dir _ _ a b w hz hw0 with h1 | h2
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
                  rcases bopL_anti _ _ a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]
        have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
        simp only [List.length_cons] at hc; omega
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨hp, hq, _, _⟩ := hpairs _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (DirPQ (pairs[r]).1 (pairs[r]).2)
        (hgoal r hr) (fun a b => bopL_dir _ _ a b) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr ⟨a, Finset.mem_singleton_self _, uopL_flip hp hq NB a w hz hd⟩
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 (rest : List W) (hwf : ∀ w ∈ rest, WF pairs w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.e).toFinset) (hS : S ⊆ (rest.map W.e).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨ (∃ u ∈ S, AntiPQ (pairs[r]).1 (pairs[r]).2 u))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      exact ⟨w, hw, (hwf w hw).dir_s1 hr hd⟩
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      exact ⟨w, hw, (hwf w hw).anti_s1 hr hd⟩
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [(hwf w hw).s1_hi (Nat.le_of_not_lt hr)] at hwr; exact Bool.false_ne_true hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split :
    ∀ (ws : List W), (ws.map W.e).Nodup → (∀ w ∈ ws, WF pairs w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.e).toFinset → S ⊆ (ws.map W.e).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨ (∃ u ∈ S, AntiPQ (pairs[r]).1 (pairs[r]).2 u)) →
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
    have hnd' : w.e ∉ rest.map W.e ∧ (rest.map W.e).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WF pairs x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (lzb (Nat.land w.hi w.s1) (fun wA => lzb (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (lzb (Nat.lor r0 w.s0) (fun r1 => lzb (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [st_eq, lzb_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.e).toFinset → A.erase w.e ⊆ (rest.map W.e).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        refine ⟨?_, h2⟩
        rw [lor_eq, Nat.testBit_lor, h1, hwf_w.s0_hi hr]; rfl
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        refine ⟨h1, ?_⟩
        rw [lor_eq, Nat.testBit_lor, h2, hwf_w.sA_hi hr]; rfl
      have hcov_R : w.e ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.e, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨
          (∃ u ∈ S, AntiPQ (pairs[r]).1 (pairs[r]).2 u) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.e
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hwf_w.dir_s0 hr hd, Bool.or_true]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
        · right; right; right; exact ⟨u, hu, hd⟩
      have hcov_S : w.e ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨
          (∃ u ∈ S.erase w.e, AntiPQ (pairs[r]).1 (pairs[r]).2 u) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hd⟩
        · by_cases huw : u = w.e
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, hwf_w.anti_sA hr hd, Bool.or_true]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.e, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨
            (∃ u ∈ S.erase w.e, AntiPQ (pairs[r]).1 (pairs[r]).2 u) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.e
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hwf_w.dir_s0 hr hd, Bool.or_true]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
          · by_cases huw : u = w.e
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, hwf_w.anti_sA hr hd, Bool.or_true]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.e) (S.erase w.e) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.e) (S.erase w.e) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.e, DirPQ (pairs[r]).1 (pairs[r]).2 u) ∨
              (∃ u ∈ S.erase w.e, AntiPQ (pairs[r]).1 (pairs[r]).2 u) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hd⟩ | ⟨u, hu, hd⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.e
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hwf_w.dir_s0 hr hd, Bool.or_true]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
            · by_cases huw : u = w.e
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, hwf_w.anti_sA hr hd, Bool.or_true]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hd⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.e) (S.erase w.e) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.e) (S.erase w.e) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.e ∈ S
          · right
            have hwR : w.e ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.e).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.e) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.e) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.e).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.e) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.e) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma ncuts0_of_tight {NB T g : ℕ} (hT : T < B64)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ} {ws : List W}
    (htr : liveTrace bopL (uopL NB) (encW T g) zs s) (hrep : Rep pairs ws s) (hc : s.card = zs.length + 1) :
    Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true]
    obtain ⟨_, _, htp, htq⟩ := hpairs _ (List.getElem_mem hr)
    obtain ⟨z, hz, hD⟩ := liveTrace_tight (DirPQ (pairs[r]).1 (pairs[r]).2)
      (by unfold DirPQ; rw [ttOf_encW _ hT]; exact ⟨htp, htq⟩) (fun a b => bopL_dir _ _ a b) htr hc
    obtain ⟨w, hw, rfl⟩ := (hrep.mem z).mp hz
    exact List.any_eq_true.mpr ⟨w, hw, (hrep.2.1 w hw).dir_s0 hr hD⟩
  · simp only [hr, decide_false]
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
    change w.s0.testBit r = true at hb
    rw [(hrep.2.1 w hw).s0_hi (Nat.le_of_not_lt hr)] at hb; exact Bool.false_ne_true hb

lemma disjPair_of_live {NB T g : ℕ} (hT : T < B64)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {s : Finset ℕ} {ws : List W} (hrep : Rep pairs ws s)
    (h : liveTrace bopL (uopL NB) (encW T g) zs s) (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [hrep.card, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso; apply h0
      exact ncuts0_of_tight hT hpairs h hrep (by rw [hrep.card]; omega)
    · obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_splitL hT hpairs zs s h (by rw [hrep.card]; omega)
      rw [← hrep.2.2] at hR hS
      exact disjPairGo_of_split ws hrep.1 hrep.2.1 R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma ncuts1_of_live {NB T g : ℕ} (hT : T < B64)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ} {ws : List W}
    (htr : liveTrace bopL (uopL NB) (encW T g) zs s) (hrep : Rep pairs ws s) :
    Nat.beq (ncuts true ws) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true]
    obtain ⟨hp, hq, htp, htq⟩ := hpairs _ (List.getElem_mem hr)
    obtain ⟨z, hz, hD⟩ := liveTrace_separates (SepPQ (pairs[r]).1 (pairs[r]).2)
      (by unfold SepPQ; rw [ttOf_encW _ hT, htp, htq]; decide)
      (fun a b => bopL_sep _ _ a b) (fun a => uopL_sep hp hq NB a) htr
    obtain ⟨w, hw, rfl⟩ := (hrep.mem z).mp hz
    have hwf := hrep.2.1 w hw
    refine List.any_eq_true.mpr ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [hwf.s1_bit, dif_pos hr]
    unfold SepPQ at hD; rw [hwf.tt_e] at hD
    revert hD
    cases w.tt.testBit (pairs[r]).1 <;> cases w.tt.testBit (pairs[r]).2 <;> simp
  · simp only [hr, decide_false]
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
    change w.s1.testBit r = true at hb
    rw [(hrep.2.1 w hw).s1_hi (Nat.le_of_not_lt hr)] at hb; exact Bool.false_ne_true hb

lemma sl1_lt (c : ℕ) : sl1 c < B65 := Nat.mod_lt _ B65_pos

lemma sU_lt {x y : ℕ} (hx : x < B65) (hy : y < B65) : sU x y < B65 := by
  rw [sU_eq]; split_ifs <;> assumption

lemma subL_refl (c : ℕ) : subL c c := ⟨Or.inr rfl, Or.inr rfl⟩

lemma sU_cases {x y g : ℕ} (hok : x = 0 ∨ y = 0 ∨ x = y) (h : sU x y = 0 ∨ sU x y = g) :
    (x = 0 ∨ x = g) ∧ (y = 0 ∨ y = g) := by
  rw [sU_eq] at h; split_ifs at h <;> omega

lemma sOk_comm (x y : ℕ) : sOk x y = sOk y x := by
  rw [Bool.eq_iff_iff, sOk_iff, sOk_iff]; constructor <;> intro h <;> omega

lemma sU_comm {x y : ℕ} (h : sOk x y = true) : sU x y = sU y x := by
  rw [sOk_iff] at h; rw [sU_eq, sU_eq]; split_ifs <;> omega

lemma bopL_comm (a b : ℕ) : bopL a b = bopL b a := by
  unfold bopL
  have hlok : lok (lbOf a) (lbOf b) = lok (lbOf b) (lbOf a) := by
    unfold lok; rw [sOk_comm (sl1 (lbOf a)), sOk_comm (sl2 (lbOf a))]
  rw [hlok]
  split_ifs with h
  · have h' := h
    unfold lok at h'; rw [andB_eq, Bool.and_eq_true] at h'
    have hl : luni (lbOf a) (lbOf b) = luni (lbOf b) (lbOf a) := by
      unfold luni; rw [sU_comm ((sOk_comm _ _).trans h'.1), sU_comm ((sOk_comm _ _).trans h'.2)]
    rw [hl, Nat.land_comm, Nat.lor_comm]
  · rfl

lemma bopL_sub (G : ℕ) : ∀ a b, ∀ z ∈ bopL a b, subL (lbOf z) G → subL (lbOf a) G ∧ subL (lbOf b) G := by
  intro a b z hz hs
  obtain ⟨hok, _, _, hlb, _⟩ := bopL_cases hz
  unfold lok at hok
  rw [andB_eq, Bool.and_eq_true, sOk_iff, sOk_iff] at hok
  unfold subL at hs ⊢
  rw [hlb] at hs
  unfold luni at hs
  rw [sl1_lcode _ (sU_lt (sl1_lt _) (sl1_lt _)), sl2_lcode _ (sU_lt (sl1_lt _) (sl1_lt _))] at hs
  have h1 := sU_cases hok.1 hs.1
  have h2 := sU_cases hok.2 hs.2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

lemma uopL_sub (NB G : ℕ) : ∀ a, ∀ z ∈ uopL NB a, subL (lbOf z) G → subL (lbOf a) G := by
  intro a z hz hs
  obtain ⟨_, _, _, h⟩ := uopL_cases hz
  rcases h with ⟨_, h1, h2, _⟩ | ⟨_, h2, hze⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · unfold subL at hs ⊢
    rw [hze, lbOf_encW _ (not_ttOf_lt a), sl1_lcode _ (sl1_lt _)] at hs
    exact ⟨hs.1, Or.inl h2⟩

lemma live_sub {NB T G : ℕ} (hT : T < B64) {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace bopL (uopL NB) (encW T G) zs s) : ∀ w ∈ s, subL (lbOf w) G :=
  liveTrace_all (fun w => subL (lbOf w) G)
    (by show subL (lbOf (encW T G)) G; rw [lbOf_encW _ hT]; exact subL_refl G)
    (bopL_sub G) (uopL_sub NB G) h

abbrev Cons (G : ℕ) (w : W) : Prop := (w.l1 = 0 ∨ w.l1 = sl1 G) ∧ (w.l2 = 0 ∨ w.l2 = sl2 G)

lemma rep_cons {NB T G : ℕ} (hT : T < B64) {zs : List ℕ} {s : Finset ℕ} {ws : List W}
    (h : liveTrace bopL (uopL NB) (encW T G) zs s) (hrep : Rep pairs ws s) : ∀ w ∈ ws, Cons G w := by
  intro w hw
  have hs := live_sub hT h w.e ((hrep.mem _).mpr ⟨w, hw, rfl⟩)
  have hwf := hrep.2.1 w hw
  unfold subL at hs; rw [hwf.sl1_e, hwf.sl2_e] at hs
  exact hs

lemma uR_cons (f : W → ℕ) (w : W) (t : List W) : uR f (w :: t) = sU (f w) (uR f t) := rfl

lemma uR_cases (f : W → ℕ) (g : ℕ) : ∀ ws : List W, (∀ w ∈ ws, f w = 0 ∨ f w = g) →
    (uR f ws = 0 ∨ uR f ws = g) ∧ (uR f ws ≠ 0 → ∃ w ∈ ws, f w ≠ 0) := by
  intro ws; induction ws with
  | nil => intro _; exact ⟨Or.inl rfl, fun h => absurd rfl h⟩
  | cons w t ih =>
    intro h
    have hw := h w (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [uR_cons, sU_eq]
    split_ifs with h0
    · exact ⟨ih1, fun hne => by
        obtain ⟨x, hx, hx0⟩ := ih2 hne
        exact ⟨x, List.mem_cons_of_mem _ hx, hx0⟩⟩
    · exact ⟨hw, fun _ => ⟨w, by simp, h0⟩⟩

lemma okR_true (G : ℕ) : ∀ ws : List W, (∀ w ∈ ws, Cons G w) → okR ws = true := by
  intro ws; induction ws with
  | nil => intro _; rfl
  | cons w t ih =>
    intro h
    have hw := h w (by simp)
    have ht : ∀ x ∈ t, Cons G x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hu1 := (uR_cases W.l1 (sl1 G) t (fun x hx => (ht x hx).1)).1
    have hu2 := (uR_cases W.l2 (sl2 G) t (fun x hx => (ht x hx).2)).1
    show andB (sOk w.l1 (uR W.l1 t)) (andB (sOk w.l2 (uR W.l2 t)) (okR t)) = true
    rw [andB_eq, andB_eq, ih ht, Bool.and_true, Bool.and_eq_true, sOk_iff, sOk_iff]
    obtain ⟨h1, h2⟩ := hw
    constructor <;> omega

theorem testBit_cutAm (ws : List W) (r : ℕ) : (cutAm ws).testBit r = ws.any (fun w => w.am.testBit r) := by
  induction ws with
  | nil => simp [cutAm]
  | cons w ws ih =>
    change (Nat.lor w.am (cutAm ws)).testBit r = _
    rw [lor_eq, Nat.testBit_lor, ih]; simp

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change Nat.succ (lenW _) = _; rw [ih]; rfl

lemma beq_false {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

lemma satOk_true {NB m60 c0 am u1 u2 : ℕ} (h : u1 ≠ 0 → (NB = 1 ∨ u2 ≠ 0) → Nat.lor c0 am = m60) :
    satOk NB m60 c0 am u1 u2 = true := by
  unfold satOk
  cases h1 : Nat.beq u1 0
  · cases h2 : Nat.beq NB 1
    · cases h3 : Nat.beq u2 0
      · exact Nat.beq_eq.mpr (h (Nat.ne_of_beq_eq_false h1) (Or.inr (Nat.ne_of_beq_eq_false h3)))
      · rfl
    · exact Nat.beq_eq.mpr (h (Nat.ne_of_beq_eq_false h1) (Or.inl (Nat.beq_eq.mp h2)))
  · rfl

lemma sat_cover {NB T G m60 : ℕ} (hT : T < B64) (hm60 : m60 = 2 ^ pairs.length - 1)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ} {v : List W}
    (htr : liveTrace bopL (uopL NB) (encW T G) zs s) (hrep : Rep pairs v s)
    (hu1 : uR W.l1 v ≠ 0) (hu2 : NB = 1 ∨ uR W.l2 v ≠ 0) :
    Nat.lor (ncuts false v) (cutAm v) = m60 := by
  have hcons := rep_cons hT htr hrep
  obtain ⟨w1, hw1, hw1l⟩ := (uR_cases W.l1 (sl1 G) v (fun w hw => (hcons w hw).1)).2 hu1
  have hw1G : w1.l1 = sl1 G := ((hcons w1 hw1).1).resolve_left hw1l
  have hslot2 : 2 ≤ NB → ∃ w2 ∈ v, w2.l2 = sl2 G := by
    intro h2
    have hu2' : uR W.l2 v ≠ 0 := hu2.resolve_left (by omega)
    obtain ⟨w2, hw2, hw2l⟩ := (uR_cases W.l2 (sl2 G) v (fun w hw => (hcons w hw).2)).2 hu2'
    exact ⟨w2, hw2, ((hcons w2 hw2).2).resolve_left hw2l⟩
  have hPg : subL (lbOf (encW T G)) G := by rw [lbOf_encW _ hT]; exact subL_refl G
  rw [hm60, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_ncuts, testBit_cutAm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    obtain ⟨hp, hq, htp, htq⟩ := hpairs _ (List.getElem_mem hr)
    have huop : ∀ a, ∀ z ∈ uopL NB a, subL (lbOf z) G → DirPQ (pairs[r]).1 (pairs[r]).2 z →
        DirPQ (pairs[r]).1 (pairs[r]).2 a ∨ v.any (fun w => w.am.testBit r) = true := by
      intro a z hz hPz hDz
      right
      have hA := uopL_flip hp hq NB a z hz hDz
      unfold AntiPQ at hA
      obtain ⟨_, _, _, hcase⟩ := uopL_cases hz
      have hta : ttOf a + 1 < B65 := by have := ttOf_lt a; have := B64_lt_B65; omega
      rcases hcase with ⟨_, _, _, hze⟩ | ⟨h2, _, hze⟩
      · have hlz : sl1 (lbOf z) = ttOf a + 1 := by
          rw [hze, lbOf_encW _ (not_ttOf_lt a), sl1_lcode _ hta]
        have hPz' : (sl1 (lbOf z) = 0 ∨ sl1 (lbOf z) = sl1 G) ∧ (sl2 (lbOf z) = 0 ∨ sl2 (lbOf z) = sl2 G) := hPz
        have hG : ttOf a + 1 = sl1 G := by
          rcases hPz'.1 with h | h <;> omega
        exact List.any_eq_true.mpr ⟨w1, hw1, (hrep.2.1 w1 hw1).am_l1 (hw1G.trans hG.symm) hr hA⟩
      · obtain ⟨w2, hw2, hw2G⟩ := hslot2 h2
        have hlz : sl2 (lbOf z) = ttOf a + 1 := by
          rw [hze, lbOf_encW _ (not_ttOf_lt a), sl2_lcode _ (sl1_lt _)]
        have hPz' : (sl1 (lbOf z) = 0 ∨ sl1 (lbOf z) = sl1 G) ∧ (sl2 (lbOf z) = 0 ∨ sl2 (lbOf z) = sl2 G) := hPz
        have hG : ttOf a + 1 = sl2 G := by
          rcases hPz'.2 with h | h <;> omega
        exact List.any_eq_true.mpr ⟨w2, hw2, (hrep.2.1 w2 hw2).am_l2 (hw2G.trans hG.symm) hr hA⟩
    have hesc := liveTrace_dir_esc (fun w => subL (lbOf w) G) (DirPQ (pairs[r]).1 (pairs[r]).2)
      (v.any (fun w => w.am.testBit r) = true) hPg (bopL_sub G) (uopL_sub NB G)
      (by unfold DirPQ; rw [ttOf_encW _ hT]; exact ⟨htp, htq⟩) (fun a b => bopL_dir _ _ a b) huop htr
    rcases hesc with ⟨z, hz, hD⟩ | hE
    · left
      obtain ⟨w, hw, rfl⟩ := (hrep.mem z).mp hz
      exact List.any_eq_true.mpr ⟨w, hw, (hrep.2.1 w hw).dir_s0 hr hD⟩
    · right; exact hE
  · simp only [hr, decide_false]
    have h1 : v.any (fun w => (wsep false w).testBit r) = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
      change w.s0.testBit r = true at hb
      rw [(hrep.2.1 w hw).s0_hi (Nat.le_of_not_lt hr)] at hb; exact Bool.false_ne_true hb
    have h2 : v.any (fun w => w.am.testBit r) = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
      rw [(hrep.2.1 w hw).am_hi (Nat.le_of_not_lt hr)] at hb; exact Bool.false_ne_true hb
    rw [h1, h2]; rfl

/-- chk with the aggregates of its own list -/
def chkA (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ze : ℕ) (v : List W) : Bool :=
  chk T m60 NB k gof ze v (lenW v) (ncuts false v) (ncuts true v) (cutAm v) (uR W.l1 v) (uR W.l2 v)

lemma andB_tt {x y : Bool} (hx : x = true) (hy : y = true) : andB x y = true := by rw [hx, hy]; rfl
lemma orB_inl {x y : Bool} (hx : x = true) : orB x y = true := by rw [hx]; rfl
lemma orB_inr {x y : Bool} (hy : y = true) : orB x y = true := by rw [hy]; cases x <;> rfl

theorem chk_true {NB T G m60 k : ℕ} (hT : T < B64) (hm60 : m60 = 2 ^ pairs.length - 1)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false)
    (gof : ℕ → List W → Bool) {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} {v : List W}
    (hpor : livePor bopL (uopL NB) (encW T G) ls zs s) (hk : zs.length ≤ k) (hrep : Rep pairs v s)
    (hgo : zs ≠ [] → gof ls v = true) : chkA T m60 NB k gof ls v = true := by
  have htr := livePor_to_trace hpor
  unfold chkA chk
  rw [orB_eq, Bool.or_eq_true]
  cases zs with
  | nil =>
    left
    have hs : s = {encW T G} := hpor
    subst hs
    have h1 : v.length = 1 := by rw [← hrep.card, Finset.card_singleton]
    rw [lenW_eq]
    exact andB_tt (Nat.beq_eq.mpr h1) (isGoal_of_rep hT hrep)
  | cons z zs' =>
    right
    have hcard := liveTrace_card htr
    rw [hrep.card] at hcard
    rw [andB_eq, andB_eq, andB_eq, andB_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, lenW_eq]
    refine ⟨Nat.ble_eq.mpr (by omega), ?_, ?_, ?_, hgo (List.cons_ne_nil _ _)⟩
    · by_cases htight : v.length = k + 1
      · have hb : Nat.beq v.length (Nat.succ k) = true := Nat.beq_eq.mpr htight
        rw [hb, hm60]
        exact ncuts0_of_tight hT hpairs htr hrep (by rw [hrep.card]; omega)
      · have hb : Nat.beq v.length (Nat.succ k) = false := beq_false htight
        rw [hb, hm60]
        exact ncuts1_of_live hT hpairs htr hrep
    · exact satOk_true (fun hu1 hu2 => sat_cover hT hm60 hpairs htr hrep hu1 hu2)
    · rw [brec]
      by_cases hk' : v.length = k
      · rw [if_pos (Nat.beq_eq.mpr hk'), hm60]
        exact disjPair_of_live hT hpairs hrep htr hk hk'
      · rw [beq_false hk']; rfl

lemma rep_child {ws : List W} {s rest : Finset ℕ} {z : ℕ} {R r Kp : List W} {nw : W}
    (hrep : Rep pairs ws s) (hperm : (R ++ r).Perm ws) (hs : s = (R.map W.e).toFinset ∪ rest)
    (hzs : z ∉ s) (hnw : WF pairs nw) (hne : nw.e = z) (hK : Kp.Sublist R)
    (hKr : ∀ w ∈ R, w.e ∈ rest ↔ w ∈ Kp) :
    Rep pairs (nw :: (Kp ++ r)) (insert z rest) := by
  have hnd : ((R ++ r).map W.e).Nodup := (hperm.map W.e).nodup_iff.mpr hrep.1
  have hmemws : ∀ w, w ∈ R ++ r → w ∈ ws := fun w hw => hperm.subset hw
  have hsubl : (Kp ++ r).Sublist (R ++ r) := hK.append (List.Sublist.refl r)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, (hsubl.map W.e).nodup hnd⟩
    intro hm
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hm
    apply hzs
    rw [← hne, ← hwe]
    exact (hrep.mem _).mpr ⟨w, hmemws w (hsubl.subset hw), rfl⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hnw
    · exact hrep.2.1 w (hmemws w (hsubl.subset hw))
  · ext u
    simp only [List.mem_toFinset, List.map_cons, List.mem_cons, List.map_append, List.mem_append,
      List.mem_map, Finset.mem_insert]
    constructor
    · rintro (h | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · left; rw [h, hne]
      · right; exact (hKr w (hK.subset hw)).mpr hw
      · right
        have hws : w.e ∈ s := (hrep.mem _).mpr ⟨w, hmemws w (List.mem_append_right _ hw), rfl⟩
        rw [hs, Finset.mem_union] at hws
        rcases hws with h | h
        · exfalso
          rw [List.mem_toFinset] at h
          obtain ⟨w', hw', he⟩ := List.mem_map.mp h
          rw [List.map_append] at hnd
          have hdis := List.disjoint_of_nodup_append hnd
          exact hdis (List.mem_map_of_mem hw') (by rw [he]; exact List.mem_map_of_mem hw)
        · exact h
    · rintro (h | h)
      · left; rw [h, hne]
      · have hs' : u ∈ s := by rw [hs]; exact Finset.mem_union_right _ h
        obtain ⟨w, hw, rfl⟩ := (hrep.mem u).mp hs'
        have hw' := hperm.symm.subset hw
        rcases List.mem_append.mp hw' with hR | hr
        · right; left; exact ⟨w, (hKr w hR).mp h, rfl⟩
        · right; right; exact ⟨w, hr, rfl⟩

/-- the aggregates the kernel keeps for a list -/
def agOf (l : List W) : Ag := ⟨ncuts false l, ncuts true l, cutAm l, uR W.l1 l, uR W.l2 l, lenW l⟩

lemma agOf_nil : agOf [] = ag0 := rfl

lemma lor_assoc3 (a b c : ℕ) : a ||| (b ||| c) = (a ||| b) ||| c := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_lor, Bool.or_assoc]

lemma ncuts_append (dir : Bool) (l1 l2 : List W) :
    ncuts dir (l1 ++ l2) = Nat.lor (ncuts dir l1) (ncuts dir l2) := by
  induction l1 with
  | nil => show ncuts dir l2 = Nat.lor 0 (ncuts dir l2); rw [lor_eq, Nat.zero_or]
  | cons w t ih =>
    show Nat.lor (wsep dir w) (ncuts dir (t ++ l2)) = Nat.lor (Nat.lor (wsep dir w) (ncuts dir t)) (ncuts dir l2)
    rw [ih, lor_eq, lor_eq, lor_eq, lor_eq, lor_assoc3]

lemma cutAm_append (l1 l2 : List W) : cutAm (l1 ++ l2) = Nat.lor (cutAm l1) (cutAm l2) := by
  induction l1 with
  | nil => show cutAm l2 = Nat.lor 0 (cutAm l2); rw [lor_eq, Nat.zero_or]
  | cons w t ih =>
    show Nat.lor w.am (cutAm (t ++ l2)) = Nat.lor (Nat.lor w.am (cutAm t)) (cutAm l2)
    rw [ih, lor_eq, lor_eq, lor_eq, lor_eq, lor_assoc3]

lemma sU_assoc (x y z : ℕ) : sU x (sU y z) = sU (sU x y) z := by
  simp only [sU_eq]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

lemma sU_zero_r (x : ℕ) : sU x 0 = x := by
  rw [sU_eq]; split_ifs with h
  · exact h.symm
  · rfl

lemma uR_append (f : W → ℕ) (l1 l2 : List W) : uR f (l1 ++ l2) = sU (uR f l1) (uR f l2) := by
  induction l1 with
  | nil => show uR f l2 = sU 0 (uR f l2); rw [sU_eq]; simp
  | cons w t ih =>
    show sU (f w) (uR f (t ++ l2)) = sU (sU (f w) (uR f t)) (uR f l2)
    rw [ih, sU_assoc]

lemma lenW_append (l1 l2 : List W) : lenW (l1 ++ l2) = Nat.add (lenW l1) (lenW l2) := by
  rw [lenW_eq, lenW_eq, lenW_eq, List.length_append]; rfl

lemma agOf_append (l1 l2 : List W) : agOf (l1 ++ l2) = agJ (agOf l1) (agOf l2) := by
  unfold agOf agJ
  simp only [ncuts_append, cutAm_append, uR_append, lenW_append]

lemma agOf_single (w : W) : agOf [w] = ⟨w.s0, w.s1, w.am, w.l1, w.l2, Nat.succ 0⟩ := by
  show Ag.mk (Nat.lor w.s0 0) (Nat.lor w.s1 0) (Nat.lor w.am 0) (sU w.l1 0) (sU w.l2 0) (Nat.succ 0) = _
  rw [lor_eq, lor_eq, lor_eq, Nat.or_zero, Nat.or_zero, Nat.or_zero, sU_zero_r, sU_zero_r]

lemma agOf_snoc (l : List W) (w : W) : agOf (l ++ [w]) = agSnoc (agOf l) w := by
  rw [agOf_append, agOf_single]; rfl

/-- the running aggregate the loops carry -/
def agFold (P : Ag) (l : List W) : Ag := l.foldl agSnoc P

lemma agFold_agOf : ∀ (l l0 : List W), agFold (agOf l0) l = agOf (l0 ++ l)
  | [], l0 => by rw [List.append_nil]; rfl
  | w :: t, l0 => by
    show agFold (agSnoc (agOf l0) w) t = _
    rw [← agOf_snoc, agFold_agOf t, List.append_assoc]; rfl

lemma sfOf_mkWS : ∀ l : List W, sfOf (mkWS l) = agOf l
  | [] => rfl
  | w :: t => by
    show agCons w (sfOf (mkWS t)) = agOf (w :: t)
    exact (congrArg (agCons w) (sfOf_mkWS t)).trans rfl

lemma wsOf_mkWS : ∀ l : List W, wsOf (mkWS l) = l
  | [] => rfl
  | w :: t => by
    show w :: wsOf (mkWS t) = w :: t
    rw [wsOf_mkWS t]

lemma mkWS_cons (a : W) (Y : List W) : mkWS (a :: Y) = ⟨a, agOf Y⟩ :: mkWS Y := by
  show (⟨a, sfOf (mkWS Y)⟩ : WS) :: mkWS Y = _
  rw [sfOf_mkWS]

lemma mkWS_append : ∀ (X Y : List W), ∃ L : List WS, wsOf L = X ∧ mkWS (X ++ Y) = L ++ mkWS Y
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: X, Y => by
    obtain ⟨L, hL, hm⟩ := mkWS_append X Y
    refine ⟨⟨x, sfOf (mkWS (X ++ Y))⟩ :: L, ?_, ?_⟩
    · show x :: wsOf L = x :: X
      rw [hL]
    · show (⟨x, sfOf (mkWS (X ++ Y))⟩ : WS) :: mkWS (X ++ Y) = (⟨x, sfOf (mkWS (X ++ Y))⟩ : WS) :: (L ++ mkWS Y)
      rw [← hm]

lemma loopB_of (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W) (pre : List W)
    (P : Ag) :
    ∀ (L : List WS) (B : WS) (post : List WS) (mid : List W) (M : Ag),
      pairAt T m60 NB k gof ls ws a B.w pre (revApp (wsOf L) mid) (wsOf post)
        (agJ P (agJ (agFold M (wsOf L)) B.sf)) = true →
      loopB T m60 NB k gof ls ws a pre P (L ++ B :: post) mid M = true := by
  intro L; induction L with
  | nil =>
    intro B post mid M h
    show orB (pairAt T m60 NB k gof ls ws a B.w pre mid (wsOf post) (agJ P (agJ M B.sf)))
      (loopB T m60 NB k gof ls ws a pre P post (B.w :: mid) (agSnoc M B.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inl h
  | cons x L ih =>
    intro B post mid M h
    show orB (pairAt T m60 NB k gof ls ws a x.w pre mid (wsOf (L ++ B :: post)) (agJ P (agJ M x.sf)))
      (loopB T m60 NB k gof ls ws a pre P (L ++ B :: post) (x.w :: mid) (agSnoc M x.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inr (ih B post (x.w :: mid) (agSnoc M x.w) h)

lemma loopA_of (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) :
    ∀ (L : List WS) (A : WS) (rest : List WS) (pre : List W) (P : Ag),
      loopB T m60 NB k gof ls ws A.w (revApp (wsOf L) pre) (agFold P (wsOf L)) rest [] ag0 = true →
      loopA T m60 NB k gof ls ws (L ++ A :: rest) pre P = true := by
  intro L; induction L with
  | nil =>
    intro A rest pre P h
    show orB (loopB T m60 NB k gof ls ws A.w pre P rest [] ag0)
      (loopA T m60 NB k gof ls ws rest (A.w :: pre) (agSnoc P A.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inl h
  | cons x L ih =>
    intro A rest pre P h
    show orB (loopB T m60 NB k gof ls ws x.w pre P (L ++ A :: rest) [] ag0)
      (loopA T m60 NB k gof ls ws (L ++ A :: rest) (x.w :: pre) (agSnoc P x.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inr (ih A rest (x.w :: pre) (agSnoc P x.w) h)

lemma loopN_of (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) :
    ∀ (L : List WS) (A : WS) (post : List WS) (pre : List W) (P : Ag),
      notAt T m60 NB k gof ls ws A.w (revApp (wsOf L) pre) (wsOf post) (agJ (agFold P (wsOf L)) A.sf) = true →
      loopN T m60 NB k gof ls ws (L ++ A :: post) pre P = true := by
  intro L; induction L with
  | nil =>
    intro A post pre P h
    show orB (notAt T m60 NB k gof ls ws A.w pre (wsOf post) (agJ P A.sf))
      (loopN T m60 NB k gof ls ws post (A.w :: pre) (agSnoc P A.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inl h
  | cons x L ih =>
    intro A post pre P h
    show orB (notAt T m60 NB k gof ls ws x.w pre (wsOf (L ++ A :: post)) (agJ P x.sf))
      (loopN T m60 NB k gof ls ws (L ++ A :: post) (x.w :: pre) (agSnoc P x.w)) = true
    rw [orB_eq, Bool.or_eq_true]; exact Or.inr (ih A post (x.w :: pre) (agSnoc P x.w) h)

lemma memE_false {ws : List W} {s : Finset ℕ} {z : ℕ} (hrep : Rep pairs ws s) (hzs : z ∉ s) :
    memE z ws = false := by
  cases h : memE z ws
  · rfl
  · exact absurd ((hrep.mem z).mpr ((memE_eq z ws).mp h)) hzs

lemma kids4_eq (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (z a b : W) (r : List W) :
    kids4 T m60 NB k gof z a b r (ncuts false r) (ncuts true r) (cutAm r) (uR W.l1 r) (uR W.l2 r)
      (lenW r) =
    orB (chkA T m60 NB k gof z.e (z :: r)) (orB (chkA T m60 NB k gof z.e (z :: a :: r))
      (orB (chkA T m60 NB k gof z.e (z :: b :: r)) (chkA T m60 NB k gof z.e (z :: a :: b :: r)))) := by
  simp only [kids4, kids4b] <;> rfl

lemma kids2_eq (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (z a : W) (r : List W) :
    kids2 T m60 NB k gof z a r (ncuts false r) (ncuts true r) (cutAm r) (uR W.l1 r) (uR W.l2 r)
      (lenW r) =
    andB (andB (sOk z.l1 (uR W.l1 r)) (sOk z.l2 (uR W.l2 r)))
      (orB (chkA T m60 NB k gof z.e (z :: r)) (chkA T m60 NB k gof z.e (z :: a :: r))) := by
  simp only [kids2, kids2b] <;> rfl

lemma newZ2_of {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a b : W} {r : List W}
    {R : Ag} {z : W}
    (hm : memE z.e ws = false) (hp : porOk ls a.e b.e z.e = true) (hR : R = agOf r)
    (hk : kids4 T m60 NB k gof z a b r (ncuts false r) (ncuts true r) (cutAm r) (uR W.l1 r) (uR W.l2 r)
      (lenW r) = true) :
    newZ2 T m60 NB k gof ls ws a b r R z = true := by
  unfold newZ2; rw [hm, hp, hR]; exact hk

lemma newZ1_of {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a : W} {r : List W}
    {R : Ag} {z : W}
    (hm : memE z.e ws = false) (hp : porOk1 ls a.e z.e = true) (hR : R = agOf r)
    (hk : kids2 T m60 NB k gof z a r (ncuts false r) (ncuts true r) (cutAm r) (uR W.l1 r) (uR W.l2 r)
      (lenW r) = true) :
    newZ1 T m60 NB k gof ls ws a r R z = true := by
  unfold newZ1; rw [hm, hp, hR]; exact hk

lemma opOne_of {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a b : W} {r : List W}
    {R : Ag} {isOr : Bool} (h0 : mkB isOr a.tt b.tt ≠ 0) (h1 : mkB isOr a.tt b.tt ≠ FULL)
    (hs1 : sOk a.l1 b.l1 = true) (hs2 : sOk a.l2 b.l2 = true)
    (hn : newZ2 T m60 NB k gof ls ws a b r R (mkZ (mkB isOr a.tt b.tt) (mkB isOr a.lo b.lo)
      (mkB isOr a.hi b.hi) (sU a.l1 b.l1) (sU a.l2 b.l2) (Nat.lor a.am b.am)) = true) :
    opOne T m60 NB k gof ls ws a b r R isOr = true := by
  unfold opOne
  simp only [st_eq, lzb_eq]
  rw [beq_false h0, beq_false h1, hs1, hs2]
  exact hn

lemma mkB_eq (isOr : Bool) (x y : ℕ) : mkB isOr x y = if isOr then x ||| y else x &&& y := by
  cases isOr <;> rfl

lemma lor4 (a b c d : ℕ) : (a ||| b) ||| (c ||| d) = (a ||| c) ||| (b ||| d) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_lor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

lemma child_bin_core {NB T m60 k ls : ℕ} {gof : ℕ → List W → Bool} {ws r : List W} {s rest : Finset ℕ}
    {z : ℕ} {u v : W}
    (hrep : Rep pairs ws s) (hperm : ([u, v] ++ r).Perm ws) (hne : u.e ≠ v.e)
    (hz : z ∈ bopL u.e v.e) (hpor : ls = 0 ∨ ls = u.e ∨ ls = v.e ∨ ls < z)
    (hzs : z ∉ s) (hs : s = {u.e, v.e} ∪ rest)
    (hcont : ∀ v', Rep pairs v' (insert z rest) → chkA T m60 NB k gof z v' = true) :
    ∃ isOr, opOne T m60 NB k gof ls ws u v r (agOf r) isOr = true := by
  have hu := hrep.2.1 u (hperm.subset (by simp))
  have hv := hrep.2.1 v (hperm.subset (by simp))
  obtain ⟨hok, isOr, htt, hlb, hzeq, hz0, hz1⟩ := bopL_cases hz
  rw [hu.lb_e, hv.lb_e] at hok hzeq
  rw [hu.tt_e, hv.tt_e] at hzeq htt
  unfold lok at hok
  rw [sl1_lcode _ hu.hl1, sl1_lcode _ hv.hl1, sl2_lcode _ hu.hl1, sl2_lcode _ hv.hl1, andB_eq,
    Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  have hluni : luni (lcode u.l1 u.l2) (lcode v.l1 v.l2) = lcode (sU u.l1 v.l1) (sU u.l2 v.l2) := by
    unfold luni; rw [sl1_lcode _ hu.hl1, sl1_lcode _ hv.hl1, sl2_lcode _ hu.hl1, sl2_lcode _ hv.hl1]
  rw [hluni, ← mkB_eq] at hzeq
  rw [← mkB_eq] at htt
  have httlt : mkB isOr u.tt v.tt < B64 := by
    rw [mkB_eq]; split
    · exact lor_lt hu.htt hv.htt
    · exact land_lt hv.htt
  have hlo : mkB isOr u.lo v.lo = loOf pairs (mkB isOr u.tt v.tt) := by
    rw [hu.hlo, hv.hlo]; cases isOr
    · exact (loOf_and _ _ _).symm
    · exact (loOf_or _ _ _).symm
  have hhi : mkB isOr u.hi v.hi = hiOf pairs (mkB isOr u.tt v.tt) := by
    rw [hu.hhi, hv.hhi]; cases isOr
    · exact (hiOf_and _ _ _).symm
    · exact (hiOf_or _ _ _).symm
  have ham : Nat.lor u.am v.am = amOf pairs (sU u.l1 v.l1) (sU u.l2 v.l2) := by
    rw [hu.ham, hv.ham]; unfold amOf; rw [antiM_sU hok1, antiM_sU hok2, lor_eq, lor4]
  obtain ⟨nw, hnw_def⟩ : ∃ nw, nw = mkZ (mkB isOr u.tt v.tt) (mkB isOr u.lo v.lo) (mkB isOr u.hi v.hi)
    (sU u.l1 v.l1) (sU u.l2 v.l2) (Nat.lor u.am v.am) := ⟨_, rfl⟩
  have hnw : WF pairs nw := by
    rw [hnw_def]; exact mkZ_WF httlt hlo hhi (sU_lt hu.hl1 hv.hl1) ham
  have hnwe : nw.e = z := by rw [hnw_def, mkZ_e, hzeq]
  refine ⟨isOr, opOne_of (by rw [← htt]; exact hz0) (by rw [← htt]; exact hz1) hok1 hok2 ?_⟩
  rw [← hnw_def]
  refine newZ2_of (by rw [hnwe]; exact memE_false hrep hzs) (porOk_of _ _ _ _ (by rw [hnwe]; exact hpor)) rfl ?_
  rw [kids4_eq, hnwe]
  have huv : u ≠ v := fun h => hne (h ▸ rfl)
  have hs' : s = (([u, v] : List W).map W.e).toFinset ∪ rest := by
    rw [hs]; congr 1; all_goals (ext x; simp)
  simp only [orB_eq, Bool.or_eq_true]
  by_cases ha : u.e ∈ rest <;> by_cases hb : v.e ∈ rest
  · right; right; right
    exact hcont _ (rep_child (Kp := [u, v]) hrep hperm hs' hzs hnw hnwe (List.Sublist.refl _) (by
      intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · simp [ha]
      · simp [hb]))
  · right; left
    exact hcont _ (rep_child (Kp := [u]) hrep hperm hs' hzs hnw hnwe
      (List.Sublist.cons₂ u (List.nil_sublist _)) (by
      intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · simp [ha]
      · simp [hb, Ne.symm huv]))
  · right; right; left
    exact hcont _ (rep_child (Kp := [v]) hrep hperm hs' hzs hnw hnwe
      ((List.Sublist.refl [v]).cons u) (by
      intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · simp [ha, huv]
      · simp [hb]))
  · left
    exact hcont _ (rep_child (Kp := []) hrep hperm hs' hzs hnw hnwe (List.nil_sublist _) (by
      intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · simp [ha]
      · simp [hb]))

lemma pair_of {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws X M P : List W} {u v : W}
    (hws : ws = X ++ u :: (M ++ v :: P))
    (h : ∃ isOr, opOne T m60 NB k gof ls ws u v (X ++ (M ++ P)) (agOf (X ++ (M ++ P))) isOr = true) :
    loopA T m60 NB k gof ls ws (mkWS ws) [] ag0 = true := by
  obtain ⟨L1, hL1, hm1⟩ := mkWS_append X (u :: (M ++ v :: P))
  obtain ⟨L2, hL2, hm2⟩ := mkWS_append M (v :: P)
  have hws' : mkWS ws = L1 ++ (⟨u, agOf (M ++ v :: P)⟩ : WS) :: (L2 ++ (⟨v, agOf P⟩ : WS) :: mkWS P) := by
    rw [hws, hm1, mkWS_cons, hm2, mkWS_cons]
  rw [hws']
  apply loopA_of
  apply loopB_of
  have hr : revApp (revApp (wsOf L1) []) (revApp (revApp (wsOf L2) []) (wsOf (mkWS P))) = X ++ (M ++ P) := by
    rw [hL1, hL2, wsOf_mkWS]; simp [revApp_eq]
  have hR : agJ (agFold ag0 (wsOf L1)) (agJ (agFold ag0 (wsOf L2)) (agOf P)) = agOf (X ++ (M ++ P)) := by
    rw [hL1, hL2, ← agOf_nil, agFold_agOf, agFold_agOf, List.nil_append, List.nil_append, ← agOf_append,
      ← agOf_append]
  obtain ⟨isOr, hop⟩ := h
  show orB (opOne T m60 NB k gof ls ws u v (revApp (revApp (wsOf L1) []) (revApp (revApp (wsOf L2) []) (wsOf (mkWS P))))
      (agJ (agFold ag0 (wsOf L1)) (agJ (agFold ag0 (wsOf L2)) (agOf P))) false)
    (opOne T m60 NB k gof ls ws u v (revApp (revApp (wsOf L1) []) (revApp (revApp (wsOf L2) []) (wsOf (mkWS P))))
      (agJ (agFold ag0 (wsOf L1)) (agJ (agFold ag0 (wsOf L2)) (agOf P))) true) = true
  rw [hr, hR, orB_eq, Bool.or_eq_true]
  cases isOr
  · exact Or.inl hop
  · exact Or.inr hop

lemma loopA_bin {NB T m60 k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {s rest : Finset ℕ} {z a b : ℕ}
    (hrep : Rep pairs ws s) (hab : a ≠ b) (hz : z ∈ bopL a b)
    (hpor : ls = 0 ∨ ls ∈ ({a, b} : Finset ℕ) ∨ ls < z) (hzs : z ∉ s) (hs : s = {a, b} ∪ rest)
    (hcont : ∀ v', Rep pairs v' (insert z rest) → chkA T m60 NB k gof z v' = true) :
    loopA T m60 NB k gof ls ws (mkWS ws) [] ag0 = true := by
  have has : a ∈ s := by rw [hs]; simp
  have hbs : b ∈ s := by rw [hs]; simp
  obtain ⟨x, hx, rfl⟩ := (hrep.mem a).mp has
  obtain ⟨y, hy, rfl⟩ := (hrep.mem _).mp hbs
  have hxy : x ≠ y := fun h => hab (h ▸ rfl)
  have hpor' : ls = 0 ∨ ls = x.e ∨ ls = y.e ∨ ls < z := by
    rcases hpor with h | h | h
    · exact Or.inl h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hx
  have hy' := hy
  rw [hXY] at hy'
  rcases List.mem_append.mp hy' with hyX | hyY
  · obtain ⟨X1, M, hX⟩ := List.append_of_mem hyX
    have hws : ws = X1 ++ y :: (M ++ x :: Y) := by rw [hXY, hX]; simp
    have hperm : ([y, x] ++ (X1 ++ (M ++ Y))).Perm ws := by
      rw [hws]
      have h1 : (X1 ++ y :: (M ++ x :: Y)).Perm (y :: (X1 ++ (M ++ x :: Y))) := List.perm_middle
      have h2 : (X1 ++ (M ++ x :: Y)).Perm (x :: (X1 ++ (M ++ Y))) := by
        have := @List.perm_middle _ x (X1 ++ M) Y
        simpa [List.append_assoc] using this
      exact (h1.trans (h2.cons y)).symm
    refine pair_of hws (child_bin_core hrep hperm (Ne.symm hab) (by rw [bopL_comm]; exact hz) ?_ hzs
      (by rw [hs, Finset.pair_comm]) hcont)
    rcases hpor' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases List.mem_cons.mp hyY with hyx | hyY'
    · exact absurd hyx.symm hxy
    · obtain ⟨M, P, hY⟩ := List.append_of_mem hyY'
      have hws : ws = X ++ x :: (M ++ y :: P) := by rw [hXY, hY]
      have hperm : ([x, y] ++ (X ++ (M ++ P))).Perm ws := by
        rw [hws]
        have h1 : (X ++ x :: (M ++ y :: P)).Perm (x :: (X ++ (M ++ y :: P))) := List.perm_middle
        have h2 : (X ++ (M ++ y :: P)).Perm (y :: (X ++ (M ++ P))) := by
          have := @List.perm_middle _ y (X ++ M) P
          simpa [List.append_assoc] using this
        exact (h1.trans (h2.cons x)).symm
      exact pair_of hws (child_bin_core hrep hperm hab hz hpor' hzs hs hcont)

lemma loopN_not {NB T G m60 k ls : ℕ} {gof : ℕ → List W → Bool} (hm60 : m60 = 2 ^ pairs.length - 1)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64)
    {ws : List W} {s rest : Finset ℕ} {z a : ℕ}
    (hrep : Rep pairs ws s) (hcws : ∀ w ∈ ws, Cons G w) (hz : z ∈ uopL NB a)
    (hpor : ls = 0 ∨ ls ∈ ({a} : Finset ℕ) ∨ ls < z) (hzs : z ∉ s) (hs : s = {a} ∪ rest)
    (hcont : ∀ v', Rep pairs v' (insert z rest) → chkA T m60 NB k gof z v' = true)
    (hcz : ∀ v', Rep pairs v' (insert z rest) → ∀ w ∈ v', Cons G w) :
    loopN T m60 NB k gof ls ws (mkWS ws) [] ag0 = true := by
  have has : a ∈ s := by rw [hs]; simp
  obtain ⟨u, hx, rfl⟩ := (hrep.mem a).mp has
  obtain ⟨X, P, hXP⟩ := List.append_of_mem hx
  have hperm : ([u] ++ (X ++ P)).Perm ws := by rw [hXP, List.singleton_append]; exact List.perm_middle.symm
  have hu := hrep.2.1 u hx
  obtain ⟨htt, _, _, hcase⟩ := uopL_cases hz
  rw [hu.tt_e] at htt hcase
  rw [hu.sl1_e, hu.sl2_e] at hcase
  have httlt : Nat.xor FULL u.tt < B64 := xor_lt FULL_lt hu.htt
  have hpor' : ls = 0 ∨ ls = u.e ∨ ls < z := by
    rcases hpor with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
    · exact Or.inr (Or.inr h)
  have hFp : ∀ pq ∈ pairs, FULL.testBit pq.1 = true := fun pq h => by
    rw [testBit_FULL]; simp [(hpairs pq h).1]
  have hFq : ∀ pq ∈ pairs, FULL.testBit pq.2 = true := fun pq h => by
    rw [testBit_FULL]; simp [(hpairs pq h).2]
  have hlo : Nat.xor m60 u.lo = loOf pairs (Nat.xor FULL u.tt) := by
    rw [hu.hlo]; simp only [xor_eq]; rw [loOf_xor hFp, hm60]
  have hhi : Nat.xor m60 u.hi = hiOf pairs (Nat.xor FULL u.tt) := by
    rw [hu.hhi]; simp only [xor_eq]; rw [hiOf_xor hFq, hm60]
  have hsA : Nat.land u.hi u.s1 = antiM pairs (u.tt + 1) := by
    rw [antiM_succ, land_eq, hu.hs1, hu.hlo, hu.hhi]
  have hl1 : u.tt + 1 < B65 := by have := hu.htt; have := B64_lt_B65; omega
  have hs' : s = (([u] : List W).map W.e).toFinset ∪ rest := by
    rw [hs]; congr 1; all_goals (ext x; simp)
  have hcr : ∀ w ∈ X ++ P, Cons G w := fun w hw =>
    hcws w (hperm.subset (List.mem_append_right _ hw))
  have hu1 := (uR_cases W.l1 (sl1 G) (X ++ P) (fun w hw => (hcr w hw).1)).1
  have hu2 := (uR_cases W.l2 (sl2 G) (X ++ P) (fun w hw => (hcr w hw).2)).1
  -- the kernel word for slot l1' l2'
  have key : ∀ (l1' l2' : ℕ) (nw : W), nw = mkZ (Nat.xor FULL u.tt) (Nat.xor m60 u.lo) (Nat.xor m60 u.hi)
      l1' l2' (Nat.lor u.am (Nat.land u.hi u.s1)) → nw.e = z → l1' < B65 →
      Nat.lor u.am (Nat.land u.hi u.s1) = amOf pairs l1' l2' →
      newZ1 T m60 NB k gof ls ws u (revApp (revApp X []) P) (agOf (X ++ P)) nw = true := by
    intro l1' l2' nw hnw_def hnwe hl1' ham
    have hnw : WF pairs nw := by rw [hnw_def]; exact mkZ_WF httlt hlo hhi hl1' ham
    have hr : revApp (revApp X []) P = X ++ P := by simp [revApp_eq]
    rw [hr]
    refine newZ1_of (by rw [hnwe]; exact memE_false hrep hzs) (porOk1_of _ _ _ (by rw [hnwe]; exact hpor'))
      rfl ?_
    rw [kids2_eq, hnwe]
    have hok : ∀ v', Rep pairs v' (insert z rest) → nw ∈ v' →
        andB (sOk nw.l1 (uR W.l1 (X ++ P))) (sOk nw.l2 (uR W.l2 (X ++ P))) = true := by
      intro v' hr' hmem
      obtain ⟨hc1, hc2⟩ := hcz v' hr' nw hmem
      rw [andB_eq, Bool.and_eq_true, sOk_iff, sOk_iff]
      constructor <;> omega
    by_cases ha : u.e ∈ rest
    · have hr' := rep_child (Kp := [u]) hrep hperm hs' hzs hnw hnwe (List.Sublist.refl _) (by
        intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
        subst hw; simp [ha])
      exact andB_tt (hok _ hr' List.mem_cons_self) (orB_inr (hcont _ hr'))
    · have hr' := rep_child (Kp := []) hrep hperm hs' hzs hnw hnwe (List.nil_sublist _) (by
        intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
        subst hw; simp [ha])
      exact andB_tt (hok _ hr' List.mem_cons_self) (orB_inl (hcont _ hr'))
  obtain ⟨L1, hL1, hm1⟩ := mkWS_append X (u :: P)
  have hws' : mkWS ws = L1 ++ (⟨u, agOf P⟩ : WS) :: mkWS P := by
    rw [hXP, hm1, mkWS_cons]
  rw [hws']
  apply loopN_of
  have hR : agJ (agFold ag0 (wsOf L1)) (agOf P) = agOf (X ++ P) := by
    rw [hL1, ← agOf_nil, agFold_agOf, List.nil_append, ← agOf_append]
  show notAt T m60 NB k gof ls ws u (revApp (wsOf L1) []) (wsOf (mkWS P)) (agJ (agFold ag0 (wsOf L1)) (agOf P)) = true
  rw [hR, wsOf_mkWS, hL1]
  unfold notAt
  simp only [st_eq, lzb_eq]
  rw [orB_eq, Bool.or_eq_true]
  rcases hcase with ⟨h1NB, hl1z, hl2z, hze⟩ | ⟨h2NB, hl2z, hze⟩
  · left
    have hc : andB (Nat.ble 1 NB) (andB (Nat.beq u.l1 0) (Nat.beq u.l2 0)) = true := by
      rw [andB_eq, andB_eq, Nat.ble_eq.mpr h1NB, Nat.beq_eq.mpr hl1z, Nat.beq_eq.mpr hl2z] <;> rfl
    rw [hc]
    refine key (Nat.succ u.tt) 0 _ rfl ?_ hl1 ?_
    · rw [mkZ_e, hze] <;> rfl
    · rw [hu.ham, hl1z, hl2z, hsA]; simp only [amOf, antiM_zero, lor_eq, Nat.or_zero, Nat.zero_or] <;> rfl
  · right
    have hc : andB (Nat.ble 2 NB) (Nat.beq u.l2 0) = true := by
      rw [andB_eq, Nat.ble_eq.mpr h2NB, Nat.beq_eq.mpr hl2z] <;> rfl
    rw [hc]
    refine key u.l1 (Nat.succ u.tt) _ rfl ?_ hu.hl1 ?_
    · rw [mkZ_e, hze] <;> rfl
    · rw [hu.ham, hl2z, hsA]; simp only [amOf, antiM_zero, lor_eq, Nat.or_zero] <;> rfl

theorem chk_complete {NB T G m60 : ℕ} (hT : T < B64) (hm60 : m60 = 2 ^ pairs.length - 1)
    (hpairs : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 ∧ T.testBit pq.1 = true ∧ T.testBit pq.2 = false) :
    ∀ k ls zs s v, livePor bopL (uopL NB) (encW T G) ls zs s → zs.length ≤ k → Rep pairs v s →
      chkA T m60 NB k (go T m60 NB k) ls v = true := by
  have hp2 : ∀ pq ∈ pairs, pq.1 < 64 ∧ pq.2 < 64 := fun pq h => ⟨(hpairs pq h).1, (hpairs pq h).2.1⟩
  intro k
  induction k with
  | zero =>
    intro ls zs s v h hl hrep
    exact chk_true hT hm60 hpairs _ h hl hrep
      (fun hne => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne)
  | succ k ih =>
    intro ls zs s v h hl hrep
    refine chk_true hT hm60 hpairs _ h hl hrep (fun hne => ?_)
    obtain ⟨z, zs', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hcws := rep_cons hT (livePor_to_trace h) hrep
    rcases h with ⟨s', ⟨A, rest, hok, hpor, hzs, hs, hs'⟩, htl⟩
    subst hs'
    have hcont : ∀ v', Rep pairs v' (insert z rest) → chkA T m60 NB k (go T m60 NB k) z v' = true :=
      fun v' hr' => ih z zs' (insert z rest) v' htl (by simp at hl; omega) hr'
    have hcz : ∀ v', Rep pairs v' (insert z rest) → ∀ w ∈ v', Cons G w :=
      fun v' hr' => rep_cons hT (livePor_to_trace htl) hr'
    show goW T m60 NB k (go T m60 NB k) ls v (mkWS v) = true
    unfold goW
    rw [orB_eq, Bool.or_eq_true]
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · left; exact loopA_bin hrep hab hz hpor hzs hs hcont
    · right; exact loopN_not hm60 hp2 hrep hcws hz hpor hzs hs hcont hcz

end NSound


section BridgeL

local instance gateOpDecEqL : DecidableEq GateOp := lineDegreeGateOpDecEq

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (Wr : List (List Bool)) (i : ℕ) : ℕ := enc (Wr.map fun w => w.getD i false)

theorem getD_map_row (Wr : List (List Bool)) (i r : ℕ) :
    (Wr.map fun w => w.getD i false).getD r false = (Wr.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases Wr[r]? <;> simp

theorem beh_testBit (Wr : List (List Bool)) (i r : ℕ) :
    (beh Wr i).testBit r = (Wr.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {Wr : List (List Bool)} {r : ℕ} (h : r < Wr.length) : Wr.getD r [] ∈ Wr := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {Wr : List (List Bool)} {r : ℕ} (h : Wr.length ≤ r) : Wr.getD r [] = [] := by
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

theorem mapstep_row (Wr : List (List Bool)) (g : Gate) (r : ℕ) :
    (Wr.map (fun w => step w g)).getD r [] = if r < Wr.length then step (Wr.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < Wr.length
  · simp [h]
  · simp [h]

theorem beh_old {Wr : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ Wr, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (Wr.map (fun w => step w g)) i = beh Wr i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < Wr.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {Wr : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ Wr, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh Wr i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < Wr.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_hi {Wr : List (List Bool)} (hN : Wr.length = 64) (i r : ℕ) (hr : 64 ≤ r) :
    (beh Wr i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

theorem beh_lt {Wr : List (List Bool)} (hN : Wr.length = 64) (i : ℕ) : beh Wr i < B64 :=
  lt_B64_of_testBit (beh_hi hN i)

lemma land_FULL {x : ℕ} (hx : x < B64) : x &&& FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_FULL]
  by_cases h : r < 64
  · simp [h]
  · simp [h, testBit_of_lt_B64 hx r (by omega)]

lemma lor_FULL {x : ℕ} (hx : x < B64) : x ||| FULL = FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_FULL]
  by_cases h : r < 64
  · simp [h]
  · simp [h, testBit_of_lt_B64 hx r (by omega)]

theorem beh_new {Wr : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ Wr, w.length = L)
    (hN : Wr.length = 64) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 64 → z.testBit r =
        g.op.eval (g.inputs.map fun i => (Wr.getD r []).getD i false)) ∧
      (64 ≤ r → z.testBit r = false)) :
    beh (Wr.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < Wr.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := Wr.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2


def stepAll (gs : List Gate) (Wr : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun Wr g => Wr.map (fun w => step w g)) Wr

theorem stepAll_eq (gs : List Gate) :
    ∀ Wr, stepAll gs Wr = Wr.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro Wr; simp [stepAll]
  | cons g gs ih =>
    intro Wr; show stepAll gs (Wr.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

lemma encW_zero (t : ℕ) : encW t 0 = t := by simp [encW]

lemma sl1_zero : sl1 0 = 0 := Nat.zero_mod _
lemma sl2_zero : sl2 0 = 0 := Nat.zero_div _

lemma subL_zero (d : ℕ) : subL 0 d := ⟨Or.inl sl1_zero, Or.inl sl2_zero⟩

lemma sl1_luni (c d : ℕ) : sl1 (luni c d) = sU (sl1 c) (sl1 d) := by
  unfold luni; rw [sl1_lcode _ (sU_lt (sl1_lt _) (sl1_lt _))]

lemma sl2_luni (c d : ℕ) : sl2 (luni c d) = sU (sl2 c) (sl2 d) := by
  unfold luni; rw [sl2_lcode _ (sU_lt (sl1_lt _) (sl1_lt _))]

lemma sU_slot {x y g : ℕ} (hx : x = 0 ∨ x = g) (hy : y = 0 ∨ y = g) : sU x y = 0 ∨ sU x y = g := by
  rw [sU_eq]; split_ifs <;> omega

lemma sU_sub_l {cx x y g : ℕ} (hc : cx = 0 ∨ cx = x) (hx : x = 0 ∨ x = g) (hy : y = 0 ∨ y = g) :
    cx = 0 ∨ cx = sU x y := by
  rw [sU_eq]; split_ifs <;> omega

lemma sU_sub_r {cy x y g : ℕ} (hc : cy = 0 ∨ cy = y) (hx : x = 0 ∨ x = g) (hy : y = 0 ∨ y = g) :
    cy = 0 ∨ cy = sU x y := by
  rw [sU_eq]; split_ifs <;> omega

lemma sU_sub_b {cx cy x y g : ℕ} (hcx : cx = 0 ∨ cx = x) (hcy : cy = 0 ∨ cy = y)
    (hx : x = 0 ∨ x = g) (hy : y = 0 ∨ y = g) : sU cx cy = 0 ∨ sU cx cy = sU x y := by
  rw [sU_eq, sU_eq]; split_ifs <;> omega

lemma subL_trans {c l d : ℕ} (h1 : subL c l) (h2 : subL l d) : subL c d := by
  unfold subL at *; omega

lemma subL_luni {lx ly cur : ℕ} (hx : subL lx cur) (hy : subL ly cur) : subL (luni lx ly) cur := by
  unfold subL at *; rw [sl1_luni, sl2_luni]; exact ⟨sU_slot hx.1 hy.1, sU_slot hx.2 hy.2⟩

lemma subL_luni_l {c lx ly cur : ℕ} (hc : subL c lx) (hx : subL lx cur) (hy : subL ly cur) :
    subL c (luni lx ly) := by
  unfold subL at *; rw [sl1_luni, sl2_luni]; exact ⟨sU_sub_l hc.1 hx.1 hy.1, sU_sub_l hc.2 hx.2 hy.2⟩

lemma subL_luni_r {c lx ly cur : ℕ} (hc : subL c ly) (hx : subL lx cur) (hy : subL ly cur) :
    subL c (luni lx ly) := by
  unfold subL at *; rw [sl1_luni, sl2_luni]; exact ⟨sU_sub_r hc.1 hx.1 hy.1, sU_sub_r hc.2 hx.2 hy.2⟩

lemma luni_mono {c1 c2 lx ly cur : ℕ} (h1 : subL c1 lx) (h2 : subL c2 ly) (hx : subL lx cur)
    (hy : subL ly cur) : subL (luni c1 c2) (luni lx ly) := by
  unfold subL at *; rw [sl1_luni, sl2_luni, sl1_luni, sl2_luni]
  exact ⟨sU_sub_b h1.1 h2.1 hx.1 hy.1, sU_sub_b h1.2 h2.2 hx.2 hy.2⟩

lemma lok_of_sub {c1 c2 cur : ℕ} (h1 : subL c1 cur) (h2 : subL c2 cur) : lok c1 c2 = true := by
  unfold lok; unfold subL at h1 h2
  rw [andB_eq, Bool.and_eq_true, sOk_iff, sOk_iff]; omega

lemma mem_bopL {x y c1 c2 : ℕ} (hx : x < B64) (hy : y < B64) (hok : lok c1 c2 = true) (isOr : Bool)
    (h0 : (if isOr then x ||| y else x &&& y) ≠ 0) (h1 : (if isOr then x ||| y else x &&& y) ≠ FULL) :
    encW (if isOr then x ||| y else x &&& y) (luni c1 c2) ∈ bopL (encW x c1) (encW y c2) := by
  have hlt : (if isOr then x ||| y else x &&& y) < B64 := by
    split
    · exact lor_lt hx hy
    · exact land_lt hy
  unfold bopL
  rw [lbOf_encW _ hx, lbOf_encW _ hy, if_pos hok, ttOf_encW _ hx, ttOf_encW _ hy, Finset.mem_filter,
    ttOf_encW _ hlt]
  refine ⟨?_, h0, h1⟩
  cases isOr <;> simp

lemma mem_uopL1 {NB x c : ℕ} (hx : x < B64) (hNB : 1 ≤ NB) (h1 : sl1 c = 0) (h2 : sl2 c = 0)
    (h0 : FULL ^^^ x ≠ 0) (hF : FULL ^^^ x ≠ FULL) :
    encW (FULL ^^^ x) (lcode (x + 1) 0) ∈ uopL NB (encW x c) := by
  unfold uopL
  rw [lbOf_encW _ hx, ttOf_encW _ hx, Finset.mem_filter, ttOf_encW _ (xor_lt FULL_lt hx)]
  refine ⟨Finset.mem_union_left _ ?_, h0, hF⟩
  rw [if_pos ⟨hNB, h1, h2⟩]; exact Finset.mem_singleton_self _

lemma mem_uopL2 {NB x c : ℕ} (hx : x < B64) (hNB : 2 ≤ NB) (h2 : sl2 c = 0)
    (h0 : FULL ^^^ x ≠ 0) (hF : FULL ^^^ x ≠ FULL) :
    encW (FULL ^^^ x) (lcode (sl1 c) (x + 1)) ∈ uopL NB (encW x c) := by
  unfold uopL
  rw [lbOf_encW _ hx, ttOf_encW _ hx, Finset.mem_filter, ttOf_encW _ (xor_lt FULL_lt hx)]
  refine ⟨Finset.mem_union_right _ ?_, h0, hF⟩
  rw [if_pos ⟨hNB, h2⟩]; exact Finset.mem_singleton_self _

/-- the slots below the NOT counter may be used; the others are empty -/
def CurOk (m cur : ℕ) : Prop := (m = 0 → sl1 cur = 0) ∧ (m ≤ 1 → sl2 cur = 0)

/-- set slot j (1 or 2) of a label code to v -/
def setSl (j c v : ℕ) : ℕ := if j = 1 then lcode v (sl2 c) else lcode (sl1 c) v

/-- a wire value is a constant or some word with a sublabel of its label is available -/
def WordAt (av : Finset ℕ) (x l : ℕ) : Prop := x = 0 ∨ x = FULL ∨ ∃ c, subL c l ∧ encW x c ∈ av

def InvL (av : Finset ℕ) (Wr : List (List Bool)) (ll : List ℕ) (m cur : ℕ) : Prop :=
  (∀ i, subL (ll.getD i 0) cur) ∧ (∀ i, WordAt av (beh Wr i) (ll.getD i 0)) ∧ CurOk m cur

/-- what a new gate adds: a constant, a word already available, or one bopL/uopL step -/
def NewOkL (NB : ℕ) (av : Finset ℕ) (z lz : ℕ) : Prop :=
  z = 0 ∨ z = FULL ∨ ∃ c, subL c lz ∧ (encW z c ∈ av ∨
    (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ encW z c ∈ bopL a b) ∨ (∃ a ∈ av, encW z c ∈ uopL NB a))

lemma newOkL_of {NB : ℕ} {av : Finset ℕ} {x l l' : ℕ} (h : WordAt av x l) (hs : ∀ c, subL c l → subL c l') :
    NewOkL NB av x l' := by
  rcases h with h | h | ⟨c, hc, hm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨c, hs c hc, Or.inl hm⟩)

lemma newOkL_bin {NB : ℕ} {av : Finset ℕ} {x y lx ly cur : ℕ} (hx : x < B64) (hy : y < B64) (isOr : Bool)
    (h1 : WordAt av x lx) (h2 : WordAt av y ly) (hlx : subL lx cur) (hly : subL ly cur) :
    NewOkL NB av (if isOr then x ||| y else x &&& y) (luni lx ly) := by
  have hL : ∀ c, subL c lx → subL c (luni lx ly) := fun c hc => subL_luni_l hc hlx hly
  have hR : ∀ c, subL c ly → subL c (luni lx ly) := fun c hc => subL_luni_r hc hlx hly
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h1 with h1 | h1 | ⟨c1, hc1, hm1⟩
    · left; rw [h1, Nat.zero_and]
    · rw [h1, Nat.and_comm, land_FULL hy]; exact newOkL_of h2 hR
    · rcases h2 with h2 | h2 | ⟨c2, hc2, hm2⟩
      · left; rw [h2, Nat.and_zero]
      · rw [h2, land_FULL hx]; exact newOkL_of (Or.inr (Or.inr ⟨c1, hc1, hm1⟩)) hL
      · by_cases he : encW x c1 = encW y c2
        · have hxy := (encW_inj hx hy he).1
          rw [hxy, Nat.and_self]
          exact newOkL_of (Or.inr (Or.inr ⟨c2, hc2, hm2⟩)) hR
        · by_cases hz0 : x &&& y = 0
          · exact Or.inl hz0
          · by_cases hz1 : x &&& y = FULL
            · exact Or.inr (Or.inl hz1)
            · refine Or.inr (Or.inr ⟨luni c1 c2, luni_mono hc1 hc2 hlx hly,
                Or.inr (Or.inl ⟨encW x c1, hm1, encW y c2, hm2, he, ?_⟩)⟩)
              have := mem_bopL hx hy (lok_of_sub (subL_trans hc1 hlx) (subL_trans hc2 hly)) false
                (by simpa using hz0) (by simpa using hz1)
              simpa using this
  · simp only [↓reduceIte]
    rcases h1 with h1 | h1 | ⟨c1, hc1, hm1⟩
    · rw [h1, Nat.zero_or]; exact newOkL_of h2 hR
    · right; left; rw [h1, Nat.or_comm, lor_FULL hy]
    · rcases h2 with h2 | h2 | ⟨c2, hc2, hm2⟩
      · rw [h2, Nat.or_zero]; exact newOkL_of (Or.inr (Or.inr ⟨c1, hc1, hm1⟩)) hL
      · right; left; rw [h2, lor_FULL hx]
      · by_cases he : encW x c1 = encW y c2
        · have hxy := (encW_inj hx hy he).1
          rw [hxy, Nat.or_self]
          exact newOkL_of (Or.inr (Or.inr ⟨c2, hc2, hm2⟩)) hR
        · by_cases hz0 : x ||| y = 0
          · exact Or.inl hz0
          · by_cases hz1 : x ||| y = FULL
            · exact Or.inr (Or.inl hz1)
            · refine Or.inr (Or.inr ⟨luni c1 c2, luni_mono hc1 hc2 hlx hly,
                Or.inr (Or.inl ⟨encW x c1, hm1, encW y c2, hm2, he, ?_⟩)⟩)
              have := mem_bopL hx hy (lok_of_sub (subL_trans hc1 hlx) (subL_trans hc2 hly)) true
                (by simpa using hz0) (by simpa using hz1)
              simpa using this

lemma newOkL_not {NB : ℕ} {av : Finset ℕ} {x lx cur m : ℕ} (hx : x < B64) (h : WordAt av x lx)
    (hlx : subL lx cur) (hcur : CurOk m cur) (hm : m + 1 ≤ NB) (hNB : NB ≤ 2) :
    NewOkL NB av (FULL ^^^ x) (setSl (m + 1) lx (x + 1)) := by
  rcases h with h | h | ⟨c, hc, hmem⟩
  · right; left; rw [h, Nat.xor_zero]
  · left; rw [h, Nat.xor_self]
  · by_cases hz0 : FULL ^^^ x = 0
    · exact Or.inl hz0
    · by_cases hz1 : FULL ^^^ x = FULL
      · exact Or.inr (Or.inl hz1)
      · unfold subL at hc hlx
        obtain ⟨hc1, hc2⟩ := hc
        obtain ⟨hl1, hl2⟩ := hlx
        obtain ⟨hk1, hk2⟩ := hcur
        rcases Nat.lt_or_ge m 1 with hm0 | hm1
        · have hm0' : m = 0 := by omega
          have e1 : sl1 cur = 0 := hk1 hm0'
          have e2 : sl2 cur = 0 := hk2 (by omega)
          have hs1 : sl1 c = 0 := by omega
          have hs2 : sl2 c = 0 := by omega
          have hsl2 : sl2 lx = 0 := by omega
          have hset : setSl (m + 1) lx (x + 1) = lcode (x + 1) 0 := by
            rw [hm0']; unfold setSl; simp [hsl2]
          refine Or.inr (Or.inr ⟨lcode (x + 1) 0, ?_, Or.inr (Or.inr ⟨encW x c, hmem, ?_⟩)⟩)
          · rw [hset]; exact subL_refl _
          · exact mem_uopL1 hx (by omega) hs1 hs2 hz0 hz1
        · have hm1' : m = 1 := by omega
          have e2 : sl2 cur = 0 := hk2 (by omega)
          have hs2 : sl2 c = 0 := by omega
          have hset : setSl (m + 1) lx (x + 1) = lcode (sl1 lx) (x + 1) := by
            rw [hm1']; unfold setSl; simp
          refine Or.inr (Or.inr ⟨lcode (sl1 c) (x + 1), ?_, Or.inr (Or.inr ⟨encW x c, hmem, ?_⟩)⟩)
          · rw [hset]
            unfold subL
            rw [sl1_lcode _ (sl1_lt c), sl1_lcode _ (sl1_lt lx), sl2_lcode _ (sl1_lt c),
              sl2_lcode _ (sl1_lt lx)]
            exact ⟨hc1, Or.inr rfl⟩
          · exact mem_uopL2 hx (by omega) hs2 hz0 hz1

lemma setSl_old {c cur m v : ℕ} (hc : subL c cur) (hcur : CurOk m cur) (hm : m ≤ 1) (hv : v < B65) :
    subL c (setSl (m + 1) cur v) := by
  unfold subL at hc ⊢
  obtain ⟨hk1, hk2⟩ := hcur
  rcases Nat.lt_or_ge m 1 with hm0 | hm1
  · have hm0' : m = 0 := by omega
    have e1 := hk1 hm0'
    have hs : setSl (m + 1) cur v = lcode v (sl2 cur) := by rw [hm0']; unfold setSl; simp
    rw [hs, sl1_lcode _ hv, sl2_lcode _ hv]; omega
  · have hm1' : m = 1 := by omega
    have e2 := hk2 (by omega)
    have hs : setSl (m + 1) cur v = lcode (sl1 cur) v := by rw [hm1']; unfold setSl; simp
    rw [hs, sl1_lcode _ (sl1_lt cur), sl2_lcode _ (sl1_lt cur)]; omega

lemma setSl_new {lx cur m v : ℕ} (hlx : subL lx cur) (hv : v < B65) :
    subL (setSl (m + 1) lx v) (setSl (m + 1) cur v) := by
  unfold subL at hlx ⊢
  unfold setSl
  split_ifs
  · rw [sl1_lcode _ hv, sl2_lcode _ hv, sl1_lcode _ hv, sl2_lcode _ hv]; omega
  · rw [sl1_lcode _ (sl1_lt lx), sl2_lcode _ (sl1_lt lx), sl1_lcode _ (sl1_lt cur), sl2_lcode _ (sl1_lt cur)]
    omega

lemma curOk_setSl {m cur v : ℕ} (hcur : CurOk m cur) (hm : m ≤ 1) (hv : v < B65) :
    CurOk (m + 1) (setSl (m + 1) cur v) := by
  refine ⟨fun h => absurd h (Nat.succ_ne_zero m), fun h => ?_⟩
  have hm0 : m = 0 := by omega
  have hs : setSl (m + 1) cur v = lcode v (sl2 cur) := by rw [hm0]; unfold setSl; simp
  rw [hs, sl2_lcode _ hv]; exact hcur.2 (by omega)

lemma curOk_succ {m cur : ℕ} (hcur : CurOk m cur) : CurOk (m + 1) cur :=
  ⟨fun h => absurd h (Nat.succ_ne_zero m), fun h => hcur.2 (by omega)⟩

theorem gate_stepL {NB : ℕ} (hNB : NB ≤ 2) {Wr : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ Wr, w.length = L)
    (hN : Wr.length = 64) {ll : List ℕ} {av : Finset ℕ} {m cur : ℕ} (hinv : InvL av Wr ll m cur)
    (g : Gate) (hg : okGateN g) (hm : m + (if g.op = GateOp.not then 1 else 0) ≤ NB) :
    ∃ lz cur', NewOkL NB av (beh (Wr.map (fun w => step w g)) L) lz ∧ subL lz cur' ∧
      (∀ c, subL c cur → subL c cur') ∧ CurOk (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
  obtain ⟨hsub, hword, hcur⟩ := hinv
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hm ⊢
  have hi := beh_hi hN
  have hb := beh_lt hN
  have hmk : ∀ r, 64 ≤ r → FULL.testBit r = false := fun r hr => by rw [testBit_FULL]; simp; omega
  have hmk' : ∀ r, r < 64 → FULL.testBit r = true := fun r hr => by rw [testBit_FULL]; simp; omega
  have hid : ∀ c, subL c cur → subL c cur := fun c h => h
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · rw [beh_new hl hN _ FULL (fun r => ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩)]
      exact ⟨0, cur, Or.inr (Or.inl rfl), subL_zero _, hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ 0 (fun r => ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩)]
      exact ⟨0, cur, Or.inl rfl, subL_zero _, hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ FULL (fun r => ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩)]
      exact ⟨0, cur, Or.inr (Or.inl rfl), subL_zero _, hid, by simpa using curOk_succ hcur⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · rw [beh_new hl hN _ (beh Wr i) (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩)]
      exact ⟨ll.getD i 0, cur, newOkL_of (hword i) (fun c h => h), hsub i, hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ (beh Wr i) (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩)]
      exact ⟨ll.getD i 0, cur, newOkL_of (hword i) (fun c h => h), hsub i, hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ (FULL ^^^ beh Wr i) (fun r => ⟨fun hr => by
          simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩)]
      simp only [↓reduceIte] at hm ⊢
      have hv : beh Wr i + 1 < B65 := by have := hb i; have := B64_lt_B65; omega
      exact ⟨setSl (m + 1) (ll.getD i 0) (beh Wr i + 1), setSl (m + 1) cur (beh Wr i + 1),
        newOkL_not (hb i) (hword i) (hsub i) hcur hm hNB, setSl_new (hsub i) hv,
        fun c h => setSl_old h hcur (by omega) hv, curOk_setSl hcur (by omega) hv⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · rw [beh_new hl hN _ (beh Wr i &&& beh Wr j) (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr]⟩)]
      exact ⟨luni (ll.getD i 0) (ll.getD j 0), cur,
        newOkL_bin (hb i) (hb j) false (hword i) (hword j) (hsub i) (hsub j),
        subL_luni (hsub i) (hsub j), hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ (beh Wr i ||| beh Wr j) (fun r => ⟨fun _ => by simp [beh_testBit, GateOp.eval],
        fun hr => by simp [hi i r hr, hi j r hr]⟩)]
      exact ⟨luni (ll.getD i 0) (ll.getD j 0), cur,
        newOkL_bin (hb i) (hb j) true (hword i) (hword j) (hsub i) (hsub j),
        subL_luni (hsub i) (hsub j), hid, by simpa using hcur⟩
    · rw [beh_new hl hN _ (FULL ^^^ beh Wr i) (fun r => ⟨fun hr => by
          simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩)]
      simp only [↓reduceIte] at hm ⊢
      have hv : beh Wr i + 1 < B65 := by have := hb i; have := B64_lt_B65; omega
      exact ⟨setSl (m + 1) (ll.getD i 0) (beh Wr i + 1), setSl (m + 1) cur (beh Wr i + 1),
        newOkL_not (hb i) (hword i) (hsub i) hcur hm hNB, setSl_new (hsub i) hv,
        fun c h => setSl_old h hcur (by omega) hv, curOk_setSl hcur (by omega) hv⟩
  | _ :: _ :: _ :: _, h => simp at h

lemma getD_snoc {ll : List ℕ} {L : ℕ} (h : ll.length = L) (x i : ℕ) :
    (ll ++ [x]).getD i 0 = if i = L then x else ll.getD i 0 := by
  subst h
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with hi
  · subst hi; simp
  · rcases Nat.lt_or_gt_of_ne hi with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem to_buildL {T NB : ℕ} (hNB : NB ≤ 2) (hT0 : T ≠ 0) (hT1 : T ≠ FULL) (gs : List Gate)
    (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (Wr : List (List Bool)) (ll : List ℕ) (av : Finset ℕ) (m cur : ℕ),
      (∀ w ∈ Wr, w.length = L) → Wr.length = 64 → ll.length = L → InvL av Wr ll m cur →
      m + (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ NB →
      ∀ o, beh (stepAll gs Wr) o = T →
      ∃ G, build bopL (uopL NB) (encW T G) gs.length av := by
  induction gs with
  | nil =>
    intro L Wr ll av m cur _ _ _ hinv _ o ho
    change beh Wr o = T at ho
    rcases hinv.2.1 o with h0 | h1 | ⟨c, _, hm⟩
    · exact absurd (ho ▸ h0) hT0
    · exact absurd (ho ▸ h1) hT1
    · exact ⟨c, by rw [← ho]; exact hm⟩
  | cons g gs ih =>
    intro L Wr ll av m cur hl hN hll hinv hcnt o ho
    have hg' : ∀ g ∈ gs, okGateN g := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have hcnt' : m + (if g.op = GateOp.not then 1 else 0) +
        (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ NB := by
      by_cases hop : g.op = GateOp.not
      · rw [if_pos hop]
        rw [List.filter_cons_of_pos (by simpa using hop), List.length_cons] at hcnt; omega
      · rw [if_neg hop]
        rw [List.filter_cons_of_neg (by simpa using hop)] at hcnt; omega
    obtain ⟨lz, cur', hnew, hlz, hold, hcur'⟩ := gate_stepL hNB hl hN hinv g (hg g (by simp)) (by omega)
    have hl' : ∀ w ∈ Wr.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (Wr.map (fun w => step w g)).length = 64 := by simp [hN]
    have hll' : (ll ++ [lz]).length = L + 1 := by simp [hll]
    have ho' : beh (stepAll gs (Wr.map (fun w => step w g))) o = T := ho
    rw [List.length_cons]
    have hsub' : ∀ i, subL ((ll ++ [lz]).getD i 0) cur' := by
      intro i; rw [getD_snoc hll]; split_ifs
      · exact hlz
      · exact hold _ (hinv.1 i)
    have hold' : ∀ (av' : Finset ℕ), av ⊆ av' → ∀ i, i ≠ L →
        WordAt av' (beh (Wr.map (fun w => step w g)) i) ((ll ++ [lz]).getD i 0) := by
      intro av' hav i hi
      rw [beh_old hl g hi, getD_snoc hll, if_neg hi]
      rcases hinv.2.1 i with h0 | h1 | ⟨c, hc, hm⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨c, hc, hav hm⟩)
    have hcnt'' : (m + (if g.op = GateOp.not then 1 else 0)) +
        (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ NB := hcnt'
    have hlzL : (ll ++ [lz]).getD L 0 = lz := by rw [getD_snoc hll, if_pos rfl]
    rcases hnew with h0 | h1 | ⟨c, hc, hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩⟩
    · have hinv' : InvL av (Wr.map (fun w => step w g)) (ll ++ [lz]) (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
        refine ⟨hsub', fun i => ?_, hcur'⟩
        by_cases hi : i = L
        · subst hi; exact Or.inl h0
        · exact hold' av (subset_refl _) i hi
      obtain ⟨G, hb⟩ := ih hg' (L + 1) _ _ av _ cur' hl' hN' hll' hinv' hcnt'' o ho'
      exact ⟨G, Or.inl hb⟩
    · have hinv' : InvL av (Wr.map (fun w => step w g)) (ll ++ [lz]) (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
        refine ⟨hsub', fun i => ?_, hcur'⟩
        by_cases hi : i = L
        · subst hi; exact Or.inr (Or.inl h1)
        · exact hold' av (subset_refl _) i hi
      obtain ⟨G, hb⟩ := ih hg' (L + 1) _ _ av _ cur' hl' hN' hll' hinv' hcnt'' o ho'
      exact ⟨G, Or.inl hb⟩
    · have hinv' : InvL av (Wr.map (fun w => step w g)) (ll ++ [lz]) (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
        refine ⟨hsub', fun i => ?_, hcur'⟩
        by_cases hi : i = L
        · subst hi; rw [hlzL]; exact Or.inr (Or.inr ⟨c, hc, hin⟩)
        · exact hold' av (subset_refl _) i hi
      obtain ⟨G, hb⟩ := ih hg' (L + 1) _ _ av _ cur' hl' hN' hll' hinv' hcnt'' o ho'
      exact ⟨G, Or.inl hb⟩
    · have hinv' : InvL (insert (encW (beh (Wr.map (fun w => step w g)) L) c) av)
          (Wr.map (fun w => step w g)) (ll ++ [lz]) (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
        refine ⟨hsub', fun i => ?_, hcur'⟩
        by_cases hi : i = L
        · subst hi; rw [hlzL]; exact Or.inr (Or.inr ⟨c, hc, Finset.mem_insert_self _ _⟩)
        · exact hold' _ (Finset.subset_insert _ _) i hi
      obtain ⟨G, hbd⟩ := ih hg' (L + 1) _ _ _ _ cur' hl' hN' hll' hinv' hcnt'' o ho'
      exact ⟨G, Or.inr (Or.inl ⟨a, ha, b, hb, hab, _, hz, hbd⟩)⟩
    · have hinv' : InvL (insert (encW (beh (Wr.map (fun w => step w g)) L) c) av)
          (Wr.map (fun w => step w g)) (ll ++ [lz]) (m + (if g.op = GateOp.not then 1 else 0)) cur' := by
        refine ⟨hsub', fun i => ?_, hcur'⟩
        by_cases hi : i = L
        · subst hi; rw [hlzL]; exact Or.inr (Or.inr ⟨c, hc, Finset.mem_insert_self _ _⟩)
        · exact hold' _ (Finset.subset_insert _ _) i hi
      obtain ⟨G, hbd⟩ := ih hg' (L + 1) _ _ _ _ cur' hl' hN' hll' hinv' hcnt'' o ho'
      exact ⟨G, Or.inr (Or.inr ⟨a, ha, _, hz, hbd⟩)⟩

end BridgeL

section FinalL

local instance gateOpDecEqF : DecidableEq GateOp := lineDegreeGateOpDecEq

def rowOf (r : ℕ) : List Bool := List.ofFn (fun j : Fin 6 => r.testBit j)

def X64 : List (List Bool) := (List.range 64).map rowOf

lemma hX_len : X64.length = 64 := by simp [X64]

lemma hX_wlen : ∀ w ∈ X64, w.length = 6 := by
  intro w hw; simp only [X64, List.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp [rowOf]

lemma X64_getD {r : ℕ} (hr : r < 64) : X64.getD r [] = rowOf r := by
  simp [X64, List.getD_eq_getElem?_getD, hr]

lemma hX_beh : (List.range 6).all (fun i => Nat.beq (beh X64 i) (VARS.getD i 0)) = true := by
  decide +kernel

lemma tableIndex_row : ∀ r < 64, tableIndex (fun j : Fin 6 => r.testBit j) = r := by
  decide +kernel

def av0 : Finset ℕ := VARS.toFinset

lemma VARS_lt : ∀ v ∈ VARS, v < B64 := by decide +kernel
lemma VARS_nodup : VARS.Nodup := by decide +kernel

lemma invL0 : InvL av0 X64 (List.replicate 6 0) 0 0 := by
  refine ⟨fun i => ?_, fun i => ?_, ⟨fun _ => sl1_zero, fun _ => sl2_zero⟩⟩
  · have : (List.replicate 6 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    rw [this]; exact subL_zero 0
  · have hz : (List.replicate 6 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    rw [hz]
    by_cases hi : i < 6
    · have h := List.all_eq_true.mp hX_beh i (List.mem_range.mpr hi)
      have hbi : beh X64 i = VARS.getD i 0 := Nat.beq_eq.mp h
      refine Or.inr (Or.inr ⟨0, subL_zero 0, ?_⟩)
      rw [encW_zero, hbi]
      simp only [av0, List.mem_toFinset]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [VARS]; omega), Option.getD_some]
      exact List.getElem_mem _
    · exact Or.inl (beh_beyond hX_wlen (by omega))

theorem build_of_circuitL {T NB : ℕ} (hNB : NB ≤ 2) (hT : T < B64) (hT0 : T ≠ 0) (hT1 : T ≠ FULL)
    (C : Circuit) (hfan : FanInTwo C) (hnot : PEqualNP.NotBracket.notCount C ≤ NB)
    (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => T.testBit (tableIndex x)) x) :
    ∃ G, build bopL (uopL NB) (encW T G) C.size av0 := by
  have hg : ∀ g ∈ C.gates, okGateN g := fun g h => hfan g h
  have ho : beh (stepAll C.gates X64) C.output = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 64
    · rw [beh_testBit, stepAll_eq]
      have hl : r < (X64.map (fun w => C.gates.foldl step w)).length := by simp [hX_len, hr]
      have hrow : (X64.map (fun w => C.gates.foldl step w)).getD r [] = C.gates.foldl step (rowOf r) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_map]
        congr 1
        have := X64_getD hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hX_len]; exact hr), Option.getD_some] at this
        exact this
      rw [hrow]
      have he := heval (fun j : Fin 6 => r.testBit j)
      simp only at he
      rw [tableIndex_row r hr] at he
      rw [← he]
      rfl
    · rw [beh_hi (by simp [stepAll_eq, hX_len]) _ r (by omega), testBit_of_lt_B64 hT r (by omega)]
  have hcnt : 0 + (C.gates.filter fun g => decide (g.op = GateOp.not)).length ≤ NB := by
    rw [Nat.zero_add]; exact hnot
  exact to_buildL hNB hT0 hT1 C.gates hg 6 X64 (List.replicate 6 0) av0 0 0 hX_wlen hX_len (by simp) invL0
    hcnt C.output ho

lemma andB_false_r (x : Bool) : andB x false = false := by cases x <;> rfl

theorem rootRun_falseF {T m60 NB K : ℕ} {ws : List W} (hlen : Nat.beq (lenW ws) 1 = false)
    (hgo : go T m60 NB K 0 ws = false) : rootRun T m60 NB K ws = false := by
  unfold rootRun; rw [aggR_eq]
  show orB (andB (Nat.beq (lenW ws) 1) (isGoal T ws)) (andB _ (andB _ (andB _ (andB _ (go T m60 NB K 0 ws))))) = false
  rw [hlen, hgo, andB_false_r, andB_false_r, andB_false_r, andB_false_r]; rfl

theorem go_succF {T m60 NB k ls : ℕ} {ws : List W}
    (h1 : loopA T m60 NB k (go T m60 NB k) ls ws (mkWS ws) [] ag0 = false)
    (h2 : loopN T m60 NB k (go T m60 NB k) ls ws (mkWS ws) [] ag0 = false) :
    go T m60 NB (k + 1) ls ws = false := by
  show orB (loopA T m60 NB k (go T m60 NB k) ls ws (mkWS ws) [] ag0)
    (loopN T m60 NB k (go T m60 NB k) ls ws (mkWS ws) [] ag0) = false
  rw [h1, h2]; rfl

lemma loopA_wsF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a : W} {t pre : List W} {P : Ag}
    (h1 : loopB T m60 NB k gof ls ws a pre P (mkWS t) [] ag0 = false)
    (h2 : loopA T m60 NB k gof ls ws (mkWS t) (a :: pre) (agSnoc P a) = false) :
    loopA T m60 NB k gof ls ws (mkWS (a :: t)) pre P = false := by
  show orB (loopB T m60 NB k gof ls ws a pre P (mkWS t) [] ag0)
    (loopA T m60 NB k gof ls ws (mkWS t) (a :: pre) (agSnoc P a)) = false
  rw [h1, h2]; rfl

lemma loopA_ws_nilF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws pre : List W} {P : Ag} :
    loopA T m60 NB k gof ls ws (mkWS []) pre P = false := rfl

lemma loopB_wsF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a b : W}
    {pre post mid : List W} {P M : Ag}
    (h1 : opOne T m60 NB k gof ls ws a b (revApp pre (revApp mid (wsOf (mkWS post))))
      (agJ P (agJ M (sfOf (mkWS post)))) false = false)
    (h2 : opOne T m60 NB k gof ls ws a b (revApp pre (revApp mid (wsOf (mkWS post))))
      (agJ P (agJ M (sfOf (mkWS post)))) true = false)
    (h3 : loopB T m60 NB k gof ls ws a pre P (mkWS post) (b :: mid) (agSnoc M b) = false) :
    loopB T m60 NB k gof ls ws a pre P (mkWS (b :: post)) mid M = false := by
  show orB (orB (opOne T m60 NB k gof ls ws a b (revApp pre (revApp mid (wsOf (mkWS post))))
      (agJ P (agJ M (sfOf (mkWS post)))) false) (opOne T m60 NB k gof ls ws a b
      (revApp pre (revApp mid (wsOf (mkWS post)))) (agJ P (agJ M (sfOf (mkWS post)))) true))
    (loopB T m60 NB k gof ls ws a pre P (mkWS post) (b :: mid) (agSnoc M b)) = false
  rw [h1, h2, h3]; rfl

lemma loopB_ws_nilF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a : W}
    {pre mid : List W} {P M : Ag} :
    loopB T m60 NB k gof ls ws a pre P (mkWS []) mid M = false := rfl

lemma loopN_wsF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a : W} {t pre : List W} {P : Ag}
    (h1 : notAt T m60 NB k gof ls ws a pre (wsOf (mkWS t)) (agJ P (sfOf (mkWS t))) = false)
    (h2 : loopN T m60 NB k gof ls ws (mkWS t) (a :: pre) (agSnoc P a) = false) :
    loopN T m60 NB k gof ls ws (mkWS (a :: t)) pre P = false := by
  show orB (notAt T m60 NB k gof ls ws a pre (wsOf (mkWS t)) (agJ P (sfOf (mkWS t))))
    (loopN T m60 NB k gof ls ws (mkWS t) (a :: pre) (agSnoc P a)) = false
  rw [h1, h2]; rfl

lemma loopN_ws_nilF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws pre : List W} {P : Ag} :
    loopN T m60 NB k gof ls ws (mkWS []) pre P = false := rfl

theorem refute_of_rootsL {T NB K : ℕ} (hNB : NB ≤ 2) (hT : T < B64) (hT0 : T ≠ 0) (hT1 : T ≠ FULL)
    (hrest : (VARS.map (mkV (mkPairs T))).sublists.all
      (fun l => orB (Nat.beq (lenW l) 6) (!rootRun T (2 ^ (mkPairs T).length - 1) NB K l)) = true)
    (hfull : rootRun T (2 ^ (mkPairs T).length - 1) NB K (VARS.map (mkV (mkPairs T))) = false) :
    ¬ (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 6 C ∧ C.size = K ∧
      PEqualNP.NotBracket.notCount C ≤ NB ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => T.testBit (tableIndex x)) x) := by
  rintro ⟨C, hfan, _, hsize, hnot, heval⟩
  obtain ⟨G, hb⟩ := build_of_circuitL hNB hT hT0 hT1 C hfan hnot heval
  rw [hsize] at hb
  obtain ⟨zs, hzs, s, hs, hpor⟩ := exists_min_por hb
  have hvp := valid_mkPairs T
  have hmkV : ∀ v, v < B64 → mkV (mkPairs T) v = mkZ v (loOf (mkPairs T) v) (hiOf (mkPairs T) v) 0 0 0 := by
    intro v _; simp only [mkV, lzb_eq]
  have lcode00 : lcode 0 0 = 0 := by simp [lcode]
  set inp := VARS.map (mkV (mkPairs T)) with hinp_def
  have hinp_e : inp.map W.e = VARS := by
    simp only [inp, List.map_map]
    conv_rhs => rw [← List.map_id VARS]
    apply List.map_congr_left; intro v hv
    simp only [Function.comp_apply, id]
    rw [hmkV v (VARS_lt v hv), mkZ_e, lcode00, encW_zero]
  have hinp_wf : ∀ w ∈ inp, WF (mkPairs T) w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    rw [hmkV v (VARS_lt v hv)]
    exact mkZ_WF (VARS_lt v hv) rfl rfl (by decide) (by simp [amOf, antiM_zero])
  let l := inp.filter (fun w => decide (w.e ∈ s))
  have hl_sub : l ∈ inp.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrep : Rep (mkPairs T) l s := by
    refine ⟨?_, fun w hw => hinp_wf w (List.mem_of_mem_filter hw), ?_⟩
    · have : (inp.map W.e).Nodup := by rw [hinp_e]; exact VARS_nodup
      exact (List.filter_sublist.map W.e).nodup this
    · ext z
      simp only [List.mem_toFinset, List.mem_map, l, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
      · intro hz
        have hz0 : z ∈ av0 := hs hz
        simp only [av0, List.mem_toFinset] at hz0
        rw [← hinp_e] at hz0
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz0
        exact ⟨w, ⟨hw, hz⟩, rfl⟩
  have hok := chk_complete (NB := NB) (T := T) (G := G) (m60 := 2 ^ (mkPairs T).length - 1)
    hT rfl hvp K 0 zs s l hpor hzs hrep
  have hroot : rootRun T (2 ^ (mkPairs T).length - 1) NB K l = true := by
    unfold rootRun; rw [aggR_eq]; exact hok
  have hall : orB (Nat.beq (lenW l) 6) (!rootRun T (2 ^ (mkPairs T).length - 1) NB K l) = true :=
    List.all_eq_true.mp hrest l hl_sub
  by_cases hlen : lenW l = 6
  · have hsub : l.Sublist inp := List.mem_sublists.mp hl_sub
    have hleq : l.length = inp.length := by
      rw [← lenW_eq, hlen]; simp [inp, VARS]
    have heq := hsub.eq_of_length hleq
    rw [heq] at hroot
    exact Bool.false_ne_true (hfull.symm.trans hroot)
  · have hb6 : Nat.beq (lenW l) 6 = false := by
      cases h : Nat.beq (lenW l) 6
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hlen
    rw [hb6, hroot] at hall
    exact Bool.false_ne_true hall

/-- the new word of a binary step -/
def opZ (isOr : Bool) (a b : W) : W :=
  mkZ (mkB isOr a.tt b.tt) (mkB isOr a.lo b.lo) (mkB isOr a.hi b.hi) (sU a.l1 b.l1) (sU a.l2 b.l2) (Nat.lor a.am b.am)

/-- the checks a binary step passes before its children are tried -/
def opG (ls : ℕ) (ws : List W) (a b : W) (isOr : Bool) : Bool :=
  andB (andB (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (mkB isOr a.tt b.tt) 0))
      (andB (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (mkB isOr a.tt b.tt) FULL))
        (andB (sOk a.l1 b.l1) (sOk a.l2 b.l2))))
    (andB (porOk ls a.e b.e (opZ isOr a b).e)
      (Bool.rec (motive := fun _ => Bool) true false (memE (opZ isOr a b).e ws)))

def kidB1 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W) (r : List W) (R : Ag)
    (isOr : Bool) : Bool :=
  andB (opG ls ws a b isOr)
    (chk T m60 NB k gof (opZ isOr a b).e (opZ isOr a b :: r) (Nat.succ R.n)
      (Nat.lor (opZ isOr a b).s0 R.c0) (Nat.lor (opZ isOr a b).s1 R.c1) (Nat.lor (opZ isOr a b).am R.am)
      (sU (opZ isOr a b).l1 R.u1) (sU (opZ isOr a b).l2 R.u2))

def kidB2 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W) (r : List W) (R : Ag)
    (isOr : Bool) : Bool :=
  andB (opG ls ws a b isOr)
    (chk T m60 NB k gof (opZ isOr a b).e (opZ isOr a b :: a :: r) (Nat.succ (Nat.succ R.n))
      (Nat.lor (opZ isOr a b).s0 (Nat.lor a.s0 R.c0)) (Nat.lor (opZ isOr a b).s1 (Nat.lor a.s1 R.c1))
      (Nat.lor (opZ isOr a b).am (Nat.lor a.am R.am))
      (sU (opZ isOr a b).l1 (sU a.l1 R.u1)) (sU (opZ isOr a b).l2 (sU a.l2 R.u2)))

def kidB3 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W) (r : List W) (R : Ag)
    (isOr : Bool) : Bool :=
  andB (opG ls ws a b isOr)
    (chk T m60 NB k gof (opZ isOr a b).e (opZ isOr a b :: b :: r) (Nat.succ (Nat.succ R.n))
      (Nat.lor (opZ isOr a b).s0 (Nat.lor b.s0 R.c0)) (Nat.lor (opZ isOr a b).s1 (Nat.lor b.s1 R.c1))
      (Nat.lor (opZ isOr a b).am (Nat.lor b.am R.am))
      (sU (opZ isOr a b).l1 (sU b.l1 R.u1)) (sU (opZ isOr a b).l2 (sU b.l2 R.u2)))

def kidB4 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a b : W) (r : List W) (R : Ag)
    (isOr : Bool) : Bool :=
  andB (opG ls ws a b isOr)
    (chk T m60 NB k gof (opZ isOr a b).e (opZ isOr a b :: a :: b :: r) (Nat.succ (Nat.succ (Nat.succ R.n)))
      (Nat.lor (opZ isOr a b).s0 (Nat.lor a.s0 (Nat.lor b.s0 R.c0)))
      (Nat.lor (opZ isOr a b).s1 (Nat.lor a.s1 (Nat.lor b.s1 R.c1)))
      (Nat.lor (opZ isOr a b).am (Nat.lor a.am (Nat.lor b.am R.am)))
      (sU (opZ isOr a b).l1 (sU a.l1 (sU b.l1 R.u1))) (sU (opZ isOr a b).l2 (sU a.l2 (sU b.l2 R.u2))))

lemma guard4F {G1 G2 c1 c2 c3 c4 : Bool} (h1 : andB (andB G1 G2) c1 = false)
    (h2 : andB (andB G1 G2) c2 = false) (h3 : andB (andB G1 G2) c3 = false)
    (h4 : andB (andB G1 G2) c4 = false) :
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (orB c1 (orB c2 (orB c3 c4))) G2) G1 = false := by
  revert h1 h2 h3 h4
  cases G1 <;> cases G2 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

lemma opOne_kidsF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a b : W} {r : List W}
    {R : Ag} {isOr : Bool}
    (h1 : kidB1 T m60 NB k gof ls ws a b r R isOr = false) (h2 : kidB2 T m60 NB k gof ls ws a b r R isOr = false)
    (h3 : kidB3 T m60 NB k gof ls ws a b r R isOr = false) (h4 : kidB4 T m60 NB k gof ls ws a b r R isOr = false) :
    opOne T m60 NB k gof ls ws a b r R isOr = false := by
  unfold opOne newZ2 kids4 kids4b
  simp only [st_eq, lzb_eq]
  exact guard4F h1 h2 h3 h4

/-- the two new words of a NOT step (slot 1, slot 2) -/
def notZ1 (m60 : ℕ) (a : W) : W :=
  mkZ (Nat.xor FULL a.tt) (Nat.xor m60 a.lo) (Nat.xor m60 a.hi) (Nat.succ a.tt) 0 (Nat.lor a.am (Nat.land a.hi a.s1))

def notZ2 (m60 : ℕ) (a : W) : W :=
  mkZ (Nat.xor FULL a.tt) (Nat.xor m60 a.lo) (Nat.xor m60 a.hi) a.l1 (Nat.succ a.tt) (Nat.lor a.am (Nat.land a.hi a.s1))

/-- the checks a NOT step into word z passes before its children are tried -/
def notG (NB ls : ℕ) (ws : List W) (a z : W) (c : Bool) (R : Ag) : Bool :=
  andB c (andB (andB (porOk1 ls a.e z.e) (Bool.rec (motive := fun _ => Bool) true false (memE z.e ws)))
    (andB (sOk z.l1 R.u1) (sOk z.l2 R.u2)))

def notC1 (NB : ℕ) (a : W) : Bool := andB (Nat.ble 1 NB) (andB (Nat.beq a.l1 0) (Nat.beq a.l2 0))
def notC2 (NB : ℕ) (a : W) : Bool := andB (Nat.ble 2 NB) (Nat.beq a.l2 0)

def kidN1 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W) (r : List W) (R : Ag)
    (z : W) (c : Bool) : Bool :=
  andB (notG NB ls ws a z c R)
    (chk T m60 NB k gof z.e (z :: r) (Nat.succ R.n) (Nat.lor z.s0 R.c0) (Nat.lor z.s1 R.c1) (Nat.lor z.am R.am)
      (sU z.l1 R.u1) (sU z.l2 R.u2))

def kidN2 (T m60 NB k : ℕ) (gof : ℕ → List W → Bool) (ls : ℕ) (ws : List W) (a : W) (r : List W) (R : Ag)
    (z : W) (c : Bool) : Bool :=
  andB (notG NB ls ws a z c R)
    (chk T m60 NB k gof z.e (z :: a :: r) (Nat.succ (Nat.succ R.n)) (Nat.lor z.s0 (Nat.lor a.s0 R.c0))
      (Nat.lor z.s1 (Nat.lor a.s1 R.c1)) (Nat.lor z.am (Nat.lor a.am R.am))
      (sU z.l1 (sU a.l1 R.u1)) (sU z.l2 (sU a.l2 R.u2)))

lemma guard2F {C H S d1 d2 : Bool} (h1 : andB (andB C (andB H S)) d1 = false)
    (h2 : andB (andB C (andB H S)) d2 = false) :
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (andB S (orB d1 d2)) H) C = false := by
  revert h1 h2
  cases C <;> cases H <;> cases S <;> cases d1 <;> cases d2 <;> decide

lemma guardN4F {C1 H1 S1 d1 d2 C2 H2 S2 d3 d4 : Bool} (h1 : andB (andB C1 (andB H1 S1)) d1 = false)
    (h2 : andB (andB C1 (andB H1 S1)) d2 = false) (h3 : andB (andB C2 (andB H2 S2)) d3 = false)
    (h4 : andB (andB C2 (andB H2 S2)) d4 = false) :
    orB (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (andB S1 (orB d1 d2)) H1) C1)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (andB S2 (orB d3 d4)) H2) C2) = false := by
  rw [guard2F h1 h2, guard2F h3 h4]; rfl

lemma notAt_kidsF {T m60 NB k ls : ℕ} {gof : ℕ → List W → Bool} {ws : List W} {a : W} {pre post : List W}
    {R : Ag}
    (h1 : kidN1 T m60 NB k gof ls ws a (revApp pre post) R (notZ1 m60 a) (notC1 NB a) = false)
    (h2 : kidN2 T m60 NB k gof ls ws a (revApp pre post) R (notZ1 m60 a) (notC1 NB a) = false)
    (h3 : kidN1 T m60 NB k gof ls ws a (revApp pre post) R (notZ2 m60 a) (notC2 NB a) = false)
    (h4 : kidN2 T m60 NB k gof ls ws a (revApp pre post) R (notZ2 m60 a) (notC2 NB a) = false) :
    notAt T m60 NB k gof ls ws a pre post R = false := by
  unfold notAt newZ1 kids2 kids2b
  simp only [st_eq, lzb_eq]
  exact guardN4F h1 h2 h3 h4

end FinalL


section Chunks

def M60 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137215
theorem m60_eq : (2 ^ (mkPairs 18408358065174651040).length - 1) = M60 := by decide +kernel
def LO0 : ℕ := 179769313444375785814462265863485611229889718115776549548420631039577310219317002994412623269274740662081739236432705187810001836059535946466111071710531010586138805679475902899325026076115314159728555304513023650469668343554312735712077933542337026461182116999945773128598494883901330663840949070650226507775
def HI0 : ℕ := 142256595874232470099221897631882762710088953197392942153733785088063506398220837420228678899355994460747152355286641906283094932387641107570901456709143270081098507460499017693283756952934410350994850538205373585936809441856007612417174856119033972806279524632682221202030512292538453646610557914841684935306
theorem lo_0 : loOf (mkPairs 18408358065174651040) 12297829382473034410 = LO0 := by decide +kernel
theorem hi_0 : hiOf (mkPairs 18408358065174651040) 12297829382473034410 = HI0 := by decide +kernel
def I0 : W := mkZ 12297829382473034410 LO0 HI0 0 0 0
def LO1 : ℕ := 179769313486231590763185205067502474281972610037491134208877555181135709923949037735689914550426783216157874676173359268785328936982121500876797751161482567295632547075994785445731088127979294026849215619918005417592245923425726781589468621749254521700639339748341713306240404870718871714609513955233879818240
def HI1 : ℕ := 166317457015875475780270307731305331229945758089048745743330701347292618253172499548083362354180063833000741896546373019776837764147560739841378501558638709489241743554888046212089081614833915022833742419711639732979433119394978674131505020862039994849612150438291439076814283474348245053137327463366080858924
theorem lo_1 : loOf (mkPairs 18408358065174651040) 14757395258967641292 = LO1 := by decide +kernel
theorem hi_1 : hiOf (mkPairs 18408358065174651040) 14757395258967641292 = HI1 := by decide +kernel
def I1 : W := mkZ 14757395258967641292 LO1 HI1 0 0 0
def LO2 : ℕ := 179769313486231590772930519078902473361269403363094992027077741372816159198983668324764656509214724291581882884336682754831741418136293127408182470776306945623892510259179016066886003364337741992169719020122007810426080208434867230622350457658868243905839406249021375555762584178616262109766956965029715378175
def HI2 : ℕ := 124209065481308985728787279962289543915235934513325847319447002532395368456893991004304096382570510140176594071881638016896691375304885121410635815974674264273468704871707520102296816902131784818673889658707873831243674740621390358659748295784020931927219306606914511159938240360173908870411008152219636804656
theorem lo_2 : loOf (mkPairs 18408358065174651040) 17361641481138401520 = LO2 := by decide +kernel
theorem hi_2 : hiOf (mkPairs 18408358065174651040) 17361641481138401520 = HI2 := by decide +kernel
def I2 : W := mkZ 17361641481138401520 LO2 HI2 0 0 0
def LO3 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805499410614616176613472387041631651377316136471641673072203277817785222852791321794586150107842378324671668066258139979423103489425470762425587596812940502412809438564958002242197110447867449209940510892682882397913462490784574828707840
def HI3 : ℕ := 44245073622219740826451039464945150677502529982075669144350230998796499537681354757680124048949966951840439629674396554982625956706078745049735895177899014843868983173038602876767318860310915154196231072080860265787572432878337318856094715867523162532877875491473804679270317303098956838974304916327666667456
theorem lo_3 : loOf (mkPairs 18408358065174651040) 18374966859414961920 = LO3 := by decide +kernel
theorem hi_3 : hiOf (mkPairs 18408358065174651040) 18374966859414961920 = HI3 := by decide +kernel
def I3 : W := mkZ 18374966859414961920 LO3 HI3 0 0 0
def LO4 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416375162445957534940063875246876899424000460945349771003409849563295803458041901942131225098361263800662332635021341330114222811523151315328117432026571396179744403705613516800
def HI4 : ℕ := 134832299828758428120071154061892149452859059266094917466516586663391770794762454519204482625260596173010779247147326861743910431915797636954817820837674196072540543119547441179182276287928681222271936575676788718723153587216491989046711436432483573633646433499988322426215855991699627486203451835455079837696
theorem lo_4 : loOf (mkPairs 18408358065174651040) 18446462603027742720 = LO4 := by decide +kernel
theorem hi_4 : hiOf (mkPairs 18408358065174651040) 18446462603027742720 = HI4 := by decide +kernel
def I4 : W := mkZ 18446462603027742720 LO4 HI4 0 0 0
def LO5 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767890303116934960309988219648864326286777203486863103866999823185503256102174290775207116857247447192615138413016124531856820856859677041338917847040
def HI5 : ℕ := 179763827404017324724407744756806921566429252792703826041417292162987274565012471166964936722797190145796324194425989139883766712385348220378012057951128345830237342690937465797862710271239576589777148403429586325465851991707593842511338736091414416485096140527668505130024017029358907161422358332630284238848
theorem lo_5 : loOf (mkPairs 18408358065174651040) 18446744069414584320 = LO5 := by decide +kernel
theorem hi_5 : hiOf (mkPairs 18408358065174651040) 18446744069414584320 = HI5 := by decide +kernel
def I5 : W := mkZ 18446744069414584320 LO5 HI5 0 0 0

theorem inp_eq : VARS.map (mkV (mkPairs 18408358065174651040)) = [I0, I1, I2, I3, I4, I5] := by
  simp only [VARS, List.map_cons, List.map_nil, mkV, lzb_eq, lo_0, hi_0, lo_1, hi_1, lo_2, hi_2, lo_3, hi_3, lo_4, hi_4, lo_5, hi_5] <;> rfl

theorem cA_0_1_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_1_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_1_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_1_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_1_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_1_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_1_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_1_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I1 (revApp [] (revApp [] (wsOf (mkWS [I2, I3, I4, I5]))))
    (agJ ag0 (agJ ag0 (sfOf (mkWS [I2, I3, I4, I5])))) true = false := by decide +kernel

theorem cA_0_2_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_2_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_2_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_2_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_0_2_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_2_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_2_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_0_2_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I2 (revApp [] (revApp [I1] (wsOf (mkWS [I3, I4, I5]))))
    (agJ ag0 (agJ (agSnoc ag0 I1) (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel

theorem cA_0_3_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_0_3_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_0_3_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_0_3_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_0_3_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_0_3_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_0_3_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_0_3_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I3 (revApp [] (revApp [I2, I1] (wsOf (mkWS [I4, I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc ag0 I1) I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel

theorem cA_0_4_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_0_4_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_0_4_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_0_4_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_0_4_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_0_4_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_0_4_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_0_4_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I4 (revApp [] (revApp [I3, I2, I1] (wsOf (mkWS [I5]))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel

theorem cA_0_5_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_0_5_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_0_5_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_0_5_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_0_5_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_0_5_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_0_5_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_0_5_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 I5 (revApp [] (revApp [I4, I3, I2, I1] (wsOf (mkWS []))))
    (agJ ag0 (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I1) I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel

theorem cA_1_2_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_1_2_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_1_2_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_1_2_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) false = false := by decide +kernel
theorem cA_1_2_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_1_2_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_1_2_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel
theorem cA_1_2_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I2 (revApp [I0] (revApp [] (wsOf (mkWS [I3, I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ ag0 (sfOf (mkWS [I3, I4, I5])))) true = false := by decide +kernel

theorem cA_1_3_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_1_3_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_1_3_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_1_3_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_1_3_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_1_3_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_1_3_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_1_3_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I3 (revApp [I0] (revApp [I2] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc ag0 I2) (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel

theorem cA_1_4_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_1_4_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_1_4_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_1_4_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_1_4_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_1_4_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_1_4_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_1_4_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I4 (revApp [I0] (revApp [I3, I2] (wsOf (mkWS [I5]))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc ag0 I2) I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel

theorem cA_1_5_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_1_5_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_1_5_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_1_5_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_1_5_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_1_5_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_1_5_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_1_5_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 I5 (revApp [I0] (revApp [I4, I3, I2] (wsOf (mkWS []))))
    (agJ (agSnoc ag0 I0) (agJ (agSnoc (agSnoc (agSnoc ag0 I2) I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel

theorem cA_2_3_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_2_3_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_2_3_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_2_3_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) false = false := by decide +kernel
theorem cA_2_3_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_2_3_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_2_3_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel
theorem cA_2_3_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I3 (revApp [I1, I0] (revApp [] (wsOf (mkWS [I4, I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ ag0 (sfOf (mkWS [I4, I5])))) true = false := by decide +kernel

theorem cA_2_4_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_2_4_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_2_4_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_2_4_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_2_4_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_2_4_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_2_4_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_2_4_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I4 (revApp [I1, I0] (revApp [I3] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc ag0 I3) (sfOf (mkWS [I5])))) true = false := by decide +kernel

theorem cA_2_5_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_2_5_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_2_5_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_2_5_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_2_5_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_2_5_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_2_5_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_2_5_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 I5 (revApp [I1, I0] (revApp [I4, I3] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (agJ (agSnoc (agSnoc ag0 I3) I4) (sfOf (mkWS [])))) true = false := by decide +kernel

theorem cA_3_4_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_3_4_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_3_4_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_3_4_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) false = false := by decide +kernel
theorem cA_3_4_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_3_4_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_3_4_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) true = false := by decide +kernel
theorem cA_3_4_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I4 (revApp [I2, I1, I0] (revApp [] (wsOf (mkWS [I5]))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ ag0 (sfOf (mkWS [I5])))) true = false := by decide +kernel

theorem cA_3_5_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_3_5_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_3_5_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_3_5_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_3_5_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_3_5_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_3_5_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_3_5_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 I5 (revApp [I2, I1, I0] (revApp [I4] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (agJ (agSnoc ag0 I4) (sfOf (mkWS [])))) true = false := by decide +kernel

theorem cA_4_5_f_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_4_5_f_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_4_5_f_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_4_5_f_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) false = false := by decide +kernel
theorem cA_4_5_t_1 : kidB1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_4_5_t_2 : kidB2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_4_5_t_3 : kidB3 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) true = false := by decide +kernel
theorem cA_4_5_t_4 : kidB4 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 I5 (revApp [I3, I2, I1, I0] (revApp [] (wsOf (mkWS []))))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (agJ ag0 (sfOf (mkWS [])))) true = false := by decide +kernel

theorem cN_0_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 (revApp [] (wsOf (mkWS [I1, I2, I3, I4, I5])))
    (agJ ag0 (sfOf (mkWS [I1, I2, I3, I4, I5]))) (notZ1 M60 I0) (notC1 1 I0) = false := by decide +kernel
theorem cN_0_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 (revApp [] (wsOf (mkWS [I1, I2, I3, I4, I5])))
    (agJ ag0 (sfOf (mkWS [I1, I2, I3, I4, I5]))) (notZ1 M60 I0) (notC1 1 I0) = false := by decide +kernel
theorem cN_0_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 (revApp [] (wsOf (mkWS [I1, I2, I3, I4, I5])))
    (agJ ag0 (sfOf (mkWS [I1, I2, I3, I4, I5]))) (notZ2 M60 I0) (notC2 1 I0) = false := by decide +kernel
theorem cN_0_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I0 (revApp [] (wsOf (mkWS [I1, I2, I3, I4, I5])))
    (agJ ag0 (sfOf (mkWS [I1, I2, I3, I4, I5]))) (notZ2 M60 I0) (notC2 1 I0) = false := by decide +kernel
theorem cN_1_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 (revApp [I0] (wsOf (mkWS [I2, I3, I4, I5])))
    (agJ (agSnoc ag0 I0) (sfOf (mkWS [I2, I3, I4, I5]))) (notZ1 M60 I1) (notC1 1 I1) = false := by decide +kernel
theorem cN_1_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 (revApp [I0] (wsOf (mkWS [I2, I3, I4, I5])))
    (agJ (agSnoc ag0 I0) (sfOf (mkWS [I2, I3, I4, I5]))) (notZ1 M60 I1) (notC1 1 I1) = false := by decide +kernel
theorem cN_1_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 (revApp [I0] (wsOf (mkWS [I2, I3, I4, I5])))
    (agJ (agSnoc ag0 I0) (sfOf (mkWS [I2, I3, I4, I5]))) (notZ2 M60 I1) (notC2 1 I1) = false := by decide +kernel
theorem cN_1_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I1 (revApp [I0] (wsOf (mkWS [I2, I3, I4, I5])))
    (agJ (agSnoc ag0 I0) (sfOf (mkWS [I2, I3, I4, I5]))) (notZ2 M60 I1) (notC2 1 I1) = false := by decide +kernel
theorem cN_2_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 (revApp [I1, I0] (wsOf (mkWS [I3, I4, I5])))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (sfOf (mkWS [I3, I4, I5]))) (notZ1 M60 I2) (notC1 1 I2) = false := by decide +kernel
theorem cN_2_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 (revApp [I1, I0] (wsOf (mkWS [I3, I4, I5])))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (sfOf (mkWS [I3, I4, I5]))) (notZ1 M60 I2) (notC1 1 I2) = false := by decide +kernel
theorem cN_2_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 (revApp [I1, I0] (wsOf (mkWS [I3, I4, I5])))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (sfOf (mkWS [I3, I4, I5]))) (notZ2 M60 I2) (notC2 1 I2) = false := by decide +kernel
theorem cN_2_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I2 (revApp [I1, I0] (wsOf (mkWS [I3, I4, I5])))
    (agJ (agSnoc (agSnoc ag0 I0) I1) (sfOf (mkWS [I3, I4, I5]))) (notZ2 M60 I2) (notC2 1 I2) = false := by decide +kernel
theorem cN_3_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 (revApp [I2, I1, I0] (wsOf (mkWS [I4, I5])))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (sfOf (mkWS [I4, I5]))) (notZ1 M60 I3) (notC1 1 I3) = false := by decide +kernel
theorem cN_3_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 (revApp [I2, I1, I0] (wsOf (mkWS [I4, I5])))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (sfOf (mkWS [I4, I5]))) (notZ1 M60 I3) (notC1 1 I3) = false := by decide +kernel
theorem cN_3_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 (revApp [I2, I1, I0] (wsOf (mkWS [I4, I5])))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (sfOf (mkWS [I4, I5]))) (notZ2 M60 I3) (notC2 1 I3) = false := by decide +kernel
theorem cN_3_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I3 (revApp [I2, I1, I0] (wsOf (mkWS [I4, I5])))
    (agJ (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) (sfOf (mkWS [I4, I5]))) (notZ2 M60 I3) (notC2 1 I3) = false := by decide +kernel
theorem cN_4_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 (revApp [I3, I2, I1, I0] (wsOf (mkWS [I5])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (sfOf (mkWS [I5]))) (notZ1 M60 I4) (notC1 1 I4) = false := by decide +kernel
theorem cN_4_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 (revApp [I3, I2, I1, I0] (wsOf (mkWS [I5])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (sfOf (mkWS [I5]))) (notZ1 M60 I4) (notC1 1 I4) = false := by decide +kernel
theorem cN_4_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 (revApp [I3, I2, I1, I0] (wsOf (mkWS [I5])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (sfOf (mkWS [I5]))) (notZ2 M60 I4) (notC2 1 I4) = false := by decide +kernel
theorem cN_4_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I4 (revApp [I3, I2, I1, I0] (wsOf (mkWS [I5])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) (sfOf (mkWS [I5]))) (notZ2 M60 I4) (notC2 1 I4) = false := by decide +kernel
theorem cN_5_1 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I5 (revApp [I4, I3, I2, I1, I0] (wsOf (mkWS [])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) I4) (sfOf (mkWS []))) (notZ1 M60 I5) (notC1 1 I5) = false := by decide +kernel
theorem cN_5_2 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I5 (revApp [I4, I3, I2, I1, I0] (wsOf (mkWS [])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) I4) (sfOf (mkWS []))) (notZ1 M60 I5) (notC1 1 I5) = false := by decide +kernel
theorem cN_5_3 : kidN1 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I5 (revApp [I4, I3, I2, I1, I0] (wsOf (mkWS [])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) I4) (sfOf (mkWS []))) (notZ2 M60 I5) (notC2 1 I5) = false := by decide +kernel
theorem cN_5_4 : kidN2 18408358065174651040 M60 1 10 (go 18408358065174651040 M60 1 10) 0 [I0, I1, I2, I3, I4, I5] I5 (revApp [I4, I3, I2, I1, I0] (wsOf (mkWS [])))
    (agJ (agSnoc (agSnoc (agSnoc (agSnoc (agSnoc ag0 I0) I1) I2) I3) I4) (sfOf (mkWS []))) (notZ2 M60 I5) (notC2 1 I5) = false := by decide +kernel

theorem fullL : rootRun 18408358065174651040 M60 1 11 [I0, I1, I2, I3, I4, I5] = false := by
  refine rootRun_falseF (by decide +kernel) (go_succF (k := 10) ?_ ?_)
  · exact (loopA_wsF (loopB_wsF (opOne_kidsF cA_0_1_f_1 cA_0_1_f_2 cA_0_1_f_3 cA_0_1_f_4) (opOne_kidsF cA_0_1_t_1 cA_0_1_t_2 cA_0_1_t_3 cA_0_1_t_4) (loopB_wsF (opOne_kidsF cA_0_2_f_1 cA_0_2_f_2 cA_0_2_f_3 cA_0_2_f_4) (opOne_kidsF cA_0_2_t_1 cA_0_2_t_2 cA_0_2_t_3 cA_0_2_t_4) (loopB_wsF (opOne_kidsF cA_0_3_f_1 cA_0_3_f_2 cA_0_3_f_3 cA_0_3_f_4) (opOne_kidsF cA_0_3_t_1 cA_0_3_t_2 cA_0_3_t_3 cA_0_3_t_4) (loopB_wsF (opOne_kidsF cA_0_4_f_1 cA_0_4_f_2 cA_0_4_f_3 cA_0_4_f_4) (opOne_kidsF cA_0_4_t_1 cA_0_4_t_2 cA_0_4_t_3 cA_0_4_t_4) (loopB_wsF (opOne_kidsF cA_0_5_f_1 cA_0_5_f_2 cA_0_5_f_3 cA_0_5_f_4) (opOne_kidsF cA_0_5_t_1 cA_0_5_t_2 cA_0_5_t_3 cA_0_5_t_4) loopB_ws_nilF))))) (loopA_wsF (loopB_wsF (opOne_kidsF cA_1_2_f_1 cA_1_2_f_2 cA_1_2_f_3 cA_1_2_f_4) (opOne_kidsF cA_1_2_t_1 cA_1_2_t_2 cA_1_2_t_3 cA_1_2_t_4) (loopB_wsF (opOne_kidsF cA_1_3_f_1 cA_1_3_f_2 cA_1_3_f_3 cA_1_3_f_4) (opOne_kidsF cA_1_3_t_1 cA_1_3_t_2 cA_1_3_t_3 cA_1_3_t_4) (loopB_wsF (opOne_kidsF cA_1_4_f_1 cA_1_4_f_2 cA_1_4_f_3 cA_1_4_f_4) (opOne_kidsF cA_1_4_t_1 cA_1_4_t_2 cA_1_4_t_3 cA_1_4_t_4) (loopB_wsF (opOne_kidsF cA_1_5_f_1 cA_1_5_f_2 cA_1_5_f_3 cA_1_5_f_4) (opOne_kidsF cA_1_5_t_1 cA_1_5_t_2 cA_1_5_t_3 cA_1_5_t_4) loopB_ws_nilF)))) (loopA_wsF (loopB_wsF (opOne_kidsF cA_2_3_f_1 cA_2_3_f_2 cA_2_3_f_3 cA_2_3_f_4) (opOne_kidsF cA_2_3_t_1 cA_2_3_t_2 cA_2_3_t_3 cA_2_3_t_4) (loopB_wsF (opOne_kidsF cA_2_4_f_1 cA_2_4_f_2 cA_2_4_f_3 cA_2_4_f_4) (opOne_kidsF cA_2_4_t_1 cA_2_4_t_2 cA_2_4_t_3 cA_2_4_t_4) (loopB_wsF (opOne_kidsF cA_2_5_f_1 cA_2_5_f_2 cA_2_5_f_3 cA_2_5_f_4) (opOne_kidsF cA_2_5_t_1 cA_2_5_t_2 cA_2_5_t_3 cA_2_5_t_4) loopB_ws_nilF))) (loopA_wsF (loopB_wsF (opOne_kidsF cA_3_4_f_1 cA_3_4_f_2 cA_3_4_f_3 cA_3_4_f_4) (opOne_kidsF cA_3_4_t_1 cA_3_4_t_2 cA_3_4_t_3 cA_3_4_t_4) (loopB_wsF (opOne_kidsF cA_3_5_f_1 cA_3_5_f_2 cA_3_5_f_3 cA_3_5_f_4) (opOne_kidsF cA_3_5_t_1 cA_3_5_t_2 cA_3_5_t_3 cA_3_5_t_4) loopB_ws_nilF)) (loopA_wsF (loopB_wsF (opOne_kidsF cA_4_5_f_1 cA_4_5_f_2 cA_4_5_f_3 cA_4_5_f_4) (opOne_kidsF cA_4_5_t_1 cA_4_5_t_2 cA_4_5_t_3 cA_4_5_t_4) loopB_ws_nilF) (loopA_wsF loopB_ws_nilF loopA_ws_nilF))))))
  · exact (loopN_wsF (notAt_kidsF cN_0_1 cN_0_2 cN_0_3 cN_0_4) (loopN_wsF (notAt_kidsF cN_1_1 cN_1_2 cN_1_3 cN_1_4) (loopN_wsF (notAt_kidsF cN_2_1 cN_2_2 cN_2_3 cN_2_4) (loopN_wsF (notAt_kidsF cN_3_1 cN_3_2 cN_3_3 cN_3_4) (loopN_wsF (notAt_kidsF cN_4_1 cN_4_2 cN_4_3 cN_4_4) (loopN_wsF (notAt_kidsF cN_5_1 cN_5_2 cN_5_3 cN_5_4) loopN_ws_nilF))))))

theorem fullF : rootRun 18408358065174651040 (2 ^ (mkPairs 18408358065174651040).length - 1) 1 11 (VARS.map (mkV (mkPairs 18408358065174651040))) = false := by
  rw [inp_eq, m60_eq]; exact fullL

theorem restF : (VARS.map (mkV (mkPairs 18408358065174651040))).sublists.all
    (fun l => orB (Nat.beq (lenW l) 6) (!rootRun 18408358065174651040 (2 ^ (mkPairs 18408358065174651040).length - 1) 1 11 l)) = true := by decide +kernel

end Chunks

end PEqualNP.Outside.L_meta_139317_aux

theorem PEqualNP.Outside.L_meta_139317 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18408358065174651040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) :=
  PEqualNP.Outside.L_meta_139317_aux.refute_of_rootsL (T := 18408358065174651040) (NB := 1) (K := 11)
    (by decide) (by decide) (by decide) (by decide) PEqualNP.Outside.L_meta_139317_aux.restF PEqualNP.Outside.L_meta_139317_aux.fullF
