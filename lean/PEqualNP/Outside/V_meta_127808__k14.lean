import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_127808__k14.Por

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
end PEqualNP.Outside.V_meta_127808__k14.Por

namespace PEqualNP.Outside.V_meta_127808__k14.Front

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 4294967295
def target : Nat := 185275230
def roots : List Nat := [2863311530,3435973836,4042322160,4278255360,4294901760]
def sample (r : Fin 32) : List Bool := List.ofFn (fun i : Fin 5 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 32 := by
  intro i
  have mask : full = 2^32 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 32, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 32, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def forceN {α : Type u} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem forceN_eq {α : Type u} (n : Nat) (f : Nat → α) : forceN n f = f n := by cases n <;> rfl
def grid (s : Nat) := if s = 64 then 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001 else if s = 63 then 0x200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001 else tile s (fun _ => 1) 32
theorem grid_eq (s : Nat) : grid s = tile s (fun _ => 1) 32 := by
  by_cases a : s = 64
  · subst s
    decide +kernel
  by_cases b : s = 63
  · subst s
    decide +kernel
  simp [grid,a,b]
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 64 * clip w
def diagonal (w : Nat) := (grid 63 * clip w) &&& grid 64
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^32 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<32) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 64 (fun q=> if (clip w).testBit q then 1 else 0) 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/64
  let p:=j % 64
  have hp : p<64 := Nat.mod_lt _ (by decide)
  have pos : 64*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid_eq,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 64 (fun _=>1) (by intro; decide) 32 q p hp,
    tileBit 64 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 32 q p hp]
  by_cases hq : q<32
  · by_cases z : p=0
    · rw [z]
      have align : 64*q+0 = 63*q+q := by omega
      rw [align,tileBit 63 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 32 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 64 (fun _=>clip w) 32 := by simp [rows,grid_eq,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 64 (fun q=> if (clip w).testBit q then full else 0) 32 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<32) (hp : p<64) :
    (rows w).testBit (64*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 64 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 32 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<32) (hp : p<32) :
    (cols w).testBit (64*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 64 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 32 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/64
  let p:=j % 64
  have hp0 : p<64 := Nat.mod_lt _ (by decide)
  have eq : 64*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 64 _ (by intro; exact lt_trans (clipBound _) (by decide)) 32 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<32 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<32) : full.testBit r=true := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    forceN (collapse stride n x) fun a => a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,forceN_eq,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 64 5 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<32 := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<32 at hq
  have atBit (v : Nat) : (rows v).testBit (64*q+r)=v.testBit r ∧ (cols v).testBit (64*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^32 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 64 _ (by intro;exact lt_trans (bound _) (by decide)) 32 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 64 _ (by intro;split <;> decide) 32 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (64*q+r) = true ∧ (except w (difTable ws)).testBit (64*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (64*q+r) <;> cases b : (except w (difTable ws)).testBit (64*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (64*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
end MorningSuffix.Fused
namespace Inherit
open CircuitNormalization SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def Dep (a b z : Nat) : Prop :=
  ∀ r q, full.testBit r = true → full.testBit q = true →
    a.testBit r = a.testBit q → b.testBit r = b.testBit q → z.testBit r = z.testBit q
theorem depUnary (a : Nat) : Dep a a (inverter full a) := by
  intro r q hr hq same _
  simp [inverter,Nat.testBit_and,Nat.testBit_xor,hr,hq,same]
theorem depBinary (a b : Nat) (op : Bool) : Dep a b (gateOut full op a b) := by
  intro r q hr hq ea eb
  cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,hr,hq,ea,eb]
theorem senseLift {ws : List Nat} {z a b w r : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z) (aw : w≠a) (bw : w≠b)
    (sen : Sense full target ws.toFinset w r) : Sense full target (child ws z a b ka kb).toFinset w r := by
  obtain ⟨hr,q,hq,out,quiet⟩ := sen
  refine ⟨hr,q,hq,out,?_⟩
  intro h mem ne
  rcases memChild.mp (List.mem_toFinset.mp mem) with eq | ⟨inside,_,_⟩
  · subst h
    exact dep r q hr hq (quiet _ (List.mem_toFinset.mpr ha) aw.symm) (quiet _ (List.mem_toFinset.mpr hb) bw.symm)
  · exact quiet h (List.mem_toFinset.mpr inside) ne
def labels (ws : List Nat) :=
  let ds := Matrix.difTable ws
  (ws.map (fun w => (w,Matrix.sensitive ds w))).filter (fun p => Matrix.bothSigns p.1 p.2)
theorem labelSpec {ws : List Nat} {p : Nat × Nat} (h : p ∈ labels ws) :
    p.1∈ws ∧ Binate full target ws.toFinset p.1 ∧ p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
  obtain ⟨source,marked⟩ := List.mem_filter.mp h
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp source
  subst p
  exact ⟨mem,Matrix.bothSigns_sound marked,rfl⟩
def apartFrom (a b w : Nat) := w != a && w != b
def score (ws : List Nat) (a b : Nat) : Nat :=
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2
  else if ls.isEmpty then 0 else 1
theorem fits {ws : List Nat} {z a b bin inv : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (child ws z a b ka kb).toFinset.card+score ws a b≤bin+1 := by
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  let W := (child ws z a b ka kb).toFinset
  have base := Fused.possibleCard pos
  change W.card ≤ bin+1 at base
  obtain ⟨n,u,fit,_,run⟩ := pos
  change n ≤ bin at fit
  obtain ⟨m,c,small,apart,positive,total⟩ := run.binRun.markedColor
  change m+W.card≤n+2 at total
  have fact (p : Nat × Nat) (h : p∈ls) : p.1∈W ∧ Binate full target W p.1 ∧
      (∀ r, Sense full target ws.toFinset p.1 r → Sense full target W p.1 r) ∧
      p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
    obtain ⟨label,avoids⟩ := List.mem_filter.mp h
    obtain ⟨used,⟨r,q,sr,sq,eq,diff⟩,value⟩ := labelSpec label
    obtain ⟨wa,wb⟩ : p.1≠a ∧ p.1≠b := by simpa [apartFrom] using avoids
    have lift (r : Nat) := senseLift (ka:=ka) (kb:=kb) (r:=r) ha hb dep wa wb
    exact ⟨List.mem_toFinset.mpr (memChild.mpr (Or.inr ⟨used,Or.inl wa,Or.inl wb⟩)),⟨r,q,lift _ sr,lift _ sq,eq,diff⟩,lift,value⟩
  change W.card+(if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2 else if ls.isEmpty then 0 else 1) ≤ bin+1
  split
  next hit =>
    obtain ⟨p,hp,k⟩ := List.any_eq_true.mp hit
    obtain ⟨q,hq,k⟩ := List.any_eq_true.mp k
    obtain ⟨ord,edge⟩ := Bool.and_eq_true_iff.mp k
    have ne := Nat.ne_of_lt (of_decide_eq_true ord)
    obtain ⟨pm,pmark,pLift,pVal⟩ := fact p hp
    obtain ⟨qm,qmark,qLift,qVal⟩ := fact q hq
    have form : sensorEdge (p.1,Matrix.sensitive (Matrix.difTable ws) p.1) (q.1,Matrix.sensitive (Matrix.difTable ws) q.1) = true := by
      simpa only [←pVal,←qVal,Prod.eta] using edge
    obtain ⟨_,r,s,pr,qr,ps,qs,diff⟩ := Matrix.matrixEdge_sound ne form
    have c1 := small _ pm
    have c2 := small _ qm
    have n1 := positive _ pm pmark
    have n2 := positive _ qm qmark
    have distinct := apart _ pm _ qm ⟨ne,r,s,pLift _ pr,qLift _ qr,pLift _ ps,qLift _ qs,diff⟩
    omega
  next =>
    split
    · omega
    next used =>
      have existsMem : ∃ p, p∈ls := by
        cases h : ls with
        | nil => simp [h] at used
        | cons p ps => exact ⟨p,by simp⟩
      obtain ⟨p,h⟩ := existsMem
      obtain ⟨pm,mark,_⟩ := fact p h
      have hi := small _ pm
      have lo := positive _ pm mark
      omega
end Inherit
namespace MorningSuffix.Fused
open CircuitNormalization SixInputPrefix
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  let score := Inherit.score ws a.1 b.1
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2 + score) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (dep : Inherit.Dep a b z) (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := Inherit.fits ha hb dep pos
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) (Inherit.depUnary a) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) (Inherit.depBinary a b op) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
end SixInputCompact
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def binary (a b : Nat) : Finset Nat :=
  ({gateOut full false a b,gateOut full true a b} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def unary (a : Nat) : Finset Nat :=
  ({inverter full a} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def ordered (ls a b z : Nat) : Prop := ls=0 ∨ ls=a ∨ ls=b ∨ ls<z
inductive Trace : Nat → Nat → Nat → Finset Nat → Prop
  | done (ls) : Trace ls 0 0 {target}
  | unary {ls b u tail} (a : Nat) (ka : Bool)
      (order : ordered ls a a (inverter full a))
      (na : a ∉ tail) (fresh : inverter full a ∉ insert a tail)
      (useful : Nonconstant full (inverter full a))
      (next : Trace (inverter full a) b u (insert (inverter full a) (CircuitNormalization.optional tail ka a))) :
      Trace ls b (u+1) (insert a tail)
  | binary {ls n u tail} (a b : Nat) (op ka kb : Bool)
      (order : ordered ls a b (gateOut full op a b))
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gateOut full op a b ∉ insert a (insert b tail))
      (useful : Nonconstant full (gateOut full op a b))
      (next : Trace (gateOut full op a b) n u (insert (gateOut full op a b) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Trace ls (n+1) u (insert a (insert b tail))
theorem forget {ls n u S} (tr : Trace ls n u S) : TwoRun full target n u S := by
  induction tr with
  | done => exact .done
  | unary a k _ na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb _ ne na nb fresh useful _ ih => exact .binary a b op ka kb ne na nb fresh useful ih
theorem plain {n u S} (tr : TwoRun full target n u S) : Run full target (n+u) S := by
  induction tr with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih => simpa [Nat.succ_add] using Run.binary a b op ka kb ne na nb fresh useful ih
theorem toBuild {n u S} (tr : TwoRun full target n u S) : Por.build binary unary target (n+u) S := by
  induction tr with
  | done => simp [Por.build]
  | unary a k na fresh useful _ ih =>
    apply Or.inr
    apply Or.inr
    refine ⟨a,by simp,inverter full a,by simpa [unary,Nonconstant] using useful,Por.build_subset ih ?_⟩
    apply Finset.insert_subset_insert
    cases k <;> simp [CircuitNormalization.optional]
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    rw [Nat.succ_add]
    apply Or.inr
    apply Or.inl
    refine ⟨a,by simp,b,by simp,ne,gateOut full op a b,?_,Por.build_subset ih ?_⟩
    · cases op <;> simp_all [binary,Nonconstant]
    · apply Finset.insert_subset_insert
      cases ka <;> cases kb <;> simp [CircuitNormalization.optional]
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
theorem choose {ls zs S} (tr : Por.livePor binary unary target ls zs S) :
    ∃ n u, n+u=zs.length ∧ Trace ls n u S := by
  induction zs generalizing ls S with
  | nil =>
    change S={target} at tr
    exact ⟨0,0,rfl,tr ▸ Trace.done ls⟩
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,ord,fresh,old,new⟩,tail⟩ := tr
    obtain ⟨n,u,len,path⟩ := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      have cases : ∃ op, z = gateOut full op a b := by
        rcases Finset.mem_insert.mp written with eq|eq
        · exact ⟨false,eq⟩
        · exact ⟨true,Finset.mem_singleton.mp eq⟩
      obtain ⟨code,rfl⟩ := cases
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      have good : ordered ls a b (gateOut full code a b) := by simpa [ordered,or_assoc] using ord
      refine ⟨n+1,u,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .binary a b code ka kb good ne (by simp [t]) (by simp [t]) (before ▸ fresh) useful (after ▸ path)
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      obtain rfl := Finset.mem_singleton.mp written
      let t := rest.erase a
      let ka := decide (a∈rest)
      have before : S=insert a t := by
        rw [old]
        ext x
        by_cases x=a <;> simp_all [t]
      have after : rest=CircuitNormalization.optional t ka a := by
        ext x
        by_cases x=a <;> by_cases a∈rest <;> simp_all [t,ka,CircuitNormalization.optional]
      have good : ordered ls a a (inverter full a) := by simpa [ordered,or_assoc] using ord
      refine ⟨n,u+1,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .unary a ka good (by simp [t]) (before ▸ fresh) useful (after ▸ path)
theorem schedule {b u : Nat} (tr : TwoRun full target b u roots.toFinset) :
    ∃ n v, n+v≤b+u ∧ Trace 0 n v roots.toFinset := by
  obtain ⟨zs,le,S,sub,h⟩ := Por.exists_min_por (toBuild tr)
  obtain ⟨n,v,len,tr⟩ := choose h
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (plain (forget tr)) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,left⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,left⟩)
  exact ⟨n,v,by omega,eq ▸ tr⟩
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
structure Node where
  core : State
  last : Nat
  deriving BEq, DecidableEq
def Fits (p : Node) : Prop :=
  ∃ b u, b≤p.core.bin ∧ u≤p.core.inv ∧ Trace p.last b u p.core.words.toFinset
theorem possible {p : Node} (fit : Fits p) : Possible full target p.core := by
  obtain ⟨b,u,hb,hu,r⟩ := fit
  exact ⟨b,u,hb,hu,forget r⟩
def keep (ls a b z : Nat) := ls==0 || ls==a || ls==b || decide (ls<z)
theorem keepEq {ls a b z} (h : ordered ls a b z) : keep ls a b z=true := by
  simpa [keep,ordered,or_assoc] using h
def children (p : Node) : List Node :=
  let s := p.core
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=Fused.bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if keep p.last a.1 a.1 z && allowed full s.words z then
        (Fused.flags s.words s.bin u ds a a z Fused.oneFlags).map (fun c => ⟨c,z⟩) else []) ++
  (if s.bin=0 then [] else
    let ds:=Fused.bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if keep p.last a.1 b.1 z && allowed full s.words z then
          (Fused.flags s.words (s.bin-1) s.inv ds a b z Fused.bothFlags).map (fun c => ⟨c,z⟩) else []) else [])
theorem inUnary {p a k} (live : p.core.inv≠0) (ha : a∈p.core.words)
    (ok : allowed full p.core.words (inverter full a)=true) (ord : ordered p.last a a (inverter full a))
    (pos : Possible full target ⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩) :
    (⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩ : Node)∈children p := by
  apply List.mem_append_left
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask ((p.core.inv-1)==0) a), Fused.bank_mem _ ha, ?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  have hk : k ∈ keepFlags := by cases k <;> decide
  exact ⟨_, Fused.emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (Fused.fresh_allowed ok) (Inherit.depUnary a) pos,rfl⟩
theorem inBinaryLt {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (lt : b<a) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  apply List.mem_append_right
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (p.core.inv==0) a),Fused.bank_mem _ ha,List.mem_flatMap.mpr
    ⟨(b,Fused.mask (p.core.inv==0) b),Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  refine ⟨op,flags op,?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  exact ⟨_,Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (Inherit.depBinary a b op) pos,rfl⟩
theorem opSwap (op : Bool) (a b : Nat) : gateOut full op b a=gateOut full op a b := by
  cases op <;> simp [gateOut,Nat.and_comm,Nat.or_comm]
theorem kidsSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) : child l w b a kb ka=child l w a b ka kb := by
  simp only [child,Bool.and_comm]
theorem inBinary {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (ne : a≠b) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have order : ordered p.last b a (gateOut full op b a) := by simpa only [opSwap op a b,ordered,or_left_comm,or_comm,or_assoc] using ord
    have member := inBinaryLt (op:=op) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [opSwap op a b] using ok) order
      (by simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using pos)
    simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using member
  · exact inBinaryLt live ha hb lt ok ord pos
theorem unaryWords {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
theorem binaryWords {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset = insert w (CircuitNormalization.optional (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;> simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
theorem allowedIf {ws : List Nat} {z} (nc : Nonconstant full z) (fresh : z∉ws.toFinset) :
    allowed full ws z=true := by
  have outside : z∉ws := by simpa using fresh
  simp [allowed,outside,nc.1,nc.2]
theorem step {p : Node} {ls b u S} (tr : Trace ls b u S) (repr : p.core.words.toFinset=S)
    (prior : ls=p.last) (bh : b≤p.core.bin) (uh : u≤p.core.inv) :
    doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈p.core.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | unary a k ord na fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩
    have has : Fits q := ⟨_,_,bh,by change _ ≤ p.core.inv-1; omega,(unaryWords repr na).symm ▸ run⟩
    exact ⟨q,inUnary (by omega) ha (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
  | binary a b op ka kb ord ne na nb fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩
    have has : Fits q := ⟨_,_,by change _ ≤ p.core.bin-1; omega,uh,(binaryWords repr ne na nb).symm ▸ run⟩
    exact ⟨q,inBinary (by omega) ha hb ne (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
theorem complete {p : Node} (h : Fits p) : doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  obtain ⟨_,_,bh,uh,tr⟩ := h
  exact step tr rfl rfl bh uh
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace GReport
open SixInputPrefix SixInputCompact MorningSuffix
def sensors (l : List Nat) : List (Nat × Nat) :=
  let ds := Matrix.difTable l
  (l.map fun w => (w,Matrix.sensitive ds w)).filter fun a => Matrix.bothSigns a.1 a.2
def autoCut (s : State) : Bool :=
  decide s.words.Nodup && (let ms := sensors s.words
    if s.bin < s.words.length then !ms.isEmpty
    else if s.bin = s.words.length then
      ms.any fun a => ms.any fun b => decide (a.1 < b.1) && sensorEdge a b
    else false)
theorem memSensors {x : Nat × Nat} {l : List Nat} (h : x ∈ sensors l) :
    x.1 ∈ l ∧ x.2 = Matrix.sensitive (Matrix.difTable l) x.1 ∧ Matrix.bothSigns x.1 x.2 = true := by
  obtain ⟨mapped, marked⟩ := List.mem_filter.mp h
  obtain ⟨w, hw, e⟩ := List.mem_map.mp mapped
  subst x
  exact ⟨hw,rfl,marked⟩
theorem autoSound {s : State} (h : autoCut s = true) : ¬Possible full target s := by
  obtain ⟨nd,pass⟩ := Bool.and_eq_true_iff.mp h
  have nd := of_decide_eq_true nd
  dsimp only at pass
  split at pass
  next hb =>
    obtain ⟨a,ha⟩ : ∃ a, a ∈ sensors s.words := by
      cases eq : sensors s.words with
      | nil => simp [eq] at pass
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨hw,he,mark⟩ := memSensors ha
    rw [he] at mark
    have size : s.bin+1 < s.words.length+1 := by omega
    apply Matrix.binateClique_sound (vs := [a.1])
    simp [Matrix.binateClique,nd,hw,size,mark]
  next =>
    split at pass
    next hb =>
      obtain ⟨a,ha,hb1⟩ := List.any_eq_true.mp pass
      obtain ⟨b,hb2,ab⟩ := List.any_eq_true.mp hb1
      obtain ⟨alt,e⟩ := Bool.and_eq_true_iff.mp ab
      have lt := of_decide_eq_true alt
      obtain ⟨ha',ae,ma⟩ := memSensors ha
      obtain ⟨hb',be,mb⟩ := memSensors hb2
      have edge : sensorEdge (a.1,Matrix.sensitive (Matrix.difTable s.words) a.1) (b.1,Matrix.sensitive (Matrix.difTable s.words) b.1) = true := by
        rw [←ae,←be]
        exact e
      rw [ae] at ma
      rw [be] at mb
      have size : s.bin+1 < s.words.length+2 := by omega
      have ne : a.1 ≠ b.1 := by omega
      apply Matrix.binateClique_sound (vs := [a.1,b.1])
      simp [Matrix.binateClique,nd,ha',hb',size,ma,mb,ne,show a.1 ≤ b.1 by omega,edge]
    next => contradiction
end GReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace OReport
open SixInputPrefix SixInputCompact MorningSuffix Scheduled
theorem relax {ls n u S} (tr : Trace ls n u S) : Trace 0 n u S := by
  cases tr with
  | done => exact .done 0
  | unary a k _ na fresh nc child => exact .unary a k (Or.inl rfl) na fresh nc child
  | binary a b op ka kb _ ne na nb fresh nc child => exact .binary a b op ka kb (Or.inl rfl) ne na nb fresh nc child
def matchNode (out : Option Node) (t : Node) : Bool :=
  match out with
  | none => false
  | some p => if p.last=0 then decide (p.core=t.core) else decide (p=t)
theorem linkSound {next : Nat → Option Node} {i t} (later : ∀ j q, next j=some q → ¬Fits q)
    (link : matchNode (next i) t=true) : ¬Fits t := by
  intro h
  cases out : next i with
  | none => simp [out,matchNode] at link
  | some p =>
    apply later i p out
    by_cases zero : p.last=0
    · have core : p.core=t.core := by simpa [out,matchNode,zero] using link
      obtain ⟨b,u,bh,uh,tr⟩ := h
      exact ⟨b,u,core ▸ bh,core ▸ uh,by rw [zero,core]; exact relax tr⟩
    · have eq : p=t := by simpa [out,matchNode,zero] using link
      exact eq ▸ h
def edges (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) : List Node → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t.core (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        matchNode (next ((data >>> 2) % (2^nw))) t && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t.core && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨linkSound later link, ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def rowOK (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) (s : Node) (data : Nat) :=
  !doneAt target s.core && edges book next nw hw (Scheduled.children s) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases Scheduled.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total z : Nat) : Node :=
  let j:=z%16
  let code:=z>>>4
  let u := code % 8
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  let sorted:=ws.foldr insertWord []
  ⟨⟨sorted,total-u,u⟩,if j=0 then 0 else sorted.getD (j-1) 0⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option Node :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option Node) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option Node) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : Node), (none : Option Node)=some t → ¬Fits t := by
  intro i t h
  contradiction
end OReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix SixInputCompact MorningSuffix Scheduled OReport
def g10u2x : Array Nat := #[0xf0f0f0f,0xeeeeeeee,0x88888888,0xfafafafa,0xa0a0a0a0,0xfcfcfcfc,0xc0c0c0c0,0xffaaffaa,0xaa00aa00,0xffccffcc,0xcc00cc00,0xfff0fff0,0xf000f000,0xffffaaaa,0xaaaa0000,0xffffcccc,0xcccc0000,0xfffff0f0,0xf0f00000,0xffffff00,0xff000000,0xafafafaf,0xa0a0a0a,0xcfcfcfcf,0xc0c0c0c,0xff0fff0f,0xf000f00,0xffff0f0f,0xf0f0000,0xfefefefe,0xe0e0e0e0,0xffeeffee,0xee00ee00,0xffffeeee,0xeeee0000,0xf8f8f8f8,0x80808080,0xff88ff88,0x88008800,0xffff8888,0x88880000,0xc8c8c8c8,0xfffafffa,0xfa00fa00,0xfffffafa,0xfafa0000,0x5f5f5f5f,0xecececec,0xffa0ffa0,0xa000a000,0xffffa0a0,0xa0a00000,0xa8a8a8a8,0xfffcfffc,0xfc00fc00,0xfffffcfc,0xfcfc0000,0x3f3f3f3f,0xeaeaeaea,0xffc0ffc0,0xc000c000,0xffffc0c0,0xc0c00000,0xcc88cc88,0xf0a0f0a0,0xffffffaa,0xffaa0000,0xeecceecc,0xfaf0faf0,0xffffaa00,0xaa000000,0xaa88aa88,0xf0c0f0c0,0xffffffcc,0xffcc0000,0xeeaaeeaa,0xfcf0fcf0,0xffffcc00,0xcc000000,0xaaa0aaa0,0xccc0ccc0,0xfffffff0,0xfff00000,0xfaaafaaa,0xfcccfccc,0xfffff000,0xf0000000,0xcccc8888,0xf0f0a0a0,0xff00aa00,0x5555ffff,0xeeeecccc,0xfafaf0f0,0xffaaff00,0xaaaa8888,0xf0f0c0c0,0xff00cc00,0x3333ffff,0xeeeeaaaa,0xfcfcf0f0,0xffccff00,0xaaaaa0a0,0xccccc0c0,0xff00f000,0xf0fffff,0xfafaaaaa,0xfcfccccc,0xfff0ff00,0xaaaaaa00,0xcccccc00,0xf0f0f000,0xffaaaaaa,0xffcccccc,0xfff0f0f0,0x8c8c8c8c,0xafaf0000,0xcececece,0x8080808,0xff0aff0a,0xa000a00,0xffff0a0a,0xa0a0000,0xcf00cf00,0xcfcf0000,0xaeaeaeae,0xffff0c0c,0xc0c0000,0xff0cff0c,0xe0e0e0e,0xcc0ccc0c,0xff0f0000,0xafaaafaa,0xcfcccfcc,0xffff0f00,0xf0a0f0a,0xf0c0f0c,0xcccc0c0c,0xafafaaaa,0xcfcfcccc,0xff0fff00,0xf000000,0xf0f0a0a,0xf0f0c0c,0xf0f0f00,0xfffefffe,0xfffffefe,0xfefe0000,0x1f1f1f1f,0xffffe0e0,0xffee0000,0xffffee00,0x1111ffff,0xfefef0f0,0xffeeff00,0xeeeee0e0,0xeeeeee00,0xfffff8f8,0xf8f80000,0x7f7f7f7f,0xff80ff80,0xffff8080,0xff880000,0xffff8800,0x7777ffff,0xf8f8f0f0,0xff88ff00,0x88888080,0x88888800,0xffffc8c8,0xc8c80000,0xfffa0000,0x505ffff,0xfefecccc,0xfffaff00,0xfafafa00,0x4c4c4c4c,0x50505050,0x5f005f00,0x5f5f0000,0xffffecec,0xecec0000,0xffffffa0,0xeccceccc,0xffffa000,0xeca0eca0,0xcccc8080,0xff00a000,0x5f5fffff,0xececcccc,0xffa0ff00,0xececa0a0,0xa0a0a000,0xffa0a0a0,0xffffa8a8,0xa8a80000,0xaaa8aaa8,0xfffffffc,0xfffc0000,0xfcfca8a8,0x303ffff,0xfefeaaaa,0xfffcff00,0xfcfcfc00,0xfffcfcfc,0x2a2a2a2a,0x3f3f0000,0xffffeaea,0xeaea0000,0xeaaaeaaa,0xffffc000,0xaaaa8080,0x3f3fffff,0xeaeaaaaa,0xffc0ff00,0xc0c0c000,0xffffcc88,0xcc880000,0xf5f0f5f,0xfffff0a0,0xffaaf0a0,0xfffaf0f0,0xfefcfefc,0xffffeecc,0xeecc0000,0xeecccccc,0xffffaa88,0xaa880000,0xfaf8faf8,0xf3f0f3f,0xfffff0c0,0xffffffee,0xffccf0c0,0xfffcf0f0,0xffffeeaa,0xeeaa0000,0x30f030f,0xa8a0a8a0,0xfffffcf0,0xaaaa8800,0xffffaaa0,0x333f333f,0xffffccc0,0xfffffffa,0xfff0aaa0,0xaaaaaaa0,0xfaaa0000,0xfccc0000,0xaaaaa000,0xccccc000,0xfaaaaaaa,0xfccccccc,0xff00ee00,0xfcfcf8f8,0xffccff88,0xf0f5f5f,0xfcfcecec,0xfff0ffa0,0xcccccc88,0xffcceecc,0xaaaa,0xddddffff,0x4444cccc,0xf5f5ffff,0x5050f0f0,0xff55ffff,0x5500ff00,0x55550000,0xfefefcfc,0x5050f0f,0xc8c8c0c0,0xeaeac0c0,0xfaaaf000,0xf0f3f3f,0xffaaeeaa,0xbbbbffff,0x2222aaaa,0xcccc,0xf3f3ffff,0x3030f0f0,0xff33ffff,0x3300ff00,0x33330000,0x3030f0f,0xa8a8a0a0,0xfffcfff0,0xaa88aa00,0xfcccf000,0x55555f5f,0xeeeeecec,0xffaaffa0,0x33333f3f,0xccccccc0,0xffccfccc,0xa0aaaaa,0xc0ccccc,0xf0f0,0xf00ff00,0xfffaffaa,0xeeeeeecc,0xfafafaf0,0xaaaaaa88,0x333333ff,0xeeeeeeaa,0xfcfcfcf0,0xf0f0fff,0xfafafaaa,0xfcfcfccc,0xaaa0a0a0,0x8080000,0xcececccc,0xff0aff00,0xa0a0a00,0xffffcf00,0xcfcfcf00,0xff0cff00,0xc0c0c00,0xe0e0000,0xf0e0f0e,0xf0f0e0e,0xf0f0808,0xffffafaa,0xf0a0000,0xf0c0000,0xafaeafae,0xf0f0f0c,0xf0f0c00,0xefefeeee,0xf0f0f0a,0x101ffff,0x1f1f0000,0xf1f1ffff,0x1100ff00,0x11110000,0x1010f0f,0x11111f1f,0xe0eeeee,0x707ffff,0x7f7f0000,0xf7f7ffff,0x7700ff00,0x77770000,0x7070f0f,0x77777f7f,0x777777ff,0x3737ffff,0x404cccc,0x500ff00,0xffff4c4c,0x4c4c0000,0x4e4e4e4e,0xdcdcdcdc,0x5c5c5c5c,0xffff5f00,0x5f0a5f0a,0xdfdfcccc,0xff5fff00,0x5f5f0a0a,0x5f5f4c4c,0x5f5f5050,0x5f5f5f00,0x1313ffff,0x135f135f,0xffffeca0,0x33337f7f,0x4c4ccccc,0xb3b3ffff,0x13135f5f,0x5f5f5fff,0xecececcc,0x5757ffff,0xffffaaa8,0xfffffffe,0xfffeaaaa,0x300ff00,0xfcfc,0x30303ff,0x2a2a0000,0x2e2e2e2e,0x3c3c3c3c,0x3f2a3f2a,0xff3fff00,0x3f3f2a2a,0x3f3f0c0c,0x3f3f3030,0x3f3f3f00,0x1515ffff,0x55557f7f,0x2a2aaaaa,0x3f3f3fff,0x3377ffff,0xf5f0000,0x1133ffff,0x5577ffff,0xf3f0000,0x1155ffff,0x575f575f,0xfcfccc00,0x555577ff,0x555ffff,0x333ffff,0x55555fff,0x33333fff,0xc0c4c4c,0x8888aaaa,0xdd00ff00,0xdddd0000,0x8888,0xf4f4fcfc,0x4040c0c0,0xff44ffcc,0x4400cc00,0x44440000,0x4444eeee,0xa0a0aaaa,0xc4c4cccc,0xf500ff00,0xf5f50000,0xdcdcfcfc,0x5454fcfc,0xd5d5ffff,0xaa00aaaa,0xcc44cccc,0xff550000,0x5544ffcc,0xf555ffff,0xff55ff00,0x5555aaaa,0x5555cccc,0x5555ff00,0x4040c0c,0x37373f3f,0x15153f3f,0x5550fff,0x8888cccc,0xb0b0f0f0,0xbb00ff00,0xbbbb0000,0xf0f0fcfc,0xc0c0cccc,0xf300ff00,0xf3f30000,0xff30fff0,0x3030fcfc,0xcc00cccc,0xff330000,0xf3f0fff0,0x3330fff0,0xf333ffff,0xbbbbaaaa,0xff33ff00,0x3333aaaa,0x3333ff00,0xc0c,0x3000f00,0x57575f5f,0x3330fff,0x44444c4c,0x55005f00,0x3333333f,0xceceeeee,0xaeaeeeee,0xc0cfcfc,0xf0affaa,0xf0fcccc,0xf0ff0f0,0xf0fff00,0xf3f3f3ff,0x303030f,0xa0a0aaa,0xc0c0ccc,0x555f5f5f,0xf0f0f0e,0x7474fcfc,0x7777ff00,0x404fcfc,0x505ff00,0x404fefe,0x5f5c5f5c,0xe4e4ecec,0x4444ecec,0x54545c5c,0x303ff00,0x303fcfc,0x30333ff,0x444cccc,0x44444ccc,0xf0f5f00,0xfff4fffc,0xf4f0fcf0,0xf4f4f0f0,0xff44ff00,0xf4f4cccc,0xf4f4fefe,0x5454fefe,0x5555eeee,0xf5f5ff00,0x5554fffc,0x5555fcfc,0x5555ffaa,0xf5f4fffc,0x5555cc00,0x5555fff0,0xc444cccc,0xf5f5fcfc,0x5544ff00,0x5454cccc,0xf5f5fff0,0xe4e4cccc,0xfbfbaaaa,0x7744ff00,0xaaaaaeae,0xabaaafaa,0x55555f00,0x55555c5c,0x55555f50]
def g10u2p0 := bank g10u2x 12 1 12 #[0xfa0]
def g10u2p1 := bank g10u2x 11 22 17 #[0x87d33fe85df4cdfa367d2afe895f4a9fa147d29fe88df485fa127d20fe845f461f91,0x2bf494fa6a5d2cfe8e5f4d1fa2]
def g10u2p2 := bank g10u2x 10 399 29 #[0x1200fc908007e580837f226801f960e00fc986007e542803f241001f950600fc902007e500833f220019f913000fca0105fe44002ff225801f93,0x2a00fca94007e5ca00372c4c01f942400fcb91007e4c8003f2e3c01f921c00fcb81077e44003bf227001f971a00fca0c007e585803f262801f96,0x44017d38008be988005f4e4002ea61c017d38c00be980043f460020fa510017d30207fe8c003ff467802fa5000f7d20600be943005d481002fa5,0x613fd08009fe853007f4c0026fa50c01fd280097e840049f480803fa40401f918200fa8ca005f4e5002ba626017d21200be9c1047f460023fa3,0x2801dd31200fe9c8807f464003fa71e01fd10e00fe9c7007e4c0c29fa10014fd0a800fe9c0051f4c3003fa61601fd18a00fe984807f442003fa6,0x24027d390013e9c7009f4e3804f2608167d2000b3e915809f4c002bfa518027d30a013e984009f4c002afa23c027d286013e94a807f4a5003fa7,0xc02ed204017c90200bb480805fa46002fd2000c3e8d800bd460030ea20a17fc8800bfe44a809f4a5004fa728025d3040bbe90005df48002dfa6,0x1a7d0b3017e9c0067f4ccc057a60019bd28c017e98580bf462805fa61202fd108017e980065f42c405fa60018fd2b1016e9400637481805fa5,0x6c037d3000dbe94600df4c2806fa610037d3060d7e84006bf427806fa52a02fd294017e9ca00b74c4805fa72202fd190017e9c780bf443805fa7,0x1dfd1870ebe440075f225406fa528037d39401ae983073f480039fa470037d3800e3e98900df4e4006fa720037530e01be9c306ff480037fa4,0x2803fd39401ee98900ff4e4407fa32003fd3800ffe89f00ff4e003efa61c03fd3800f7e880079f4a2007fa60c03fd28601fa90300fb480807fa4,0x1004f9288026e943013f4a1009fa50022fd200113e8c4087f4a0043fa500217d314022e989011f4e4008fa71c047d380107e8c0081f443008ba5,0x24fd1b602be985091f420048fa118057d314027e9ca01374c4809fa72204fd190027e9c7813f443809fa70023fd0c6027e9c008df4c2009fa6,0x1405dd28802ee943017f4a180bea40026fd20402fe941017d47300bfa400267d18a12fe940097f4a004afa628055d31202be9c8015f4e380afa7,0x20067d38e033e9c00a3f44d80cfa618287d080143e84a01774c480bfa72205fd19002fe9c009ff45380bfa700277d30e02fe9c601774a280bea5,0x24073d31003be9ca01b74c480dfa7002bfd1d6037e9c00adf4c400dfa71c06fd386037e9400abf480054fa40029fd28014be98a01974c480cfa7,0xb807f5180173a8878b7f22005bf911c2d7d20016be92101df4e3859fa3002cfd1ad03be9c70b1f440058fa244077d39403be9ca01d74c480efa7,0x1007fd30f11fe86f01ff4c005efa5bc07dd28017ae90381ff46180ffa50807fd28f0d3e86e81ff4a005dfa40407fd20f0a7e86e01ff48005cfa3,0x28085d312043e9ca81ff4a500ffa72807dd31303fe90901ff4e440ffa32007fd38e03fe9c701fe4c380f7a61a07fd20c03fe98581ff46280ffa6,0x408fd2110a7e871823f480063fa322317c88018be4480c3f480061fa494087d390183e8c00c1f46e010fa7202ffd08017fe851021f4e5010fa7,0x1c08fd38e045e986823f483011fa61408fd31113fe8b2823f4c0065fa5ca08dd280196e904023f4c1811fa5221ffd164047e9400c9f481011fa5,0x2433fd10019fe89c025f4e4866fa100337d0ad04be9ca025f4e5012ba62a08fd294047e9ca02374c4c11fa42408fd390047e9c8023d4c40117a6,0x365d20a04fe984027f4c1813fa5d609fd2eb04fa9000d7f48006bea3d409f92001abe9000d5e464c69f910034fc8921a3e9000d1f494812fa7,0x36fd0941bee8e902974c506eba2940a5d3141b6e86102974c5013fa72809dd31204fe9c9027b4c48137a62009fd38e04fe9c00d9f4bb013ba5,0x14057e9ca02b74c50157a6240afd390057e9c702bf4e38157a6100afd3001cbe9400e3f4bc015fa600387d2801bfe8c00ddf44506dfa1]
def g10u2p3 := bank g10u2x 9 1478 41 #[0x180bfcb0000b05fe4c000502ff2c0002417f92000100bfcb000171e3e44003b82ff2c0001817f950000a0bf880000205fe5000000edf22001d417f940a02c00dcb80074007e4c140b003f2e001cc01f92,0x360bfc90001905fe48003a803f280005817f120002a0bfca8001405fe5c000a02f72c0004817f97000220bfc98001005fe5c000782ff240003817f970001c0bf8b000171ebe4400000f5f22001e417f97,0x80cfca80006067e400001833f240000819f94000040cf49800191dbe44003e833f261406001b97000f800fca0007b006e50280082f72e0e00417f170003a0bfc9000011ebe44003c803f2e0a00417f97,0x280cdcb00013067e500009033f2e0004419f93000200cfcb80010067a580007833f240003819f97000323ffc8800001ffe44003f033f2e0003019f96000160cf4980008067e580003833d200001419f92,0x70020cfcc0041d067e48000e833f240007019f97008323ffc8800011ffe44003f003f2e0006819f960010000fcb00006007e540400833d280006019f94000300cf4980016067e4c003e803f260005019f97,0x4600fca00022007e5c2001003d2e0e00801f980004000fcb02002007e5c000f003f2a0600801e950000440fc880001207e440000103f221400419b97090020cfcc04401067e502000833d2e0f00419f93,0xa00800dcb8002e007e542402003b2e0e01001f170500800fcb8000005fe442801803f301400c01b970700600f8b80029007e480014003f2e0a00c01f970a00400fcc05002006e5c2401003f300208c01f94,0x900c00ecb84006007a5c1c03003f30000d801f960600c00ecb00001067e440000033f221401401b970006600fcb80033005e581402803f2e000c401b950300a00eca810050074500018003f28000c001e93,0x88020dfca0380106fe60000e837f240021801f970010a00fca00084007e4c0041803f2c0020801f930010400f4985007006e5c001f003f2e1401801b970307200fca80039007e54001c003f2e1201801f98,0x9600fcb0004a007e5c280500372e1202801f980701400fcc02848007e480000911f220000088f910a01200dcb80046007e5c0022003f280010c01f960801000fcc03808007e600020003f260000087f91,0x1140efc980089007e4c280e00372e0015801f97000aa00fca8380c007e600028003f241402c01b970881600fca0004e007e5c1c05803f300a02c01b960401600dcb0004d0076500405803d280a12c01f96,0x140efcb00009077e48000403bf2c000748df91001180efcb0008c076e54000383bf26000181df950000a0efc900004077e54000903bf200000c1df92000040efca0001d1ffe44004583bf28000747af91,0x458020efca8008b007e50000b03bf26000541df95000280efcb80014076e58000983bf200004c1d790000220efc980010077e5c000783bf24000381df970001c0ebcb0000d077e50000603bf2c0002c1df93,0xa01c00dcb8480e005e5c2007003f30140041db97080020efcc03801075e5c000e03bf2e000701d796050020efcb8001a077e59180083b72c0023001b95030020efcb00012007e5c040083bf2a000601df94,0x301e00fcb0005d007e54ba07803b2a0017401d940101e00fca9700f007e54002e003f285c03c01e94000b800f498000f1ebe448407003f300016001f931101c00fcc0000e23be44000011df221403801f98,0xc800eca00811007e5400088fff22000408ff910000247fc88000023fe442808003f301404001b970902000fcc0500f007e60280780372e1003c01f980701e00f8b8280f007e5cbc0780372c0017801b95,0x20efc880000077e44280900372e1404401f980a02200dcb84011007e601c08802f2e0c04401f970502200fcb99411007e5cca0880372c0019401b950402200fcb81811007e580032003f2a6404401d95,0xda00fc900000243e4428370037264a05001b970a0da00dc900014242e44280980372e1204c01d970902600acb0006c006e540035803f2a001ac01e94000d400f8a00067007e4c7009003f300019801f92,0x900c017538002201ba981c03005d4e0801802ea60000c18750000000c3a880c0106bc401401002ba70005c017d28380400bc9c0010009f4c0801002f26000000f7d204015007e600038803f2c001b801f93,0xc0fed200000253e44280f00574e000501eba60003c49fd20000024fe900000125f4c000481efa7000200f7530000e07be9c0000123f4a1401802ba70a00c017538500600aa980c1c805d48000e002ea6,0x2810dd30000025fe980007043f4e0000096fa500024107d38000e083e9c2404005f500008808fa708010017538300800ae98280103f74e0025402fa70003c0fed200002253e44000a03f74c0000095fa6,0x28115d30001208be9c00080b9d40000005cea2080042ff100501000aa982408005d4e0000022fa6000042c7500500e00ae9c2407004f4e000880efa70801c017538500c00ae9c1c06005f500000851ea0,0x300411f5280002263e44000a04774c0004023ea60002011bd30000e08de980006047f4c0026823ba5000004d5d200000267e900003047f4a0000011fa2000b811f500000003fe840011931f220000098f91,0x29028015d380014272e8c28010dd5401404c02ba70000434fc80000026fe8c0049025f4e3804802ea709004337900000219bc80280900574e00088237a60800411b530009a00ae94000f047f4a0026402fa5,0x505d20000027fe44000a049f4e0005024ba6000004f7d200000277e980007049e4c0002824fa600000037d20380200fc9c0014005f4e1400803b260a00401d530002800ba9800010ddd40141bc02ba4,0xa401fd38500c00ee9c1c06007e4e0013003f230701001f938001409ee980000147f4c0002027ba500000517d28000e09be9c280300774e0e01803f2700050037d38003600fe980000143f4c00000a17a5,0x700614b9300003293e44000a05374c0003829f260001c14bd3000a60a6e94000014d7480001829fa50000052fd200029293e440000149f220003803f2000000087d30000003be98000a05174c00048287a6,0x547d09481400ee9c000a15174200000a7fa10702201b9300028045e98003280774a0018c03f2300006317c80380f00dc980000053f420000c5bf902101c01f938880e00fc9c280700764c1203803726,0xa014025d38480a013ea01c05009f500e02804f270701002793800140aae980000155f4400000a9fa60001c157930501e012e9c1c0f009e4e0024404fa60a00c025d383806013c9c001b009f4c0e05403726,0x357918380416748000020b3a402203804f270a01c027938500e012c982407008e4c1003804f2700028165d3000080b2e941c15809e4e00000abfa50001c15fd38380c013c9c00020a1e400012804fa7,0x1c177930000e0b9e98005705d74a00000aeba40015a17752000002b7a8c003505de40000182efa50005c567c8800002b3e4400000bbf480001066f200a020027d405010012e9c8407009e4e000386af20,0x587488002f05fc441c0a808e4c00000affa400008377d0000142bee9028020dd7404a05004ba70a008171d3038040b9c98000f05df4a00010acf9100028175d3000140b9e98000a05c74a000482e7a6,0x59bc88000c0bfe58000585ff26000282ff960001217fc9000080bfe580017965f22000bcb2b910000c17fca800060bf650000205fb28000bcb1d910000417fca0002f2c3e440000161f22000bcb0e91,0x300a17eca800300bfe50001805fd2600014b0f910000a58748800150bfe54000a05ff2e000502fb960002417fcb800110bfe4c000805ff2e0003c2ff920001c17fcb8002f2cfe440000167f22000bcb3791,0x621855201830017290000a061d4c0005030aa50002418753000302d7a88005a061d4c0003830ea60001018752850050bee5c001985ff2e000cc2f7960000a59fc8800052cde44001885ff2c000c42fb95,0x3c02ed205030016e9c0019861f4e000cc307a600062185d280006017680000a06174c0004830fa7000005afd1800002d3e980008061d4c0003830fa70a06002d53000330c3a980019860d4a000c430ea5,0x307202ed2040060172981c0300bb4e3301805da71980c02ad30d806017698620300b34a1401005b26000660279300033011c94140200be4c14010059a60a00402dd38003300be9c0019804f4c000c402ba5,0x6618dd3000330c4e94000016d74a0004831ba60002018dd30000e0c6e9800188a17401401805ba70900c02ed38003301be9c001980cf4c000d805fa60600c02ed30003101ae94280300bb4e14018059a6,0x901402fd40003302be9c0019814f4c000cc097a60008a02ed200033023e9c0019810f4c0005032ba6000005c7d3000002e1e94000016fd44000cc31fa70006618bd30000e0c7e9c00000a1f42002d805ba6,0x2419bd0000332e9e88005a066f4c000cc667a00001c19bd000033033e9c0019818f4c1402c05ba70009c02fd38003302fe9c0019816f4c0602c05ca40009a02ed2000002e7e8c002500bf4e1402805ba7,0x16c19fd3800b60cee980000025f4c00000bafa20016819fd38000019be84000a067f4e0005033ba60002819bd3000140cce940008067f4e00040337a65b066029d3000332ede90005b066f4c002d8333a5,0x6208dd2800640176900018023d4600000bffa30000a317c805010016e9c001981ef4c000c40fba50201e02e920005d017690001801fd46000145bf90000005f5d2000002f7a880000179f22140cc053a6,0x700c1af938000630fe84006100df4e000d835fa60003c1af92000140d6e98000706be4c00000c3fa100000617d30009301be94001982af4c00000c1fa50a0dc02dd192814016e9c000a181742000cc117a6,0x62fd3000140dae98000906df4e0003836fa70006c627d08380c01bea000030a1f400012c06fa607014037d4000000dbe94002180df4c1002006ea707010037d4000061076800003081d401401835ba7,0xc2ced00880e01ba9c280700df501403806ba700070077d38480e019e9c200700dd4e0e01837fa80006c1bdd2800140dee98000706ff4e0002037ba50018c037d30383601bea0001b18df4a00000c6fa5,0x70097d3800000e3e9800030c1b401404006ba70002035f50000061afa8000000d7d461001860ca00a020037538501001aa98240800dd4e4203806fa80000c63fd20000031fe90004901df4e0e01859da0,0x1c1cbd3000ca0e6e9400001957480003039fa6000d61cf5000000327e900003073f4a000e4c8f9100000647c8800140e2e9800030c9f400000064fa40000c33fd00000619fa8000030cdf401404806ba7,0x700c1cbd3800360e7e99940307374c0032806ba50003c1cfd280006047e800c35873d480032406fa503072647c880006323e44000a07374c00050397a6000281c9d2800120e5e980008073d4c00040397a6,0x702a033d380000333e94003880dd4a000186eea00000c36fd00001432ee90006282974c140186eaa00a00c36dd0050060e6e9c280307274c000e039fa7000701cbd3048060e5e9c2003073d4e10018396a6,0xe677c8800140ebe5c000a07572c000483af97000221d7c9800100ebe5c0007875f20000383af9700074677c88000033be440004075f2c000183af95000041d7ca00000337e44001c02bf4e1005406ea7,0x7c073d30000034be9800001a4f4a00000d1f220001c1e7d38480601f69c001f00df4e000f806ea60a00403dd38003e00be9c000a07774c00000d0fa30000067fd30000e0efc98280387572e000f83af97,0x1c207d38000c102e94200601174e0e03008ba70000018dd200008142e80000a1af7440001c62f90000006b5d200000357c8800001a9f22140f8073a60000033fd10000034fe84000a07d74c000503e3a5,0xbc21dd000000377e9400000bd748000206dba0000006e7d28000819bc8000040c3740000205aba000084077d38500e022e9c2407010f4e00000dbfa6000006d7c880012103e9c00001b3f4400000d8fa6,0x8c045d305006026e9c002300df4e0801809ba60002822dd300008116e94000a08974c0004844fa700000707d18000037fe980008089d4c0003844fa7000006f7d200006113a90000a08774c00038437a6,0x8c08bd300065026e9400048c5f20001180f7a6000bc04dd28000916fe40000708ef4c00000e1ea20002804dd000000052e9400000dbf420005046ba000024233d303808027c9c0023011f4e0010809ba6,0x142cfd00b40e02bea0002501df4e140380aba70901c057d40480e029e9c00001cdf4c00000e5f910706c057d400036123e9800051c9f480005048ba60001c247930000038fe8400001c5f4c0e0300afa8,0x6c25fd3000e902be98000a09774c000404b7a60001c25bd30006512ee8000001d3f4a0000065ba40001437550000003a3e940062825f4e1202866fa000094097d38501202ae9c007381df4e0e02859fa0,0x5605dd28280402ee98280101754c120080bea70009c017530380202fa9c180101754a080080baa50003c05f520004d00ba900075017f4e001384cfa700028265d3000003afe8c00001d5f4c000404cfa7,0x6c05dd28280602ea94280301754c060e40bea40009c037530380602fa9c6c0301754a080180baa50002826dd3000003bbe98000409b74a00000edfa100000767c88500402ee9c0027009f4e0e0100bf27,0x2101c05dd38500e02ee9c2407016f4e001380efa7000a405dd30004e032e981c0601774e0e0280bea70901405dd38004e02ae981c0501774e120200bba70009c045d30380802ee9c002700df4e0e0180bfa8,0x1e0067d380036143e98000a0a174c0004050fa700000787d30004e045e98180881774c0a0440baa50302205f528006402fe9400058c5f20000384f7a60000077fd0800ea13be9c000a09d740000484e7a6,0x1833fd005010032e9c00001e9f4a003cc0efa72101c065d38380c16768000060b3b40220380cfa8000a4077d38500e032e9c2407018f4e100380cfa800000797d30000e147e9c00001e3f220e0d80cfa8,0xac083d300056039e98002b00df4e0005055ba6000007bfd200012157e9c00080abd4c0003855fa7000282a5d3000003dbe9000070a9e4c0005053ba60001c29bd3000003d7e8400000d9748000306eba0,0x29024073d38000e19de80700901cf4e12038667200001c333d010812039e9c0000051f4c0003861fa00001c2ff900501003ae9c240801cf4e00000fbea3000007d791800003e7e8800001f1f420005056ba0,0xa044075d384822039e9c000008df4c000386efa00001c36f901481403ae9c28070dd7404a0500eba70a01c36d901081403ae9c0000067f4c0003866f200a024073d385012038e980000066f4a00038687a0,0x1c807d20000e403a8c00071fff220005059fa7000282cdd30001216769800002037480000100ea3000007ffc880022163e9c0007022f4000038fefa5000202c753000003f7e9000071f9f480010822fa7,0xb6837c88000041be44002da0dd220000106e910020a2dfca0005b413e44002da09e22001085afa70001c0abd00000e40fe94000a0b574c0003902fa2000842cfd38480e1656980007203f4a0003901ba4,0xb685bc88000d16fe5000060b7f2c0002c5bf93000142dfcb0000816fe58002da15f220016d0ab91002122dfcb0000716fe4c00030b7f2a000105bf95000b6847c88010716fe54000020ff28000085bf94,0xb82df498000f41be441e2da0dd220003d06e91078b6827888001516fe54000a0b7f2e000505bb96000262dfca0001216fe5c00088b7f26000405bf970001e2dfc90000e16fe5c00070b7e2c0016d0bf91,0x2182e7520500f16ee5c1c078b7e2e0f16d0b7910008e2dfc90005e16fe58bc078b772c001785bb95078b6855c88180f16fe58001a0b7f24001745bf950020e07fca8002916fe48002e0b7f285c03c5be94,0xba2e7d280012173e9c0000047f46000385cfa700000867d200006173a90282e01f54c0e1700fe26070b807b531785c03ea94002f0b95490c1700fea5000ba2e75200014172a9400090b9d4c000385cea6,0x2182efd280006177e94002ea1bf22000010df910a00407dd38002203fe9c200101fd4e0e0080ff270003c07fd28180203fa94002e805f4a0017829ba50014c07dd28000f293e44008601ff4a061700fea5,0x2f00c07dd30005e01ae941c0201ee4c002f80fba50017a07f518000f2f3e44002f0bb74a0003d0df91000282efd380014176e98000005df48000405dfa70001c2ef930000e175e9800050bbf4c000010efa2,0x21fd28000e17be9c000a01f7400e1780fb26070bc079d30001217ae9800080bd74c000385eba6000bc36dd00000043fe8c280301f74e000e00ffa70800c07f538380603fc9c1c0301ef4e000d80ffa6,0xa01c07b930500e03cc94240701ee4c420380f7a71101c07bd380000443e90002901ff4e140300fba70701807f938004e03de98002601fe46001080ffa70a01007dd38380803fc9c1c0401ee4c003840fea3,0xd807dd28006b03fa90003501fe480003c69f900702207b930006503ee94002f02374a0018c0ff230001e317c80501003ce98280701ef4e140380f3a60801c07bd39080e03fc9c440701fe4e140380fb26,0x88fc885038042e9c000a0bf74c000004efa629028085d3850101baa80000007df4c0004067ea000020337d005012042e9c2809020f4e14048103a6000e007f929481403ee9c840a01f74e1404c0f3a6,0xc48cdc88011818be5800030c5f2a0001062f95000c48bfc88011618be54000022df280000862f94000c48afc880062457a440031229f220044c62f9300020897d280010447e44000a0c174c0004860da6,0x2a317ca8001418be5c000a0c572c0004c62f9400024317cb8001118be4c00080c5f2e0003862f970001c313cb0006246be440031234f220003462f9400018317cb0000a18be5800040c5f2c0018919f91,0xa022315cb83811189e5c2231234f220c04462f970009e317c98006518be58ca088c572c0019462b95088c48cdc88181118be58001f8c5f260019062f950022c08fca84462457a4400148c5f240018c62f94,0x8dfc883804045c980015823f4c00088117a6000ca015d28001e047e940c01023d4a0019002fa50702214b93000650a6e94005302374a0018c29f2300022527c88001418ee9800080c7f4e0004063ea6,0x23a08fd300065193e9800328c974a000451bf9100028327d380014192e980000073f480004064fa700020327530000e191e98008e8c9f4c0003064fa600014327d300008193e980000239f42001911bf91,0x8e8ca08dd300012196e9800080cb74c0003865ba6000ca8f5d083008046e98280302374e000e011fa70800c08f5383806045e9c001b023f4c6501811ba6000ca035d2800d6046e94006a823e4600044d4f91,0x801c08bd39080e045e9c4407022f4e000011ffa4000a408fd38500c046e9c2006023d4e0e030117a7060ca08dd30000012fe9400070cbf4e000011efa10002808dd004065046a98203282274c0e194113a6,0x24377d0050121be68028090dd7404a05012ba72902808dd385013044e98003602374a0019413ba5000d608f520006a047c9000088d3f2014040113a60902008bd385010046a982807022f4e14038113a6,0xa4337d38003819be9c00168cde4c0004922ba40002490fd180012487a880009241f220005066fa700028335d30012219ae9400002457480048466ea30000090f5100066483e440000241f220000056fa6,0xd293fc88000049fe440034a4fd220000127e9100000937c88006949bc44000024de220004925fa500024927d10005219fe9c001c0cff4e0004923f910002833dd30006748fe440000247f22140e012ba7,0x2693fc88001349fa440009a4de220005069f970002834dcb000121a7e5c00090d3b2c0004069f970001c34fcb80069077e44003483af220002869f960001034fcb000694a6e4400030d3f2a001a528d91,0x28357d3800141aae9800040d5e4a000506af260002835592800121abc9800090d4e4a000406af260025435792800061abc9028098d372e1204c69d97000d834dca8006b1a7e5400358d3d28001a869f14,0xd8035d28506b04ea98243582794c001b06baa40002835dd3000121afe9c00070d7f4e000506bea60002835d52800121afa9800070d7d4c000206bea50a0d409d930486a04f49800360d5648001ac6ae23,0x28985d2000144bee8c000a25d722000512dba10008436dd3000144b2e90000a25774614048133a60a02409cd30000e1b3e9c000a027740121b0139a600024365d3000101b2e9800070d974c1401813ba7,0x9a7d0800121c7e9c00070e3f4e0005070fa700028385d3000004c7e440000261f48000012ef910002836dd3000004b3e90000a2677480005132ba40002898dc8800143d6e8400290dd74c001286eaa5,0x280702af4e10038157a72101c0abd38880e055e9c00080e5f4e00038727a6]
def g10u2p4 := bank g10u2x 8 1372 50 #[0x380605fc5c00000d817f96000300605f658001401417b16000003305fc5800000cc17715000180505f450001400817b97000380205fc5c000005076b96000000e1dbc58000000135f91000507505ee5c000e1d417f170000000077e40000005888f90,0x1361eba4c000003817f10000380c05fc5c000014017f12000500b05ee5c000013817f97000380b05fc5c000013417d94000004a05fe5c001402817b97000480a05fe60000e02817f17000380805fc5c000e1dc17f17000500605ee5c001201817d97,0x381105dc58000019017d94000501005ee5c00000007af91001080e05fc5c002203817f17000500e05fc5c001403817b16000480e05dc58001003817f17000005d05f65000000507ab96000000e1ebc5800004dc7ab9500000061ebe5400001747ad90,0xe0280105fc60000e06c17f17000008605fe5c000021017f12000501905ee5c000e06417f170000079067e5c00001f417f120000000207e44001405817b16000281605fc58000000138f91000506e05ee4c004a05017b9700000144e2e44000019817f12,0x61ffe40001400819b970005002067a5c001400819a960004802067a5c000008819e960003802067a5c00001f476f12000507d066e5c000000819e90000013a006e5000004e401b96000381d05dc5800001e41d796000281d05fe5c000017401d94,0x10067a40000e03019f98000500b066a58000013819e96000380b067a5c000802c19a950004008067a5c001401c19a96000003e067a58001401419b970000033067e5c00000cc197960000030067a40001401019b970003804067c5c001201819d97,0x1ffe44001404019a960004810067a5c000017419f95000880e067a5c001403819b97000480e065e5c001003819e97000007e1fde58000019019f95000006406765000000507fb96000000e1fde5800000307ff96000013b1fee5400001907fd90,0x6400765000000008ff91000507e006e5c000e20001f98000480600765c500200419a970005018066a5800001ec19a930005016066e5c00141f401b97000506e066a4c00000513cb91000006b067a4000001a819f140000067067a4c001404819b97,0x12207e5c000004081e96000000e207e5c00000013df91000000b207a40501000419a970017401067654007d03c01f13000381d065e5c00001f81d7960000012067e5c00000181df90000081d067a5000001f41df93000501c066e5c006400419d95,0x5002242e4000000081df900026402007654000026401d9400000004ffe44001408801b97000000223fa40501000801a970003820007e6000000013ef91000481e00765c500600801a97120180200725c001400881b97000001d207e40000005081b96,0xa0100500745800140c001b970005030006a5800140b801396000482e005658000419801d101203804005458480a01001d980e02804007c60000001088f90000001405ee58000029401d940000000503e4400021b801e90000509c006e5050021b801a90,0xe03006007660000614001d900000014066e58000003819f970005033004e5800b60cc013960000033075e40003302801f98000cc0a005e5c500601401997000cc0600765c003301801596000c406006654500401401916000cc04007458003301001515,0x86075e5800002101df930003885007e60000050401f97000503e004e5848060e4015970005039004e5800120e4015960001864007640000619801d9000048060776405012018019971404006006a5c481001801c97120380600565c000e0d801f98,0x1280e007e60500e02801b98120380a005e60000e00488f980000144007e4c000005088b960000012223e5c000003888f97000000050fe44001411001b97000000e21fe5c000000142f91000000b21ee40008604401797001900106f654000e0741b797,0x13811005e5c281102c01a96001900b007654000000146f91001380a006e5c380a02c01b980013808006e5c001413401996000204d006654500202c01a970013802007a5c004d00801c940000000517e44000a1b801a900039c0e007e60000e0288ef90,0x8c1fee5400004ec1db950000064077650000e22c1d7970000038077e5c000622c1de95000088b077a50000e0747a716000008c1eae5400004dc1db95000005d07765000004d81de93000008a1ebc4800000381d7900000147077e50000002c90b90,0x100507745000000c01de93000002e075e54000e0101d7160002804077e5c001204c1d5900003803075c5800000a01d7960005002076e5c00000881df970004002077a5c000e0081d7970000020077e58008c0081db96000001e077e5400060081de95,0x46075e58000e0201d797000388c075e5c00000501db90000388c074e5800140181db970001839075e5400000e41d7950004006077a5c000e0181d7970000036077e58000c0181dd960023006076e58000a0141df970000031076e5400060141dd95,0x5010074e58000e03c1d716000005e076e5400001701de93000500e075e5c00140381d396000400e075e5c00420381d797000880e075e5c000e0301d797000004e075e58000e02c1d797000200b076e5800001341dd94000080b077a50000e0281d797,0x500e242e4000000388ff901404001074e5c00140701d3960e02801075e6000002081de93000708c074e5800001ec1db940002816077e5c001404c1d396000006c076e5400001ac1de94000006a077c50008c04c1d396000006a075c5000001941db95,0x405d00765c000e17401d16000285d007658010c17401d950017402007654005d17001d95001745c00725000001787ab95000005c1eba4c000003948f91000000e4ffe44004208801f98000386e007e40000003890f90140386e006e41281403801b98,0x47464007658000a19001d960002064007658006400801d9500000651fee5400000508fb96000001223fe4050101b801a901404810004e5c501003c01397140380f005c5c500e03c01316000185d007654005e17401995000505d00765c001417401996,0x486b00765c00141ac01a96000486b00725800141a801b16000486a00745800121a801515000008c076e545010044013970004065006e5c000c19001d960019464007658006519001995000506400765c001419001996000406400765c000e19001596,0x1802323a4000140e002aa6000502201aa98001401830aa600000140c2a9400140b8023a600000022b3e40000e08004f270000130007650004a1b801a960005130006650000005145b91000512b006e5000001b890b93140481300465800141ac01b97,0x1404810008a98000c0086eaa0000480e081e9c001400894b97000000252be440000050953a5000500607e698000005094b96000000052be44000007949f91000001424ce94000000149f91000501007aa98000003891fa70005006272a8050060e4022a6,0x53be44000000062f90000000016fe40000026898b95000005c263a40000005098b96000000e261e5800002614d791000000c263e5800002614cb910000006263e5400000014bf940000098457a44000008866f200005012088e98001000866e20,0x547e4400000092ee9000050024c6e4000520086eaa600050024baa40001400869b970000000543e44000000927e90000000249bc4000000014ff910004802483c40001400866b260000002483c4000000094ef91000001e263e54000600898e95,0xa6292e5400000a506e900000014292e580000038a4f1600000a4555e44000029154b910000006293e54000000153f94000000041be44000029106e91000000041ba44000029114f11000000054be4400000015279100000002c3a4400000509e3a5,0x2804167480004a03804f27140380a012c9c480e028047270000000567e44000e24404f270003836013c9c000000158f910000014562e44000000157f910003803189c5800000a0627960000000293e44000000d06e90000500e0a4c94000000156f91,0x437e44000001120f1014040041baa8000000506ab200010804167498000e010ffd10000500416749800140105992500000043ff440004208804f2700038041bbc80500e0106eb204a0500e012c9c000a0106eaa00039c0e013c9c380a01059d20,0x502e2b0e5800002b8acb9500000ad2b3a5000001a8acf10000002e56ba440000050acb9600000142b1e580000050ac395000000e2b3c5800002b15bb9100000062b3e54000000107f94000000056be4400002b15ae91000000056ba4400002b104f11,0x502f05ec5800060bc17d1400000044bbe40004a0106eaa600050044bae4000140782e3a600050042b0e580000078acf95000000456be4400000115ae91000500e0b8c9400000502e3a000050ad0b8a940000050adaa5000506a0b8c9400140182e3a6,0x102c3a580000038b0f970000000577e4400140bcb0a9600000b32c3a4800002ccb069200000b22c2a4800060bcb0c9400000142c2a540000048b0e96000000f2c3a480000038b0e9600000b0577a440000570b0e9600000062c3a500000008b0e93,0x18390bf65000100182fc9600038060bf65c00360182fd96000002f58364400140102f996000502f2c6658000057c2fd9400050020bee5c00000782fd94000000057be4400140bcb0b9700000060bf6400000050b0b9600000122c3e5c0000044b0e93,0x4a0bfe5c00140282fb97000480a0bfe6000001142fd94000000058be4400002ccb2b9200000b32c8e4800005842fb96000182f2ca65400140182fb9700048060bf65c00000d82ff9600030060bf658000000160f9100050060bf65c00140182f996,0x62cfe540000008b3f94005902f2cce5800060bcb359500001642cce540000018b379500000122cde580000008b379400000b3575e44000058cb379400000b31e9e440000038b3796000500b0bee5c00001382ff97000180b0bf25000001342fd94,0x59fe4400001902fd94000000059be4400140402fb97000100f0bf45000001742fd940000000597e4400140bcb339600001640bee5400060bcb3d9500000142cee580000050b339500000112cde4c0000040b3796000000f2cde400000590b3b95,0x18300bf2500014014b0b9700000332c3e5c00000ccb079600050052c2a5800000ccb0e9600000332c1a5400000c4b0a9400018052c325000000c0b0e9000000005a3e4400141b82fb9300128140bee5c000005168b91000002f5a2e44000000168b91,0x312cee540006014b3d9500000302cfa4c00000c4b339500590052cce580006014b359500000302cda4c00000ccb379000000b60bee5850060142f997000cc060bf65c00330182f596000c4060be654000001560d9100050300bee5c00140c02fa96,0xcc0a013c9c003302804726000501e0166980014018059a600000005a7e4400140cc302a5002d8330c0a9400002d830aa5140183001629800000c169e9100000055a2e440000000b3f9100050330bce5800b60cc2f39600000002cde440014014b3396,0x142e0e800000050b7aa500000b60cce9400140cc063a6002d833018e9800000cc36fa700000330d9e9850061b8058a0140183901469800360e405da600018053236405010018058a6140cc0601469ad833018051a6002d80601669800b60cc04325,0x50b40cce98000000120f9100050100cce9800b6040333a600000335b1e4400b62d0333a60000033481e400000138337a6000016b0cde98500602c058a6060e40b017290004e01805ca6360180b01629400000016bfa600000005abe4400120cc0a7a0,0x145c6a88000005170b9100000005bfe4400000cc62796000003118ae5400000c062e9300000005bbe4800000cc5b796000003116ee5400040145bd14000003016fa4c000001506e9000000005b7a44000000126f1100000005b3e4400002d8b4ba6,0x383616768000000d859da000000c503be9c001403836ba7000480e0d9e9c000e0d8c4f2700001730dbe9c000003836fa7000000636b640000001972f9100038360d7c9c000030836fa700000005cbe44000001949f91001286e016a9800140152eb90,0x141aea805012040062a6001080616769c000e018ffd90000500616769c0014018599a600000063ff640004208806ea700038061bba8000c50500eba714038061baa80000e0d837ba70003836319e9c00005d436fa600000361baa8000005d00efa7,0x14321e580000050c83950000012321e580000040c8e960000010321e580000038c8796000000c323e58000032176b910000006323e54000000116f9400000c8457a4400000191bf90000000046fe44000001923f900000006483e4000140186baa6,0x4006321a58000e018c87970000036323e58000602cc8e9000018c85dae440000078c8f9500000c85dfe44000001916f9000018c8457a440000050393a0000506b0e4a9400003286baa40005039320e580000328c8b95000006b323a400000050c8b96,0x38360e5e9c001032806aa6000000618be4050061ac392a600328061aea9400000d8c9fa61401839320e5c00380e4c87970032806322e5800061acc8e940005006322e5c0014018c83960000038323e5c00000e0c87960004806321e5c0010018c8e97,0x633be540000008cef9400000005f3e4400120183ad9700000005efe4400140083ab9700000005ebe440000050cdb96000000e337c58000000179f9100000064bba40000005178b9100000c51baa9400140192ea9000050064aea805010018392a6,0x60be440000000cef91000503e0e8e58001401cce3960000000607e44000005181b910000000603e4400000017ff9100000005fbe4400140e8ce396000017d0eae540000050ceb960000014338e540000044ce790000000e339e5800005f4ceb95,0x39c12039e9c00000018af910000000627e44000011862796000004616de58000002506e900000000623e44001401844aa60000008483c40000000187f91000000061be44000005185b91000000049fa44000000184f11000000048fe44000000183f91,0x1380800aa9800001381eea600000023b3a4000000018bf91000000a4baa40001202920f90000480a1baa80480e028595a7000380a3ffe40001402859ba7000480a16769c0000028fff90000380a1baa80004a0480e7a7140480e028e9c00c50480e7a7,0x138060e5a9838060e40b6a7000d83902ea9400c90180bea50000006637a8c004e0d806aa60e0d80602ea9c004e02006aa60000000633e440000050ecb9600000083b2e5400001382bba6001380a012e9c380a0100bb27000484e009a98004e03002aa6,0xd81102ea940000138647a6000286402ea94000002d1bf90000004e189e58000c02c62b96000280b18aa54000602c62e95000000063be4400121380a3a6120380a02ce9c0012138083a6000004e0dae98000e0d80bba7001380a01aa98380a0180baa7,0x480e481c40000000192f910000000647e44000000190f91000000063fe4400000312eb90000000c48fe40000e030ffd90000500c1666980000030ffd900010822032e9c000e0306eba0000000e3c7e5c00003c036fa7001380c044e98004e018116a6,0xe189e400042048227a7000000e4bbe4000520386eba7001280e1baa9800141646eba0000500e4bae4000140380f32000000140cce94001403866325000000e483c4000120386e7a0140480e1b8e8128140480e3a7000000e48de40005203866726,0x106413c48005b41904e1200001064138480042048595a60000042403a980000108fff97000480e3fd658000003993f91000000e64fa440052050599a60012814166e9c000005100aa500000143ffe5c0000050ffb9600000123ff658000000193e91,0x10666fa44000066906e95000000441ba50000041999e91000019841ba50000041997e91000000241ba4c00006585b794000019516ee5000006505bf120000106413a48001416d04b16000000e16fc58005b42904b12000185b413c54000041d04f14,0x10841ba48000041d06e94006605b41ba54000005506e94000001441ba58000005106a95000001341ba4c000004906e96000000f41ba40000003906e96000000e41b85400004199ce91000001041ba58000003506e93000000c41ba54000002106e95,0xa41ba54000001d06e93000000641be54000001906e94000000441be54000066106f950000000663e50001416d06a96000385b41b858000042d06e920016d0b419a48000042d06692000010a41ba48005b42906a92000010a41aa48000042506e95,0x1e16fe5400060085be950000000677e44000042d06792000010a41ae48000616d06e95000010841be4800006605bf95000010541ba4c000005106b96000001241be5c000004506e90000000e41be5c000003906f16000000c41be58000002d06e93,0x1a016ee54000067c5be93000019e16fc48000005107b960000107685e50000003907f160000107682e50000041d9fe92000000067fe4800000019fe92000010767bc44000001907f95000500216ee5c00000885bf97000400216fa5c000e0085bf17,0x185b42ae58000041d0ab9500001a716de5800006985be9300001a516fc480000001a4f93000500616ee5c00000e05bf97000400616fa5c000e0185bf17000003616fe580000019a3f91000005b68fe440000001a3f9100001a216fe5000006845b795,0x6a7e5000001485bf97000500c16ee5c000e0305bf17000004e16de5800001305bf1300000006a3e4400001085bf97000500816ee5c000e0205bf17000010b429e48000e16d0ab16000010b42ae48005b42d0a392000010b428e4800000505bb90,0x5c16fa4c00140385b797000500e16ce5800420385bf17000880e16fc5c000016dabf11000500e16ec5800140385b716000500e16cc5400120385b716000505b42ce5800006a85bb95006a85b42ce58000616d0b796000010742de54000e16d0b716,0x6b7e4400520505bb97001081416ee5c0000051adb91000005b6b6e440000001adb91000501316ce5800001b05bb95000006b16fa5000001a85bf14000381116dc5800001945bb95000006316fc4c0000001acf91000501016ce5800001785bb95,0x1785b41aa54000f42906a92000500f41aa58000e03d06e16000004741ba48000017906e95001780f41aa54000017906a94000003441ba48000017506e94006600f41ba54000017106e90001785b412c54005c16d04e130003d0641384800001c05bf15,0x19f03fa4c000017507d9000000a616ee5400004305bf95000185c16fa54005e1705ba95000505c16ea58000e1705be16004305c16fa54000041c5ce94000005b41ba44000017906b95000180f41ba54000017506f95000019803fe54000f42d06692,0x140385c03c89400001710de90000000f6b6e44500e03c5b316001785b42ce58005c16d0b69400000e116fa4c000e1785bb16000005b42ae44000f42d0a392001705b42aa50005e0185bb96000000f68fe4400002f85bb9500000bd16fa4c000017907b95,0x5d6bbe4400000510df970000014436e5800000410df97000000e437c5800000290df960000006437e540000435aef9100000006bbe4400140880f3a6140400203ca98500e0080f3260000002437e400000178a4b95000005c437e40000000098f91,0x6c7e4400520380f726140380c03cc98500e0200f32600000006c3e4450100180f2a6140380603cc98000003d6de91000000f49bc4000001790db9500000002b3e4400140405d3a6000500e175c9800140385d32500000006bfe4400004310df95,0x1b218ba48000005111b96000001244765800140412ea900005010198e98000004120f90000506b03ca9400141a80f325000500f1a4e58000003d27e90000386503cc94000e03c62716000005e18ae5450220380f326420500e03cc9948140380f326,0x1e18be54000600862e950001862457a5400006d862f950005062456a58000e18915696001891a455a48000c18915e960018919456a48000045915e94006d862457a54000044d15e9300001b5189e4c000e44c6271600001b418ae4c00006cc62d93,0x3806189e5c00000d862f9600000626efe44000e01062716000002b18be5800006e862f96000011645f65000006e46279500001b818ae5400006dc62e93000001445ae580000459b9794000000e459e580000459b8b94000000c45be580000459b7e92,0x626ffe44000c02062b960003062466e5800006f862f950003862464e58006246919392000001418ae40000618919b960000116466e5401be18919b960000113466e4c00006f46279600001bc18ba4c001401862b97000003818be5c001001862e97,0x500e188e58001003862797001080e189e5c002203862797000006270de4400141891a39600001c218ae54000070462f120070862468e580000704627930070462469c4c0000704627120000000703e50000014862f97000500c18ae5c000e03062797,0xd518bc4c000047462f96000006545ae54000019116d900019462456a54000e0a46271600000a618ae54005205062b970000062712e44001404c62396000006c18ae5400001ac62e94000006a18bc50000019462b950005010188e58001403862797,0x846fe58000046dc6f91000011b717e4400000091bf9000038650a4c94000e044a47160000065292e54000018ca4f130019462468e58001170462712000306518ae58000e19462396004746518ae58000018919b91001940618ae58000035862b95,0x1404006044a98000004527e900000011613c4400001951bf96000006546ee540000000c8f910005010190e980000001c7f91000011d46fe5800000511bf97000001446ee5800000411bf97000001046fa5800000391b796000000c46fe5800000291bf96,0x12042de440000481cab910000000727e440000481c9e910000000727a4400000492ef9000128121baa9800140492eb90000506b044a9400141a81132500000651aac9000140446939600000651a6e54000004526f100000000723e440012040653a6,0x1cc49bc4c0000049cbf91000005248fe5c00000e123f97000001448ee58000014920f970000038483e5c00000b520f160000012727e440000049c9e910000014486a94000048920b950000121483a4c0000199c9e910000014483e5c000005120b96,0x1271ffa44000004127e96000000649fa50000073527e93000001449ae5800141a526b16000486949b458000007526f12000012949ac48000049d26e12000001449ac54000004926f16000001049bc5800004987af11000000e49bc58000001926f14,0x1d4a6e48000005069b9000050061a6e5c0000001cef9100050694a2658000004869d96000001449ee58000004927f97000000e49fe5c00141a527a96000486949f258000007527e92000012949ea48000005127a95000001249fa58000003927e96,0x6b49bc5000001ad26e13000000074be440000051d2b91000006974ae440000001d2b910000000747e4400001a5d1d9100050121a66580000001d0f910005069074e58000023069b950023069074e5800121a41d596000000073fe4400121a529996,0x50061aac98000004dd2b91000001374764400121b069996000506b1a6a5800121ac69c96000506a1a6c5800121a869d16000006a49fc50001404d27a96000006c49ea5000001a927e13000006b49fa40001404d26b16000481349b45800001b126b14,0x75fe440000001d4f91000001475ae440000051d5b910000014752e4400001492eb96000004a4baa540000051d3b9400050121ace9800140486b2a5000506b1aa89400140486a325]
def g10u2p5 := bank g10u2x 7 524 57 #[0xa0600cd4b000005022066a580000280103352c00380a074177170000002820bf8b00000507d05ec580000943702f52c0000140387a3150024070140bb8b80120380605d45800001c1b02fe2e00380c01817d1700005b0660b98a80140180505e4580000660302fa2c00003301817515,0x660500800e8b80330280400545a40701402002a2e00000e01088f170000010dc4854800000500223ea580000280810352c00000013881e9600002e8fa00e8a00000013a066a4c0000009c83352a005012040192960000270100cd4b00000503e064a540000281983272c0000b60cc19396,0x70ba0ea8a8000138640056580050c80580312a000000039d8f91001c050dc00d4800000480e221e5c0000002710f72c000086190015960000002820ebcb5012040060042580000660503af2000503301801196016c1980c008cb00000cc0607564005b0660200222a0000330101d510,0x94070dc00d4b800000139074e540000283583a52a0000141a81d3150000460d40e98a800013808074e5800009c0103ad2c0050100181d29600000706c0ebcb800e0300607565c0050080283ba2c00380a0101d7170000090d40ea88000005022074e5800a0200103a52c00000e2307a315,0x3824c389000000022483c4000002001241c2000000c0092ea9000000a004a51cb000000014524e5400a00c0119052c000014008ac3960000000dca2d4800140486b00465800a0243580212a0050121a8011150028080c8008cb00140405d00465800a01c2e802a2c00500e17401115,0x2aa8334900000015441aa480000000a20d52000000003906e150000003308374a0000001064538480000000a2a272a0000000015ae9100000a004eb548000005002756c400000a40125d52c00000005150b9600000a00493d4b00000500249ac580000280124162c00000000106e90,0x28020b2374900014038044bac400000140225d52000380a010ffd100028050082cc930000028043ff440007014020dd440000000001c9e9100000014c8354a00000000076ae440000280714862a00000055554392000000000ecfc880000000067fa480000000320dd2000000000198f94,0xa00c561cb00000000076fe44000000032b5d280000142b15a2950000002b6ad54900000001456aa54000000072b5c2a0000006615ae940000002b4827090014040044baa40000084021ffa2c0128140105992600000a0087fe8b0000050043fe45400001c0225de2001280e0106ea26,0xa0045854b00140182f05e4580000940225d52c000014078ac396000000000eefc880000001e56ba50000000173b87220000142b4ac29500000a0d45618a80000502e568a54000000572b55280000001a95ae10000000000ee5c88000000ac770e440000280715862a000000050ac390,0xcb45c800000000077be440000000a2c172c0050061b82f89000000305eb44c80014018390bc65800006c1c85fb2c0050100182f89600000a05eb04cb00000515f0be658000000012d17200000140782f99600000a00c17ccb0000001682c2a48000000b096152a0050060bcb0896,0x1980c5824a8000050302c2a580000943705f52c0050060bcb31960000b200c17cca8000050022cce580b200c1796632c000164008b339600280301617c4b00060e40b0bf25000009c0305f92c00d80602c2f895000000014b3fc80000001682cce40000000002d17220001610182f996,0x2c80300a598cb0000590302cca5400000c02ad13200050330182f196016c1980c178cb00000cc062cd64000016c0305f32c00001401560996000000060b45480014018300be2580000281996072c0000b60ccb039600000a0665814a80002d8332c0a5400a00c0296112c000033018b0c96,0xd1fc88000128054baa58000000003c1d220000000cd066950000000628354a00000000077fa4800000019b92d2000d83902c058a5009c1b00c02c530014018054ba24000a00c0299032c000036014c8d96000c0580a646480000000335a0e4000a00c0296632c0000140c0b3295,0xa1908a94a800000000787e4400000003393d20000042018ffd970000628282ccd30000050063ff65c000028031ff32c00000e0192ee9000006281c375530014018591ba28000a01c0325d5200000000d92ea9000000706c7fec80000050361666980000001b1ffb2000000e0d86eaa0,0x18a9754a80140186b320a5800000c643c4722000000321e379100280800c6414b000003836321e5c00009c03190d2c00380602cc869700001b0166454a80000e0c85d8e58000028642ee72c0050063211529600001c1908ab4b00000506b320a54000000643c4722000000050c8390,0x50168dd4a80001380c188e5800009c030c4d2c00003602c62a9500001b19205d52800000006793a440000001b31b5400000120292ea900024070147facb80000500a3fee5c000024051ffb2e00000e0292ea9000240701437150000000046419a540000280119c72c0000000517ab96,0x2501c9754b0000050594bae40000028070b66200000140392031500000001ce4f0800000480e4b9e40025024070dc54c0050120392e39000002901c9038b00000480e725c4000002407392c20000000001e6e91000000000f2f4880000500c3fe65800001c0625d7200000001391b796,0x35a825890000001a3413c48000000cfa09c2400000641904e140000003308278a00004290641284c0000288320942a00019841904e140000210247facb0000148143fe6580000940a1ff72e000000001e7b910000290b2374d30000128591baa98000028371ff7200000520392eb97,0x70108370b00000004e419a54000000f4a0d92600000013106e1200000a3308354b00000003841ba58000024cc20d92c00000e66106e16000000020cc74b0000001e841ba54000018cc20d92a00001400906a960000000448374b00000380241b8580000000f20dd2800000066002e94,0x2101c8370b00000880e41b8580000280720d42a0000140390661500000a01c8310a00000480e41985400001c83338c2a0000007ad06a940000003d48364980000006341b8480000280820c52a00000014906e9600000a0188354b00000380c41b8580000002120dd2c00001402106a96,0x34a8370900006610841b250000000d0a0cd2800000068106a9400000033c837090000001a341ba400000003820dc2800005205106a960000210288354b000005013418a540000003620d5280000001a906e13000000000f674980000005e41aa500000280720cd2c00001403906295,0x24cc6c800000000e663c5800000006331b2a0000006619fe9000000035a835490000001ab41b84800a01c2da0c42a00001442d062950000003548354a00006a90b418a5400033085a0cd2a00000e42d06615000085a148314980000390a41a8540003308520d52a00000069d06695,0x32148354a80000019842ae54000000cc211b2800000068906e9300000032c8334980000019541aa4c000000ca20dc2400000e045066150000000ca8354a00000500e418e580000280720c62a0000120390671600000a00c8354b00000380641b8580000001b20dd2a00000005198b96,0x33ecf7090000000026b6e40000000003dff220000140885b396000000004d674800140400216ca5800a01c010b662c000000001eef91000000004d1f48000000014676e580000000833bd2c0000000399df1600000000ccef4a0000000007b7e5000000c85a0cd2a0000006610b795,0x280800c2d94b00140380616cc58000000003e3f2200000042da3790000000214d1dc800000001468ee5800000008347d2c000000039a3f16000000000f85ca00000500e41cc54000000d0b4072a0000006859f694000000340cfd4a00000000667fa500000000a33f52a0000000399fe15,0x2901c2db8b00140380c16cc58000000003eaf22000000001f4f94000000000f9fc88000000086b6e4000a01c040b662c00000642d0a3960000072168518a8000001ad42ce400000000035b7220000006850a39500000033e855498000000066b6e40000000003e5f22000000019ace90,0x1cf9f8880000000e7bfc4400a044070b662c000000039adb1000000001cd6b8800420500e16cc58029028070b662c000014039ad3100000070b6d698800000000e6b4c4000001cd50b662a0000006810b39500000033e85b498000000007dfa48000000003edf22000000031adb90,0xa4d6dcb0000000147eee50000000fdb5b72a000000109adb96000000026d69c800000506b16ca54000000003f5d220000141a85b3150000070ca2d98a8000000007e6e440000000a35872a000000001f8f94000000020d69c800000000e6b5e400000280735a720000000039ad390,0xbacc6c800001790b418a540000008520d52000500e03d062150000070bc8350a8000000be41aa50000000003f9d2400005e66106a9500002eb308364a00000010c41ba50000000cc0b9d2800000041904e1200002f20c8250a0000000007efe500000000a3ed722000000051f3b91,0xa020901cb000005010434e580000280721ae2c0000140390d3150000000fa86f8900000380f6b4c4000000085a1472000005c42d0a2940000000bcd1dca80000005e67ea500000002e35b52000500e1705b2150000000b8d1f4800000010b419a400000bc0320d52a00000017998b95,0x70ca5218a8000000007fae440000cae08c462a0000141ac6229500000a0d43118a8000051c1188c54000384e08c462a0001c1189193130000072268c98a801404006188a58000000fe8c4e280000007f5167140000003888ad4900007046245584c00001c89a2ac2a00000070462712,0x1017c8800000052727a580000001c393d2c000012661c9c93000000244e4d4a000000000806e4400000085b9472400000042dc9692000000394e4d49000000014726a54000000cc393d2800004a0492ea9600000a0208d9cb00000008646de5800000100237e240000007fd1bf12,0xd6e954800000006a74ac400000283524f42a0000141ad26a150000090d69360a80000000074ae440000000a39d72c00000074927a9200000a39a93d4b0000001d249ac48000028e624d62c00000000203f91]
def g10u2p6 := bank g10u2x 6 94 50 #[0x4e0d8060be25800001a9dc310000506a5688500000039dc310000500e5688512814010ff9164a010591ba09450041b8ff9104a038044ba85850041652e91014028043fe458380a0112ea10000000e768c400014039062103302804075442d83301817115,0x480e6614400052039c9615120399872504000000d9e4a90120380a4b8a40000078d7639200001e25dce4800c5050ff99600314591ba29450061b8ff890003140e4baa5850061652e89000050363fe658000e0d92ea903602c05322254d83902c2f895,0x1403808418854500e6610621512039984190540014041982950005022418a54500e00906215001486e3fe658004a1b8ffa9600148594ba658004a1652ea96000512e3fee000000039ad310000000e804c400014039c92144a0480e4b8a58000003a03710,0x5010674a5400140399d3150003865418850500e01906215000500e660c54000e6b50621000039aa41885000141a90621400000147b0a50502203906215420500e41885548140390621500039eb418850000e7a906414001480e419854500e03106215,0x39fb6b4c400000039f6710000380c6b4c40000e021ad31000050066b0a540010019ad29000038066b4c400014041a3295000500e68cc540000039f0310000500e67c8500000051ef39500000226b4e400014009ac29500040026b4a40000e009ad310,0xe7f8c50000e171ad210000006b6b4a400000051fa294000006a6b4c400000039f9314000500e7bcc540000039fb710000500e7ccc400014039f6310001480e6b4c540014039fb310000880e6b4c400042039ad315]
def g10u2p7 := bank g10u2x 5 8 49 #[0x2925c7fcc3001292e3fea18018a371ff12a00c51652e895280325c7fc404a0106e3fe05650082ca5d02a50044b8ff900]
def g10u2p8 := bank g10u2x 4 2 49 #[0x18a971ff10b28044b8ff805]
def g10u2h : Array Nat := #[0x8f,0x1f6cb06,0x4f,0x9b,0x504022,0x97,0x1f6ca0a,0xd3,0x174d20a,0xa7,0x1241412,0xb0c512,0x174d242,0x11b,0xab,0x2f,0x5b,0xb04012,0xcb,0xa08006,0x50400a,0x1f,0x1a3,0x1f6ca22,0x57,0xb24512,0x12b,0xb04512,0x133,0x193,0x174ca22,0x70d20a,0x6b,0x504042,0x174cb06,0x37,0x1f6da22,0x1f6cb0e,0xb4d242,0x117,0x67,0xc7,0xd30a0a,0x10f,0x1f6cb26,0x3b,0xb04042,0x174ca0a,0xb0c506,0x14b,0x1d6ca0a,0xe3,0x1f6da62,0x1208022,0x74d242,0xf6cb06,0xb0c70a,0x1f4cb06,0xe10506,0x127,0x1a61412,0xb0d242,0xb3,0x719412,0x1d64b06,0x1e6cb06,0x153,0xd24a0a,0x1d6cb06,0xb0d20a,0x154d242,0x70d242,0x1a6cb06,0x708a22,0x164d20a,0x1e6ca0a,0x176cb06,0x89,0xe18506,0x1d6da22,0x73,0x174cb26,0x74d20a,0x49,0x1c3,0x1d64a0a,0x718a22,0xe30506,0xf6ca0a,0x74ca22,0x85,0x141000a,0x176ca22,0x1545242,0x174d206,0x4d,0xd20a0a,0xf4cb06,0xf4d242,0xf6ca22,0x91,0x45,0x18b,0x1410006,0x709242,0x1d65a22,0x105,0x70ca0a,0x124cb06,0x51,0x147,0x719242,0x1f6ca06,0x154ca22,0x1d6ca22,0x154520a,0xa04012,0x164d242,0xb0ca0a,0x1a60a0a,0x70ca22,0x1208006,0x1240512,0x154d20a,0x70d206,0x1208012,0xf4ca22,0x70c506,0xa1,0xb0c71a,0xb0c50a,0x1f64b06,0x1544506,0x718506,0x1c60a0a,0x164ca22,0x1e6ca22,0x176ca0a,0x109,0x154ca0a,0xb6da22,0xaf,0xd30e1a,0xb24a0a,0x1a6cb0e,0x176cb26,0xe19242,0x74d206,0x1a6ca0a,0x1241432,0x1a61c22,0x1d4cb06,0x164ca0a,0xb4d20a,0x174ca12,0xd31422,0xbb,0x9f,0x187,0x8d,0x1544512,0x1744512,0x1a60e12,0x1618506,0xe1850e,0x154d206,0x1c30a0a,0x71920a,0x3f,0x156ca22,0x54d242,0x1f6ca12,0x1f6ce12,0xa08012,0x1d6cb0e,0x174da62,0x174d262,0x124cb26,0x1a6cb26,0x6d,0x1c61a22,0x719612,0xb6ca0a,0x5f,0x174cb0e,0x1e4cb06,0x154cb26,0x1545206,0xd31446,0xd31412,0x54ca22,0x1430a0a,0xb45242,0x166cb06,0xf4ca0a,0x79,0x59,0xd31546,0x154cb06]
namespace g10u2m8
abbrev K := chunk g10u2h g10u2p8 (fun _ => none) 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p8 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 2 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p8 i = some t → ¬Fits t := afterBank (S a0)
end g10u2m8
abbrev g10u2l8 := g10u2m8.A
namespace g10u2m7
abbrev K := chunk g10u2h g10u2p7 g10u2p8 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p7 i n := chunkSafe g10u2l8 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 8 0xa01d00c0000280600000403 = true := by decide +kernel
theorem A : ∀ i t, g10u2p7 i = some t → ¬Fits t := afterBank (S a0)
end g10u2m7
abbrev g10u2l7 := g10u2m7.A
namespace g10u2m6
abbrev K := chunk g10u2h g10u2p6 g10u2p7 3 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p6 i n := chunkSafe g10u2l7 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x518109040b000a08164de0613780d0000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1fc0bab40a0031681467c0b19f01a0040099f02c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x93781819f0340000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x800000015016a01a202c4037729bda107c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x20000000000000000000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 10 0x801 = true := by decide +kernel
theorem A : ∀ i t, g10u2p6 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84))))
end g10u2m6
abbrev g10u2l6 := g10u2m6.A
namespace g10u2m5
abbrev K := chunk g10u2h g10u2p5 g10u2p6 7 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p5 i n := chunkSafe g10u2l6 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x800004003002002000000020080a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0xe700e0000280c0020050300080060040000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x10536d81516f117a98b6db06a004000000000039c01417002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x1001014090020000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10000000000000004008b60280000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x10010010000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x24090481200000000000000000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x13794f05c0a80c26f0d706f4699f6c22238010001a04834090000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x28013c702d8380c108a409983808819a30204a2306f3621a30c87e1d06401701101a003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xc4090006204800003df01800000000002d02400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x40087be038008e4090007204800000d409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x40000200000000000000000200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x4116f060b78161e9ff0540060000000001000a00001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x100000400800800004000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x40000200400801000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x21981267c9b82c00400800811403800600400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0xfe061748c1b87f2c9466c411545100602480c00245e53c161340591780b8370feb6494ce2500100200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18000030fe058b7818612c8130b782481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x8000000000001000006003348126502400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x198107111381719f01ed7ce2b74de6c4606d01a000b780d19f0305bc6d124221488bc1ba0fa35336a0f11c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x102048fa051e47504c00000b780c16f02481a0000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x2ebd7050baa30494aa119f164210950f855028550293a4c99f0a2190254404882412468124480b05bcda0628c0842833e01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x48812004000000080000000004c20498402c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x2b95a824588140040030015a0495205001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x19204800000000058ac1048000025e81400400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x6e812000011aa05800d902400315aa099aa68828c50140033409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x38409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xe9024007481200394097281200000000240900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x7a812000000040078812004000fa053b4fa09000c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x80080000200001000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x21b0580837110150d0261202a0a04c0409001800c003f40a3e40a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x10012102a3a04c64098c81200000000000045409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x910252204800002532504c00cb4054a40992812002001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1390149a80b9c81335024008004003310153102400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0xaa814ae80ba2812002824d6b20f55409a8812a0a9aa483ce902545505254f42800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x16db28256d026d204d9409002c2048000050d94c141c262030a080c869015041e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x20000100000ac80a5440a5540a001490293d02800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x1000000000080000000090240000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x100000801001710240000000002e204dc409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x2000000040000000000005d40900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4080078003000000ea050008d01400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 8 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p5 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (joinSafe (S a36) (S a48)))) (joinSafe (joinSafe (S a60) (joinSafe (S a72) (S a84))) (joinSafe (S a96) (joinSafe (S a108) (S a120))))) (joinSafe (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (joinSafe (S a168) (S a180)))) (joinSafe (joinSafe (S a192) (joinSafe (S a204) (S a216))) (joinSafe (S a228) (joinSafe (S a240) (S a252)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a264) (S a276)) (joinSafe (S a288) (joinSafe (S a300) (S a312)))) (joinSafe (joinSafe (S a324) (joinSafe (S a336) (S a348))) (joinSafe (S a360) (joinSafe (S a372) (S a384))))) (joinSafe (joinSafe (joinSafe (S a396) (S a408)) (joinSafe (S a420) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (S a456) (joinSafe (S a468) (S a480))) (joinSafe (S a492) (joinSafe (S a504) (S a516)))))))
end g10u2m5
abbrev g10u2l5 := g10u2m5.A
namespace g10u2m4
abbrev K := chunk g10u2h g10u2p4 g10u2p5 10 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p4 i n := chunkSafe g10u2l5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xe03c00d0100090028004260000080000098100000026040005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x4004001403a0680100000000a00640f002a0098008804c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x840c000006000981006380f00204c0a002002001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x6f01c000989820000000040080700d0020de03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x200302900e00100000104c08025317003a0040000384c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x6a01cb604298100000006218e00e000c5ae0681681802d00f01680e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x3d00780000200100100000800800607206001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x700200400809a0680100009206001004502208200f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x100080000200050000000200000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x1f3d82a0040040082605000260400002881c003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x6001400001000180080002981c0030001640c05508e01c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x183281800426260801840d0000060ba060010020018005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x5300b0001a54c0a80002981c002000c00001800001400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x7503c03880583600000c00cb000e0b601b9606d00640da01000100040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xc00001c07810a04083801f40f20e0000000000401c038038068005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0xe000c00000c008000e704a800e112102082005304414c2540c8010004880b811a02241d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x400002002000120040000004c81c0020039c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x98100002c0913020294c5c1800028401e13a0604e81813a00f014c0e014c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18a60ad0175b0076d80b898db0b102c0a618e0638270b600e05680e00180a6070a60db01900e05800802c2a417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x16c0505c816a01d0980a2981202981c29814004008010a605001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x1000600060818260405e818260400000200102380e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0xc903018a068000040000080030004c0800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x42547380362604022473800f020435406c4c0800ef6260dbd898201a200443340c00000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x181f1304c1c20680103740110d900e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x1001001000000010010021d20340087280705f80d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x5001ec080f577e0b878866ccf08c4c080edc30cd0804c0800000130204c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0xd5c075d4c658568b66d805402c007b2c3f516002ea616cdb00a016c01c0170044002800000a605098090003e411c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x21207841440419001000800500100060009810016a60638c700c4029b2cdb0460007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xa001b600b844000019602596016004004006003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3fc0f00200100018006003021a078000040040010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xb601806d08e08e1200000008c82000022a0700008881c19a07c1700000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x49424f2fe129181046041181046041181024200802ee07000d6c23a0aa2c0508e805c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x968011230208c08002ac4c10004e93c1a230204a60c142302005816460ddafadcd79b0e48c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x20001380c130200028748e7dd5391f1391108c0811f48f37d53a3f1351108c0800f15f9659c4c4bb8820ef03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1451391356185a00141381649e06000341811062820a418110604218100044f40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x165831610804c60c05815d159069e6048aa86f0190022a204c4c1f14d0078a4803c009ff003c8c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0xc881831a06098c482806143020e0be8bc8302ea2e3f616d0b45a40cab13042ac087b130408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x418d082800400418a0828b9dec4c1b23020004830206744c141990304c65414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0xf1c0c034a6301f4605f6c6d46b8aa10f03410f27e57cab9471b140e28835a55e03caf9579b1a940e2d0af8181a529e0c03bc0d831610500d70380d703800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0xc006011d183702fb63b235c4b2306f37174615843c0d0ea80362042c1cd1c170de8e8b3f230b039a3926186a70c0398708e2c821e0718381a506b8372ae51f6e8c714651c10de8118d706e99f6e8c6e462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x219215211130b08340c0027790482e2640a0a1008183fa3f20644c6241403ea1810707c47b4181e91e5fb0f085b39c77417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0xfb11480c3ec4520b118104640317473616118104604118104604112818403060a1108b083043a01c84423 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4d560880000148f401e0011c80700e281b5008d460488d407646e400bc8c0800208c48b41a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0x826041248195626046ac3782648a61c1724100e0000084c26088005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25d00e0000025901a4aa0612884c1501313050009268260b00000209d584c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x14081a4fa06000804f208000304ea0098380049c49b41809a4265004210e4c20c063818021c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x200329d29914a94884383e002002001851a070010c302eaca1414289030a140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x82a90012289030a940c0000040022a100eab7b04000ab7bab060004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0x4004ab18e02c51206050a071588ab41900000ab7bab06000ab7bab13082ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x2c52c115e84c2e2b9013062af0c4c182b527100d8015581013680f28902e27d12a862ab1468034003ab10e260d801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5ca034b8408e0c8012dd030b6411c1800202d50245a20083d8101ec0b341b0b24041ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x156f6081828ba433c2530177e0bd58115683c137b2fd1748425f2060ab020f2e9029285030b94bd4182e517881a2ed17481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x41810118153dc0b51e0591811060418485ea0b75ec31ab13040309038c240cab022ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x8c080cc0a0c5431130d002e230208c0839e05f981073c0b0abc0e016e1dc1a230208c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x63a33058c60480080b772e71ccba9a079b1248c1bc5d1cd85646041cf02c23028e781603181c02dc3b8342306e1fcc666c9c43f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x11810831a10548c0839e05832e071cf02c65cc941805b81a16e06118100c845bcc34272de4dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x1060400186260800183020008cd40c1989968ca4267b021ec0883023cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x867a30a0ca6c0900bc0e831410500138bf836a3024ce4319007a8c08285ab7b07041816003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0xb024058161a098c0787f5b35102f362a058100b27e668669a81ca388c3493180f334334540f362803302c68229e0c83bc0d4d81201781c02c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x11837a38b9b0ac8c0802c0a1b880d340c70b075eec1436d1acf991852369365068a0986409381c1d70d042c1ba199ad9b094717407f0386ba35908c0b8370feb66aa99c6402c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x1000870206004e07098106fa060010001c138160de43750748c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x1c89c689b848467031747361611810460421810703060a1c480705d0c08001e79c282e0045fc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x9c060ec5b38300045fceb4180020018752318301d29d09ce830d00e4e6403804e069ca86303004e5fc17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x58120ae0601397f05c8c082302019816860402702c0043b90bf83286040ed40d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0xe001e0803c0000189898200d846a201004c0180fe061de81aa86320ac460ddafadcff9b0e88c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x100000000005589820005560400031e28011001801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x1ec087b02000c18d0829062c20a5589820000001300b5580589802c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0xbf0344c088314105000ab020f240c830208c080070304c0883022adec10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0xde3e11e89a8c1c19870da8b244e000541e698d0bd1a99f08179b14a2c0801ee8d3406c40c03ae53c1822f8b0503d93d5034503520e875c79a3411a502e0de8c2b62cf45338f60e381c3cd29e0c071c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x10020058c08318120d703541c0c3de059ef02cf78160060c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0x18c090160598c090160580f02c058160cc0b1f680b060f941f48367ca4dc171d70582a4dc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0xcc0901e05a8c094011fe8070009fc8fc40d0fc40d3f51f88320001b8180ef0340dc0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x8340d0502028d442620a800601a6802c75cdb82c409068aab04c0b381c3ae0d04b383715f974680b43c63001806703c0781603c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x11814460404e4431042d0ac1d71e680dc5fa1a9d1a148bf18909422f0460dd07a9d1a10a0f18828b81e0050f81683a20c905427002834110520c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1ab803d165115154451066293d1f065ec4c107d8120bf034d5c10a44053d13611c50288d77cc151aed182a89a44945e1ac86f408c1bc5a22d1a1ccd90c44143d4390421219aa8dc81648e6e2e8d0d42c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x11c51b41b4690311945c7ec8c21685f81849c0b00111740c0001200024db5eb82e6da07f0648c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x25692a5295287ed27493292a4851ad73bd82692248d489090a902200010604000fbfb0451f40c13435050004790311d40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x14244c142629234a0aa03f61d93f49f29ea9e29da9d225272a70a6ea6c8604a9246a6a84c0013453353244990cc98a98297afb0b84b925aa5884e12640f7d921416002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0x254d031527ec5d55142c54153d060a725290694d54c54b42452901aa4a06134498a0d1484a3a0d28ca8aa88a868604d125481b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c281e0c481c002c692a5627ec585242890fb24280c06140d58115f52755e7ec5755710c481915b40c5695650615855455745c430001565557ed5442c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0xb7ab720da9480d5b52d88cf42619e80e5ad5a95a509000254807ad0acea6c8985848d1667ec2327c9655644260b0a02297212c44c23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0xc1218106d815807ecae216afe8183020357e40c5f55f1060bdabd20c8bca0717840d17740e5d95d55d10b9a2e48a089a5c55c101b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x18c58b40cb14b12b10fd800c0aee94a45040d067a03400830205040c0018740c0030d8641461503184583418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x18b406b28b26830000a081800098c4828c920632281864163d064c72068c6a03c6140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x19d40e0024199c45042366d030cd2068cca0700141a1a828cbacaa0c000661fb65d6590b59550d45d424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x6a9352b50b4eb4c87ccfa0359640c695655061965a5418631031a45a34180004da2414685030d020699f59e419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0xc3021b55f6c826d15ed1410486cd0320c08141030d92068d52d8a6c109daf40c6b96b506297816d620619f5ab5aa425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0x6c96ad34099a60c4ce120a6e0a063808186fd3788d8ad426f904369d031bb5b35ac5b05a65965ecc926f52fc9bc4846ed0320c086e96e5061b840c001b75b6418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x26040010002eae5bf610394b9283038c81ce4271971d09438c9c541c001c440c70d14106000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0xe9a0609b92828e92e6a0c0013a29c641938c807ba0873d06dce4504187350314260c14001cc40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x75d74d01a830205040c13021d644c14130220c0833d030e9a03a0c087550304dd4414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x46040008ed2eaaf6103b4818eca063a48182820609a1a828eca063b0c1828e6a06001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0xeeaee20c8008004b676d0540c0810230208c0823020002c181000160c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x2786262610001201831610808c0843e058bdc8c1500200473d50e0c800c0061de40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x20c08230200b817e60400176041b702d638160048c08230204c4c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0xab0200000037801d9020230204e477d09a828230208c080004c4c109b02000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x1e340c002f120600000000005e140c781031e040c8302000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x20c080010c08791030000000080004e059278180001380d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x43020138162fef320c00063024c602800002002001e540c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x10020020018017a10310c08630200000279d8305000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x7810340043021ea40c000007a50300084c08430208604801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x106043d8818f5a0641810001f6050f3df60b06ce077d810d9c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x10c0800000c181000001130204c0800000830210c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x37c965be28425b7c1054002cd810f6043debdc8302604000f6a0610c0530c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x6381830508c08418d082a0040060030f9a07801000008004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x230208c082302000c30204f0c100021fe06118102756260c09d5820003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x342068c95fb42611000c3f4810002fca0341ba860586129f85f740d3eca1692f3ea887c310c04293e10088a3028fa201084024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x402803c004430201381600113a004192273feffa090ffbd8267f510655f4141fe4fea4157f1068460420c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x20240cab0204c087b021ec080000080013c3130600028005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x120440cab0204c087b02000002000a275608001000b01a00f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x61898201bc0b819032065edec1c00302a0260c06f02eac08000004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0xc10c0e830618980a0005002adec049078008801560404c090020640c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0x41681826044148198604001001ec08825c305000800001ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x1301677a034ef43786f30e16801230208c08230208c08230220b60a5ec20ab13c3062ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 4 0x831304400415d00e15900e = true := by decide +kernel
theorem A : ∀ i t, g10u2p4 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a336) (joinSafe (S a348) (S a360))) (joinSafe (joinSafe (S a372) (S a384)) (joinSafe (S a396) (S a408)))) (joinSafe (joinSafe (S a420) (joinSafe (S a432) (S a444))) (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))))) (joinSafe (joinSafe (joinSafe (S a504) (joinSafe (S a516) (S a528))) (joinSafe (joinSafe (S a540) (S a552)) (joinSafe (S a564) (S a576)))) (joinSafe (joinSafe (joinSafe (S a588) (S a600)) (joinSafe (S a612) (S a624))) (joinSafe (joinSafe (S a636) (S a648)) (joinSafe (S a660) (S a672))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a684) (joinSafe (S a696) (S a708))) (joinSafe (joinSafe (S a720) (S a732)) (joinSafe (S a744) (S a756)))) (joinSafe (joinSafe (S a768) (joinSafe (S a780) (S a792))) (joinSafe (joinSafe (S a804) (S a816)) (joinSafe (S a828) (S a840))))) (joinSafe (joinSafe (joinSafe (S a852) (joinSafe (S a864) (S a876))) (joinSafe (joinSafe (S a888) (S a900)) (joinSafe (S a912) (S a924)))) (joinSafe (joinSafe (joinSafe (S a936) (S a948)) (joinSafe (S a960) (S a972))) (joinSafe (joinSafe (S a984) (S a996)) (joinSafe (S a1008) (S a1020)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1032) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))) (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188))))) (joinSafe (joinSafe (joinSafe (S a1200) (joinSafe (S a1212) (S a1224))) (joinSafe (joinSafe (S a1236) (S a1248)) (joinSafe (S a1260) (S a1272)))) (joinSafe (joinSafe (joinSafe (S a1284) (S a1296)) (joinSafe (S a1308) (S a1320))) (joinSafe (joinSafe (S a1332) (S a1344)) (joinSafe (S a1356) (S a1368))))))))
end g10u2m4
abbrev g10u2l4 := g10u2m4.A
namespace g10u2m3
abbrev K := chunk g10u2h g10u2p3 g10u2p4 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p3 i n := chunkSafe g10u2l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x9a04506cb0480124088045008201e8580720351d9d858d000c40169d80a4ec04b2676767676163c008400742c6389f0ec032015008858d81887933b7318801a001218e27c3400037d58d96cad4c0014ac4c0a616c00082614c0acad6c0dcc6c3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x2f42cec0b993008a589602e9d8582d42b12f833b0254ec1627623800502b64c0a9052828413a0991604be0cec0953b0c812208dfb1b030448cf02142c1020114b03eb1f26800f204800ea00e40e236061e81b406903292c62e0614b931b4b1ac05d02c81540a200e4ecac5405b2c6cec22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x8684272c10507618e0ec162363406cb610100d85837060d89a985414c1fa16c02703e40f50d81e236362183b40e901ca31dcc1c2760dd17c53003db5b06e81876036400e06a9d89f933b13425e26e636061680ba0d11308c19a0c9062bd85e00c105889827 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0xa480a280b09e7616228050413d0185010ea1cedcc2709c8087070135098825a04a424a20e060649c438ee10e21c24212047402320f04540d0deab1b03535b000a061306d4c22213031b935b5b1ee360606388007601cb5c1f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x6061290dc86d4371cc06c42ce6a1c02296258035a0948e6160b0d4869434231033ae604f41990654410c89070c68312360618519e09e858604022764985f407005e4060d858581750b885b40c2d256e6060696e613cadcc2c8f016539b9958521610ae81958184f2b730b1542b20554151398585342c50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x2987c406b6363981e589603da398341e92982b5b030c481e126e61087944c0c0c3c2060696e6062d01dd0016061301d929832c04feded8374ec59731cf0c1a0ea81d103e138e61cd0e49585801c5006f42c161c110416e606641950b06f52c4c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1008056c00e958988a60b850044ab6088402b0014c12029ad80320874432e608542110835cc10486f43f24009881405c2d88040c8cb00d96c3fa06036b61f9130faa994c2201cc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x32c0d80c4e2b606c462062a8ded89b44c4d2a61d2d8d89944c2a619000a60905312e86f6c4b2061f0530032c1d025501ba0f894424d06c2321909241b627c232190a61228db08c120847a08e423508c41622d1b2b5bdb0bdb734b3b0b2b800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x2a114e82d8a641c029500f20b10b1b0318e7677267676963f32c00d65801a2d7034365b2b1488022361e8dad828d13530bc5b00c0144809c5e58a1428113e81710c04f2088db09d56c025 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x20ced4c00280705daa61341749da982e500e1c85317085ba0e700de0d4c26363636061c82d902d50b441ce0b342502c90b14ec5822bd3b3b13e2d0ae4a6036b6b6e606210ad46d4c13031b03735b3b0a6818d80002b11568d8d840439b982c44d6c690203060aa413b9c98470a9429 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xca40c7413d05c0c9464201bcb0d87f43986f44d6c6f0fc80e02110400c743faa65b2dad863218aad8c454c787373c31868c243200060a0b81ce3010e613005fa36b6e62f90702980ad6c0c2717a842a17d0bc437a1606365606e616e61193b0b2820c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x1a480d172c02a00198a983a34119e86c19c8d8d88506370606623626a6200a60cd43606b6b7b639818a829819885b13e37b606cec53131b0353000a061b8a60cb5b035b03730311e0c6d4c13031b1bcb03035b3b73031c8001b53000a2632d0d000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xe1422d17b6038102c1637d1bca98dd54c8816c2d80b8a61b8836d6c0021b68903690d943611ae85c981c98d95b985321726e6967616560010637060d89a986435929801adadb981884360639c1a88186400070029822298cb5b033b73030f60c0d546a2163634d1b0318e31c0c6dcd2cec2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x1deb2c7725b0ed401020c6d4c076226a61c8014c11298eb47525b4986a531d2b6c69a160e846d4c063639d035b8b3b1b1b1ac732531cab2f6c72222d1382d81ce0361b031ce0d740c331b5b071a26138d8e240b0005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x1074a620c905482220688129620290042d4c118878a96590ff47f23f53b0bc1f8a587da3e90b078a3e51587c23dd1ec8f547a23cd1383c903b0f14148a6006b606e6061b0010636a600144c2f0a601adb98185a001ce0a06c2f9cb13e3606cec45cb0f0416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x120445510346ba56161208fa058d9584e47910346a206180d8e704c8ea010238a991b419ea61ba58160911a44652308fb462a45d22c88aa451089a33c40509e837a1f685858c54e50b94738892088a1d910487a08720b1d0435218842d24c405058898ae1f690a467862a0b0f484a42119e058045cc44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x100113648524d519ec9c9a24cd15eac9920642913132b2628180142c6c2608cf1fab1f0de8588a1f688324bd0583325c92d4678f54962160b10b17010644ad254a99294401284ac49d17ea61b81858215649911541b130d492a491246a5891248506d2c5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x4ed16c053094274810272a982b06a619e370636061e001ed04c00281e1b6b6a624501613846781905b5b5301e14c01adad87e40c3a6189ba07602619e39c6c2c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x1c2b6ca2a2888a61e1060a61e4e587020b18e31c0b03c8e106a600142c6c6c0c639d89c1b9a59d9d90432ca1a37d14240d4659414a0227e8343b07920b81be96c4f90530cc002d84f5530812f0d4c1809e2a6062aeaf0c0d4c28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x1002c4a9a0e8a925b05c5452a0c5a994f4a724bc0c6ca6a8b298adc59d82062cb01b6b652d02216d6ca5204229801adadb98186c1b2d94940860c6d4c13031b03035b3b7303188a4233c10251d63e1eb6c38528c82500d6dcc0c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x530b60a95a45655313e400a160d958870b10e265734b3b0b28c0002865958401709814caba0cb2c02d960165b0ab20c0aaa5515ae1305b003c00c1a984c0c6c6c0c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x5b00c659960986580741a996740b818d8d81890db0cb02c004059901bd18e85c1965951644b6180b1a5898b532c2abf2c080cafa365792ba91631d5b8b3b0c0c599836d6cae204456d19e1810944384385f424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0xb625ad732d4b0c6cae4e4e4c23ad8e632c16d6c0c3fa0de81894565034763618c8aa44f840406c0b13b1980fd58d96d4c05e471ab531e4836065a519e10885a984f21bd4b0589d9540032c02d960165b0b423fc23002003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x365b2bcb00d12b0ea0d4c509002858d8d8f046c6c0c6c6789c18e6960d10b2cb2cbb22995842828175b8b2eaed8a040e881724a0d6c2e8bd84e5b8bcb17340c502e200d86f2e4c1a989fa47102ef61bc27d0e881706281729c000b8a0790a40f8310639c26363636261e17042de836b6e626b62316e42dae18d95b9ad87370c59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x17c413701eb7c4badc379b15cbdae677c20007c2f12eb68fe13882460417a405e507c05dc1002f080b070083e088058185b00b0a6035b73030b053050d0bcb1c48d96c0cbbbb62891cc0c84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x998348f84000581c0c12160c1181029703460551e4610980417f41d132fc9af0801370384cbea49c2000938220049c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x5814631062d30f13e0dd08c89c460418a58c153128cc16310861d131b037361e76363ddccac0cecac8a230208c08018641230a898998442a0581218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x46043d819c1501605898a704c0630380c6a160c806303c0581608f81c00f38244604018c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0x11f65ecbd53a3f2ee21118101904c7a7bc270b021bfa1b7f0b23e5dc3c230200ef0382c08047c0e0c726dc1a00160787bc07a9f8b0b53e5dc49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3d8d91830019f413066058999e4151301ea7e2e8ccdb3621898999d41d0b338a199b52786a66966e3fccca1666119746ccb2860632a8d99441399340ccceccb2302032499158c2435e91d4fc5b379b0f1edce8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x23e05918100b0240d1208812e070ff1fe931a14d0202749e29118114604198100b024bb0288c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x798180c0a63c1b35881f08c1b8a062c0b9ab4bb8ca46041aa40279499a940cd4269d15c266990582c081af030ff8c69fcfba9a3f23e695158d2264932098c079f754e8fc8f9a3474230202c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x6c11313c335e8640bc0b4d8120660601981817703400bc1065e059181047c0b31ce1803d0c51316166b92ee2f81ad411 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x4c5382602c0b230226c08005e078cc097b7b63061ec5b80f079ec6c8c188336681f364898da5a1818d8d95b9959b14ecac9a2ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x6604002c0d230204c3bc142ec0a0db81a9b024b3c0c1bf0308c087b630402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x136042e78343384998d87046041c166c150b0208c087b1b2306066048380820166fd4337c998646f5378fd859bb46cdd286063728d9b84dba6d936a999b44bb4d93f3ef1746e1c3a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x4d8140bc0b230226c0838a9c450ccc6cec3a9b0204ce1a0aae78343384998d81880160405810460403bc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x9b0208c0801ae0781ca42c192302006b81e07250660e4d81026721054f3028e3a0689899c641d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x2c0d035c0e00f2af3796674655c420cc0a1d2453c1a03181a00b03474507411cf4e7273539890f1ae3481bf03c8c08131339683a0bc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x3b8e1c9cd84a3b6803a088793f2ae55ca39da4afd18f43b29d8423811c73d30eabc079572af27372675d2bf46580e8a1d6443c291d54e72d1c261d44e9acfc8c2e08e0ef0607390af83646040581006b81cf62629c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x1f344e8c1d3e48dd183a7c5c31301e55e6cf6317462c1f040cc193de9d9ee50cf6a7b13d695f170f527a53d0c3f3cefd9db98d9e650c0c7951b3c88bca78d3c49e140cccf02567c83be82008e00f439b15499d19de45302ec0e03baf9918420e8a43c1b0021e4fcab95728f1657e8c5a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x46040d702c3f482c180fca07fed0c7e1333ee8fb22be3391811760479918200ee061f566c15058127d123055ec6c8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x85d042c89f42a86c8510830768214268188c849211508283d20e506a1606363656068057310e3616e613d002769670083141681a0a423856068250309e13c2784f410938062681d0340ca05502280d404818195818d8d84f09e3680510f268013843fe8e601dccff27627e4cee4c641ae058986704c03aa8e9206301e8617b7467f51ae389f44c78303f881dd43a8811b183702fb7467ed1ae4001fc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0xabab7b7b03f561bead1daf68e94b2b0de8e54b470a3751b28d54689b2022450c1b4669192118a8c11b931208bd45ca2d4448b98188e22c46c0c1f045682201bc1581b1152268a5c3114289d2b4b2b18044c88950891446911224910a88143e887943a887142c8874368f021a48593b13f11c3b10ca49c9a184ecec3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25b4ad2d213d2ca158184f4b084f09e95d3b4ac9272a41b730488bd4aa898469514a6a52528a9417b124127a0481d9272835930b88bd49a89a4c4301d925a9293b058807110124a0482484ab048ea46407756915ab488d5a39521a909482a3441b034808cf23f46c2c8f941a8582c42cf3ab11ea8f12b4bab03e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x12703933a9d506826744e889cd05e27244d0a5a7143309c100fa68426f40cf4dc84da8163781fab4b4d889ad4d495a581f134b4d28769a117e4f00d818267401d0d2d0c334cc932a4c8931a98911130a084d4beb9866260400ee697d933b4ac84f3628cc979097525c4734ae8595a5652c67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x13c2460a84f0827a44dc2d13ca4570ee13852e0709e144f15e13277412e0d29702d47918261370344d3b20a89702c049c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x27d40b05c46048031820016e1dc1b02bc0e4f88c603d0ccc2bcda134522302018c0c13134f683a66040989704c02c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0xa090b70ee1200cc0d50282bc1a2302011c08e55e128a0108e0b70ee1904fe93f257c292302046048031820016e1dc1b02bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x119c0f0014623184228b405b8770a428a4a2533098045f0480af0397604a88540be646150a1d1432028543128442b8320b02540a50698c24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5b87706802c0c09867053cc080f60a353184a28d416e1dc2783f304063029a781602ce080078af8ba39b71e1d08c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x3181401482c60e029045b87709c1dc0c23781a03181c02dc3b83446043da8f58c1d51ea1701e11a8e5ce8c1d018c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x5f8ef32e65e2ce3d18bf16800c608802dc3b83823024524b182e2924a616309452e8b70ee12a9654aa528949a333311c5de068a491309a9142d0cc0a053c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x9887c1728f4a355ee4617853a998300985389c7094e78161970350f81673ce782c029045bb9732e65d4ce3d1cd8c4003a9b41b14d271c1a00700e1dccbc5d1cda99452 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x1ec6c8c187b73a30620d3a207d38a369686063656e656a8d033b2b54493e28d48c17bb023cfcc1018c0a131354283aa8153e9984400e2626a790a45d8161efcc8c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x262bc1311605899df04c01c131355a8561562aad4309f5549daa9453118120ee06098af04c9b0288b0284c4cef836550aa750ca9913ea955489d9e446b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x2870348c08136058989ab341d002f04002b241403b81a01c1314e102b1451082b042d03f81aa3d55eaae42701dc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x2c0e0ae10cc1a014e0780ae07000b03c6301e8666add0af36228c603d0ccd6e3bcd880460404d8182b640f000bc120ad55688cc26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0x538242570160c0b0d0b0914e153d898a706c330284d60a29e108318184ae58082bf4af90af5578abb42c2c730ae92b940bc2a0016078003d0ccc5f215e6c33898029c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x165ab290af918c07a1a199ac942bcd8f02c8449c1b0af558e97613858cac55e64617057a83306c07781e00ae08000b03c5888cc181181202c0b02c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x9748eb7c4bc5cd878b4104dc07adf12e15d6e6c5759e8dd183a15d7faff12e21e6c3f052e07828f2305c59c937068b0102c18257005e0d801305e0d16020583059a82bf40b27e868666b310ae51c6f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x5c0adf56f2b755b8adb56d2e7065b2836b6143032d746d6b20275aa8199859ea4604007a199ad4463a15e6c490169a09807a199ad8575a4cd88815d0c2bad8579b0e40003d0ccc63215e6d68a289181066040cc095febfccc438579b0f08c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x1e6460801dc0da3020cc0802c0a5cc9182af636460c02ec0d5caae4407adfa35c2c5cd8aa00581c066062e3403ae250d70a5fc45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x2c0b17fa1983208c0b17f2460b80b02c03d0ccd6c2bafd66c445f88bed0ae1385f4805838be55f08bdd4304ebd92fe2a2f54bd12f34bc95e2af04bbd5dc85daaec42eb50c5d48275d2827142a5d097f413ae74bf8cc2d3123022ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0x1e8666b615e6c3388a5cc8c110740fe06b0340b15288446c60dc3fadb0240bcd8f8180a460dc3fad8579b31e2a1181046040cc09330201dc0c30042b83215c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x62cd5b1540918a356c4dab624b1141b036208cf30f46c2cc390de85b0642cc4061a81832186230b41f614830941e18423075832160636067676372676769641998100ae0602c090660582615c15058eac1418c07a199adb0542e6c6a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x5810130bb82c0031e58ea0d31c5ec67816150c6d1305c634bd82e31940f1b03786f44c2a63081a360db064ac27062e8981a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0x1303bc167b03ec60d81f42e03c210df562727361580b02cb60480c6073d85704c8c0803181a4604098989b1f425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0x3d8d8af06c97cb3ab7a32cee3c4003e1bd9221186f7300c6d6b2193d8d91830f727360c41b1e40f8da5a1818d95b995b234ecad91256491181064281c262626c810948c0803e01c8c1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x2c08058e0780ef03ded8c10831932263636369606add3b1b1eee60676564786302c4d92a0a80bc0d02c0a05781a34f034059c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0xcc0c65082625c2223020160480f238ff1747361b029c0d7b1b230612f81756f466fd2f87e2629c1300f59e86a9e8d93a1f80785a1c5d19bf0dd2f85a5f56f466fc3c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0x25f02c8c0800ce0785810460416702c8c080c6058989b2941d330204c8f82602c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x460432b47bb2a46c0c350b021edce8c182306f1747361fc3683230404c338262331e0de2e8e6c37130370506fc0c00670402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x16068cc0900bc0e230209b0284c4d96a0e82f02c00b03833816460432c47b8d9d85019c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1981a6728a78345808582c0ce12bf40e820593f33438b66ea0728e400cd966a815f20e7a3180f33438b668a079b22cb010582e15ea33064ccd14f0682bd4664b3158c34520819820cbd16e3bc46630220d972261bc6c0dcc6cadcc0cecac70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x6604814e071181066040160500f2390f1747361b029c0d7b1b230600f99ca666ac170c7496301ee7463898b736768179b2a8538161981444e29040c69fccd0d4d03cdb3a46b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x6829ef0680b028d0115e0c99fa160b19f2160b19ea0702c0906303046048989b3c41d00581a0cc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x11812c6040b3818131368e83cd191b06c4c4da2a3606f6bbc0c0c67ab9818d9d93c230240630380d7038d110b058686b424661288c0907bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0xd516305c0b02803181e0016081a9ad49198486a2b504661208c091a7ad3969a86969a62bb1151a5a26e0c92b80b05cd296928cc2434842c16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c081181207781c06303576048c605002c0d058120c60661b5658c1d06aa8583218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0x7b019c1900f031b0a6be85784e6bed182cd8135f4661235e46ba86b8858d6d35a5acae6d6101b031442c0813136ae83a05814011b18378ba302f36220980dc15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0x15eabb0646c88db83603bc0f0af5033070630280581601cd8d0b131b731b03731b0353ee6566656460016070019c110d8933061ec8c100cc0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x160484c33828f636460c0364560a31c98c078afcba36d49679b1ec00fbb43cba36d2cd886036e0804c338285808582c1670340afd0164fd77a1b684ce8ca38c66ce857c8c603d77a1b664ce8e6c6b2c0436542c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x4d238262609f82c0c606118102626db1074318162615c130160591810262786dad095861bf0588c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x2ffec97d18bf25e1e065e8bf06c1781600b27e8687174651c434d93f3ef1746e1c3a2302033243bc1c7b1ba30600fc9cd836261336e41f1313136da84a46c685e2e8e6c33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x1bc247360de2e8e4788a05c0b0f60ddd3184a3248dd909b27e7dcfbc599d1b7546f1ba2cc921f0a03735b925ee46188a3505b87709c5ffdfd92fa317e1c8cc121f06c2fccbc5d1b7145f87e330471c1b6e080ef9b73ee7d4ce3d1b6f462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0x1460400bc0d0430300160691810197adf91de143d86704c95c1ba2364599a58e87550583743286c5d1b7d4a394f364fcfbc5d1c970e42c65e60c9be2ded6f48373458a87511181706e5058ba36f2a672ac2c641fc1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0xcc0d38b4012e25c2a38a4c383638943c96d099ba86432cc4ed27109c3a03c96212baec1770c87b6f4b857cc8c4207fe4fc5842f6362bc1b7088d897080e0d704b814ec002a58076cc99a236968606b25933b3ae9d89f7309ee01033b3b2b4282c0805a1c5d1b7f4a387200bc0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x3985cbae5909df63dfed0dcaa18b944ec7bb937edc92722b905c7ae3971a908160402fefec97d19470dc0cc0c23020005e0880b02dc63160a85d81803ce2bc1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0x7dabec5f5a13836fa905df4a7d0be75f33f67ca8f3d7c8be35f1201916fb3cf46c1f0f7031f0a11be05efaf797ba868f710b7b6bda7ec0deca8606f617aebd640deaa66f512b5e9a7a4bd15e823cf5e7279a8be3cc5e5a794bc94790bc745378c9e2af117469e1af09fb3b0b3c15e02efd1b2b3be5deaef13bb436ee97729c25cca369691bb85dbbf6ed976abb45d9aec9762bb05d7aeb93ad4a5758bab5d52ea5750ba75d32e95fb748ba35d12e85654ba05cfae79548b9d5ce2e6d734b99526 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x410607a0d1fc27a499a073035fb11d03140b5d3c0a5d3c09604301d80c8e7015800c045c9a1a4035009802fdc0043d1b7fe82a7fcbfd5fe23e546c0c477f687f48d8185a1f2afe503094fe17eebf65f6361c8fd51b05dfa3f6fcd7e4bf15f827debee46c6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x43961c3f60686ec3661230d536a8d843450cd43250c537cc2452c5b860c2f617303d0d216b0b1fb856c2a614b0a184ec26509520f09120e508f7846a1c22610a67511e10236060e9ff27f0c1f42941e5075838c1b60d221c1960c305d82c8d9e44493fe4fa13b04b055828c134ec0c373e84f49824c11436 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0x1125030541b0290c087e0c487ed0e23a861fc46622b04109e222878c43414c42620a79109c8788d82e168710187e998dc3e44787a8182a21e30ed1b742b874ba741a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x20e0591810f636460c0d781822720841918201ef034041c10035e07c4d40d3389882b12d89499d427 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x13230402e2928636e9d331b1086604809703c228a08831818262714107402c0c03303004c4b82e460444f66c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0x660406605118187cc5f41522f31750345c62da4bcec4d1691b0345962cf23168a6c5862ba031b3b38c8c088ac8582a8aa91f0651512ee0c81605009703c114d0488c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x2627460c24146d0dcc6e34319d0588a8230251992b45151390ac3c176058f32304cfa22627871950c84644cc18463631336118bf02c0cc0c46140e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x1e4717473663c3609c6b41623020cc0846a42b8331a59b0542c080330308c08046058d702c4c8c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x2c70311b137e0c8166fc151313a30604c53826016063785ec8d8e2e8e6df822537866c1502e058c60507f02c005c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x46e638b7611a38a8e0f9918591b90ef0642c080b0204e37a0add81036e0646e636b3611003c0d2cf0302c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x26c088ea899183a2646084d8111d18e6a19d998d9d88446042ec09238be6460f86605058111c90b0548c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x19248f6864119a47438b66f371e91bc8c08087c0e017b9183336047981005c0b230204c8c108f28989d184b1e1c39b0763ba3686e6371d98ce82c4ac5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x5815061f90870be85c4604458111f98fa80144c6c0dcc438d8f7732b033b2b2348c0823021ec630481e60681f003ba88e8c1b95862e3e205e6c7103ec609d1a7f4357e41e6c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x20e3fe55a872a9952a54329d4a6652a3dca4651a0d4a25285940a4fa93c923d04f27504e3b0938a4da48f46e4c3d00f724d293297ea1dc9864bb25909e4aa1725120f24d03924a181c91648209cce4d742508ff247b2390270cc7fa578ff6348d413923114a45b22994f22520e3fd22190ec8652159089161bfa8676104836413205900c7f441 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x4b252853b04b309035285013cc147f866066980cbf52f90d52f54bc47fcb797687f2e920f2e520f2e10f65ba3fc83cb665ab2d11281b96682e964cb1483a58293ca4da95e8d8063812796305c9368d81cae42c256a364ac426 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x8730905668a09c189a0ccf56b21384ce45fa8d850168733504e573310f413ccb58ccf216cca664a76111bfa1983027c6c0c1b4b244306132110e63a8616cc6662b3119868dad6449 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x26d21736543788cd84ec4c2302019816a30250c081981335d33ccd64274ce50c0b818104ce46e6aa12218112a520e3fe6a29a6a1cd250c5b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x2733395034e4671b38973134e15ae33814df66f236033dad462d6b3169b8cdd41380c6ced211ae058160505810460402c090cc0a09b882336044db48c1513230426c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x176058f32304d73226273a90a84e94cc18518122fc0bbb020bb0280cc0c00b03001c4c4e7421489cea18b514cc413841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x13bd0ae0c85810330248c0804605899182027360831246d0c37cee437b3b513eec080bb0300f32305827629d687b00c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x8d8e2e8e54b361ad18101fc0b017033cc0818c0a09e087f070005c1031e05879c0d23020cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0x19816160405810269e282d76040db819460402c09079c0e1314e098058182619c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0xf30208c0813230404c8c109ee89d183b3d99eacd8453d19e6a1b9cee437a073c91648c080ff0308c082ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x3df99183800e2bc177b1b15e0d8038073be115055ccef8405328bfa08a1d0368123628280b40147a5baa4bc2e7fa01d93a373f943032d14ef276791346cfd67e33ed031b1b43ded8c1000dd1672818d0ba1a9d1cfa42e6c6e238b42eebd93cd8729f280373411b1a1753a39f08179b1c401fc10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 12 0x8c0802703285a41db8a16266d28d81969215c6d6b209dbb999d94e4604113aec152273fe33080ffcd82615e0603302c35e77c1850a5425a109d9b7a2fcce908634ad07541911a2ec0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1380 : K 1380 12 0x76060952954a19dcd1e549d0de85818d8d9581d1d46c2c279a84ed2cc5a4cd254ae922f6560748d03031900c4e912074858ecd2068fb47903032b031b1b09e13c6e8eb27471358a36919da2282c42cac0c6c0cee4cee4cecd3a769652d1a68ca574617b2b4ba2e81a581d1640c810313a2a81d14679344da24d1140c0cacac6c0cae88277267743d34033028287208dd8106604286a50c4c3858013841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1392 : K 1392 12 0x53c69db4e90a4a72a0f069dbd3865fd37430a6c80781d80da6ad3269a34a90d299a374c97b0a81cc0c14298a060bd3052e97a274b92b4b11e96a0a5883f4ad76e01e9523de4dcdcc53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1404 : K 1404 12 0x21e05d4f40af839539036a6a06d2e6a62363696861d0e60554b6a52e60750d2b646899525a90b995c995aa24471cc0ea1b51d2b0d2a32c9c0c0c0c0ea2a569613ea229750d24e46d426a0a060606075012b4ba7ed3e52e4c8791853d40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1416 : K 1416 12 0x1181116041dc70dcc8c25aa2c18dd184a17606079918298643c131a381a33f23054aa0aaf0693f87705857c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1428 : K 1428 12 0x46059181116042cf70c6c8c25230202a9ac60c80581829703451e460a954926e0d009382049c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1440 : K 1440 12 0x1702cfa218f06860287f0688c082302002c0c59e9dc48c1bc5d2e68e6c528b02063028d3c0c01670408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1452 : K 1452 12 0x8c08019c0e5cc81fc1a3e8805c1a0de1be0c7bbaf2388178330e35ad5940bd5840b93af663c13606bcc1660681f00f46159732aae83800b81d5590de01eaaa01c039da7c31f137940ba1b0255827ed02f55135680730e1fc0ba0531c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1464 : K 1464 12 0x2c080b020198162fc0b0071313ab685218c0b016058bb02c8c0883830028986f0de369606363ddcc0cecac86156904003a7d3066fa8589b6a46dcd9dae6367606c151fd46cacd72e63dcccece4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1476 : K 1476 2 0x2ec0a0cc0a = true := by decide +kernel
theorem A : ∀ i t, g10u2p3 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (joinSafe (S a84) (S a96)) (joinSafe (S a108) (S a120))) (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (S a168))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a180) (S a192)) (joinSafe (S a204) (S a216))) (joinSafe (joinSafe (S a228) (S a240)) (joinSafe (S a252) (S a264)))) (joinSafe (joinSafe (joinSafe (S a276) (S a288)) (joinSafe (S a300) (S a312))) (joinSafe (joinSafe (S a324) (S a336)) (joinSafe (S a348) (S a360)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a372) (joinSafe (S a384) (S a396))) (joinSafe (joinSafe (S a408) (S a420)) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))) (joinSafe (joinSafe (S a504) (S a516)) (joinSafe (S a528) (S a540))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a552) (S a564)) (joinSafe (S a576) (S a588))) (joinSafe (joinSafe (S a600) (S a612)) (joinSafe (S a624) (S a636)))) (joinSafe (joinSafe (joinSafe (S a648) (S a660)) (joinSafe (S a672) (S a684))) (joinSafe (joinSafe (S a696) (S a708)) (joinSafe (S a720) (S a732))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a744) (joinSafe (S a756) (S a768))) (joinSafe (joinSafe (S a780) (S a792)) (joinSafe (S a804) (S a816)))) (joinSafe (joinSafe (joinSafe (S a828) (S a840)) (joinSafe (S a852) (S a864))) (joinSafe (joinSafe (S a876) (S a888)) (joinSafe (S a900) (S a912))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a924) (S a936)) (joinSafe (S a948) (S a960))) (joinSafe (joinSafe (S a972) (S a984)) (joinSafe (S a996) (S a1008)))) (joinSafe (joinSafe (joinSafe (S a1020) (S a1032)) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188)))) (joinSafe (joinSafe (joinSafe (S a1200) (S a1212)) (joinSafe (S a1224) (S a1236))) (joinSafe (joinSafe (S a1248) (S a1260)) (joinSafe (S a1272) (S a1284))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1296) (S a1308)) (joinSafe (S a1320) (S a1332))) (joinSafe (joinSafe (S a1344) (S a1356)) (joinSafe (S a1368) (S a1380)))) (joinSafe (joinSafe (joinSafe (S a1392) (S a1404)) (joinSafe (S a1416) (S a1428))) (joinSafe (joinSafe (S a1440) (S a1452)) (joinSafe (S a1464) (S a1476))))))))
end g10u2m3
abbrev g10u2l3 := g10u2m3.A
namespace g10u2m2
abbrev K := chunk g10u2h g10u2p2 g10u2p3 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p2 i n := chunkSafe g10u2l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x219d35334c42a5617f4f4dac1f88f5b5bb307fc7d60fdac2cc3042220d104840a2010fe83f21f505b587c43da0bb30b282e43d21e53700f0d9a99c61ddb30ec9dd98e707578daecc3a245cd38737aecc393c61c5b30e0f5d9d9d985a5606f4372361b506c64dadaf2c35a23ecc2cbd7661a95b2c41a50d0d9a9819d0cc8654eecf2c191e36b22e69d6cd3d9f19a78bebb35bebebebb3b3b300ad9f185a860c6862516185530c085f417905d42e20b0bf96d616d0b485b5c5c585976f6c2c2b6b7b615d0ac85542dac2d5b02a28b0a6a985241450a084f427213504c425a1290495af2c1f845c243c611d07ed716b717b61195b5b08a84441f8434213661056834c2020fd07c83d41e20ed07483941c20dd06c83542c4783444783374c8b83248ba1e98588f06282e443830417a0b90b10e0b505882b415201505285bbe0a16b5304e8d80dadadadac132d617f4f4e2c47adadf5d9b598c0256cd4c0488234ec112085b3cb02040fa45f8dacd3add99a78bb3ebb3db03cf5d981d6cecc0e29c01b40d2065eb03081740b2055028813409204502085f580f407203501880b4052860250bb30108c7b300ef58c7eb0b18f66019b300a80442dc1001b66a60024eceecf2c005d36b22e69d6eccd3c5f5d9ed8005afacda = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x358e546e2fae2f6c6f6c3911c685e4713c63850b3b0b1c08df54c6f2a63753d06e31607e2d4c36d1b48d940f8d862f2c35d06b3c6d63551a8a2c69ab717b634953530d1434104a467a33919a8226cd781988cb46523251908b554c63a31918a8c4461a3091828c045fa2f917a8bc50c5da162e919e2e51708b745b22d50b531688b345920d9162858b0408a2bd0b7c1ac6c6dae2c5723766762b5536b530e636d6a6d62b101b5b5bef0beb7d7a62ade3eb0bed61656358d8d8e70aa40f4c3e22a56b6be3431ec543a6a629d698a6452a5617f4f4f2d1b8a4451a0fc47adade985f8b6bd3144ed850a0ff8faf4f8d0c1fb585abe28113e84f213a89c54c26d0585f6b8b5b0f8ad89a6cc16dd313289842dac2f2cff12ef1a99c62591b07fc6d6addac1fadedf18df8b6be3cb718955ac2f8f8d0f4f4c2d0e1288d8da9893449216d6d716d6d7b62450b6b5f189042fb585b5b5e59c23df8d4c47a08e446a37c62316b1bf17c645f8dac6fbe76b5b8bdb6be3cb1af8c45a87c62294a444a3636a6036b6b8b6b1108875aecdadadaf2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x9e24ed27489ca4e113749b2064d5058590a4d104b246a59986c266932498a26092f44b925a9592c495a964a92529d89712e6004a124e824c8495248c992352c2c6d1b835324492f036b0be17dae2dadac73e992178c8bb5f1a185f6b0b3706dae2e0c6f2c90227923e8d8df191e44c6c2c941b8b83cb23a91c48db063dc8d30605c7a2329185ac8ba036b6b6b6b22c85f5bebd311e455228f188feb226818d859dad636224911440a4411b16a90f4872435204431216c5a990a55f8ff21285a2c8439641d699065ac82a41120682c812b7a717164052008ff76c7f20b0ccf58fd42520d90b6b0b689ac4f316d716b62055bb30bc8fc47da3e90b1b0b1f28f847baa66687b23d58b530f4479a4bc2e2f2c3c9e36b1e28f042d163bd5bdbe38b8b1dc8ed47623ad06647523a51d08e74161639904481142f4c2dad = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x160401e1819394afa5790b0b13d2cac2966612959304aea965712b69d95a4aca6bc8f8f804995445610aba2ac9554aa254d0b0b1f42a485450326a9504bb128a7a0653929a81a5a58181a595a58dc9b5a191e531c3c329694a40c9aba6162e02929484a3a4995a594642c5928a82888a1a27d2ca122594140ca0203034b27ec99595a592a4ee4dac9f24d13d402c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0xcaa0ca264d19246620c18d99146cc8236063663d1be331c8e831a98c4c5a62918940c0cc427661d3b93eb05e4c01864c2a161318440388f47e171834c1213c8b8587025e19816ec2730097f4bf207cbebe6462797c412c0cacac7b97b44902f497944e517844c12ee8bb22eab1b19025d12e68b925c51704b7a965b9194b6a5b12d696a45a503032d096740cb325952c896352cae2589932c29604ec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x1ad4d626ad1b033549a946a11b34e9a64d2a471a44178300626066294b3469d9a24d0a68105e0bc7f19f4cf26750c923607762792c6711b4b430bc3249982f070636768614033682c198343040cd2366653308d81b9f1a18ae05e0619744c4ccb206069656760606d60bc75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1c640e2a38882c370e1a07091c152648d9333150e0226e63606861a8cfa6fd13bb0ac6f937abdf99186633e86f131498c333769ba4dca6e136aa59b745600e66099b660cec6cdaa766d111c016068d9a3648073629b042e6c5135ec19d9ae42a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x3ca8987913185e3a0c99394f1a7891988c4989c980b0947853c084f3be9de4279dd47713b69da4eca76121e35cb055843050eba06275675903032b2b1b936b431c807551c442c283a889898e9a964d56b0b140074903031c14e8b762283a08e7a1ce47353989263889354705125466664d00e5b26072624a858807293929c84e3a5606765726967727660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x8f908f523c51da8e945c998b48e523851ba8d946aa3440cacac0cc3a4ad3b4b4b11e665a08cd1192768c54609da2f5173267625cef910068b545881a2b51528a545081819595a274ac95b26769625cef99c2264b344ad9a24511a9dd1127766885b3440a1a774322e87debb3b334e1766879b343aa1c5fba1b7aececc03ab221a50ca861eb42ea1650aa851426a12508a84141e9d85f5a0e506a831416a0a504a868214322e176681d40cd9f590f40ad985a046cd01a809402a004ffbd617661a93fcc381fd40c0c4b430c4fe2267ed3a0dd86e7e97b3f29f87cc8c3f0fbb567d9933ea813e13cfa22f9f34f927c53e09ef4f7206067b53d8819e54e4a7ad2b3d49624f4b2677d3d09e74f32890189a59395ec6c2c3d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x26c46c9ad1b1b4c2a189213524d28584c9a11b4ce8da6646d2c6d32bc6863604c8931b7613018989a6240c0cacad30a06065606d77641098125f4ed2f279c5789006269754b8a5b52d206065656965033ce2bc8f12c2257495925549514a68949331b09454a0a4f449ca4d526292d24a524a8fd3333258490923b2691948ac9f5cd8ae244476768fdb30b0f521a1212482a4051fa27c2c58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x2a04ed4fa53ca9d46d4e2a6d1889c51b46ca9a4cc382994ed4c252ea964ed4aa36a295288ea00b0360c6c0c6d49a369636a49e35228ce13020a41318540351ea8e44d2eb26a3528c545a8d95149a2544aa2150ea8653faa15508a7b58d8d07141a0b70ee13a82540aa01934fea7e53ea9f14f68b70ee43027a49e52546ec354f093ba9d92754ac4e8a734ac6d392863f938a9c14dea6e49b525446caccc69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x161a0b090cc28582ac04afd2be55ea578abb4ec4d533332100ae90356ca5ab957622ab8415ba56ad94b0cc4556a8568ab34ac9aaac9562858c22b042af5572ab52ac4155a8e925292b4179142aa4552aa8553a06360726772696767696764a9b305e58153202c19152a0636a91430d09c51b13bb09951aa89542bda6052ebe6462c818c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x15abf5862c2d5d870c29612b08583af32311583260ab044c0d604b014c015feafe45faafc4bed2e557d2be52da5572be15eeaf650c5eaaf4579abc95e2af0577a0606bb95daaec406b912c8aeb4ad6caaa15d4ae95742b9d460660481abf4ec9ca5cc9999890172ab915be96f25c6ae24b852e056fac6c64615ade56eab711987056b6d5b4ad956c2964b95aead64b5512e15c8f16a22d35692b45139568259e8b3912e566ab31596aca564a16166780b2158e89621868b1903c358a8195ac440c0cacac6cadad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x2b646997a16178472b65c95b2d40f958d8dc9b2c74d0c7d031313656818195958d81b5dd8ca056060616120654994a661361b2874c2b85187a6660c327432642c25192ac9164699120606360726767697d61643b2174d902c7d2bd36bd307fa7a7a60fc2c4783f062f1f5d98df32dad8f2c756b638b1b58d2c65630b1758b23616d6d7a7a7c6c55e3436b0bd362892710f67d7c616c3ecd89a45c3caddecd893a616ce8c45620b0f40d872c3510c55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xe6d1d098d210290b475a32d150b0b1dc4c0da220303030303676ab264cacacee4dada1a4e8473425a0ad0167eb3e4acac0d58a572696772623c179602626cf56788181b3b52c0d9d2d679c772b132ec1a672bd9e646138c60501f2b00f95b3359c2211981186560656cdd1b1b9366ce9b35467668b182a062606a356669a35992c8d662e1b3058d8c8b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x6b59e09b605afa16161535e435d4d7106da9a662500b02dada062603036b495b53530b26d619c786b29ac2d5d6acb555aa2065606d4d6a49da588f33291edec0629c246a289b5040da7a06d350369cb414acb12e629c53942062697863616180981b4d5ec4d2c4da62f636b1c656968989834a4c61b81e1b4941484cc35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x6e081ab64acbb0e2ec086c0f99183a0d89b1834dbd6dc8da5b6d43706dab2660fb6c5b5a3636d956d48881b0202c1b836d28d818da58db6878d0c5a6ce8670600db2226d9903134b6acb654d12d916c68670ce4c86c4b6142c25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x726b925c8ae41930303939313e13d2d2fac2c94ab03e71e959c7229c4271a89b8c5c5a06e290371081b894b2256dc97314e29cae0357e9de1b99986a2656e2103f8696e1d03ee653c631c32e152bf41c221c1ae0963631a0af0cac3308803702b0c700b7f5bf21beadf16f6b7a42c2c9013036f2bd8181a595958dc9b5b7847206ee8660d8dd9ab375417860dd16e6b725b8a0636063726967697660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0xde0a26d990374ca59a34f0d784b915e0af016363298efd04700ace55722bbe5deaef10b0b1e9dda774bb9427baf5cfba62bc6077084f2b4bd3a30e023bb75db2ed575ea588f3316823bb45d9aec973e95a588f0b1881d8aec175ebae419886eb57589d5aea909eea54b7508e5d3333205d3a06e990181ba54acc3ae91936b7468fee890e85740b9f4e790e5d2b93058dce7539c5cdae6973295a5b985cbae5911e16460e55728a592c2c35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x6afd030f79330d47babdc4267b684ded27b287b09ebaf597aabd442c2cac08e56f4d7a4959581a5a5958195046d2f4de8a4b83d043306c079e9e7206030303388e3cd4f311b79681b3a46c0d2caced2b94e8a7606369619c33984eed08e11e4c8c33776856e9918c2e7949e4af214b78e9e322b4b78a8d211c330570de2256063727a6862284739558c21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x26565656fd11b4b937e6b5a18c426c60801bf044db3206a357e4e1bf144df82c6c64301e1bef4cc2500c4c3ee42c2a0fb519832fb17d6e1bea5f4afa1032b0330e9d95e99991c3e75f32267ca81818d81c99d95f5858f4f9113ab7c6818181be140c0cacac6dcdac5392496afd7c4898ddd8742606f857b137b7c089bd8d9b71940c4eadefa18c30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x838c1b60d32607015938029eca0607270656feacf427c99dd4ac4f95c184ec27c99df7ae0ba961ee25a281613082ce1882aa0a234882f13c23c134b22fe52b032b8249574ee4c4782f22a08ae052d1608281ec0e42c2c60206a68e899ebb0316fa902d68ec064f77776479b230197b40a604b0214076033e6463b40544cf5d2cb60224036012c63127f53db0054005ffa7fcbfd5fe2fed7f48b71de4d0fe51544ac2fe16fa965a3f74aa21fb2fd5333326dec6c8c187b18c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x23da8f4c7963c24b47763b31d50b1ba3a31cd1b8e485e25a38b1c18de9987411d1b98da9a34aeb1b1032b2b038d6c6a4ed2d2c47999651a58d0c6740e333195464631a6be8c7703138c481c614b1a5758c0818195958195c5f64ced2cd7d19831798bafd85c5c42e2db1698b2c5850e2ba86168acc5562a21714d8a4c51628313d89cc4d6262166712d33556253125890c476233115888c436213105fb88085c3f61f30f5878c3b5b530e9872a1c3850e1ba170d986aa9461a30cd0b864c314da30c185ec2e616b0b185685c2a4ce14b10a14226427484ca18790950381ab4840c0cacac6dcdad0c6f3dc6122e050b0b0e108d00e21129ed7b4a10a840b80568277920fb0793c0c1d4bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x948ca365129428587c363728143094bb02a4fa262727903034b2b6ca81819581b5dd90f275938c9b7cc8c3769e89b6664d32659308181a595c9740fcc8c8e2b0ac6e4b2c650d24aa928c936493245490523d91ca3baab92a851c58d6999997e91ac9a3ba16160dc8c5cc6e45b2290fd225471644214a43b21990aa8d642320d9048181c8152018fec6b5453271f98fac7c4dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x984a60be646164c065fa06972f997a8dc8565e233254a92898c25976cba65ca772e136ac6d65ba31a4a28f4cb64cc314a451e94b565a32cd0b1312c94b165832bd95ccad42e6c604ac52ad0b0b0b00c6e5528612a54b2a194e92411b03bb13e532258ae52a369686228920b724accc2d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0xcc0a132d856db3490c268b341039928181a5add4ad2cad6ca3726d733d27a672660a80715b4aea0bc3199abf74b12fe51b031b934b3b3b4b3b2b8d982f2702c08998e198601fbb0d1e0a07d32d9949e6462293255be96f213214c74e0d5becc6662b311636326e4e61a3727d430c92a54a46ec24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x15d2240fd2169021d051f68f2a3a97d347111d46da34d19546b461a2ed1640745503a28d136892666ae54c3b445935cad10687a828a1ca86a49a852725930b14e862a16a853425a108589741da0cd05682340d10505524c2c2028131b5344d0168020607272613d2d2fac2c8e9fe9071ff3f90b9fa85a7e33ed9f4cf967c2873dd430b4f667ab3d10b9e68279e48279e2cf04cc2d3e9decee676b3b19d6cea674a41c7fcb7674339d9cc85ce5672338d78ace25b6b3859c0a1cdf50e6f216ce19baa9b66e336d0b9b4cd94dbb3619ae8279accd54ce6a21709e189a6a184186073317f08195b4940c0cacac6dcdad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x2a0b50153f42c3553e54f5a1885858720195d3c50c2753b69d34e553854950ad47d0350d6eeec82292a660b95a182051f69bb761253644c4e9aa060696574d103032b6bbb1fe99b4c9a62d3054bdf323149c5226d99a5cd2d6962060696574ad03f323238a1ab4140e952061620d2954a1a4ea932a4aa92348d50a4cccc7d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xab0d57531d808bfb4b130154f8c015a523607559aaa970a7913b3ca9764de297551aa6d526a8a9a0bca0b05ea82262753d7068f77624bf05eea73535a989e646270189f2ba6ca1860a769760c2a5a7991841529a92d4852ea3a57465a8cd4546b53b54a13184aa509511a869986550957f461050c4cccc1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0xb26d9252cad2ec8a3dc6ec828de6c7258f6c73215344c98f02060763593933b2b09fd6165195d8c6c5a7a53c0d8a6c4b6214bb0e958d84f09f263761921f36675856c22d632503e3216b6b6bb06b58df430bed7c617a623ec13605e311fd7601afe83fafc85feb07f5f507ead35d7c6bdad75e9af28bfa8ad7865e35ddaec90e6baad6d7a75d1e3ae6f1a1d7250dac2f4eb8b67d7c6175c1b32f6d6f6b735b5ad8b585d9d6b6b535a5d30b7ceadffab4286148981d50600356060656563606d686395675c2a5d848accab2a61c15910e6b1b3212c8cc95ff27be9581ae3571256b91378a5d626b0a5e9c2a2f2ab0266661d2afaabcd5d4ff14fe9c2215712eeaadaab4d59499 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xcc0a00581a06262769903032b2b1b03036bbb1b6d2b691036b230c80c4db3368db44da140c0cacac6c0cf39190e01958566612018180616115a04167d3309c2b3304acf36754b034bb38897a314acdb465346d9a56db665032b030330e9d95ada74ccca82bb30d97575ab6db2cd9540c0caeca296b6913e0625e8cb6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0xb6ec0b4b13035036988d81c975a6a6168ddb64dfa9619c33982f6f7539b4abf059cb6d5542db446ed9a40047612db25ee0fcc3db6281f08f6c108ea9acca699af05812b0859cb6bd3f297d4deb6b993b5a9da26c25b5881f00e1fc437bb56c0764ead91307550b6a937ada94c798f2504dec2381f7b8302e20976051e6460916a16305ed3b01e2c204fe1dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0xc4563058c450cc1805c56e221613ae1af6b848585868f60b0440d46a27705b80818195b0e6dfa06d629c84a6c9a370edf36f5032b0361c9d95e99990309d02c1793e9a26de36ed0181c981a5959170b1e04c4c0ea82f6f6060606f852b2b1b936bb7491e11d53dc32c8ccc6062f812b4b70e9581a5b8852d862576e53f69814dfb2623edc2840984db3a2619c31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 3 0x2ec0a1b23041ee0eec18 = true := by decide +kernel
theorem A : ∀ i t, g10u2p2 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84)))) (joinSafe (joinSafe (joinSafe (S a96) (S a108)) (joinSafe (S a120) (S a132))) (joinSafe (joinSafe (S a144) (S a156)) (joinSafe (S a168) (joinSafe (S a180) (S a192)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240))) (joinSafe (joinSafe (S a252) (S a264)) (joinSafe (S a276) (S a288)))) (joinSafe (joinSafe (joinSafe (S a300) (S a312)) (joinSafe (S a324) (S a336))) (joinSafe (joinSafe (S a348) (S a360)) (joinSafe (S a372) (joinSafe (S a384) (S a396)))))))
end g10u2m2
abbrev g10u2l2 := g10u2m2.A
namespace g10u2m1
abbrev K := chunk g10u2h g10u2p1 g10u2p2 9 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p1 i n := chunkSafe g10u2l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x5f79a06f240de2bc177aee41fbb57628e5d6ba90be586eeecc507e96e941fba173ae646fb95722e35c483f07ee146fb816fa37dbcb756e237d4c83f6dada53bb65d31f2d85aea1a1aead65aa95b512b69ad25a2b411becf59ca3966acc41f8a165a66666835b2964ad6c858eb1962ac478d86b0960ad6d7a7a6c057eaf9d35eabc78ceab5aed11fc63e447ae9434353d72ae1035ba06b656aad159a17d6485f2c237d6283f14217d6083f0b0b3981fabd5720fd5aab155a37d54aa5542a741f83f1be37c6fa9907ea5548a8d512a17ad40e98e9eb4fa9e53aaae9c536a694ca9852ea594aa94526a4948a9051ea3946a8c516a2944a884469999a048750ca15eb42283504a05403667f4fc9f53e27b7acf49e53c2774ecd99d53a2734e49c5b33826f7acdc9b5363663a4d69a934a684ce9996e4ca99131a624c2c99812fa5e4ba9712da5a4b29612ba564aaf595129a234a48585a0e514a093deb2724d49892d2524949091d232457ac8890d212414808fd1f23d478d98edb3ebb31d3d6394708dd1b20bc17b0437c6a8d119a324628c117a2e45a8b115a9dc54a7714a37c508df13a2644a89111a224428810b0b4e43e8790ea1c62c36a98690ca1842e8590aa1442c26c5849cb08a1041e83906a860c42c16c58295b04b160876c0e81902a044068580900a0042dc8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 10 0x31ce35c638b714e25c4217c1fe1d0befb42fe1907ee541fe156b61b84706a1a19fe078244de4a5e05c36a3806fe89addbbbb216fcdf5be37b6f4de5f3231482fde1bbb766eadd1b9b7242f85f7da17ee2dc1b7b6e6dadb146e0fd54dadb53696d0b59fd46f676ccd95b2363568b13616c0bc9afb5e6baa59ae35b6b4981acb5858d8caaabb566aad51a9b526a2d41a7b4e69ad31a5b4a5cad25a434768cd15a2343554d09a0b4067ecf923b3d678ced9d2b5ce59c3375a8cd99ab3452cccd9933145ccc197b2e4ccccb596b2c656ca994b2864ec9992b24646c8990b2063ec7961b1d638c6d8d319630c5d8b27f62ac5189b1248ec458830f61cc35862cbc2d8530956ec2183b064c0c158230345cc0980b005febf90b0b32c2f81bf50befc42fbed7d2f95f0bdd0bedbdb78df0bef651b83f53237deab59d546ef450d0d28 = true := by decide +kernel
theorem A : ∀ i t, g10u2p1 i = some t → ¬Fits t := afterBank (joinSafe (S a0) (S a12))
end g10u2m1
abbrev g10u2l1 := g10u2m1.A
namespace g10u2m0
abbrev K := chunk g10u2h g10u2p0 g10u2p1 5 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p0 i n := chunkSafe g10u2l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x55a3364c582f5cb562b54a54274c9522344856301e8686062cce8c2e6ce5 = true := by decide +kernel
theorem A : ∀ i t, g10u2p0 i = some t → ¬Fits t := afterBank (S a0)
end g10u2m0
abbrev g10u2l0 := g10u2m0.A
theorem bound10 : ¬Fits ⟨rootState 10 2,0⟩ := g10u2l0 0 _ (by decide +kernel)
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
theorem firstBit : full.testBit 0=true := by decide
def zeroPhase (w : Nat) := if w.testBit 0 then inverter full w else w &&& full
def gate (a b : Nat) (i : Fin 4) : Nat :=
  if i.val=0 then gateOut full true a b else if i.val=1 then gateOut full true a (inverter full b)
  else if i.val=2 then gateOut full true (inverter full a) b else gateOut full false a b
theorem evalInv (w j : Nat) : (inverter full w).testBit j = (full.testBit j ^^ (full.testBit j && w.testBit j)) := by
  simp only [inverter,Nat.testBit_and,Nat.testBit_xor]
theorem evalGate (op : Bool) (a b j : Nat) : (gateOut full op a b).testBit j =
    ((if op then a.testBit j && b.testBit j else a.testBit j || b.testBit j) && full.testBit j) := by
  cases op <;> simp only [gateOut,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true]
theorem evalPhase (w j : Nat) : (zeroPhase w).testBit j =
    (if w.testBit 0 then full.testBit j ^^ (full.testBit j && w.testBit j) else w.testBit j && full.testBit j) := by
  unfold zeroPhase
  split
  · exact evalInv w j
  · exact Nat.testBit_and _ _ _
theorem evalFree (a b : Nat) (i : Fin 4) (j : Nat) : (gate a b i).testBit j =
    (if i.val=0 then (a.testBit j && b.testBit j) && full.testBit j
     else if i.val=1 then (a.testBit j && (full.testBit j ^^ (full.testBit j && b.testBit j))) && full.testBit j
     else if i.val=2 then ((full.testBit j ^^ (full.testBit j && a.testBit j)) && b.testBit j) && full.testBit j
     else (a.testBit j || b.testBit j) && full.testBit j) := by
  fin_cases i <;> simp [gate,evalGate,evalInv]
theorem validInv (w : Nat) : Valid full (inverter full w) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,evalInv]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem validGate (op : Bool) (a b : Nat) : Valid full (gateOut full op a b) := by
  cases op <;> simp [Valid,gateOut,Nat.and_assoc]
theorem validPhase (w : Nat) : Valid full (zeroPhase w) := by
  unfold zeroPhase
  split
  · exact validInv w
  · simp [Valid,Nat.and_assoc]
theorem phaseBit (w : Nat) : (zeroPhase w).testBit 0=false := by
  simp only [evalPhase,firstBit]
  cases w.testBit 0 <;> rfl
theorem phaseSelf {w : Nat} (ok : Valid full w) (b : w.testBit 0=false) : zeroPhase w=w := by
  simp only [zeroPhase,b,Bool.false_eq_true,ite_false]
  exact ok
theorem doubleInv (w : Nat) : inverter full (inverter full w)=w &&& full := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalInv,Nat.testBit_and]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseInv (w : Nat) : zeroPhase (inverter full w)=zeroPhase w := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalPhase,evalInv,firstBit]
  cases w.testBit 0 <;> cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseNonzero {w : Nat} (ok : Valid full w) (nc : Nonconstant full w) : zeroPhase w≠0 := by
  unfold zeroPhase
  split
  · intro h
    have ee:=congrArg (inverter full) h
    rw [doubleInv,show w &&& full=w from ok,show inverter full 0=full by decide] at ee
    exact nc.2 ee
  · simpa [show w &&& full=w from ok] using nc.1
theorem phaseGate (a b : Nat) (op : Bool) :
    ∃ i : Fin 4, zeroPhase (gateOut full op a b)=gate (zeroPhase a) (zeroPhase b) i := by
  cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;> cases op
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
theorem diagonal {x : Nat} (v : Valid full x) (i : Fin 4) : gate x x i=x ∨ gate x x i=0 := by
  have xs : x &&& full=x := v
  have mask : gateOut full true x (inverter full x)=0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases a : x.testBit j <;> cases d : full.testBit j <;> simp [gateOut,inverter,Nat.testBit_xor,Nat.testBit_and,a,d]
  fin_cases i <;> simp [gate,gateOut, xs, show x &&& inverter full x &&& full=0 from mask,Nat.and_comm (inverter full x) x]
def binary (a b : Nat) : Finset Nat :=
  ((Finset.univ : Finset (Fin 4)).image (gate a b)).filter (fun z => z≠0)
def noUnary (_ : Nat) : Finset Nat := ∅
theorem optSub {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem buildFrom {b u S} (tr : TwoRun full target b u S) {A : Finset Nat}
    (cover : ∀ w∈S,zeroPhase w∈A) : Por.build binary noUnary (zeroPhase target) b A := by
  induction tr generalizing A with
  | done => exact cover _ (by simp)
  | unary a k na fresh useful child ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with eq|rest
    · subst w
      rw [phaseInv]
      exact cover _ (by simp)
    · apply cover
      cases k <;> simp_all [CircuitNormalization.optional]
  | @binary n nInv tail a b op ka kb ne na nb fresh useful child ih =>
    let z:=gateOut full op a b
    obtain ⟨i,eq⟩ := phaseGate a b op
    have nz : zeroPhase z≠0 := phaseNonzero (validGate op a b) useful
    have hold {A' : Finset Nat} (sub : A⊆A') (added : zeroPhase z∈A') :
        Por.build binary noUnary (zeroPhase target) n A' := by
      apply ih
      intro w hw
      rcases Finset.mem_insert.mp hw with e|rest
      · exact e ▸ added
      · apply sub
        apply cover
        rcases Finset.mem_insert.mp (optSub rest) with eq|inside
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (optSub inside)
    by_cases same : zeroPhase a=zeroPhase b
    · apply Or.inl
      rw [same] at eq
      rcases diagonal (validPhase b) i with self|zero
      · exact hold (Finset.Subset.rfl) (eq.trans self ▸ cover b (by simp))
      · exact (nz (eq.trans zero)).elim
    · apply Or.inr
      apply Or.inl
      refine ⟨zeroPhase a,cover _ (by simp),zeroPhase b,cover _ (by simp),same,zeroPhase z,?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩,nz⟩
      · exact hold (Finset.subset_insert _ _) (by simp)
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def Good (w : Nat) := Valid full w ∧ w.testBit 0=false ∧ w≠0
theorem goodNeFull {w} (g : Good w) : w≠full := by
  intro eq
  have b:=g.2.1
  rw [eq,firstBit] at b
  contradiction
theorem goodGate {a b} (ha : Good a) (hb : Good b) (i : Fin 4) (nz : gate a b i≠0) : Good (gate a b i) := by
  refine ⟨?_,?_,nz⟩
  · unfold gate
    split
    · exact validGate true a b
    · split
      · exact validGate true a _
      · split
        · exact validGate true _ b
        · exact validGate false a b
  · simp only [evalFree,ha.2.1,hb.2.1,firstBit]
    fin_cases i <;> rfl
theorem invBit {a} (h : Good a) : (inverter full a).testBit 0=true := by simp only [evalInv,firstBit,h.2.1];rfl
theorem invDiff {a b} (ha : Good a) (hb : Good b) : inverter full a ≠ b := by
  intro eq
  have h:=invBit ha
  rw [eq,hb.2.1] at h
  contradiction
theorem invNonconstant {a} (h : Good a) : Nonconstant full (inverter full a) := by
  constructor
  · intro eq
    have b := invBit h
    rw [eq] at b
    contradiction
  · intro eq
    have ee := congrArg (inverter full) eq
    rw [doubleInv,show a &&& full=a from h.1,show inverter full full=0 by decide] at ee
    exact h.2.2 ee
inductive Live : Nat → Finset Nat → Prop
  | done : Live 0 {target}
  | step {n tail} (a b : Nat) (i : Fin 4) (ka kb : Bool)
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gate a b i∉insert a (insert b tail)) (nz : gate a b i≠0)
      (child : Live n (insert (gate a b i) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Live (n+1) (insert a (insert b tail))
theorem subTail {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem swapTail (t : Finset Nat) (a b : Nat) (ka kb : Bool) :
    CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a =
    CircuitNormalization.optional (CircuitNormalization.optional t ka a) kb b := by
  cases ka <;> cases kb <;> simp [CircuitNormalization.optional,Finset.insert_comm]
theorem mixRight {n u a b : Nat} {t : Finset Nat} {ka kb : Bool} (ne : a≠b) (na : a∉t) (nb : b∉t)
    (g : ∀ w∈insert a (insert b t), Good w)
    (fresh : gateOut full true a (inverter full b) ∉insert a (insert b t))
    (useful : Nonconstant full (gateOut full true a (inverter full b)))
    (gz : Good (gateOut full true a (inverter full b)))
    (next : TwoRun full target n u (insert (gateOut full true a (inverter full b))
      (CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a))) :
    TwoRun full target (n+1) (u+1) (insert a (insert b t)) := by
  let z := gateOut full true a (inverter full b)
  let bt := CircuitNormalization.optional t kb b
  have ha := g a (by simp)
  have hb := g b (by simp)
  have old {w} (hw : w∈bt) : w∈insert a (insert b t) := Finset.mem_insert_of_mem (subTail hw)
  have tn : a∉bt := fun h => (Finset.mem_insert.mp (subTail h)).elim ne na
  have ni : inverter full b∉bt := fun h => invDiff hb (g _ (old h)) rfl
  have zz : z∉insert a (insert (inverter full b) bt) := by
    intro hz
    rcases Finset.mem_insert.mp hz with eq|ins
    · exact fresh (by simpa [z,eq])
    · rcases Finset.mem_insert.mp ins with eq|tail
      · exact invDiff hb gz eq.symm
      · exact fresh (old tail)
  have binaryRun : TwoRun full target (n+1) u (insert a (insert (inverter full b) bt)) :=
    .binary a (inverter full b) true ka false (Ne.symm (invDiff hb ha)) tn ni zz useful
      (by simpa [bt,CircuitNormalization.optional] using next)
  have repr : insert (inverter full b) (CircuitNormalization.optional (insert a t) kb b) =
      insert a (insert (inverter full b) bt) := by
    cases kb <;> simp [bt,CircuitNormalization.optional,Finset.insert_comm]
  have nf : inverter full b∉insert b (insert a t) := fun h =>
    invDiff hb (g _ (by simpa [Finset.insert_comm b a] using h)) rfl
  have result : TwoRun full target (n+1) (u+1) (insert b (insert a t)) :=
    .unary b kb (by simp [Ne.symm ne,nb]) nf (invNonconstant hb) (repr.symm ▸ binaryRun)
  simpa [Finset.insert_comm b a] using result
theorem actualize {n S} (run : Live n S) (good : ∀ w∈S, Good w) : ∃ u≤n, TwoRun full target n u S := by
  induction run with
  | done => exact ⟨0,by omega,.done⟩
  | step a b i ka kb ne na nb fresh nz child ih =>
    have gz := goodGate (good a (by simp)) (good b (by simp)) i nz
    have nc : Nonconstant full (gate a b i) := ⟨nz,goodNeFull gz⟩
    obtain ⟨u,hu,tail⟩ := ih (fun w h => by
      rcases Finset.mem_insert.mp h with eq|rest
      · exact eq ▸ gz
      · apply good
        rcases Finset.mem_insert.mp (subTail rest) with eq|inside
        · simp [eq]
        · exact Finset.mem_insert_of_mem (subTail inside))
    fin_cases i
    · exact ⟨u,by omega,.binary a b true ka kb ne na nb fresh nc tail⟩
    · exact ⟨u+1,by omega,mixRight ne na nb good fresh nc gz tail⟩
    · change gateOut full true (inverter full a) b ∉ _ at fresh
      change Nonconstant full (gateOut full true (inverter full a) b) at nc
      change Good (gateOut full true (inverter full a) b) at gz
      change TwoRun full target _ u (insert (gateOut full true (inverter full a) b) _) at tail
      have swap : gateOut full true b (inverter full a)=gateOut full true (inverter full a) b := by
        simp [gate,gateOut,Nat.and_comm b (inverter full a)]
      have r := mixRight (a:=b) (b:=a) (ka:=kb) (kb:=ka) ne.symm nb na
        (by simpa only [Finset.insert_comm b a] using good)
        (by simpa only [swap,Finset.insert_comm b a] using fresh)
        (by simpa only [swap] using nc) (by simpa only [swap] using gz)
        (by simpa only [swap,swapTail _ b a kb ka] using tail)
      exact ⟨u+1,by omega,by simpa only [Finset.insert_comm b a] using r⟩
    · exact ⟨u,by omega,.binary a b false ka kb ne na nb fresh nc tail⟩
theorem reify {zs S} (tr : Por.liveTrace binary noUnary target zs S) : Live zs.length S := by
  induction zs generalizing S with
  | nil =>
    change S={target} at tr
    exact tr ▸ Live.done
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,fresh,old,new⟩,tail⟩ := tr
    have path := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,nz⟩ := Finset.mem_filter.mp out
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp written
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      rw [before]
      exact .step a b i ka kb ne (by simp [t]) (by simp [t]) (before ▸ fresh) nz (after ▸ path)
    · simpa [noUnary] using out
theorem root {n u} (r : TwoRun full target n u roots.toFinset) : ∃ k≤n, Live k roots.toFinset := by
  have rootPhases : ∀ w∈roots, zeroPhase w=w := by decide
  have build := buildFrom r (A:=roots.toFinset) (fun w mem => by rwa [rootPhases _ (List.mem_toFinset.mp mem)])
  rw [show zeroPhase target=target by decide] at build
  obtain ⟨zs,le,S,sub,trail⟩ := Por.compress_trace build
  have run := reify trail
  have rawOK : ∀ w∈roots,Good w := by unfold Good Valid; decide
  obtain ⟨u',_,ordinary⟩ := actualize run (fun w mem => rawOK _ (List.mem_toFinset.mp (sub mem)))
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
        ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (Scheduled.plain ordinary) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,quiet⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,quiet⟩)
  exact ⟨zs.length,le,eq ▸ run⟩
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeSearch
open SixInputPrefix SixInputCompact MorningSuffix FreePhase CircuitNormalization
open PEqualNP.Outside.V_meta_127808__k14

def Fits (s : State) := s.inv = s.bin+1 ∧ (∀ w∈s.words.toFinset,Good w) ∧ ∃ n≤s.bin,Live n s.words.toFinset

theorem possible {s : State} (h : Fits s) : Possible full target s := by
  obtain ⟨eq,good,n,le,r⟩ := h
  obtain ⟨u,hu,p⟩ := actualize r good
  exact ⟨n,u,le,by omega,p⟩

def children (s : State) : List State :=
  if s.bin=0 then [] else
    let bin:=s.bin-1
    let inv:=bin+1
    let ds:=Fused.bank (inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then (List.finRange 4).flatMap (fun i =>
        let z:=gate a.1 b.1 i
        if allowed full s.words z then Fused.flags s.words bin inv ds a b z Fused.bothFlags else []) else []

theorem dep (a b : Nat) (i : Fin 4) : Inherit.Dep a b (gate a b i) := by
  intro r q hr hq ha hb
  simp only [evalFree,hr,hq,ha,hb]

def mirror (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 1 else i

theorem gateSwap (a b : Nat) (i : Fin 4) : gate b a (mirror i)=gate a b i := by
  fin_cases i <;> simp [mirror,gate,gateOut,Nat.and_comm,Nat.or_comm]

theorem inLt {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (lt : b<a) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  simp only [children,live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (((s.bin-1)+1)==0) a), Fused.bank_mem _ ha, List.mem_flatMap.mpr
    ⟨(b,Fused.mask (((s.bin-1)+1)==0) b), Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨i,by fin_cases i <;> decide,?_⟩
  simp only [ok,ite_true]
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  exact Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (dep a b i) pos

theorem inBoth {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (ne : a≠b) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have member := inLt (i:=mirror i) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [gateSwap] using ok)
      (by simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using pos)
    simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using member
  · exact inLt live ha hb lt ok pos

theorem step {s : State} {n S} (tr : Live n S) (repr : s.words.toFinset=S)
    (good : ∀w∈s.words.toFinset,Good w) (le : n≤s.bin) :
    doneAt target s=true ∨ ∃ q∈children s, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ s.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈s.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | step a b i ka kb ne na nb fresh nz run =>
    right
    have ha : a∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have gz := goodGate (good _ (List.mem_toFinset.mpr ha)) (good _ (List.mem_toFinset.mpr hb)) i nz
    let q : State := ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩
    have has : Fits q := by
      refine ⟨rfl,?_,_,by change _≤s.bin-1; omega,(Scheduled.binaryWords repr ne na nb).symm ▸ run⟩
      intro w mem
      rcases memChild.mp (List.mem_toFinset.mp mem) with eq|rest
      · exact eq ▸ gz
      · exact good w (List.mem_toFinset.mpr rest.1)
    exact ⟨q,inBoth (by omega) ha hb ne (Scheduled.allowedIf ⟨nz,goodNeFull gz⟩ (repr ▸ fresh)) (possible has),has⟩

theorem complete {s : State} (h : Fits s) : doneAt target s=true ∨ ∃ q∈children s,Fits q := by
  obtain ⟨_,good,n,le,r⟩ := h
  exact step r rfl good le
end FreeSearch
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeReport
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch
def edges (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        decide (next ((data >>> 2) % (2^nw)) = some t) && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨later _ _ (of_decide_eq_true link), ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def rowOK (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next nw hw (FreeSearch.children s) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases FreeSearch.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total code : Nat) : State :=
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  ⟨ws.foldr insertWord [], total-1, total⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option State) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option State) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : State), (none : Option State)=some t → ¬Fits t := by
  intro i t h
  contradiction
end FreeReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeCatalogue
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch FreeReport
def g9u1x : Array Nat := #[0x88888888,0x44444444,0x22222222,0xeeeeeeee,0xa0a0a0a0,0x50505050,0xa0a0a0a,0xfafafafa,0xc0c0c0c0,0x30303030,0xc0c0c0c,0xfcfcfcfc,0xaa00aa00,0x55005500,0xaa00aa,0xffaaffaa,0xcc00cc00,0x33003300,0xcc00cc,0xffccffcc,0xf000f000,0xf000f00,0xf000f0,0xfff0fff0,0xaaaa0000,0x55550000,0xaaaa,0xffffaaaa,0xcccc0000,0x33330000,0xcccc,0xffffcccc,0xf0f00000,0xf0f0000,0xf0f0,0xfffff0f0,0xff000000,0xff0000,0xff00,0xffffff00,0x88880000,0x77770000,0xffff8888,0xb0b0b0b0,0x4040404,0xf4f4f4f4,0xbbbb0000,0xffff4444,0xdd00dd00,0xff22ff22,0xdddd0000,0xffff2222,0xe0e0e0e,0xfefefefe,0xeeee0000,0x11110000,0xeeee,0xffffeeee,0x4c4c4c4c,0xecececec,0x5f005f00,0xffa0ffa0,0x5f5f0000,0xffffa0a0,0xdcdcdcdc,0xafaf0000,0xffff5050,0xc4c4c4c4,0xa0a0000,0xf5f50000,0xffff0a0a,0xfafa0000,0xfafa,0x3f3f0000,0xffffc0c0,0xcf00cf00,0xff30ff30,0xcfcf0000,0xffff3030,0xaeaeaeae,0xc0c0000,0xf3f30000,0xc0c,0xffff0c0c,0x54545454,0xfc00fc,0xfffcfffc,0xfcfc0000,0xfcfc,0xfffffcfc,0x55ff0000,0xffffaa00,0xaaff0000,0xffff5500,0xcc44cc44,0xcceeccee,0xff550000,0xffff00aa,0xffaa0000,0xffaa,0x22aa22aa,0x33ff0000,0xffffcc00,0xbbaabbaa,0xccff0000,0xffff3300,0xf0fcf0fc,0xff330000,0xffff00cc,0x55445544,0xffcc0000,0xffcc,0xfff0000,0xfffff000,0xa0aaa0aa,0xafaaafaa,0xf0ff0000,0xffff0f00,0xcc0ccc0c,0xccfcccfc,0xff0f0000,0xffff00f0,0xaaa0aaa0,0x55505550,0x4444cccc,0xeeeecccc,0xfafaf0f0,0x5500ff00,0xffaaff00,0x8888cccc,0xddddcccc,0xaa00ff00,0xff55ff00,0x33332222,0x4444,0x5500,0xffffffaa,0x2222aaaa,0xfcfcf0f0,0x3300ff00,0xffccff00,0x8888aaaa,0xbbbbaaaa,0xcc00ff00,0xff33ff00,0xaaaa2222,0xaaaaeeee,0xf0f03030,0xf0f0fcfc,0x55554444,0xf0f0c0c,0xa0aaaaa,0xfafaaaaa,0xc0ccccc,0xfcfccccc,0xf00ff00,0xfff0ff00,0xa0a0aaaa,0xc0c0cccc,0xf000ff00,0xff0fff00,0xccccfcfc,0xaaaaa0a0,0xccccc0c0,0x33333030,0xaaaaaa,0xaaffaaaa,0xaaaa00aa,0xaaaaffaa,0xaaaaaa00,0x55555500,0xfff4fff4,0xf4f4,0xfffff4f4,0xffffdd00,0xffffff22,0xdddddd00,0xfefe,0xf0f0fefe,0xffff5f00,0x5f00,0xffffffa0,0x5f5f5f00,0xdcdc,0x5050dcdc,0xc4c4cccc,0x404cccc,0xffffcf00,0x3030fcfc,0xfbfbaaaa,0x5454,0xffff5454,0xffff00fc,0x55545554,0xfffc,0x5454fcfc,0xa8a8fcfc,0xfcfc5454,0xaaaafefe,0xffff22aa,0xf5f4f5f4,0xf0f0fffc,0xffffa0aa,0xffffafaa,0xccfc,0xf0ccfc,0xffff5550,0xf4f4fcfc,0x5555ff00,0xf0f0f4f4,0xf0f0f5f0,0x3333ff00,0xfff0ff30,0xf0fff00,0x44444c4c,0xaaaaaeae,0x4444cc44]
def g9u1p0 := bank g9u1x 10 1 8 #[0xf9]
def g9u1p1 := bank g9u1x 9 42 14 #[0x43e4ff93be4df933e4bf92be49f923e47f91be45f913e43f90be41f9,0x83e5ff97be5df973e5bf96be59f963e57f95be55f953e53f94be51f9,0xa3e68b99fe67b99be65f993e63f98be61f9]
def g9u1p2 := bank g9u1x 8 333 26 #[0xc00ba4080be9000bbe4b802d9000bb64002df92c00b64002cd928006e40427b91c007c4041bf1000afe4002af9000a7e40002f9,0xcde40032b9000c6e4a002b90209ee49002f92000ba4081fe91c00be47002f10206fc40030f9000bfe46002f90204ba44402e9,0xebe40039f9000e3e40037f920013a4101fe91c013e4101af9000dbe40035f90c013a4100be92800ee40034f9000d1e40033f9,0x604fe40041f928016e41427b900103e4004079000ffe4003f79000fae4003db90c01764003ce9000efa4a004b924013e41022f9,0x804fe4a007b90709ee47007f10706fc40047f90011be40045f90c01f640044f92801ae41827b90607fe40043f90010be45006f9,0x13fe4004ef900136e4004cb900033e4a009b90012fe4004af928022e42027b900127e40048f90807fe47008f10806fc45008f9,0xc067e40057f90015be40055f92802ee4900bf92002fa42c1fe91c02fe40054f90014fe40052f900147e40050f92802ae4281ff9,0x28032e43027b90016be43059f900167e43058f900163e4900cf90c08be4800ce90c07fe4301fe90c077e4700cf90c06fe4301af9,0x1006be43c27b90018be400627900187e400617900183a4005fe92803ae4700ef90017be4005df928036e4005cf90016fe4400db9,0x1b7e4006cf91804ee4006bf91c04be4006af9001a7e40068f90019fe40066f91c047e40065f900193e40063f91009ee47010f9,0x1e3a40077e91c05be40076f9001d7e40074f9001cfe40072f9001c7e40070f9001bfe49014f91c053e4006ef92404fe47013f9,0x1fba4007df9191f7a4007de90006fe4641bf11807fe4601df91c063e4601af9001f3e4007bf91707fe4007af9001e7e40078f9,0x20fe40082f900073e4701af128066e46427b91c067c47019790006be4641a7981066e40081b919202e40080b9001ffe5f819e9,0x2006fe4701b792806ae46827b91a09de468273925069e4901a791a089e4681f791d069e40019f98506ae40085b98406ae40084b9,0x28073e4a01cb91c09fe47027b91c09de47027391c095e4901c791c089e4801cf91c07fe4701f791c075e4a01bf92806ee49c1bb9,0x20075e4001ef91d079e6341db900236e4748cb900232e4008bf90007fe4741fe90022be6241cf91c223e4e81cf91c21fe40086f9,0x1e07de4001df99107ae40091b99007ae40090b900083e4801ee90023fe63c1ef10023fc6381ef10023bc4a01db91d09ee4801de9,0x28082e48027b924083e4a01fb92707ee4901ff92307fe4801f799507fe40095f99407fe40093f90024be4a01eb91e09ee4781fe9,0x282e40024f92408b64009ff90027be4a021b924087640022f900276e4009cb90026fa4009ae900267c40098f10025fe40096f9,0x29be56824f92414fe400a5f900293e400a3f928092e49027b92808ee400a2f92808ae48827b92208f668422b900286e68022b9,0xabf9002abe4a0abb9282aae400a9f9002a3e4a027b92809ce6a427b9a809ee40028b90029fe40027b9]
def g9u1p3 := bank g9u1x 7 205 36 #[0xa02e99000b82799002b82ed9000b8add9000802ec9000b81fc9000702ed9000702ed1000b81bd1002b02ed9000b812c9000b811c91c0042731000a82739000007de9000002ed9,0x703079000a02f39000008ff12803002a90c00827a90000859e91c03002e10c0081be1000c00ce9000a02eb9000b827b9000902ed9000b81fe9000702ef1000b81bf1000602ed9,0xb3f90025404e900000b2f9000d81fe92803004a90001059e90003039e9280100ba900000b1b9000a03439002c0343900000afb90025402e91c00827312407002711c0081f61,0x1c03007d100000b9f90010c14f90010c13f9001b406f9000a041b900000b8f9001041fe900000b7b9000a04039001002739002d8403900100b53900000b4b9280300599000a03ca9,0xbdf9001341fb900000bcb90000059f9000301fe9000a0483900000bbe91c02027311c0201f711c05008f11c02013f1001b408f91c01c273100118273900000bae9280300799,0xc4f9000307de900000c3f90007057f900000c2f90007056f900000c1f9000a055b90015427b9001541fe90007055f1001541bf100000c0f900000bff90000095f900000bef1,0xa05839000905979000885979000309fe9280800ca92003027a9280301fa90c09c1fa91c03027390007059791c0301f6900000c6f90c06827390006859790c0681f6900000c5f9,0xc9f9240701379000706d791c06013b9001b418b9001f013b9000706a790007068f100000c879001882739000705e790016827b9000a059b9000a059390009c59b900000c7f9,0x707de1000707d69000687d69003407de9001f41be10006095d900000cff90025417d900000cef900000cdf9001e01fe9001e0cde900000ccf900000cb7900000caf9240701479,0x3442739002801a39002541a79000688c390007027391c068273100000d1b928070193100068273900070803900068803900000d0f9002047da9002007da9000a07da9001f427a9,0x70a9f12807027391c2a427b100070a8713a07027398907027391c2a427311c2a0273100070a039200702739280701f390007093f1000709579000708c39280801b39003441a39,0xa095b90025427b90009095d90025423d9003541fb9002448fb1002408fb1000a08fb10023c27b1000808fe10023c1fe10023c1f7100000d4b9000748f7100070d3d900070d2d9,0xd9e9002ac2739000a0a9b90036427a900090d8f100000d7e9000a0a2b900000d6b9000a09ba9000a099b12809020392808c1f39002881fe9]
def g9u1p4 := bank g9u1x 6 23 43 #[0xe182f200705509cc400e0aa0fb080000a0b8390050020b252007095009840140042c94f00c00827210038010b2c200702e09cc40120381728801c0b81f6100381704e2202b81c0b94400e05c0fa080ac0b81189,0x1c3658400e1b213908000070d13100500e0fa4200706d060e400003861bc8000070c2f1]
def g9u1h : Array Nat := #[0x9b,0x4f,0x8f,0x5b,0xab,0xd3,0x2f,0x97,0x1f,0xa7,0x57,0xb3,0xcb,0x6b,0x67,0xe3,0x37,0x3b,0x4d,0xc7,0x19,0x85,0x89,0x99,0x49,0x91]
namespace g9u1m4
abbrev K := chunk g9u1h g9u1p4 (fun _ => none) 1 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p4 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 11 0x2000800000004006003001000600400 = true := by decide +kernel
theorem A : ∀ i t, g9u1p4 i = some t → ¬Fits t := afterBank (joinSafe (S a0) (S a12))
end g9u1m4
abbrev g9u1l4 := g9u1m4.A
namespace g9u1m3
abbrev K := chunk g9u1h g9u1p3 g9u1p4 5 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p3 i n := chunkSafe g9u1l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x20280580080d120a0c00100102c008020280000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1000c80e2a041101cc9511058000006002068058901c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x2901c108c8680e8a810004414520840080000250094202129d03909d03800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x2002d010b407000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x218808620380000000800200100100000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x200071560300ab010002000000020030000040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x18000e00000000000040040000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x100114cbb301c598452081e20b0ecc07000f404807a010001b90050d40500e4d4030003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x400800800391082403a06350100040000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x200000800000b5282000400180000200400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x40080060014008004024aac0b809203c4928c14a3518120010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x2680e00000000000030a301a0040080100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xa880f4407a3340e0000000000800004d01c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x400180114810000015101c0080000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x40080100050022c81200400600215409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x20000080100000000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x155009000008008000000000400800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 1 0x59009 = true := by decide +kernel
theorem A : ∀ i t, g9u1p3 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (joinSafe (S a84) (S a96))))) (joinSafe (joinSafe (joinSafe (S a108) (S a120)) (joinSafe (S a132) (S a144))) (joinSafe (joinSafe (S a156) (S a168)) (joinSafe (S a180) (joinSafe (S a192) (S a204))))))
end g9u1m3
abbrev g9u1l3 := g9u1m3.A
namespace g9u1m2
abbrev K := chunk g9u1h g9u1p2 g9u1p3 8 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p2 i n := chunkSafe g9u1l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xf4390d43102d0a4250840e80c8054112000040c00040e331b53730b0b0c0000350c090700340c0b0210c028090b530b0882c6c050680042c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x3e82501100075112428811942482105506108a0740924c0418fa174168f21636028ea170001040b002a0200088160c0e2368691946117401625016050b22ac9dd828809a2488a020806502c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x332749943090cc6c996b0098956b535373530c90e2c2c6c20438b040cc6c102446dcd4c2220c791c42c83d0661002241b42a8390360e8930428a20880b40c08104d05211a0143a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x528bd00d05858ea0d058d8583016040588b90300000b00003016a0b106800082b42a4528585250800f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x660d801b21aa00703446680e6d61621c5858d840870608198d820648d82462802c173046c12331b0b0b0800ad28418000200008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10107e8010880040c0e9007800307083e4038001ea78810058d82001ea00170f1076800223a43941c2118666e9b286628304198493562c06c6c6c6c36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x8e962006d4dcc2424748ca2a020800800232006404548880024101002286a1a1201004341fa01d00b0310c084242d4c2c220b0b0b41422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x198d80030163608198d93901d4d46dcc2c2209884b41a83430420c0290c2d4c1810d290061210010430031290b1b0b4954c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x142003c00080004b40160c80000d002145298583a16a616a0858541616080000519b98209c92d4f41f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0xda81451b10949685b5ad48056003695a119561402c559001304f52d0580a48019d332655715a41551fa328de2a21910610276358930a0c0803205f45e41a2ea0b8816d0522d21650058054584ae8565555454d524000045f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x19a18094599a983086040734e486f5ad6945848098a568e2373a2e28d4b42ceb1a0ae80da2d1313a20b0096820e69c9714dcb6a332c4800a282a46907054908f013125a0db7a1636161100dc811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x12ec8d8d8d8443666ec80e19bb21636110d858d830663608198d820663616361000001d502466036ea8084cc6c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xf283c2078cc0cde5004666360800f0804ccc06c001c33530400000c1dd430b0b0910c1b0482c6c104300a0000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0xcc2c103306e0500f858d820010080170010097102320c07f401e04987e40044001f93ea7c48a803b1b930106fa9ed0888ed09a1636080f887b47a42c0bc93bb0001c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x8850aa1d0118d819828163608086442a0386636844074cc6c2d4c2020d0012338340d804266a60810680112094353530b0b0cd0c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x331b040179128807a35936498b42c30916418f6398b6358c409200516858240114813000600002e21f10158000902250f4802202c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x265984ce4509a5d1b9046c240b9863d0710e598e41c9742d4c1a956350b0706c2e4d068cc6c109546e490b09259954cc6c2400060b1b0141a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x9e50c126153a806271430482c6c2c0508a5d53048cc6d0ccc209742c12331b0410c0800200136801a0b9a412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x289030000160142800649b40c0285009858112e8d82534cca0a2180531a26d9a6819f4359742c120006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x15c8160ae536814aa6103600ae457a0800299134ab92b506f5490c0016ac42fab44d32ed52863b26742428691206d4b509124da06358402fc84282d14e8012005320500a540a44108014cca91d51a2043d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x331b0402c08a2671331b0900000384b4a280682c0810c0a05520783ab62abd08c15681e03ed82a4423530b531d422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x3ac9ba6e5b642c30b86ddb66d5b46c901002d4c75068cc6c10b340a730214c08430202d4c750b0882ec90486c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x14c2c6c05091cee13306add1bb341cb554c12b450c120b1b0414ee90b068cc6c100bb954c1a331b040000bb6412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0xc25429ad015ba2029935202900c2412c154a9a55fa000d06857c80680bd408e0b78b0126202d0b0212d001f7edf24c4bd6f1a367508a6210000b923483bb412d28a118148811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x10c0ac571133c34cc2e430202c2c10331b040cc6c10c45ac12331b0430d6b5333088cc6c10002002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x60ac640318c8988c04230b023150290c080b020cc6c100b020cc6e9d9e42400102c081b128a01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x150bb32e83792864863608000936cba668612016051b900705eb9081900b530500086b0b1b0bc742c0c2407ba200d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 9 0xcb40b0502c08cb403000ca415e94c222b10b1b0bcc42e0ae465201e43cb4cc6c2210c4baad55299483a = true := by decide +kernel
theorem A : ∀ i t, g9u1p2 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324))))))
end g9u1m2
abbrev g9u1l2 := g9u1m2.A
namespace g9u1m1
abbrev K := chunk g9u1h g9u1p1 g9u1p2 9 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p1 i n := chunkSafe g9u1l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x7f47e41f53e27b4467a4f29e11dd0ec9d53a239a724e29c137a6e4da818991a581191918189d0336256464676764746a89507acc9ad2b3520d29a133a0cc995322634ec4cec8c4c0c8cec0c4cb6918910727626624149595a406156c6042fa065e40c4c0cba81898197103233b03137b7b3b132da465606560680169232ca06584ec4c0c0cececec4c4c0c4c8c4d8cac0c0cb915d15902caa9595114d0a4945130303132824f42b2b13a0a4acad8cacad8d8cad02139135009892d25206494908981898191d7b2b2b7b2b632b4b032325656567988a888821a1092b20a064047e826067606c656f6f656f63e40c8c0d8d8ce90f50f10076958e92b1ca963840c4cac6e8181a58d9031aaf6c65656f656f696563440c8e6c66819595a923258c6286085e8b916a2c4568a914a1423b230313234b13a2640c4c4a89123234b002469696469a08d2b112462148c40b587d0313230f20626c61d40c4c0c4c0c8c8d8c8d2c8cac8d050e21b43480ca1842e8590550289184d2b0920228413b233b0307a0e41a83105a0a4ec12821034b23639b2b9b4b4b5c00e81902a044068180900a26060606c6560606964647360066c8c8cd8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x58181898581972970add2d9018181819b923033b13035aab440c0ccccd3a9d898181248d0dad9668b240d6281819d918989818989ac10357a069606ae40cac0cac0ced1b5b56a15881aad03033b233b2b23035b133b13034b034b0355206a940cea0b0354206a744ccccc4cec0cec0c4cec8c0ced8cac0c0cb65353206a554c8d48851a08c8cdc81918981819d81a892b23033b4b2822023c1acad42850213e91a79034ea5646765626465676464f43f49c48c4c0cec4d2c8c8c0d106b5b4da13481a6503033b2b233b23233b13033b032308a76069840cac0cea73234ba06964ed2a83b233b4b132303234b234b131303033b23134b082c69440c0d0a0b49a069242d22a4123d0181898181899d9191a58981898191a5818989a013d06d1ca3503462068b40d1481819dad9d898189818981a581a25034b0344206067682a1d5b43210a81a1103035b2b23133b5b5b035b130303034b032303131339d06ada090340a0626804ed6c0d6c4c0c0c0d2c0c8c0c0cecbc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x18185818189cb59433e4facf532a9e29da1606573a672ce10396b2944e3ac691d0b61522a1403c26a418a0d258e6ead81ccd8b0346525c81898189818981cd9034b032b2b2b2b32a6acd196b3362d0dceb5d13430139933140c4e60cbd033ba25ccb518212c8e5898d2b2b95a48530952072944c0d0e50a18989c9d03033b93226060696772544c8e48819da5b1c8d132b912060695c617baa60646267d40e4289c217f22f48e4095c7d8f31d4461843005feb996fa01d934a2b432a611c636c698ca4618830f5ecb957223594258c2b9566876462606754e88d098114d10d45d8b232b1544c062a430c397b31448e2681b4512622c218830f5fac397ea0270d618819dc2d85206c646760709610c1d8330545a95c1181a069840980b005febd97eafe5fab8d6aab8409bf17da0606fa5f29d9cd0f84c6819dbdd7b2c6f54ac02a70de576bd10b79a060309859581b1bc917af148cf0496cc58ebbd772ed5d8bad7523a5742e75ccb9572238d6f2cc592b215ba56a51aa0536a554824323926742924c45282e8590158e5c4b853811be86f256b6ba59ab791303130338a0a292d1303632b0aa0452c8d2c0da8ae9479bab716dada5b2b616bad65aab312b5b632d458cad908f409b4d6920606d15a0819c10c656060628433d16ace4ad9ab3160996b2964ac8574b1963ac644d8ab11030361ac240cde860a4840c0d2d80afd035f2bd5788055daba540 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 6 0x8606360616060626a646469616074c696d1943a2a361666ef5c4816363616a6d6d6e6163687506a754668ad01331b1b0b836b6b73331ba5349672cdd9ab2a63ec71893025dcb856eacb4fe9ad30a5a4ae93922a3d46488d0e20758fa32874556e0c0ddabad1b682d0c0d6d6c0c8cad6c8d22a395b5b1303130313034b034b03a42074740d469c2b73440e3cc6d88b015d8ba9702dc5b4b29a334268a9f92b5b232b24d4888f1035b035b632b0da0658d6d8d6e88add0d5b6406d6e0d0c4d0c2c6e8489818981a581a581d05032b032b82ccc0d0c0d0dd2b650303a022606062676460676473f40c0cc4 = true := by decide +kernel
theorem A : ∀ i t, g9u1p1 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36)))
end g9u1m1
abbrev g9u1l1 := g9u1m1.A
namespace g9u1m0
abbrev K := chunk g9u1h g9u1p0 g9u1p1 6 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p0 i n := chunkSafe g9u1l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x296867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49484746454443424140550 = true := by decide +kernel
theorem A : ∀ i t, g9u1p0 i = some t → ¬Fits t := afterBank (S a0)
end g9u1m0
abbrev g9u1l0 := g9u1m0.A
theorem bound9 : ¬Fits (rootState 9 10) := g9u1l0 0 _ (by decide +kernel)
end FreeCatalogue
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix MorningSuffix Scheduled CircuitNormalization PEqualNP.MetaComplexity
theorem rootBudget {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 7 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have test : Matrix.binateClique (rootState 6 u).words (SixInputCompact.wordsFor roots 19) (rootState 6 u).bin = true :=
      (by decide +kernel : Matrix.binateClique roots (SixInputCompact.wordsFor roots 19) 6 = true)
    exact Matrix.binateClique_sound test ⟨b,u,by change b ≤ 6; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [11,27,31]) run (by decide)
    have two : successiveDrops target 1 [11,27,31] = 2 := by decide
    rw [two] at bound
    by_contra! low
    have h : u = 0 ∨ u = 1 := by omega
    rcases h with hu | hu <;> simp_all
theorem coreLower (s : Nat) (has : HasCircuitSize 5 (fun x : Fin 5 → Bool => (185275230 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,ev⟩ := has
  have sampleTarget : ∀ r : Fin 32, target.testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 32) : C.eval (sample i) = target.testBit i.val :=
    (ev _).trans (sampleTarget i)
  obtain ⟨b0,u0,total,base⟩ := initial fan rep
  obtain ⟨b,u,tally,run⟩ := schedule base
  obtain ⟨hb,hu⟩ := rootBudget (forget run)
  by_contra! low
  have signed : b=10 := by
    by_contra ne
    have le : b≤9 := by omega
    obtain ⟨k,kl,free⟩ := FreePhase.root (forget run)
    have rawOK : ∀ w∈roots, FreePhase.Good w := by unfold FreePhase.Good Valid; decide
    exact FreeCatalogue.bound9 ⟨rfl,fun w mem => rawOK _ (List.mem_toFinset.mp mem),k,by change k≤9; omega,free⟩
  subst b
  exact bound10 ⟨10,u,by rfl,by change u ≤ 2; omega,run⟩
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Elim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

abbrev table (n mask : Nat) : (Fin n → Bool) → Bool := fun x => mask.testBit (tableIndex x)

end PEqualNP.Outside.V_meta_127808__k14.Elim

namespace PEqualNP.Outside.V_meta_127808__k14.Relabel
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def idx {n : Nat} (p : Fin n → Fin n) (i : Nat) : Nat :=
  if h : i < n then (p ⟨i,h⟩).val else i

def gate {n} (p : Fin n → Fin n) (g : Gate) : Gate := ⟨g.op, g.inputs.map (idx p)⟩

theorem getD_eq {n} (p : Fin n → Fin n) (x : Fin n → Bool) (w : List Bool) (i : Nat) :
    (List.ofFn (fun j => x (p j)) ++ w).getD i false =
    (List.ofFn x ++ w).getD (idx p i) false := by
  by_cases h : i < n
  · simp only [idx, dite_eq_left h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left (by simp)]
    simp [h]
  · simp only [idx, dite_eq_right h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h),
        List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

theorem simulate {n} (p : Fin n → Fin n) (x : Fin n → Bool) :
    ∀ (gs : List Gate) (w : List Bool), ∃ t : List Bool,
      run gs (List.ofFn (fun j => x (p j)) ++ w) = List.ofFn (fun j => x (p j)) ++ t ∧
      run (gs.map (gate p)) (List.ofFn x ++ w) = List.ofFn x ++ t := by
  intro gs; induction gs with
  | nil => intro w; exact ⟨w,rfl,rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ w).getD (idx p i) false)
    have eqv : g.op.eval (g.inputs.map fun i => (List.ofFn (fun j => x (p j)) ++ w).getD i false) = v := by
      dsimp [v]; congr 1; apply List.map_congr_left; intro i _; exact getD_eq p x w i
    obtain ⟨t,ha,hb⟩ := ih (w ++ [v])
    refine ⟨t, ?_, ?_⟩
    · change run gs ((List.ofFn (fun j => x (p j)) ++ w) ++ [_]) = _
      simpa only [eqv, List.append_assoc] using ha
    · change run (gs.map (gate p)) ((List.ofFn x ++ w) ++ [_]) = _
      simpa [gate, v, List.map_map, Function.comp_def, List.append_assoc] using hb

theorem relabel {n t} (p : Fin n → Fin n) {f : (Fin n → Bool) → Bool} (h : HasCircuitSize n f t) :
    HasCircuitSize n (fun x => f (fun j => x (p j))) t := by
  obtain ⟨C, hf, hs, he⟩ := h
  refine ⟨⟨C.gates.map (gate p), idx p C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    simpa [gate] using hf g0 hg0
  · simpa [Circuit.size] using hs
  · intro x
    obtain ⟨w,ha,hb⟩ := simulate p x C.gates []
    rw [List.append_nil] at ha hb
    change _ = f (fun j => x (p j))
    rw [← he (fun j => x (p j))]
    change (run (C.gates.map (gate p)) (List.ofFn x)).getD (idx p C.output) false =
      (run C.gates (List.ofFn (fun j => x (p j)))).getD C.output false
    rw [ha,hb]; exact (getD_eq p x w C.output).symm
end PEqualNP.Outside.V_meta_127808__k14.Relabel

namespace PEqualNP.Outside.V_meta_127808__k14.Combine
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Outside.V_meta_127808__k14.Elim
def perm : Fin 6 → Fin 6 := ![0,1,5,2,4,3]
theorem project {s : Nat} (hs : HasCircuitSize 6 (table 6 122460525706499566) s) :
    ∃ u, u + 1 ≤ s ∧ HasCircuitSize 5 (table 5 185275230) u := by
  have hre := PEqualNP.Outside.V_meta_127808__k14.Relabel.relabel perm hs
  have ident : (fun x : Fin 6 → Bool => table 6 122460525706499566 (fun j => x (perm j))) = table 6 795751053933810526 := by
    funext x
    exact (by decide +kernel : ∀ x : Fin 6 → Bool, table 6 122460525706499566 (fun j => x (perm j)) = table 6 795751053933810526 x) x
  rw [ident] at hre
  have dep : ∃ x : Fin 6 → Bool, table 6 795751053933810526 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ table 6 795751053933810526 x :=
    ⟨fun i => (16 : Nat).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) ≠ table 6 795751053933810526 (Fin.snoc y' true) :=
    ⟨fun i => (1 : Nat).testBit i.val, fun i => (0 : Nat).testBit i.val, by decide +kernel⟩
  have eq : (fun y : Fin 5 → Bool => table 6 795751053933810526 (Fin.snoc y true)) = table 5 185275230 := by
    funext y
    exact (by decide +kernel : ∀ y : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) = table 5 185275230 y) y
  simpa only [eq] using gate_elim_one 5 (table 6 795751053933810526) true s dep nc hre
end PEqualNP.Outside.V_meta_127808__k14.Combine

namespace PEqualNP.Outside.V_meta_127808__k14.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuit : Circuit := {
  gates := [⟨.and, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 18]⟩]
  output := 19 }
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : Nat).testBit (tableIndex x)) 14 := by
  refine ⟨circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127808__k14.Witness

theorem PEqualNP.Outside.V_meta_127808__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_127808__k14.Witness.upper, ?_⟩
  intro s hs
  obtain ⟨u, hu, core⟩ := PEqualNP.Outside.V_meta_127808__k14.Combine.project hs
  have h := PEqualNP.Outside.V_meta_127808__k14.Front.coreLower u core
  omega
