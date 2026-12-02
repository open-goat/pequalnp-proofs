import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124877__k13_aux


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

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 5028854275

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (5028854275 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


def inpw_0 : List W := [⟨42,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨2688,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨172032,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨8322,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨33288,0xf0,0x99999,0x60,0x99969,0,0,0⟩,⟨133152,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 174762 141826 32936 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_0 : checkNode 174762 141826 32936 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5) = true := by decide +kernel
lemma sub_0 : SubRefute 174762 5 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨37,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨151552,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨39728447488,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1073745921,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4294983684,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨34359869472,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 39728599077 4295102465 35433496612 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_1 : checkNode 39728599077 4295102465 35433496612 0xfffff 0 0 5 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 5) = true := by decide +kernel
lemma sub_1 : SubRefute 39728599077 5 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨38,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨155648,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨40802189312,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491842,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4294983684,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨34359869472,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 40802344998 4295106562 36507238436 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_2 : checkNode 40802344998 4295106562 36507238436 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5) = true := by decide +kernel
lemma sub_2 : SubRefute 40802344998 5 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨2368,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨151552,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨39728447488,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1073745984,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨4294983936,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩,⟨34359871488,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 39728601408 4295104512 35433496896 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_3 : checkNode 39728601408 4295104512 35433496896 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 39728601408 5 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨2432,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨155648,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨40802189312,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491968,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨4294983936,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩,⟨34359871488,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 40802347392 4295108608 36507238784 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_4 : checkNode 40802347392 4295108608 36507238784 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 40802347392 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨2816,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨180224,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨47244640256,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨4294983936,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8589967872,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨34359871488,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 47244823296 4295100928 42949722368 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_5 : checkNode 47244823296 4295100928 42949722368 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5) = true := by decide +kernel
lemma sub_5 : SubRefute 47244823296 5 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨14,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨234881024,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨15032385536,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181038082,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4362076164,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨8724152328,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 15267266574 4462739458 10804527116 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_6 : checkNode 15267266574 4462739458 10804527116 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 15267266574 5 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨38,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨637534208,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨40802189312,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181038082,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4362076164,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨34896609312,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 41439723558 4865392642 36574330916 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_7 : checkNode 41439723558 4865392642 36574330916 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 41439723558 5 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨42,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨2688,0xff0,0x44444444,0xbb0,0x44444bb4,0,0,0⟩,⟨172032,0xff000,0x88888888,0x77000,0x88877888,0,0,0⟩,⟨11010048,0xfff00000,0x0,0xfff00000,0xfff00000,1,0,1⟩,⟨532610,0xf0f00f,0x44444444,0xb0b00b,0x44b4b44b,0,0,0⟩,⟨2130440,0xf0000f0,0x99999999,0x6000060,0x96999969,0,0,0⟩,⟨8521760,0xf00f0f00,0x22222222,0xd00d0d00,0xd22d2d22,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 11184810 11151874 32936 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_8 : checkNode 11184810 11151874 32936 0xffffffff 32 32 6 [(174762,6)] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 6) = true := by decide +kernel
lemma sub_8 : SubRefute 11184810 6 :=
  prove_submat chk_8 (ball_cons sub_0 (ball_nil)) ok_8
def inpw_9 : List W := [⟨42,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨2688,0xff0,0x44444444,0xbb0,0x44444bb4,0,0,0⟩,⟨172032,0xff000,0x88888888,0x77000,0x88877888,0,0,0⟩,⟨704643072,0xfff00000,0x0,0xfff00000,0xfff00000,1,0,1⟩,⟨33562754,0xf0f00f,0x44444444,0xb0b00b,0x44b4b44b,0,0,0⟩,⟨134251016,0xf0000f0,0x99999999,0x6000060,0x96999969,0,0,0⟩,⟨537004064,0xf00f0f00,0x22222222,0xd00d0d00,0xd22d2d22,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 704817834 704784898 32936 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_9 : checkNode 704817834 704784898 32936 0xffffffff 32 32 6 [(174762,6)] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 6) = true := by decide +kernel
lemma sub_9 : SubRefute 704817834 6 :=
  prove_submat chk_9 (ball_cons sub_0 (ball_nil)) ok_9
def inpw_10 : List W := [⟨2880,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨184320,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨48318382080,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨1073745984,0x1fc000,0x112244891,0x1b8000,0x1123b8891,0,0,0⟩,⟨4294983936,0x7f0000000,0x60c18306,0x790000000,0x790c18306,0,0,0⟩,⟨8589967872,0x7f,0x2850a1428,0x57,0x2850a1457,1,0,1⟩,⟨34359871488,0xfe03f80,0x408102040,0x7e01f80,0x407f01fc0,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 48318569280 4295105024 44023464256 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_10 : checkNode 48318569280 4295105024 44023464256 0x7ffffffff 32 32 6 [(39728601408,6)] inpw_10 = true := by decide +kernel
lemma ok_10 : (rs_10).all (fn_10 6) = true := by decide +kernel
lemma sub_10 : SubRefute 48318569280 6 :=
  prove_submat chk_10 (ball_cons sub_3 (ball_nil)) ok_10
def inpw_11 : List W := [⟨2944,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨188416,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨49392123904,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2147491968,0x1fc000,0x112244891,0x1b8000,0x1123b8891,0,0,0⟩,⟨4294983936,0x7f0000000,0x60c18306,0x790000000,0x790c18306,0,0,0⟩,⟨8589967872,0x7f,0x2850a1428,0x57,0x2850a1457,1,0,1⟩,⟨34359871488,0xfe03f80,0x408102040,0x7e01f80,0x407f01fc0,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 49392315264 4295109120 45097206144 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_11 : checkNode 49392315264 4295109120 45097206144 0x7ffffffff 32 32 6 [(40802347392,6)] inpw_11 = true := by decide +kernel
lemma ok_11 : (rs_11).all (fn_11 6) = true := by decide +kernel
lemma sub_11 : SubRefute 49392315264 6 :=
  prove_submat chk_11 (ball_cons sub_4 (ball_nil)) ok_11
def inpw_12 : List W := [⟨37,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2368,0x3f80,0xc183060c,0x3980,0xc183398c,1,0,1⟩,⟨151552,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨39728447488,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨1073745985,0x1fc07f,0x244891224,0x16c05b,0x24496d25b,0,0,0⟩,⟨4294983940,0x7f0000000,0x193264c99,0x660000000,0x663264c99,0,0,0⟩,⟨34359871520,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 39728601445 4295104513 35433496932 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_12 : checkNode 39728601445 4295104513 35433496932 0x7ffffffff 32 32 6 [(39728599077,6)] inpw_12 = true := by decide +kernel
lemma ok_12 : (rs_12).all (fn_12 6) = true := by decide +kernel
lemma sub_12 : SubRefute 39728601445 6 :=
  prove_submat chk_12 (ball_cons sub_1 (ball_nil)) ok_12
def inpw_13 : List W := [⟨38,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2432,0x3f80,0xc183060c,0x3980,0xc183398c,1,0,1⟩,⟨155648,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨40802189312,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2147491970,0x1fc07f,0x244891224,0x16c05b,0x24496d25b,0,0,0⟩,⟨4294983940,0x7f0000000,0x193264c99,0x660000000,0x663264c99,0,0,0⟩,⟨34359871520,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 40802347430 4295108610 36507238820 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_13 : checkNode 40802347430 4295108610 36507238820 0x7ffffffff 32 32 6 [(40802344998,6)] inpw_13 = true := by decide +kernel
lemma ok_13 : (rs_13).all (fn_13 6) = true := by decide +kernel
lemma sub_13 : SubRefute 40802347430 6 :=
  prove_submat chk_13 (ball_cons sub_2 (ball_nil)) ok_13
def inpw_14 : List W := [⟨2368,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨151552,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨9699328,0x3fff8000,0x0,0x3fff8000,0x3fff8000,1,0,1⟩,⟨39728447488,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨1074008128,0xf83e0,0x25294a529,0xb02c0,0x2529b26c9,0,0,0⟩,⟨4296032512,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0,0,0⟩,⟨34368260096,0x3e007c1f,0x421084210,0x1e003c0f,0x41f083e0f,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 39738300736 4304803840 35433496896 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_14 : checkNode 39738300736 4304803840 35433496896 0x7ffffffff 32 32 6 [(39728601408,6)] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 6) = true := by decide +kernel
lemma sub_14 : SubRefute 39738300736 6 :=
  prove_submat chk_14 (ball_cons sub_3 (ball_nil)) ok_14
def inpw_15 : List W := [⟨2432,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨155648,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨9961472,0x3fff8000,0x0,0x3fff8000,0x3fff8000,1,0,1⟩,⟨40802189312,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨2148016256,0xf83e0,0x25294a529,0xb02c0,0x2529b26c9,0,0,0⟩,⟨4296032512,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0,0,0⟩,⟨34368260096,0x3e007c1f,0x421084210,0x1e003c0f,0x41f083e0f,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 40812308864 4305070080 36507238784 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_15 : checkNode 40812308864 4305070080 36507238784 0x7ffffffff 32 32 6 [(40802347392,6)] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 6) = true := by decide +kernel
lemma sub_15 : SubRefute 40812308864 6 :=
  prove_submat chk_15 (ball_cons sub_4 (ball_nil)) ok_15
def inpw_16 : List W := [⟨2816,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨180224,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0,0,0⟩,⟨11534336,0x3fff8000,0x0,0x3fff8000,0x3fff8000,1,0,1⟩,⟨47244640256,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨4296032512,0x7c00f8000,0xc6318c63,0x7000e0000,0x7063e0c63,0,0,0⟩,⟨8592065024,0x1f0001f,0x318c6318c,0x1300013,0x319363193,0,0,0⟩,⟨34368260096,0x3e007fe0,0x421084210,0x1e003de0,0x41f083df0,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 47256357632 4306635264 42949722368 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_16 : checkNode 47256357632 4306635264 42949722368 0x7ffffffff 32 32 6 [(47244823296,6)] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 6) = true := by decide +kernel
lemma sub_16 : SubRefute 47256357632 6 :=
  prove_submat chk_16 (ball_cons sub_5 (ball_nil)) ok_16
def inpw_17 : List W := [⟨14,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨896,0x3f80,0xc183060c,0x3980,0xc183398c,1,0,1⟩,⟨234881024,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨15032385536,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181038210,0x1fc07f,0x244891224,0x16c05b,0x24496d25b,0,0,0⟩,⟨4362076420,0x7f0000000,0x193264c99,0x660000000,0x663264c99,0,0,0⟩,⟨8724152840,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 15267267470 4462739970 10804527500 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_17 : checkNode 15267267470 4462739970 10804527500 0x7ffffffff 32 32 6 [(15267266574,6)] inpw_17 = true := by decide +kernel
lemma ok_17 : (rs_17).all (fn_17 6) = true := by decide +kernel
lemma sub_17 : SubRefute 15267267470 6 :=
  prove_submat chk_17 (ball_cons sub_6 (ball_nil)) ok_17
def inpw_18 : List W := [⟨38,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2432,0x3f80,0xc183060c,0x3980,0xc183398c,1,0,1⟩,⟨637534208,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨40802189312,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181038210,0x1fc07f,0x244891224,0x16c05b,0x24496d25b,0,0,0⟩,⟨4362076420,0x7f0000000,0x193264c99,0x660000000,0x663264c99,0,0,0⟩,⟨34896611360,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 41439725990 4865394690 36574331300 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_18 : checkNode 41439725990 4865394690 36574331300 0x7ffffffff 32 32 6 [(41439723558,6)] inpw_18 = true := by decide +kernel
lemma ok_18 : (rs_18).all (fn_18 6) = true := by decide +kernel
lemma sub_18 : SubRefute 41439725990 6 :=
  prove_submat chk_18 (ball_cons sub_7 (ball_nil)) ok_18
def inpw_19 : List W := [⟨3904,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨249856,0xfffc000,0x70e1c3870e1c38,0x8f1c000,0x70e1c388f1dc38,0,0,0⟩,⟨15990784,0xfffffff0000000,0x81020408102040,0x7efdfbf0000000,0x7efdfbf8102040,0,0,0⟩,⟨266304,0x7f01fc000,0x2040810204081,0x7e01f8000,0x2040fe03f8081,0,0,0⟩,⟨1065216,0x3f800000000,0x142850a142850a,0x3a800000000,0x142ba8a142850a,0,0,0⟩,⟨2130432,0x1fc000000007f,0x20408102040810,0x1bc000000006f,0x21bc810204086f,0,0,0⟩,⟨4260864,0x0,0xc993264c993264,0x0,0xc993264c993264,0,0,0⟩,⟨8521728,0xfe00000fe03f80,0x0,0xfe00000fe03f80,0xfe00000fe03f80,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 16244544 11934208 4310336 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_19 : checkNode 16244544 11934208 4310336 0xffffffffffffff 0 0 6 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 6) = true := by decide +kernel
lemma sub_19 : SubRefute 16244544 6 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨3968,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨253952,0xfffc000,0x70e1c3870e1c38,0x8f1c000,0x70e1c388f1dc38,0,0,0⟩,⟨16252928,0xfffffff0000000,0x81020408102040,0x7efdfbf0000000,0x7efdfbf8102040,0,0,0⟩,⟨532608,0x7f01fc000,0x2040810204081,0x7e01f8000,0x2040fe03f8081,0,0,0⟩,⟨1065216,0x3f800000000,0x142850a142850a,0x3a800000000,0x142ba8a142850a,0,0,0⟩,⟨2130432,0x1fc000000007f,0x20408102040810,0x1bc000000006f,0x21bc810204086f,0,0,0⟩,⟨4260864,0x0,0xc993264c993264,0x0,0xc993264c993264,0,0,0⟩,⟨8521728,0xfe00000fe03f80,0x0,0xfe00000fe03f80,0xfe00000fe03f80,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 16510848 12200448 4310400 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_20 : checkNode 16510848 12200448 4310400 0xffffffffffffff 0 0 6 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 6) = true := by decide +kernel
lemma sub_20 : SubRefute 16510848 6 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨43,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0,0,0⟩,⟨2752,0xffc00,0x318c6318c6318c,0x9cc00,0x318c6318c9cd8c,0,0,0⟩,⟨176128,0x7fff00000,0x42108421084210,0x3def00000,0x421083def84210,0,0,0⟩,⟨11272192,0x7ffff800000000,0x0,0x7ffff800000000,0x7ffff800000000,0,0,0⟩,⟨266305,0xf801f0001f,0x10842108421084,0xd801b0001b,0x1084d909b2109b,1,0,1⟩,⟨532610,0x1f003e0003e0,0x21084210842108,0x17002e0002e0,0x2117422e8422e8,0,0,0⟩,⟨2130440,0x3e00000007c00,0x46318c6318c631,0x1c00000003800,0x45d18c6318ba31,0,0,0⟩,⟨8521760,0x7c0007c00f8000,0x8421084210842,0x740007400e8000,0x744217442e8842,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 11451115 11418115 33000 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0x7fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_21 : checkNode 11451115 11418115 33000 0x7fffffffffffff 32 32 7 [(11184810,7)] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 7) = true := by decide +kernel
lemma sub_21 : SubRefute 11451115 7 :=
  prove_submat chk_21 (ball_cons sub_8 (ball_nil)) ok_21
def inpw_22 : List W := [⟨58,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨3712,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,0,0,0⟩,⟨237568,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0,0,0⟩,⟨15204352,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨532610,0xff00ff0000ff,0x808080808080808,0xf700f70000f7,0x808f708f70808f7,0,0,0⟩,⟨2130440,0xff00000000ff00,0x2121212121212121,0xde00000000de00,0x21de21212121de21,0,0,0⟩,⟨4260880,0x0,0xd2d2d2d2d2d2d2d2,0x0,0xd2d2d2d2d2d2d2d2,1,0,1⟩,⟨8521760,0xff0000ff00ff0000,0x404040404040404,0xfb0000fb00fb0000,0xfb0404fb04fb0404,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 15445690 11151874 4293816 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_22 : checkNode 15445690 11151874 4293816 0xffffffffffffffff 32 32 7 [(11184810,7)] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 7) = true := by decide +kernel
lemma sub_22 : SubRefute 15445690 7 :=
  prove_submat chk_22 (ball_cons sub_8 (ball_nil)) ok_22
def inpw_23 : List W := [⟨46,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨2944,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,0,0,0⟩,⟨188416,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0,0,0⟩,⟨771751936,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨33562754,0xff00ff0000ff,0x808080808080808,0xf700f70000f7,0x808f708f70808f7,0,0,0⟩,⟨67125508,0x0,0xb1b1b1b1b1b1b1b1,0x0,0xb1b1b1b1b1b1b1b1,1,0,1⟩,⟨134251016,0xff00000000ff00,0x4242424242424242,0xbd00000000bd00,0x42bd42424242bd42,0,0,0⟩,⟨537004064,0xff0000ff00ff0000,0x404040404040404,0xfb0000fb00fb0000,0xfb0404fb04fb0404,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 771943342 704784898 67158444 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_23 : checkNode 771943342 704784898 67158444 0xffffffffffffffff 32 32 7 [(704817834,7)] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 7) = true := by decide +kernel
lemma sub_23 : SubRefute 771943342 7 :=
  prove_submat chk_23 (ball_cons sub_9 (ball_nil)) ok_23
def inpw_24 : List W := [⟨58,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨3712,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,0,0,0⟩,⟨237568,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0,0,0⟩,⟨973078528,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨33562754,0xff00ff0000ff,0x808080808080808,0xf700f70000f7,0x808f708f70808f7,0,0,0⟩,⟨134251016,0xff00000000ff00,0x2121212121212121,0xde00000000de00,0x21de21212121de21,0,0,0⟩,⟨268502032,0x0,0xd2d2d2d2d2d2d2d2,0x0,0xd2d2d2d2d2d2d2d2,1,0,1⟩,⟨537004064,0xff0000ff00ff0000,0x404040404040404,0xfb0000fb00fb0000,0xfb0404fb04fb0404,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 973319866 704784898 268534968 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_24 : checkNode 973319866 704784898 268534968 0xffffffffffffffff 32 32 7 [(704817834,7)] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 7) = true := by decide +kernel
lemma sub_24 : SubRefute 973319866 7 :=
  prove_submat chk_24 (ball_cons sub_9 (ball_nil)) ok_24
def inpw_25 : List W := [⟨3904,0xfffff,0x701c0701c07,0xfe3f8,0x701c07fe3f8,0,0,0⟩,⟨249856,0xfffff00000,0x380e0380e038,0xf1fc700000,0x38f1fc70e038,0,0,0⟩,⟨65498251264,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨1073745984,0x3ff00000,0x411044110441,0x3be00000,0x41107be10441,0,0,0⟩,⟨4294983936,0x3ff0000000000,0xa0280a0280a,0x3f50000000000,0x3f50280a0280a,0,0,0⟩,⟨8589967872,0x3ff,0x902409024090,0x36f,0x90240902436f,0,0,0⟩,⟨17179935744,0x0,0x1244912449124,0x0,0x1244912449124,0,0,0⟩,⟨34359871488,0xffc00ffc00,0x2008020080200,0x7fc007fc00,0x2007fe007fe00,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 65498505024 4295105024 61203400000 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_25 : checkNode 65498505024 4295105024 61203400000 0x3ffffffffffff 0 0 6 [] inpw_25 = true := by decide +kernel
lemma ok_25 : (rs_25).all (fn_25 6) = true := by decide +kernel
lemma sub_25 : SubRefute 65498505024 6 :=
  prove_submat chk_25 (ball_nil) ok_25
def inpw_26 : List W := [⟨3968,0xfffff,0x701c0701c07,0xfe3f8,0x701c07fe3f8,0,0,0⟩,⟨253952,0xfffff00000,0x380e0380e038,0xf1fc700000,0x38f1fc70e038,0,0,0⟩,⟨66571993088,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨2147491968,0x3ff00000,0x411044110441,0x3be00000,0x41107be10441,0,0,0⟩,⟨4294983936,0x3ff0000000000,0xa0280a0280a,0x3f50000000000,0x3f50280a0280a,0,0,0⟩,⟨8589967872,0x3ff,0x902409024090,0x36f,0x90240902436f,0,0,0⟩,⟨17179935744,0x0,0x1244912449124,0x0,0x1244912449124,0,0,0⟩,⟨34359871488,0xffc00ffc00,0x2008020080200,0x7fc007fc00,0x2007fe007fe00,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 66572251008 4295109120 62277141888 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_26 : checkNode 66572251008 4295109120 62277141888 0x3ffffffffffff 0 0 6 [] inpw_26 = true := by decide +kernel
lemma ok_26 : (rs_26).all (fn_26 6) = true := by decide +kernel
lemma sub_26 : SubRefute 66572251008 6 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := [⟨45,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,64,0,64⟩,⟨2880,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨184320,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨48318382080,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨1073745985,0xffc00003ff,0x220882208822088,0xddc0000377,0x22088ddc8822377,0,0,0⟩,⟨4294983940,0xffc000000000000,0xc4310c4310c431,0xf38000000000000,0xf38310c4310c431,0,0,0⟩,⟨8589967880,0xffc00,0x509425094250942,0xaf400,0x5094250942af542,1,0,1⟩,⟨34359871520,0x3ff003ff00000,0x812048120481204,0x1fb001fb00000,0x811fb811fb81204,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 48318569325 4295105025 44023464300 0xfffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffffffffffffff 2080 2145 8)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
lemma chk_27 : checkNode 48318569325 4295105025 44023464300 0xfffffffffffffff 2080 2145 8 [(39728601445,7),(48318569280,7)] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27_0 : ((rs_27).take 18).all (fn_27 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27_1 : ((rs_27).drop 18).all (fn_27 8) = true := by decide +kernel
lemma ok_27 : (rs_27).all (fn_27 8) = true := by
  rw [← List.take_append_drop 18 rs_27, List.all_append, ok_27_0, ok_27_1]; rfl
lemma sub_27 : SubRefute 48318569325 8 :=
  prove_submat chk_27 (ball_cons sub_12 (ball_cons sub_10 (ball_nil))) ok_27
def inpw_28 : List W := [⟨46,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,64,0,64⟩,⟨2944,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨188416,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨49392123904,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2147491970,0xffc00003ff,0x220882208822088,0xddc0000377,0x22088ddc8822377,0,0,0⟩,⟨4294983940,0xffc000000000000,0xc4310c4310c431,0xf38000000000000,0xf38310c4310c431,0,0,0⟩,⟨8589967880,0xffc00,0x509425094250942,0xaf400,0x5094250942af542,1,0,1⟩,⟨34359871520,0x3ff003ff00000,0x812048120481204,0x1fb001fb00000,0x811fb811fb81204,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 49392315310 4295109122 45097206188 0xfffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffffffffffffff 2080 2145 8)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
lemma chk_28 : checkNode 49392315310 4295109122 45097206188 0xfffffffffffffff 2080 2145 8 [(40802347430,7),(49392315264,7)] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28_0 : ((rs_28).take 18).all (fn_28 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28_1 : ((rs_28).drop 18).all (fn_28 8) = true := by decide +kernel
lemma ok_28 : (rs_28).all (fn_28 8) = true := by
  rw [← List.take_append_drop 18 rs_28, List.all_append, ok_28_0, ok_28_1]; rfl
lemma sub_28 : SubRefute 49392315310 8 :=
  prove_submat chk_28 (ball_cons sub_13 (ball_cons sub_11 (ball_nil))) ok_28
def inpw_29 : List W := [⟨58,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,0,0,0⟩,⟨3712,0x1fffff800,0x180300600c018,0x1f9ff3800,0x18031f9ff3818,0,0,0⟩,⟨237568,0x7ffffe00000000,0x600c018030060,0x79ff3e00000000,0x79ff3e18030060,0,0,0⟩,⟨62277025792,0x0,0x780f01e03c0780,0x0,0x780f01e03c0780,0,0,0⟩,⟨2147491970,0xffe000007ff,0x8811022044088,0xeee00000777,0x88eee22044777,0,0,0⟩,⟨8589967880,0x3ff800,0x12124248490921,0x36f000,0x1212424876f121,0,0,0⟩,⟨17179935760,0x0,0x2524a494929252,0x0,0x2524a494929252,0,0,0⟩,⟨34359871520,0x7ff001ffc00000,0x40480901202404,0x3fb000fec00000,0x3fb808fee02404,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 62277267130 141826 62277125304 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0x7fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_29 : checkNode 62277267130 141826 62277125304 0x7fffffffffffff 0 0 6 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 6) = true := by decide +kernel
lemma sub_29 : SubRefute 62277267130 6 :=
  prove_submat chk_29 (ball_nil) ok_29
def inpw_30 : List W := [⟨3904,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨15990784,0xffffffff0000,0x8080808080808,0xf7f7f7f70000,0x8f7f7f7f70808,0,0,0⟩,⟨65498251264,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨1074004032,0xff0000,0x11111111111111,0xee0000,0x11111111ee1111,0,0,0⟩,⟨4296016128,0xff0000ff000000,0x2020202020202,0xfd0000fd000000,0xfd0202fd020202,0,0,0⟩,⟨8592032256,0xff000000ff,0x20202020202020,0xdf000000df,0x2020df202020df,0,0,0⟩,⟨17184064512,0x0,0x4c4c4c4c4c4c4c,0x0,0x4c4c4c4c4c4c4c,0,0,0⟩,⟨34368129024,0xff000000ff00,0x80808080808080,0x7f0000007f00,0x807f8080807f80,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 65514245952 4306766336 61207479616 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_30 : checkNode 65514245952 4306766336 61207479616 0xffffffffffffff 0 0 6 [] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 6) = true := by decide +kernel
lemma sub_30 : SubRefute 65514245952 6 :=
  prove_submat chk_30 (ball_nil) ok_30
def inpw_31 : List W := [⟨3968,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨16252928,0xffffffff0000,0x8080808080808,0xf7f7f7f70000,0x8f7f7f7f70808,0,0,0⟩,⟨66571993088,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨2148008064,0xff0000,0x11111111111111,0xee0000,0x11111111ee1111,0,0,0⟩,⟨4296016128,0xff0000ff000000,0x2020202020202,0xfd0000fd000000,0xfd0202fd020202,0,0,0⟩,⟨8592032256,0xff000000ff,0x20202020202020,0xdf000000df,0x2020df202020df,0,0,0⟩,⟨17184064512,0x0,0x4c4c4c4c4c4c4c,0x0,0x4c4c4c4c4c4c4c,0,0,0⟩,⟨34368129024,0xff000000ff00,0x80808080808080,0x7f0000007f00,0x807f8080807f80,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 66588249984 4307028480 62281221504 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_31 : checkNode 66588249984 4307028480 62281221504 0xffffffffffffff 0 0 6 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 6) = true := by decide +kernel
lemma sub_31 : SubRefute 66588249984 6 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := [⟨30,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨1920,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,0,0,0⟩,⟨7864320,0x3fffffff00000,0x100401004010040,0x3bfeffbf00000,0x103bfeffbf10040,0,0,0⟩,⟨32212254720,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2148008066,0x3ff003ff,0x220882208822088,0x37700377,0x220882237722377,0,0,0⟩,⟨4296016132,0xffc00ffc0000000,0x44110441104411,0xfb800fb80000000,0xfb811fb81104411,0,0,0⟩,⟨8592032264,0x3ff00000ffc00,0x409024090240902,0x2fd00000bf400,0x40afd40902bf502,0,0,0⟩,⟨17184064528,0x0,0x992649926499264,0x0,0x992649926499264,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 32220120990 4298637826 27921483164 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_32 : checkNode 32220120990 4298637826 27921483164 0xfffffffffffffff 0 0 7 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 7) = true := by decide +kernel
lemma sub_32 : SubRefute 32220120990 7 :=
  prove_submat chk_32 (ball_nil) ok_32
def inpw_33 : List W := [⟨249856,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨15990784,0xffffffff0000,0x8080808080808,0xf7f7f7f70000,0x8f7f7f7f70808,0,0,0⟩,⟨65498251264,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨1074008064,0xff00ff,0x10101010101010,0xef00ef,0x10101010ef10ef,0,0,0⟩,⟨4296032256,0xff0000ff000000,0x1010101010101,0xfe0000fe000000,0xfe0101fe010101,0,0,0⟩,⟨8592064512,0xff00000000,0x22222222222222,0xdd00000000,0x2222dd22222222,0,0,0⟩,⟨17184129024,0x0,0x4c4c4c4c4c4c4c,0x0,0x4c4c4c4c4c4c4c,0,0,0⟩,⟨34368258048,0xff000000ff00,0x80808080808080,0x7f0000007f00,0x807f8080807f80,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 65514491904 4306898944 61207592960 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_33 : checkNode 65514491904 4306898944 61207592960 0xffffffffffffff 0 0 6 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 6) = true := by decide +kernel
lemma sub_33 : SubRefute 65514491904 6 :=
  prove_submat chk_33 (ball_nil) ok_33
def inpw_34 : List W := [⟨253952,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨16252928,0xffffffff0000,0x8080808080808,0xf7f7f7f70000,0x8f7f7f7f70808,0,0,0⟩,⟨66571993088,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨2148016128,0xff00ff,0x10101010101010,0xef00ef,0x10101010ef10ef,0,0,0⟩,⟨4296032256,0xff0000ff000000,0x1010101010101,0xfe0000fe000000,0xfe0101fe010101,0,0,0⟩,⟨8592064512,0xff00000000,0x22222222222222,0xdd00000000,0x2222dd22222222,0,0,0⟩,⟨17184129024,0x0,0x4c4c4c4c4c4c4c,0x0,0x4c4c4c4c4c4c4c,0,0,0⟩,⟨34368258048,0xff000000ff00,0x80808080808080,0x7f0000007f00,0x807f8080807f80,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 66588499968 4307165184 62281334784 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_34 : checkNode 66588499968 4307165184 62281334784 0xffffffffffffff 0 0 6 [] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 6) = true := by decide +kernel
lemma sub_34 : SubRefute 66588499968 6 :=
  prove_submat chk_34 (ball_nil) ok_34
def inpw_35 : List W := [⟨58,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨237568,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨15204352,0xfffffffc0000000,0x80200802008020,0xf7fdff7c0000000,0xf7fdff7c2008020,0,0,0⟩,⟨62277025792,0x0,0xf03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0,0,0,0⟩,⟨2148016130,0xffc00fffff,0x100401004010040,0xefc00effbf,0x10040efc40effbf,0,0,0⟩,⟨8592064520,0x3ff0000000000,0x224892248922489,0x3760000000000,0x227762248922489,0,0,0⟩,⟨17184129040,0x0,0x4c9324c9324c932,0x0,0x4c9324c9324c932,0,0,0⟩,⟨34368258080,0xffc00003ff00000,0x812048120481204,0x7ec00001fb00000,0x7ee04811fb81204,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 62292467770 11149314 62281318456 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_35 : checkNode 62292467770 11149314 62281318456 0xfffffffffffffff 0 0 5 [] inpw_35 = true := by decide +kernel
lemma ok_35 : (rs_35).all (fn_35 5) = true := by decide +kernel
lemma sub_35 : SubRefute 62292467770 5 :=
  prove_submat chk_35 (ball_nil) ok_35
def inpw_36 : List W := [⟨1856,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨118784,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,0,0,0⟩,⟨7602176,0x3fffffff00000,0x100401004010040,0x3bfeffbf00000,0x103bfeffbf10040,0,0,0⟩,⟨31138512896,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨1074008128,0x3ffffc00,0x204812048120481,0x37edf800,0x204812077edf881,0,0,0⟩,⟨4296032512,0xffc00ffc0000000,0x280a0280a0280a,0xfd400fd40000000,0xfd40afd40a0280a,0,0,0⟩,⟨8592065024,0x3ff00000003ff,0x441104411044110,0x2ef00000002ef,0x442ef44110442ef,0,0,0⟩,⟨17184130048,0x0,0x992649926499264,0x0,0x992649926499264,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 31146235712 4298379776 26847855936 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_36 : checkNode 31146235712 4298379776 26847855936 0xfffffffffffffff 0 0 7 [] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 7) = true := by decide +kernel
lemma sub_36 : SubRefute 31146235712 7 :=
  prove_submat chk_36 (ball_nil) ok_36
def inpw_37 : List W := [⟨1920,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨122880,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,0,0,0⟩,⟨7864320,0x3fffffff00000,0x100401004010040,0x3bfeffbf00000,0x103bfeffbf10040,0,0,0⟩,⟨32212254720,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2148016256,0x3ffffc00,0x204812048120481,0x37edf800,0x204812077edf881,0,0,0⟩,⟨4296032512,0xffc00ffc0000000,0x280a0280a0280a,0xfd400fd40000000,0xfd40afd40a0280a,0,0,0⟩,⟨8592065024,0x3ff00000003ff,0x441104411044110,0x2ef00000002ef,0x442ef44110442ef,0,0,0⟩,⟨17184130048,0x0,0x992649926499264,0x0,0x992649926499264,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 32220243840 4298646016 27921597824 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_37 : checkNode 32220243840 4298646016 27921597824 0xfffffffffffffff 0 0 7 [] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 7) = true := by decide +kernel
lemma sub_37 : SubRefute 32220243840 7 :=
  prove_submat chk_37 (ball_nil) ok_37
def inpw_38 : List W := [⟨2880,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨184320,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0,0,0⟩,⟨11796480,0xfffffff0000000,0x0,0xfffffff0000000,0xfffffff0000000,1,0,1⟩,⟨48318382080,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩,⟨1074008128,0x7f01fc000,0x1122448912244891,0x6e01b8000,0x1122448ee23b8891,0,0,0⟩,⟨4296032512,0x7f0003f800000000,0x60c183060c18306,0x790003c800000000,0x790c1bc860c18306,0,0,0⟩,⟨8592065024,0x1fc000000007f,0x2850a142850a1428,0x15c0000000057,0x28515d42850a1457,0,0,0⟩,⟨34368260096,0xfe00000fe03f80,0x4081020408102040,0x7e000007e01f80,0x407f020407f01fc0,0,0,0⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 48330365760 4306901504 44023464256 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_38 : checkNode 48330365760 4306901504 44023464256 0x7fffffffffffffff 32 32 7 [(48318569280,7)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 7) = true := by decide +kernel
lemma sub_38 : SubRefute 48330365760 7 :=
  prove_submat chk_38 (ball_cons sub_10 (ball_nil)) ok_38
def inpw_39 : List W := [⟨2944,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨188416,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0,0,0⟩,⟨12058624,0xfffffff0000000,0x0,0xfffffff0000000,0xfffffff0000000,1,0,1⟩,⟨49392123904,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩,⟨2148016256,0x7f01fc000,0x1122448912244891,0x6e01b8000,0x1122448ee23b8891,0,0,0⟩,⟨4296032512,0x7f0003f800000000,0x60c183060c18306,0x790003c800000000,0x790c1bc860c18306,0,0,0⟩,⟨8592065024,0x1fc000000007f,0x2850a142850a1428,0x15c0000000057,0x28515d42850a1457,0,0,0⟩,⟨34368260096,0xfe00000fe03f80,0x4081020408102040,0x7e000007e01f80,0x407f020407f01fc0,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 49404373888 4307167744 45097206144 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_39 : checkNode 49404373888 4307167744 45097206144 0x7fffffffffffffff 32 32 7 [(49392315264,7)] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 7) = true := by decide +kernel
lemma sub_39 : SubRefute 49404373888 7 :=
  prove_submat chk_39 (ball_cons sub_11 (ball_nil)) ok_39
def inpw_40 : List W := [⟨3392,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨217088,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨13893632,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨56908316672,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨1074008128,0xff803fe00,0x1048241209048241,0xdf0037c00,0x1048241df1077c41,0,0,0⟩,⟨4296032512,0x7fc01ff000000000,0x28140a05028140a,0x7d401f5000000000,0x7d415f505028140a,0,0,0⟩,⟨17184130048,0x0,0x2d168b45a2d168b4,0x0,0x2d168b45a2d168b4,1,0,1⟩,⟨34368260096,0x3fe00007fc01ff,0x4020100804020100,0x1fe00003fc00ff,0x401ff00803fe00ff,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 56922430784 4304803840 52617626944 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_40 : checkNode 56922430784 4304803840 52617626944 0x7fffffffffffffff 32 32 7 [(39738300736,7)] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 7) = true := by decide +kernel
lemma sub_40 : SubRefute 56922430784 7 :=
  prove_submat chk_40 (ball_cons sub_14 (ball_nil)) ok_40
def inpw_41 : List W := [⟨3456,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨221184,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨14155776,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨57982058496,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2148016256,0xff803fe00,0x1048241209048241,0xdf0037c00,0x1048241df1077c41,0,0,0⟩,⟨4296032512,0x7fc01ff000000000,0x28140a05028140a,0x7d401f5000000000,0x7d415f505028140a,0,0,0⟩,⟨17184130048,0x0,0x2d168b45a2d168b4,0x0,0x2d168b45a2d168b4,1,0,1⟩,⟨34368260096,0x3fe00007fc01ff,0x4020100804020100,0x1fe00003fc00ff,0x401ff00803fe00ff,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 57996438912 4305070080 53691368832 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_41 : checkNode 57996438912 4305070080 53691368832 0x7fffffffffffffff 32 32 7 [(40812308864,7)] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 7) = true := by decide +kernel
lemma sub_41 : SubRefute 57996438912 7 :=
  prove_submat chk_41 (ball_cons sub_15 (ball_nil)) ok_41
def inpw_42 : List W := [⟨3712,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨237568,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨15204352,0x7ffffff000000000,0x402010080402010,0x7bfdfef000000000,0x7bfdfef080402010,0,0,0⟩,⟨62277025792,0x0,0x783c1e0f0783c1e0,0x0,0x783c1e0f0783c1e0,0,0,0⟩,⟨2148016256,0x1ff007fc0000,0x844221108844221,0x1de007780000,0x8443de10f784221,0,0,0⟩,⟨8592065024,0x3fe000000001ff,0x1108844221108844,0x376000000001bb,0x11376442211089bb,0,0,0⟩,⟨17184130048,0x0,0x269349a4d269349a,0x0,0x269349a4d269349a,0,0,0⟩,⟨34368260096,0x7fc0000ff803fe00,0x4020100804020100,0x3fc00007f801fe00,0x3fe01007fc01ff00,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 62292471424 11151872 62281319552 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x7fffffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_42 : checkNode 62292471424 11151872 62281319552 0x7fffffffffffffff 0 0 5 [] inpw_42 = true := by decide +kernel
lemma ok_42 : (rs_42).all (fn_42 5) = true := by decide +kernel
lemma sub_42 : SubRefute 62292471424 5 :=
  prove_submat chk_42 (ball_nil) ok_42
def inpw_43 : List W := [⟨3840,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨245760,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0,0,0⟩,⟨15728640,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨64424509440,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨4296032512,0x7fc0000ff8000000,0x140a05028140a05,0x7e80000fd0000000,0x7e80a05fd0140a05,0,0,0⟩,⟨8592065024,0x1ff0000001ff,0x1209048241209048,0x1b70000001b7,0x12091b72412091b7,0,0,0⟩,⟨17184130048,0x0,0x2c964b2592c964b2,0x0,0x2c964b2592c964b2,1,0,1⟩,⟨34368260096,0x3fe00007fffe00,0x4020100804020100,0x1fe00003fdfe00,0x401ff00803fdff00,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 64440487680 4306635264 60133852416 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_43 : checkNode 64440487680 4306635264 60133852416 0x7fffffffffffffff 32 32 7 [(47256357632,7)] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 7) = true := by decide +kernel
lemma sub_43 : SubRefute 64440487680 7 :=
  prove_submat chk_43 (ball_cons sub_16 (ball_nil)) ok_43
def inpw_44 : List W := [⟨38,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2432,0x3f80,0x183060c183060c,0x3980,0x183060c183398c,0,0,0⟩,⟨155648,0xfffc000,0x20408102040810,0xdfbc000,0x2040810dfbc810,0,0,0⟩,⟨9961472,0x1fffff0000000,0x0,0x1fffff0000000,0x1fffff0000000,1,0,1⟩,⟨40802189312,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,0,0,0⟩,⟨2148016258,0x7f01fc07f,0x48912244891224,0x5b016c05b,0x489125b496d25b,0,0,0⟩,⟨4296032516,0xfe03f800000000,0x3264c993264c99,0xcc033000000000,0xcc673193264c99,0,0,0⟩,⟨34368260128,0x1fc000fe03f80,0x850a142850a142,0xf40007a01e80,0x84f61427b09ec2,0,0,0⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 40812308902 4305070082 36507238820 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_44 : checkNode 40812308902 4305070082 36507238820 0xffffffffffffff 32 32 7 [(40802347430,7)] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 7) = true := by decide +kernel
lemma sub_44 : SubRefute 40812308902 7 :=
  prove_submat chk_44 (ball_cons sub_13 (ball_nil)) ok_44
def inpw_45 : List W := [⟨42,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2688,0x1fff80,0x8102040810204,0x1efd80,0x81020409efd84,0,0,0⟩,⟨172032,0x7ffe00000,0x10204081020408,0x77ee00000,0x1020477ee20408,0,0,0⟩,⟨11010048,0xfffff800000000,0x0,0xfffff800000000,0xfffff800000000,0,0,0⟩,⟨45097156608,0x0,0xe1c3870e1c3870,0x0,0xe1c3870e1c3870,1,0,1⟩,⟨2148016258,0x3f80fe0007f,0x2850a142850a14,0x3580d60006b,0x2853594d650a6b,0,0,0⟩,⟨8592065032,0x1fc0000003f80,0x52a54a952a54a9,0x1580000002b00,0x53594a952a6b29,0,0,0⟩,⟨34368260128,0xfe0007f01fc000,0x850a142850a142,0x7a0003d00f4000,0x7b0a13d84f6142,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 45108341418 11151874 45097189544 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_45 : checkNode 45108341418 11151874 45097189544 0xffffffffffffff 32 32 7 [(11184810,7)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 7) = true := by decide +kernel
lemma sub_45 : SubRefute 45108341418 7 :=
  prove_submat chk_45 (ball_cons sub_8 (ball_nil)) ok_45
def inpw_46 : List W := [⟨46,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨188416,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,1,0,1⟩,⟨771751936,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨49392123904,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2181046274,0xff803ffff,0x1008040201008040,0xdf8037fbf,0x1008040df9037fbf,0,0,0⟩,⟨4362092548,0x7fc0000000000000,0xa45229148a45229,0x7580000000000000,0x7585229148a45229,0,0,0⟩,⟨8724185096,0x1ff000000000,0x2492492492492492,0x16d000000000,0x249256d492492492,0,0,0⟩,⟨34896740384,0x3fe00007fc0000,0x4120904824120904,0x1f600003ec0000,0x411f704823ee0904,1,0,1⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 50164064302 4999749634 45164314668 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7fffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
lemma chk_46 : checkNode 50164064302 4999749634 45164314668 0x7fffffffffffffff 32 33 7 [(15267266574,6)] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 7) = true := by decide +kernel
lemma sub_46 : SubRefute 50164064302 7 :=
  prove_submat chk_46 (ball_cons sub_6 (ball_nil)) ok_46
def inpw_47 : List W := [⟨58,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨237568,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨973078528,0xfffffffc0000000,0x80200802008020,0xf7fdff7c0000000,0xf7fdff7c2008020,0,0,0⟩,⟨62277025792,0x0,0xf03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0,0,0,0⟩,⟨2181046274,0xffc00fffff,0x100401004010040,0xefc00effbf,0x10040efc40effbf,0,0,0⟩,⟨8724185096,0x3ff0000000000,0x224892248922489,0x3760000000000,0x227762248922489,0,0,0⟩,⟨17448370192,0x0,0x4c9324c9324c932,0x0,0x4c9324c9324c932,0,0,0⟩,⟨34896740384,0xffc00003ff00000,0x812048120481204,0x7ec00001fb00000,0x7ee04811fb81204,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 63250341946 704782338 62545559608 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xfffffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_47 : checkNode 63250341946 704782338 62545559608 0xfffffffffffffff 0 0 5 [] inpw_47 = true := by decide +kernel
lemma ok_47 : (rs_47).all (fn_47 5) = true := by decide +kernel
lemma sub_47 : SubRefute 63250341946 5 :=
  prove_submat chk_47 (ball_nil) ok_47
def inpw_48 : List W := [⟨3712,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨237568,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨973078528,0x7ffffff000000000,0x402010080402010,0x7bfdfef000000000,0x7bfdfef080402010,0,0,0⟩,⟨62277025792,0x0,0x783c1e0f0783c1e0,0x0,0x783c1e0f0783c1e0,0,0,0⟩,⟨2181046400,0x1ff007fc0000,0x844221108844221,0x1de007780000,0x8443de10f784221,0,0,0⟩,⟨8724185600,0x3fe000000001ff,0x1108844221108844,0x376000000001bb,0x11376442211089bb,0,0,0⟩,⟨17448371200,0x0,0x269349a4d269349a,0x0,0x269349a4d269349a,0,0,0⟩,⟨34896742400,0x7fc0000ff803fe00,0x4020100804020100,0x3fc00007f801fe00,0x3fe01007fc01ff00,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 63250345600 704784896 62545560704 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0x7fffffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_48 : checkNode 63250345600 704784896 62545560704 0x7fffffffffffffff 0 0 5 [] inpw_48 = true := by decide +kernel
lemma ok_48 : (rs_48).all (fn_48 5) = true := by decide +kernel
lemma sub_48 : SubRefute 63250345600 5 :=
  prove_submat chk_48 (ball_nil) ok_48
def inpw_49 : List W := [⟨42,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2688,0x1fff80,0x8102040810204,0x1efd80,0x81020409efd84,0,0,0⟩,⟨172032,0x7ffe00000,0x10204081020408,0x77ee00000,0x1020477ee20408,0,0,0⟩,⟨704643072,0xfffff800000000,0x0,0xfffff800000000,0xfffff800000000,0,0,0⟩,⟨45097156608,0x0,0xe1c3870e1c3870,0x0,0xe1c3870e1c3870,1,0,1⟩,⟨2181046402,0x3f80fe0007f,0x2850a142850a14,0x3580d60006b,0x2853594d650a6b,0,0,0⟩,⟨8724185608,0x1fc0000003f80,0x52a54a952a54a9,0x1580000002b00,0x53594a952a6b29,0,0,0⟩,⟨34896742432,0xfe0007f01fc000,0x850a142850a142,0x7a0003d00f4000,0x7b0a13d84f6142,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 45801974442 704784898 45097189544 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_49 : checkNode 45801974442 704784898 45097189544 0xffffffffffffff 32 32 7 [(704817834,7)] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 7) = true := by decide +kernel
lemma sub_49 : SubRefute 45801974442 7 :=
  prove_submat chk_49 (ball_cons sub_9 (ball_nil)) ok_49
def inpw_50 : List W := [⟨14,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨896,0x3f80,0x183060c183060c,0x3980,0x183060c183398c,0,0,0⟩,⟨3670016,0x7ffffc000,0x0,0x7ffffc000,0x7ffffc000,1,0,1⟩,⟨234881024,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,0,0,0⟩,⟨15032385536,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,0,0,0⟩,⟨2181562498,0x3f8001fc07f,0x48912244891224,0x2d80016c05b,0x4892da4496d25b,0,0,0⟩,⟨4363124996,0xfe00000fe00000,0x3264c993264c99,0xcc00000cc00000,0xcc64c99cc64c99,0,0,0⟩,⟨8726249992,0x1fc07f0003f80,0x850a142850a142,0xf403d0001e80,0x84f613d8509ec2,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 15270937486 4466409986 10804527500 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_50 : checkNode 15270937486 4466409986 10804527500 0xffffffffffffff 32 32 7 [(15267267470,7)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 7) = true := by decide +kernel
lemma sub_50 : SubRefute 15270937486 7 :=
  prove_submat chk_50 (ball_cons sub_17 (ball_nil)) ok_50
def inpw_51 : List W := [⟨38,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2432,0x3f80,0x183060c183060c,0x3980,0x183060c183398c,0,0,0⟩,⟨9961472,0x7ffffc000,0x0,0x7ffffc000,0x7ffffc000,1,0,1⟩,⟨637534208,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,0,0,0⟩,⟨40802189312,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,0,0,0⟩,⟨2181562498,0x3f8001fc07f,0x48912244891224,0x2d80016c05b,0x4892da4496d25b,0,0,0⟩,⟨4363124996,0xfe00000fe00000,0x3264c993264c99,0xcc00000cc00000,0xcc64c99cc64c99,0,0,0⟩,⟨34904999968,0x1fc07f0003f80,0x850a142850a142,0xf403d0001e80,0x84f613d8509ec2,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 41449687462 4875356162 36574331300 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_51 : checkNode 41449687462 4875356162 36574331300 0xffffffffffffff 32 32 7 [(41439725990,7)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 7) = true := by decide +kernel
lemma sub_51 : SubRefute 41449687462 7 :=
  prove_submat chk_51 (ball_cons sub_18 (ball_nil)) ok_51
def inpw_52 : List W := [⟨47,0xffff,0x70707070707070707070707,0xf8f8,0x7070707070707070707f8f8,0,0,0⟩,⟨3008,0xffff0000,0x383838383838383838383838,0xc7c70000,0x3838383838383838c7c73838,0,0,0⟩,⟨192512,0xffffff00000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f00000000,0xc0c0c0c0c03f3f3fc0c0c0c0,0,0,0⟩,⟨12320768,0xffffffffff00000000000000,0x0,0xffffffffff00000000000000,0xffffffffff00000000000000,0,0,0⟩,⟨266305,0xff0000ff000000ff,0x80808080808080808080808,0xf70000f7000000f7,0x8080808f70808f7080808f7,0,0,0⟩,⟨532610,0xff0000ff000000ff00,0x101010101010101010101010,0xef0000ef000000ef00,0x101010ef1010ef101010ef10,0,0,0⟩,⟨1065220,0xff000000000000000000,0x616161616161616161616161,0x9e000000000000000000,0x61619e616161616161616161,1,0,1⟩,⟨2130440,0xff00000000000000ff0000,0x828282828282828282828282,0x7d000000000000007d0000,0x827d828282828282827d8282,0,0,0⟩,⟨8521760,0xff00000000ff0000ff000000,0x40404040404040404040404,0xfb00000000fb0000fb000000,0xfb04040404fb0404fb040404,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 12516335 12466691 49644 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_52 : checkNode 12516335 12466691 49644 0xffffffffffffffffffffffff 32 32 8 [(11451115,8)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 8) = true := by decide +kernel
lemma sub_52 : SubRefute 12516335 8 :=
  prove_submat chk_52 (ball_cons sub_21 (ball_nil)) ok_52
def inpw_53 : List W := [⟨46,0xff,0x70707070707070707070707,0xf8,0x707070707070707070707f8,0,0,0⟩,⟨2944,0xffff00,0x181818181818181818181818,0xe7e700,0x181818181818181818e7e718,0,0,0⟩,⟨188416,0xffff000000,0x606060606060606060606060,0x9f9f000000,0x606060606060609f9f606060,0,0,0⟩,⟨12058624,0xffffffff0000000000,0x0,0xffffffff0000000000,0xffffffff0000000000,1,0,1⟩,⟨771751936,0xffffff000000000000000000,0x808080808080808080808080,0x7f7f7f000000000000000000,0x7f7f7f808080808080808080,0,0,0⟩,⟨34087042,0xff000000ff00ff0000ff,0x80808080808080808080808,0xf7000000f700f70000f7,0x808f7080808f708f70808f7,0,0,0⟩,⟨68174084,0xff000000000000,0xb1b1b1b1b1b1b1b1b1b1b1b1,0x4e000000000000,0xb1b1b1b1b14eb1b1b1b1b1b1,0,0,0⟩,⟨136348168,0xff0000ff0000000000ff00,0x424242424242424242424242,0xbd0000bd0000000000bd00,0x42bd4242bd4242424242bd42,0,0,0⟩,⟨545392672,0xff0000ff000000ff00ff0000,0x40404040404040404040404,0xfb0000fb000000fb00fb0000,0xfb0404fb040404fb04fb0404,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 784001966 716843522 67158444 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_53 : checkNode 784001966 716843522 67158444 0xffffffffffffffffffffffff 32 32 8 [(771943342,8)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 8) = true := by decide +kernel
lemma sub_53 : SubRefute 784001966 8 :=
  prove_submat chk_53 (ball_cons sub_23 (ball_nil)) ok_53
def inpw_54 : List W := [⟨62,0x3fff,0x3c00f003c00f003c00f,0x3ff0,0x3c00f003c00f003fff0,0,0,0⟩,⟨3968,0x3ffffffc000,0x1c007001c007001c0070,0x3f8ffe3c000,0x1c007001c3f8ffe3c070,0,0,0⟩,⟨253952,0x3ffffffc0000000000,0xe003800e003800e00380,0x3c7ff1fc0000000000,0xe03c7ff1fc3800e00380,0,0,0⟩,⟨66571993088,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨2147491970,0xfffc0000003fff,0x104041010404101040410,0xefbc0000003bef,0x1040410efbc4101043bef,0,0,0⟩,⟨4294983940,0xfffc00000000000000000,0x2840a102840a102840a1,0xfd7800000000000000000,0xfd780a102840a102840a1,0,0,0⟩,⟨8589967880,0xfffc000,0x240890224089022408902,0xdbf4000,0x24089022408902dbf4902,0,0,0⟩,⟨17179935760,0x0,0x491124449112444911244,0x0,0x491124449112444911244,1,0,1⟩,⟨34359871520,0x3fff0003fff0000000,0x802200880220088022008,0x1ff70001ff70000000,0x8021ff78021ff78022008,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 66572251070 4295109122 62277141948 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0xfffffffffffffffffffff 32 31 8)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_54 : checkNode 66572251070 4295109122 62277141948 0xfffffffffffffffffffff 32 31 8 [(49392315310,9)] inpw_54 = true := by decide +kernel
lemma ok_54 : (rs_54).all (fn_54 8) = true := by decide +kernel
lemma sub_54 : SubRefute 66572251070 8 :=
  prove_submat chk_54 (ball_cons sub_28 (ball_nil)) ok_54
def inpw_55 : List W := [⟨31,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨1984,0xfff000000,0x78078078078078078078078,0xf87000000,0x78078078078078f87078078,0,0,0⟩,⟨8126464,0xffffffffffff000000000,0x80080080080080080080080,0xf7ff7ff7ff7f000000000,0x80f7ff7ff7ff7f080080080,0,0,0⟩,⟨33285996544,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,0,0,0⟩,⟨1074004033,0xfff000000fff,0x108108108108108108108108,0xef7000000ef7,0x108108108108ef7108108ef7,1,0,1⟩,⟨2148008066,0xfff000000fff000,0x210210210210210210210210,0xdef000000def000,0x210210210def210210def210,0,0,0⟩,⟨4296016132,0xfff000fff000000000000000,0x21021021021021021021021,0xfde000fde000000000000000,0xfde021fde021021021021021,0,0,0⟩,⟨8592032264,0xfff000000000fff000000,0x402402402402402402402402,0xbfd000000000bfd000000,0x402bfd402402402bfd402402,0,0,0⟩,⟨17184064528,0x0,0x8c48c48c48c48c48c48c48c4,0x0,0x8c48c48c48c48c48c48c48c4,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 33294125023 4298899971 28995225052 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_55 : checkNode 33294125023 4298899971 28995225052 0xffffffffffffffffffffffff 32 32 8 [(32220120990,8)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 8) = true := by decide +kernel
lemma sub_55 : SubRefute 33294125023 8 :=
  prove_submat chk_55 (ball_cons sub_32 (ball_nil)) ok_55
def inpw_56 : List W := [⟨62,0xfff,0xf00f00f00f00f00f00f00f,0xff0,0xf00f00f00f00f00f00fff0,0,0,0⟩,⟨253952,0xffffff000,0x70070070070070070070070,0xf8ff8f000,0x70070070070070f8ff8f070,0,0,0⟩,⟨16252928,0xffffffffffff000000000,0x80080080080080080080080,0xf7ff7ff7ff7f000000000,0x80f7ff7ff7ff7f080080080,0,0,0⟩,⟨66571993088,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,0,0,0⟩,⟨2148016130,0xfff000ffffff,0x100100100100100100100100,0xeff000effeff,0x100100100100eff100effeff,0,0,0⟩,⟨4296032260,0xfff000000fff000000000000,0x11011011011011011011011,0xfee000000fee000000000000,0xfee011011fee011011011011,0,0,0⟩,⟨8592064520,0xfff000000000000000,0x222222222222222222222222,0xddd000000000000000,0x222222ddd222222222222222,0,0,0⟩,⟨17184129040,0x0,0x4c44c44c44c44c44c44c44c4,0x0,0x4c44c44c44c44c44c44c44c4,0,0,0⟩,⟨34368258080,0xfff000000000fff000000,0x808808808808808808808808,0x7f70000000007f7000000,0x8087f78088088087f7808808,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 66588500030 4307165186 62281334844 0xffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0xffffffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_56 : checkNode 66588500030 4307165186 62281334844 0xffffffffffffffffffffffff 0 0 7 [] inpw_56 = true := by decide +kernel
lemma ok_56 : (rs_56).all (fn_56 7) = true := by decide +kernel
lemma sub_56 : SubRefute 66588500030 7 :=
  prove_submat chk_56 (ball_nil) ok_56
def inpw_57 : List W := [⟨1984,0xfff,0xf00f00f00f00f00f00f00f,0xff0,0xf00f00f00f00f00f00fff0,0,0,0⟩,⟨126976,0xffffff000,0x70070070070070070070070,0xf8ff8f000,0x70070070070070f8ff8f070,0,0,0⟩,⟨8126464,0xffffffffffff000000000,0x80080080080080080080080,0xf7ff7ff7ff7f000000000,0x80f7ff7ff7ff7f080080080,0,0,0⟩,⟨33285996544,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,0,0,0⟩,⟨1074008128,0xfff000fff000,0x101101101101101101101101,0xefe000efe000,0x101101101101efe101efe101,1,0,1⟩,⟨2148016256,0xfff000fff000000,0x202202202202202202202202,0xdfd000dfd000000,0x202202202dfd202dfd202202,0,0,0⟩,⟨4296032512,0xfff000fff000000000000000,0x14014014014014014014014,0xfeb000feb000000000000000,0xfeb014feb014014014014014,0,0,0⟩,⟨8592065024,0xfff000000000000000fff,0x420420420420420420420420,0xbdf000000000000000bdf,0x420bdf420420420420420bdf,0,0,0⟩,⟨17184130048,0x0,0x8c88c88c88c88c88c88c88c8,0x0,0x8c88c88c88c88c88c88c88c8,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 33294251968 4298912256 28995339712 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_57 : checkNode 33294251968 4298912256 28995339712 0xffffffffffffffffffffffff 32 32 8 [(32220243840,8)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 8) = true := by decide +kernel
lemma sub_57 : SubRefute 33294251968 8 :=
  prove_submat chk_57 (ball_cons sub_37 (ball_nil)) ok_57
def inpw_58 : List W := [⟨3904,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0x40000000000,0,0x40000000000⟩,⟨249856,0xfffffc00000,0x380700e01c0380700e01c038,0xf8ff1c00000,0x380700e01c038f8ff1c1c038,0x1000000000,0,0x1000000000⟩,⟨15990784,0xfffffffffff00000000000,0x400801002004008010020040,0xf7feffdffbf00000000000,0x40f7feffdffbf08010020040,0x40000000,0,0x40000000⟩,⟨65498251264,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x1000000,0,0x1000000⟩,⟨1074008128,0x7ff001ffc00000,0x811022044088110220440881,0x77e001df800000,0x8110220440f7e103df840881,4096,0,4096⟩,⟨4296032512,0x7ff000003ff80000000000000,0xa0140280500a0140280500a,0x7f5000003fa80000000000000,0x7f501402bfa80a0140280500a,0,0,0⟩,⟨8592065024,0x1ffc00000000000007ff,0x1102204408811022044088110,0x1bbc00000000000006ef,0x110221bbc88110220440886ef,64,0,64⟩,⟨17184130048,0x0,0x2644c8991322644c899132264,0x0,0x2644c8991322644c899132264,1,0,1⟩,⟨34368260096,0xffe00000000ffe003ff800,0x4008010020040080100200400,0x7fe000000007fe001ff800,0x4007ff002004007ff001ffc00,0x40000,0,0x40000⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 65514495808 4306901504 61207594304 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 9)).map (fun l => ⟨0, Nat.sub 0x8a28a2861861 (sumC l), l⟩)
lemma chk_58 : checkNode 65514495808 4306901504 61207594304 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 9 [(48330365760,8),(56922430784,8),(64440487680,8),(31146235712,8),(16244544,7),(65498505024,7),(65514245952,7),(65514491904,7)] inpw_58 = true := by decide +kernel
abbrev ex_58_0 : List St := (rs_58).flatMap (kidsL 65514495808 0x7ffffffffffffffffffffffff 0x820820820820 8)
abbrev ex_58_1 : List St := ex_58_0.drop 93
abbrev ex_58_2 : List St := ex_58_1.drop 113
abbrev ex_58_3 : List St := ex_58_2.drop 12
abbrev ex_58_4 : List St := ex_58_3.drop 75
abbrev ex_58_5 : List St := ex_58_4.drop 142
abbrev ex_58_6 : List St := ex_58_5.drop 145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c0 : (ex_58_0.take 93).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c1 : (ex_58_1.take 113).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c2 : (ex_58_2.take 12).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c3 : (ex_58_3.take 75).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c4 : (ex_58_4.take 142).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c5 : (ex_58_5.take 145).all (fn_58 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58_c6 : (ex_58_6).all (fn_58 8) = true := by decide +kernel
lemma ok_58_t5 : (ex_58_5).all (fn_58 8) = true := by
  rw [← List.take_append_drop 145 ex_58_5, List.all_append, ok_58_c5, ok_58_c6]; rfl
lemma ok_58_t4 : (ex_58_4).all (fn_58 8) = true := by
  rw [← List.take_append_drop 142 ex_58_4, List.all_append, ok_58_c4, ok_58_t5]; rfl
lemma ok_58_t3 : (ex_58_3).all (fn_58 8) = true := by
  rw [← List.take_append_drop 75 ex_58_3, List.all_append, ok_58_c3, ok_58_t4]; rfl
lemma ok_58_t2 : (ex_58_2).all (fn_58 8) = true := by
  rw [← List.take_append_drop 12 ex_58_2, List.all_append, ok_58_c2, ok_58_t3]; rfl
lemma ok_58_t1 : (ex_58_1).all (fn_58 8) = true := by
  rw [← List.take_append_drop 113 ex_58_1, List.all_append, ok_58_c1, ok_58_t2]; rfl
lemma ok_58_t0 : (ex_58_0).all (fn_58 8) = true := by
  rw [← List.take_append_drop 93 ex_58_0, List.all_append, ok_58_c0, ok_58_t1]; rfl
lemma ok_58_h1 : (rs_58).all (fun s => !isGoalW 4306901504 s.ws) = true := by decide +kernel
lemma ok_58 : (rs_58).all (fn_58 9) = true :=
  expand_refute 65514495808 4306901504 61207594304 0x7ffffffffffffffffffffffff 0x820820820820 6 rs_58 ok_58_h1 ok_58_t0
lemma sub_58 : SubRefute 65514495808 9 :=
  prove_submat chk_58 (ball_cons sub_38 (ball_cons sub_40 (ball_cons sub_43 (ball_cons sub_36 (ball_cons sub_19 (ball_cons sub_25 (ball_cons sub_30 (ball_cons sub_33 (ball_nil))))))))) ok_58
def inpw_59 : List W := [⟨3968,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0x40000000000,0,0x40000000000⟩,⟨253952,0xfffffc00000,0x380700e01c0380700e01c038,0xf8ff1c00000,0x380700e01c038f8ff1c1c038,0x1000000000,0,0x1000000000⟩,⟨16252928,0xfffffffffff00000000000,0x400801002004008010020040,0xf7feffdffbf00000000000,0x40f7feffdffbf08010020040,0x40000000,0,0x40000000⟩,⟨66571993088,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x1000000,0,0x1000000⟩,⟨2148016256,0x7ff001ffc00000,0x811022044088110220440881,0x77e001df800000,0x8110220440f7e103df840881,4096,0,4096⟩,⟨4296032512,0x7ff000003ff80000000000000,0xa0140280500a0140280500a,0x7f5000003fa80000000000000,0x7f501402bfa80a0140280500a,0,0,0⟩,⟨8592065024,0x1ffc00000000000007ff,0x1102204408811022044088110,0x1bbc00000000000006ef,0x110221bbc88110220440886ef,64,0,64⟩,⟨17184130048,0x0,0x2644c8991322644c899132264,0x0,0x2644c8991322644c899132264,1,0,1⟩,⟨34368260096,0xffe00000000ffe003ff800,0x4008010020040080100200400,0x7fe000000007fe001ff800,0x4007ff002004007ff001ffc00,0x40000,0,0x40000⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 66588503936 4307167744 62281336192 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 9)).map (fun l => ⟨0, Nat.sub 0x8a28a2861861 (sumC l), l⟩)
lemma chk_59 : checkNode 66588503936 4307167744 62281336192 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 9 [(49404373888,8),(57996438912,8),(64440487680,8),(32220243840,8),(16510848,7),(66572251008,7),(66588249984,7),(66588499968,7)] inpw_59 = true := by decide +kernel
abbrev ex_59_0 : List St := (rs_59).flatMap (kidsL 66588503936 0x7ffffffffffffffffffffffff 0x820820820820 8)
abbrev ex_59_1 : List St := ex_59_0.drop 93
abbrev ex_59_2 : List St := ex_59_1.drop 113
abbrev ex_59_3 : List St := ex_59_2.drop 12
abbrev ex_59_4 : List St := ex_59_3.drop 75
abbrev ex_59_5 : List St := ex_59_4.drop 142
abbrev ex_59_6 : List St := ex_59_5.drop 145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c0 : (ex_59_0.take 93).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c1 : (ex_59_1.take 113).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c2 : (ex_59_2.take 12).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c3 : (ex_59_3.take 75).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c4 : (ex_59_4.take 142).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c5 : (ex_59_5.take 145).all (fn_59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59_c6 : (ex_59_6).all (fn_59 8) = true := by decide +kernel
lemma ok_59_t5 : (ex_59_5).all (fn_59 8) = true := by
  rw [← List.take_append_drop 145 ex_59_5, List.all_append, ok_59_c5, ok_59_c6]; rfl
lemma ok_59_t4 : (ex_59_4).all (fn_59 8) = true := by
  rw [← List.take_append_drop 142 ex_59_4, List.all_append, ok_59_c4, ok_59_t5]; rfl
lemma ok_59_t3 : (ex_59_3).all (fn_59 8) = true := by
  rw [← List.take_append_drop 75 ex_59_3, List.all_append, ok_59_c3, ok_59_t4]; rfl
lemma ok_59_t2 : (ex_59_2).all (fn_59 8) = true := by
  rw [← List.take_append_drop 12 ex_59_2, List.all_append, ok_59_c2, ok_59_t3]; rfl
lemma ok_59_t1 : (ex_59_1).all (fn_59 8) = true := by
  rw [← List.take_append_drop 113 ex_59_1, List.all_append, ok_59_c1, ok_59_t2]; rfl
lemma ok_59_t0 : (ex_59_0).all (fn_59 8) = true := by
  rw [← List.take_append_drop 93 ex_59_0, List.all_append, ok_59_c0, ok_59_t1]; rfl
lemma ok_59_h1 : (rs_59).all (fun s => !isGoalW 4307167744 s.ws) = true := by decide +kernel
lemma ok_59 : (rs_59).all (fn_59 9) = true :=
  expand_refute 66588503936 4307167744 62281336192 0x7ffffffffffffffffffffffff 0x820820820820 6 rs_59 ok_59_h1 ok_59_t0
lemma sub_59 : SubRefute 66588503936 9 :=
  prove_submat chk_59 (ball_cons sub_39 (ball_cons sub_41 (ball_cons sub_43 (ball_cons sub_37 (ball_cons sub_20 (ball_cons sub_26 (ball_cons sub_31 (ball_cons sub_34 (ball_nil))))))))) ok_59
def inpw_60 : List W := [⟨45,0x3ff,0x1c0701c0701c0701c0701c07,0x3f8,0x1c0701c0701c0701c0701ff8,0,0,0⟩,⟨2880,0x3ffffc00,0x601806018060180601806018,0x3e7f9c00,0x60180601806018063e7f9c18,0,0,0⟩,⟨184320,0x3ffffc0000000,0x1806018060180601806018060,0x39fe7c0000000,0x18060180601839fe7c6018060,0,0,0⟩,⟨11796480,0x3fffffffffc000000000000,0x0,0x3fffffffffc000000000000,0x3fffffffffc000000000000,1,0,1⟩,⟨48318382080,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0,0,0⟩,⟨1074008129,0xffc00ffc00003ff,0x2208822088220882208822088,0xddc00ddc0000377,0x2208822088ddc88ddc8822377,0,0,0⟩,⟨4296032516,0xffc00003ff000000000000000,0xc4310c4310c4310c4310c431,0xf3800003ce000000000000000,0xf38310c7ce0c4310c4310c431,0,0,0⟩,⟨8592065032,0xffc000000000000ffc00,0x5094250942509425094250942,0xaf4000000000000af400,0x50942af5425094250942af542,0,0,0⟩,⟨34368260128,0x3ff00000003ff003ff00000,0x8120481204812048120481204,0x1fb00000001fb001fb00000,0x811fb81204811fb811fb81204,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 48330365805 4306901505 44023464300 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_60 : checkNode 48330365805 4306901505 44023464300 0xfffffffffffffffffffffffff 32 32 9 [(48318569325,9)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 9) = true := by decide +kernel
lemma sub_60 : SubRefute 48330365805 9 :=
  prove_submat chk_60 (ball_cons sub_27 (ball_nil)) ok_60
def inpw_61 : List W := [⟨46,0x3ff,0x1c0701c0701c0701c0701c07,0x3f8,0x1c0701c0701c0701c0701ff8,0,0,0⟩,⟨2944,0x3ffffc00,0x601806018060180601806018,0x3e7f9c00,0x60180601806018063e7f9c18,0,0,0⟩,⟨188416,0x3ffffc0000000,0x1806018060180601806018060,0x39fe7c0000000,0x18060180601839fe7c6018060,0,0,0⟩,⟨12058624,0x3fffffffffc000000000000,0x0,0x3fffffffffc000000000000,0x3fffffffffc000000000000,1,0,1⟩,⟨49392123904,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0,0,0⟩,⟨2148016258,0xffc00ffc00003ff,0x2208822088220882208822088,0xddc00ddc0000377,0x2208822088ddc88ddc8822377,0,0,0⟩,⟨4296032516,0xffc00003ff000000000000000,0xc4310c4310c4310c4310c431,0xf3800003ce000000000000000,0xf38310c7ce0c4310c4310c431,0,0,0⟩,⟨8592065032,0xffc000000000000ffc00,0x5094250942509425094250942,0xaf4000000000000af400,0x50942af5425094250942af542,0,0,0⟩,⟨34368260128,0x3ff00000003ff003ff00000,0x8120481204812048120481204,0x1fb00000001fb001fb00000,0x811fb81204811fb811fb81204,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 49404373934 4307167746 45097206188 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_61 : checkNode 49404373934 4307167746 45097206188 0xfffffffffffffffffffffffff 32 32 9 [(49392315310,9)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 9) = true := by decide +kernel
lemma sub_61 : SubRefute 49404373934 9 :=
  prove_submat chk_61 (ball_cons sub_28 (ball_nil)) ok_61
def inpw_62 : List W := [⟨54,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0,0,0⟩,⟨3456,0xfff000,0x38038038038038038038038,0xfc7000,0x38038038038038038fc7038,0,0,0⟩,⟨221184,0xffffff000000,0xc00c00c00c00c00c00c00c0,0xf3ff3f000000,0xc00c00c00c0f3ff3f0c00c0,0,0,0⟩,⟨14155776,0xfffffffff000000000000,0x100100100100100100100100,0xeffeffeff000000000000,0x100effeffeff100100100100,0,0,0⟩,⟨57982058496,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0,0,0⟩,⟨2148016258,0xfff000fff000fff,0x208208208208208208208208,0xdf7000df7000df7,0x208208208df7208df7208df7,0,0,0⟩,⟨4296032516,0xfff000fff000000000000000,0x51051051051051051051051,0xfae000fae000000000000000,0xfae051fae051051051051051,0,0,0⟩,⟨17184130064,0x0,0x5a25a25a25a25a25a25a25a2,0x0,0x5a25a25a25a25a25a25a25a2,1,0,1⟩,⟨34368260128,0xfff000000fff000fff000,0x804804804804804804804804,0x7fb0000007fb0007fb000,0x8047fb8048047fb8047fb804,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 57996438966 4305070082 53691368884 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_62 : checkNode 57996438966 4305070082 53691368884 0xffffffffffffffffffffffff 32 32 8 [(40812308902,8)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 8) = true := by decide +kernel
lemma sub_62 : SubRefute 57996438966 8 :=
  prove_submat chk_62 (ball_cons sub_44 (ball_nil)) ok_62
def inpw_63 : List W := [⟨58,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0x40000,0,0x40000⟩,⟨3712,0xffffff000,0x18018018018018018018018,0xfe7fe7000,0x18018018018018fe7fe7018,0x1000000,0,0x1000000⟩,⟨237568,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨15204352,0xfffffffff000000000000000,0x80080080080080080080080,0xf7ff7ff7f000000000000000,0xf7ff7ff7f080080080080080,4096,0,4096⟩,⟨62277025792,0x0,0xf00f00f00f00f00f00f00f00,0x0,0xf00f00f00f00f00f00f00f00,1,0,1⟩,⟨2148016258,0xfff000fff000000fff,0x108108108108108108108108,0xef7000ef7000000ef7,0x108108ef7108ef7108108ef7,0,0,0⟩,⟨8592065032,0xfff000000000000fff000,0x221221221221221221221221,0xdde000000000000dde000,0x221dde221221221221dde221,0,0,0⟩,⟨17184130064,0x0,0x4d24d24d24d24d24d24d24d2,0x0,0x4d24d24d24d24d24d24d24d2,64,0,64⟩,⟨34368260128,0xfff000000fff000fff000000,0x804804804804804804804804,0x7fb0000007fb0007fb000000,0x7fb8048047fb8047fb804804,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 62292471482 11151874 62281319608 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820 0x228a1820 8)).map (fun l => ⟨0, Nat.sub 0x228a1820 (sumC l), l⟩)
lemma chk_63 : checkNode 62292471482 11151874 62281319608 0xffffffffffffffffffffffff 0x20820820 0x228a1820 8 [(15445690,8),(45108341418,8),(62277267130,7),(62292471424,6),(62292467770,6)] inpw_63 = true := by decide +kernel
abbrev ex_63_0 : List St := (rs_63).flatMap (kidsL 62292471482 0xffffffffffffffffffffffff 0x20820820 7)
abbrev ex_63_1 : List St := ex_63_0.drop 17
abbrev ex_63_2 : List St := ex_63_1.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63_c0 : (ex_63_0.take 17).all (fn_63 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63_c1 : (ex_63_1.take 10).all (fn_63 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63_c2 : (ex_63_2).all (fn_63 7) = true := by decide +kernel
lemma ok_63_t1 : (ex_63_1).all (fn_63 7) = true := by
  rw [← List.take_append_drop 10 ex_63_1, List.all_append, ok_63_c1, ok_63_c2]; rfl
lemma ok_63_t0 : (ex_63_0).all (fn_63 7) = true := by
  rw [← List.take_append_drop 17 ex_63_0, List.all_append, ok_63_c0, ok_63_t1]; rfl
lemma ok_63_h1 : (rs_63).all (fun s => !isGoalW 11151874 s.ws) = true := by decide +kernel
lemma ok_63 : (rs_63).all (fn_63 8) = true :=
  expand_refute 62292471482 11151874 62281319608 0xffffffffffffffffffffffff 0x20820820 5 rs_63 ok_63_h1 ok_63_t0
lemma sub_63 : SubRefute 62292471482 8 :=
  prove_submat chk_63 (ball_cons sub_22 (ball_cons sub_45 (ball_cons sub_29 (ball_cons sub_42 (ball_cons sub_35 (ball_nil)))))) ok_63
def inpw_64 : List W := [⟨45,0x7ff,0x700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c03ff8,0,0,0⟩,⟨2880,0x1fffff800,0x180300600c0180300600c018,0x1f9ff3800,0x180300600c018031f9ff3818,0,0,0⟩,⟨184320,0x7ffffe00000000,0x600c0180300600c018030060,0x79ff3e00000000,0x600c01803079ff3e18030060,0,0,0⟩,⟨754974720,0xffffffff80000000000000,0x801002004008010020040080,0xeffdffbf80000000000000,0x80effdffbf88010020040080,1,0,1⟩,⟨48318382080,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,⟨1090523201,0x3ff800ffe000007ff,0x1082104208410821042084108,0x37b800dee000006f7,0x1082104237b908dee420846f7,0,0,0⟩,⟨4362092804,0x7ff0000000000000000000000,0xb11622c4588b11622c4588b1,0x74e0000000000000000000000,0x74e1622c4588b11622c4588b1,0,0,0⟩,⟨8724185608,0x1ffc00000000003ff800,0x2424849092124248490921242,0x16f400000000002de800,0x2424856f52124248490adea42,0,0,0⟩,⟨34896742432,0xffe000007ff001ffc00000,0x4048090120240480901202404,0x7f6000003fb000fec00000,0x4047f7012023fb808fee02404,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 49073544045 4982970881 44090573164 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_64 : checkNode 49073544045 4982970881 44090573164 0x7ffffffffffffffffffffffff 32 32 9 [(48318569325,9)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 9) = true := by decide +kernel
lemma sub_64 : SubRefute 49073544045 9 :=
  prove_submat chk_64 (ball_cons sub_27 (ball_nil)) ok_64
def inpw_65 : List W := [⟨46,0x7ff,0x700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c03ff8,0,0,0⟩,⟨2944,0x1fffff800,0x180300600c0180300600c018,0x1f9ff3800,0x180300600c018031f9ff3818,0,0,0⟩,⟨188416,0x7ffffe00000000,0x600c0180300600c018030060,0x79ff3e00000000,0x600c01803079ff3e18030060,0,0,0⟩,⟨771751936,0xffffffff80000000000000,0x801002004008010020040080,0xeffdffbf80000000000000,0x80effdffbf88010020040080,1,0,1⟩,⟨49392123904,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,⟨2181046402,0x3ff800ffe000007ff,0x1082104208410821042084108,0x37b800dee000006f7,0x1082104237b908dee420846f7,0,0,0⟩,⟨4362092804,0x7ff0000000000000000000000,0xb11622c4588b11622c4588b1,0x74e0000000000000000000000,0x74e1622c4588b11622c4588b1,0,0,0⟩,⟨8724185608,0x1ffc00000000003ff800,0x2424849092124248490921242,0x16f400000000002de800,0x2424856f52124248490adea42,0,0,0⟩,⟨34896742432,0xffe000007ff001ffc00000,0x4048090120240480901202404,0x7f6000003fb000fec00000,0x4047f7012023fb808fee02404,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 50164067246 4999752194 45164315052 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_65 : checkNode 50164067246 4999752194 45164315052 0x7ffffffffffffffffffffffff 32 32 9 [(49392315310,9)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 9) = true := by decide +kernel
lemma sub_65 : SubRefute 50164067246 9 :=
  prove_submat chk_65 (ball_cons sub_28 (ball_nil)) ok_65
def inpw_66 : List W := [⟨58,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0x40000,0,0x40000⟩,⟨3712,0xffffff000,0x18018018018018018018018,0xfe7fe7000,0x18018018018018fe7fe7018,0x1000000,0,0x1000000⟩,⟨237568,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨973078528,0xfffffffff000000000000000,0x80080080080080080080080,0xf7ff7ff7f000000000000000,0xf7ff7ff7f080080080080080,4096,0,4096⟩,⟨62277025792,0x0,0xf00f00f00f00f00f00f00f00,0x0,0xf00f00f00f00f00f00f00f00,1,0,1⟩,⟨2181046402,0xfff000fff000000fff,0x108108108108108108108108,0xef7000ef7000000ef7,0x108108ef7108ef7108108ef7,0,0,0⟩,⟨8724185608,0xfff000000000000fff000,0x221221221221221221221221,0xdde000000000000dde000,0x221dde221221221221dde221,0,0,0⟩,⟨17448371216,0x0,0x4d24d24d24d24d24d24d24d2,0x0,0x4d24d24d24d24d24d24d24d2,64,0,64⟩,⟨34896742432,0xfff000000fff000fff000000,0x804804804804804804804804,0x7fb0000007fb0007fb000000,0x7fb8048047fb8047fb804804,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 63250345658 704784898 62545560760 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820 0x228a1820 8)).map (fun l => ⟨0, Nat.sub 0x228a1820 (sumC l), l⟩)
lemma chk_66 : checkNode 63250345658 704784898 62545560760 0xffffffffffffffffffffffff 0x20820820 0x228a1820 8 [(973319866,8),(45801974442,8),(62277267130,7),(63250345600,6),(63250341946,6)] inpw_66 = true := by decide +kernel
abbrev ex_66_0 : List St := (rs_66).flatMap (kidsL 63250345658 0xffffffffffffffffffffffff 0x20820820 7)
abbrev ex_66_1 : List St := ex_66_0.drop 17
abbrev ex_66_2 : List St := ex_66_1.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66_c0 : (ex_66_0.take 17).all (fn_66 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66_c1 : (ex_66_1.take 10).all (fn_66 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66_c2 : (ex_66_2).all (fn_66 7) = true := by decide +kernel
lemma ok_66_t1 : (ex_66_1).all (fn_66 7) = true := by
  rw [← List.take_append_drop 10 ex_66_1, List.all_append, ok_66_c1, ok_66_c2]; rfl
lemma ok_66_t0 : (ex_66_0).all (fn_66 7) = true := by
  rw [← List.take_append_drop 17 ex_66_0, List.all_append, ok_66_c0, ok_66_t1]; rfl
lemma ok_66_h1 : (rs_66).all (fun s => !isGoalW 704784898 s.ws) = true := by decide +kernel
lemma ok_66 : (rs_66).all (fn_66 8) = true :=
  expand_refute 63250345658 704784898 62545560760 0xffffffffffffffffffffffff 0x20820820 5 rs_66 ok_66_h1 ok_66_t0
lemma sub_66 : SubRefute 63250345658 8 :=
  prove_submat chk_66 (ball_cons sub_24 (ball_cons sub_49 (ball_cons sub_29 (ball_cons sub_48 (ball_cons sub_47 (ball_nil)))))) ok_66
def inpw_67 : List W := [⟨31,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨8126464,0xffffffffff00000,0x200802008020080200802008,0xfdff7fdff700000,0x200802008fdff7fdff702008,0,0,0⟩,⟨520093696,0x3fffffff000000000000000,0xc0300c0300c0300c0300c030,0x3cff3fcf000000000000000,0xc3cff3fcf0c0300c0300c030,0,0,0⟩,⟨33285996544,0xffc0000000000000000000000,0xf03c0f03c0f03c0f03c0f03c0,0xfc0000000000000000000000,0xffc0f03c0f03c0f03c0f03c0,0,0,0⟩,⟨1090781185,0x3ff00000003ff003ff,0x1004010040100401004010040,0x3bf00000003bf003bf,0x10040103bf10040103bf103bf,0,0,0⟩,⟨2181562370,0xffc0000000ffc00ffc00,0x2008020080200802008020080,0xdfc0000000dfc00dfc00,0x20080dfc8020080dfc80dfc80,0,0,0⟩,⟨4363124740,0xffc0000000003ff0000000000,0x441104411044110441104411,0xfb80000000003ee0000000000,0xfb81104411047ee0441104411,0,0,0⟩,⟨8726249480,0x3ff00000ffc000000000000,0x4090240902409024090240902,0x2fd00000bf4000000000000,0x40afd40902bf5024090240902,0,0,0⟩,⟨17452498960,0x0,0x8b22c8b22c8b22c8b22c8b22c,0x0,0x8b22c8b22c8b22c8b22c8b22c,0,0,0⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 33814216735 4483448835 29330767900 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_67 : checkNode 33814216735 4483448835 29330767900 0xfffffffffffffffffffffffff 0 0 7 [] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 7) = true := by decide +kernel
lemma sub_67 : SubRefute 33814216735 7 :=
  prove_submat chk_67 (ball_nil) ok_67
def inpw_68 : List W := [⟨55,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨14417920,0xffffffffff00000,0x200802008020080200802008,0xfdff7fdff700000,0x200802008fdff7fdff702008,0,0,0⟩,⟨922746880,0x3fffffff000000000000000,0xc0300c0300c0300c0300c030,0x3cff3fcf000000000000000,0xc3cff3fcf0c0300c0300c030,0,0,0⟩,⟨59055800320,0xffc0000000000000000000000,0xf03c0f03c0f03c0f03c0f03c0,0xfc0000000000000000000000,0xffc0f03c0f03c0f03c0f03c0,0,0,0⟩,⟨1090781185,0x3ff00000003ff003ff,0x1004010040100401004010040,0x3bf00000003bf003bf,0x10040103bf10040103bf103bf,0,0,0⟩,⟨2181562370,0xffc0000000ffc00ffc00,0x2008020080200802008020080,0xdfc0000000dfc00dfc00,0x20080dfc8020080dfc80dfc80,0,0,0⟩,⟨4363124740,0xffc0000000003ff0000000000,0x441104411044110441104411,0xfb80000000003ee0000000000,0xfb81104411047ee0441104411,0,0,0⟩,⟨17452498960,0x0,0x4a92a4a92a4a92a4a92a4a92a,0x0,0x4a92a4a92a4a92a4a92a4a92a,0,0,0⟩,⟨34904997920,0x3ff00000ffc000000000000,0x8120481204812048120481204,0x1fb000007ec000000000000,0x811fb812047ee048120481204,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 59992965175 4892393475 55100571700 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_68 : checkNode 59992965175 4892393475 55100571700 0xfffffffffffffffffffffffff 0 0 7 [] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 7) = true := by decide +kernel
lemma sub_68 : SubRefute 59992965175 7 :=
  prove_submat chk_68 (ball_nil) ok_68
def inpw_69 : List W := [⟨30,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0,0,0⟩,⟨1920,0xfff000,0x38038038038038038038038,0xfc7000,0x38038038038038038fc7038,0,0,0⟩,⟨7864320,0xfffffffff000000,0x40040040040040040040040,0xfbffbffbf000000,0x40040040fbffbffbf040040,0,0,0⟩,⟨503316480,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨32212254720,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0,0,0⟩,⟨2181562498,0xfff000000fff000fff,0x208208208208208208208208,0xdf7000000df7000df7,0x208208df7208208df7208df7,0,0,0⟩,⟨4363124996,0xfff000000000fff000000000,0x91091091091091091091091,0xf6e000000000f6e000000000,0xf6e091091091f6e091091091,0,0,0⟩,⟨8726249992,0xfff000fff000000fff000,0x402402402402402402402402,0xbfd000bfd000000bfd000,0x402bfd402bfd402402bfd402,0,0,0⟩,⟨17452499984,0x0,0x964964964964964964964964,0x0,0x964964964964964964964964,1,0,1⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 32723437470 4466409986 28257027484 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_69 : checkNode 32723437470 4466409986 28257027484 0xffffffffffffffffffffffff 32 32 8 [(15270937486,8)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 8) = true := by decide +kernel
lemma sub_69 : SubRefute 32723437470 8 :=
  prove_submat chk_69 (ball_cons sub_50 (ball_nil)) ok_69
def inpw_70 : List W := [⟨54,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0,0,0⟩,⟨3456,0xfff000,0x38038038038038038038038,0xfc7000,0x38038038038038038fc7038,0,0,0⟩,⟨14155776,0xfffffffff000000,0x40040040040040040040040,0xfbffbffbf000000,0x40040040fbffbffbf040040,0,0,0⟩,⟨905969664,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨57982058496,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0,0,0⟩,⟨2181562498,0xfff000000fff000fff,0x208208208208208208208208,0xdf7000000df7000df7,0x208208df7208208df7208df7,0,0,0⟩,⟨4363124996,0xfff000000000fff000000000,0x91091091091091091091091,0xf6e000000000f6e000000000,0xf6e091091091f6e091091091,0,0,0⟩,⟨17452499984,0x0,0x562562562562562562562562,0x0,0x562562562562562562562562,1,0,1⟩,⟨34904999968,0xfff000fff000000fff000,0x804804804804804804804804,0x7fb0007fb0000007fb000,0x8047fb8047fb8048047fb804,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 58902187446 4875356162 54026831284 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_70 : checkNode 58902187446 4875356162 54026831284 0xffffffffffffffffffffffff 32 32 8 [(41449687462,8)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 8) = true := by decide +kernel
lemma sub_70 : SubRefute 58902187446 8 :=
  prove_submat chk_70 (ball_cons sub_51 (ball_nil)) ok_70
def inpw_71 : List W := [⟨46,0x1ff,0x1c0e070381c0e070381c0e07,0x1f8,0x1c0e070381c0e070381c0ff8,0,0,0⟩,⟨188416,0x7fffe00,0x6030180c06030180c0603018,0x79fce00,0x6030180c06030180c79fce18,0,0,0⟩,⟨12058624,0x7ffffffff8000000,0x0,0x7ffffffff8000000,0x7ffffffff8000000,1,0,1⟩,⟨771751936,0x3ffffff8000000000000000,0x804020100804020100804020,0x3bfdfef8000000000000000,0x83bfdfef8804020100804020,0,0,0⟩,⟨49392123904,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,0,0,0⟩,⟨2181570562,0xff8000000ff803ffff,0x1008040201008040201008040,0xdf8000000df8037fbf,0x1008040df9008040df9037fbf,0,0,0⟩,⟨4363141124,0x7fc00000000001ff000000000,0xa45229148a45229148a45229,0x75800000000001d6000000000,0x7585229148a453d6148a45229,0,0,0⟩,⟨8726282248,0x1ff00003fe00000000000,0x2492492492492492492492492,0x16d00002da00000000000,0x249256d4924ada92492492492,0,0,0⟩,⟨34905128992,0x3fe00007fc0000007fc0000,0x4120904824120904824120904,0x1f600003ec0000003ec0000,0x411f704823ee0904823ee0904,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 50176122926 5011808258 45164314668 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_71 : checkNode 50176122926 5011808258 45164314668 0x7ffffffffffffffffffffffff 32 32 8 [(50164064302,8)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 8) = true := by decide +kernel
lemma sub_71 : SubRefute 50176122926 8 :=
  prove_submat chk_71 (ball_cons sub_46 (ball_nil)) ok_71
def inpw_72 : List W := [⟨47,0x3ffff,0x381c0e070381c0e070381c0e070381c0e07,0x3f1f8,0x381c0e070381c0e070381c0e070381ff1f8,0,0,0⟩,⟨3008,0xffffc0000,0x1c0e070381c0e070381c0e070381c0e07038,0xe3f1c0000,0x1c0e070381c0e070381c0e07038e3f1c7038,0,0,0⟩,⟨192512,0x7ffffff000000000,0x6030180c06030180c06030180c06030180c0,0x4fe7f3f000000000,0x6030180c06030180c0604fe7f3f6030180c0,0,0,0⟩,⟨12320768,0xfffffffffff8000000000000000,0x0,0xfffffffffff8000000000000000,0xfffffffffff8000000000000000,0,0,0⟩,⟨788529152,0xfffffffff000000000000000000000000000,0x804020100804020100804020100804020100,0x7fbfdfeff000000000000000000000000000,0x7fbfdfeff804020100804020100804020100,1,0,1⟩,⟨17043521,0x1ff000000000ff80001ff0000001ff,0x40201008040201008040201008040201008,0x1f7000000000fb80001f70000001f7,0x402011f7040201008fb82011f70402011f7,0,0,0⟩,⟨34087042,0x3fe000000001ff00003fe0000003fe00,0x80402010080402010080402010080402010,0x3de000000001ef00003de0000003de00,0x8043de100804021ef08043de1008043de10,0,0,0⟩,⟨68174084,0x3fe00000000000000000000,0xb0d86c361b0d86c361b0d86c361b0d86c361,0x13c00000000000000000000,0xb0d86c361b0d853d61b0d86c361b0d86c361,0,0,0⟩,⟨136348168,0x7fc0000007fc0000000000000007fc0000,0x412090482412090482412090482412090482,0x5f40000005f40000000000000005f40000,0x415f50482415f50482412090482415f50482,0,0,0⟩,⟨545392672,0xff8000000ff8000000007fc0000ff8000000,0x20100804020100804020100804020100804,0xfd8000000fd8000000007ec0000fd8000000,0xfd8100804fd8100804027ec0804fd8100804,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 801045487 733886979 67158508 0xffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_72 : checkNode 801045487 733886979 67158508 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(12516335,9)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72_0 : ((rs_72).take 3).all (fn_72 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72_1 : ((rs_72).drop 3).all (fn_72 9) = true := by decide +kernel
lemma ok_72 : (rs_72).all (fn_72 9) = true := by
  rw [← List.take_append_drop 3 rs_72, List.all_append, ok_72_0, ok_72_1]; rfl
lemma sub_72 : SubRefute 801045487 9 :=
  prove_submat chk_72 (ball_cons sub_52 (ball_nil)) ok_72
def inpw_73 : List W := [⟨62,0x1fff,0x7803c01e00f007803c01e00f007803c01e00f,0x1ff0,0x7803c01e00f007803c01e00f007803c01fff0,0,0,0⟩,⟨3968,0x7fffffe000,0x3801c00e007003801c00e007003801c00e0070,0x7e3ff1e000,0x3801c00e007003801c00e00700387e3ff1e070,0,0,0⟩,⟨253952,0x1ffffff8000000000,0x1c00e007003801c00e007003801c00e00700380,0x1c7fe3f8000000000,0x1c00e007003801c00e00701c7fe3f8e00700380,0,0,0⟩,⟨16252928,0x1ffffffffffffe0000000000000000,0x200100080040020010008004002001000800400,0x1bffdffefff7fe0000000000000000,0x2001000801bffdffefff7fe4002001000800400,0,0,0⟩,⟨1040187392,0xfffffffffe00000000000000000000000000000,0xc006003001800c006003001800c006003001800,0x3ff9ffcffe00000000000000000000000000000,0x3ff9ffcfff800c006003001800c006003001800,0,0,0⟩,⟨34087042,0x3ffe0000000003ffe000fff8000001fff,0x8004002001000800400200100080040020010,0x3fde0000000003fde000ff78000001fef,0x80043fde0100080043fde010ff78040021fef,0,0,0⟩,⟨68174084,0x7ffc0000000000000000000,0x450a2851428a1450a2851428a1450a2851428a1,0x5d780000000000000000000,0x450a2851428a1450dd791428a1450a2851428a1,0,0,0⟩,⟨136348168,0x7ffc000000fff80000000000000003ffe000,0x81040820410208104082041020810408204102,0x7bf4000000f7e80000000000000003dfa000,0x817bf4204102f7e8408204102081040bdfa102,0,0,0⟩,⟨272696336,0x0,0xb225912c89644b225912c89644b225912c89644,0x0,0xb225912c89644b225912c89644b225912c89644,1,0,1⟩,⟨545392672,0xfff8000001fff0000000001fff0007ffc000000,0x4002001000800400200100080040020010008,0xffb8000001ff70000000001ff70007fdc000000,0xffb8020011ff70040020011ff70047fdc010008,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 1056698302 716843522 339854780 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_73 : checkNode 1056698302 716843522 339854780 0xfffffffffffffffffffffffffffffffffffffff 32 32 9 [(784001966,9)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 9) = true := by decide +kernel
lemma sub_73 : SubRefute 1056698302 9 :=
  prove_submat chk_73 (ball_cons sub_53 (ball_nil)) ok_73
def inpw_74 : List W := [⟨63,0xffffffff,0xf000f000f000f000f000f000f000f,0xfff0fff0,0xf000f000f000f000f000ffff0fff0,0,0,0⟩,⟨4032,0xffffffff00000000,0xf000f000f000f000f000f000f000f0,0xff0fff0f00000000,0xf000f000f000f0ff0fff0f00f000f0,0,0,0⟩,⟨258048,0xffffffffffff0000000000000000,0x7000700070007000700070007000700,0xf8fff8fff8ff0000000000000000,0x700f8fff8fff8ff0700070007000700,0,0,0⟩,⟨67645734912,0xffff0000000000000000000000000000,0xf800f800f800f800f800f800f800f800,0x7ff0000000000000000000000000000,0x7fff800f800f800f800f800f800f800,0,0,0⟩,⟨1073745985,0xffff000000000000ffff,0x8100810081008100810081008100810,0xf7ef000000000000f7ef,0x81008100810f7ef081008100810f7ef,1,0,1⟩,⟨2147491970,0xffff000000000000ffff0000,0x10201020102010201020102010201020,0xefdf000000000000efdf0000,0x10201020efdf102010201020efdf1020,0,0,0⟩,⟨4294983940,0xffff0000000000000000000000000000,0x1410141014101410141014101410141,0xfebe0000000000000000000000000000,0xfebe0141014101410141014101410141,0,0,0⟩,⟨8589967880,0xffff00000000,0x22022202220222022202220222022202,0xddfd00000000,0x22022202220222022202ddfd22022202,0,0,0⟩,⟨17179935760,0x0,0x44844484448444844484448444844484,0x0,0x44844484448444844484448444844484,0,0,0⟩,⟨34359871520,0xffff00000000ffff000000000000,0x80088008800880088008800880088008,0x7ff7000000007ff7000000000000,0x80087ff7800880087ff7800880088008,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 67645997055 4295113219 63350883836 0xffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_74 : checkNode 67645997055 4295113219 63350883836 0xffffffffffffffffffffffffffffffff 32 32 9 [(66572251070,9)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 9) = true := by decide +kernel
lemma sub_74 : SubRefute 67645997055 9 :=
  prove_submat chk_74 (ball_cons sub_54 (ball_nil)) ok_74
def inpw_75 : List W := [⟨63,0x3ffffff,0x3c01e00f007803c01e00f007803c01e00f,0x3fe1ff0,0x3c01e00f007803c01e00f007803ffe1ff0,0,0,0⟩,⟨258048,0x1fffffffffc000000,0x1c00e007003801c00e007003801c00e0070,0x1f8ffc7fe3c000000,0x1c00e007003801c00e1f8ffc7fe3c0e0070,0,0,0⟩,⟨16515072,0x3fffffffffffffffe0000000000000000,0x20010008004002001000800400200100080,0x3efff7ffbffdffefe0000000000000000,0x203efff7ffbffdffefe0800400200100080,0,0,0⟩,⟨67645734912,0x7ffc00000000000000000000000000000000,0x7c03e01f00f807c03e01f00f807c03e01f00,0x3fc00000000000000000000000000000000,0x3ffe01f00f807c03e01f00f807c03e01f00,0,0,0⟩,⟨1074008065,0x3ffe0000007ffc001fff,0x40020010008004002001000800400200100,0x3dfe0000007bfc001eff,0x4002001000800403dfe1000807bfc201eff,1,0,1⟩,⟨2148016130,0x7ffc000000fff8003ffe000,0x80040020010008004002001000800400200,0x77fc000000eff8003bfe000,0x80040020010077fc400200eff8803bfe200,0,0,0⟩,⟨4296032260,0x7ffc000000fff80000000000000000000000,0x4402201100880440220110088044022011,0x7fb8000000ff700000000000000000000000,0x7fb8022011ff700440220110088044022011,0,0,0⟩,⟨8592064520,0x1fff00000000000000000000000000,0x108884442221110888444222111088844422,0x1bdd00000000000000000000000000,0x1088845bdd21110888444222111088844422,0,0,0⟩,⟨17184129040,0x0,0x23111888c446223111888c446223111888c4,0x0,0x23111888c446223111888c446223111888c4,0,0,0⟩,⟨34368258080,0x3ffe0000000000001fff0000000000000,0x402201100880440220110088044022011008,0x1fee0000000000000ff70000000000000,0x4021fef0088044022010ff78044022011008,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 67662508095 4307431427 63355076668 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_75 : checkNode 67662508095 4307431427 63355076668 0x7fffffffffffffffffffffffffffffffffff 32 32 8 [(66588500030,8)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 8) = true := by decide +kernel
lemma sub_75 : SubRefute 67662508095 8 :=
  prove_submat chk_75 (ball_cons sub_56 (ball_nil)) ok_75
def inpw_76 : List W := [⟨4032,0x3ffffff,0x3c01e00f007803c01e00f007803c01e00f,0x3fe1ff0,0x3c01e00f007803c01e00f007803ffe1ff0,0,0,0⟩,⟨258048,0x1fffffffffc000000,0x1c00e007003801c00e007003801c00e0070,0x1f8ffc7fe3c000000,0x1c00e007003801c00e1f8ffc7fe3c0e0070,0,0,0⟩,⟨16515072,0x3fffffffffffffffe0000000000000000,0x20010008004002001000800400200100080,0x3efff7ffbffdffefe0000000000000000,0x203efff7ffbffdffefe0800400200100080,0,0,0⟩,⟨67645734912,0x7ffc00000000000000000000000000000000,0x7c03e01f00f807c03e01f00f807c03e01f00,0x3fc00000000000000000000000000000000,0x3ffe01f00f807c03e01f00f807c03e01f00,0,0,0⟩,⟨1074008128,0x3ffe0000007ffc000000,0x40420210108084042021010808404202101,0x3dfc0000007bf8000000,0x4042021010808407dfc101080fbf8202101,1,0,1⟩,⟨2148016256,0x7ffc000000fff8000000000,0x80840420210108084042021010808404202,0x77f4000000efe8000000000,0x80840420210177f4404202efe8808404202,0,0,0⟩,⟨4296032512,0x7ffc000000fff80000000000000000000000,0x5002801400a005002801400a0050028014,0x7fac000000ff580000000000000000000000,0x7fac028014ff5805002801400a0050028014,0,0,0⟩,⟨8592065024,0x1fff00000000000000000000001fff,0x108084042021010808404202101080840420,0x1bdf00000000000000000000001bdf,0x1080841bdf21010808404202101080841bdf,0,0,0⟩,⟨17184130048,0x0,0x23211908c846423211908c846423211908c8,0x0,0x23211908c846423211908c846423211908c8,0,0,0⟩,⟨34368260096,0x3ffe0000000000001fff0000003ffe000,0x400200100080040020010008004002001000,0x1ffe0000000000000fff0000001ffe000,0x4001fff0008004002000fff8004001fff000,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 67662512064 4307433984 63355078080 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 31 9)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_76 : checkNode 67662512064 4307433984 63355078080 0x7fffffffffffffffffffffffffffffffffff 32 31 9 [(66588503936,10)] inpw_76 = true := by decide +kernel
lemma ok_76 : (rs_76).all (fn_76 9) = true := by decide +kernel
lemma sub_76 : SubRefute 67662512064 9 :=
  prove_submat chk_76 (ball_cons sub_59 (ball_nil)) ok_76
def inpw_77 : List W := [⟨47,0xffffff,0x7007007007007007007007007007007007007,0xff8ff8,0x7007007007007007007007007007007ff8ff8,0,0,0⟩,⟨3008,0xffffff000000,0x38038038038038038038038038038038038038,0xfc7fc7000000,0x38038038038038038038038038fc7fc7038038,0,0,0⟩,⟨192512,0xfffffffff000000000000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0,0xf3ff3ff3f000000000000,0xc00c00c00c00c00c0f3ff3ff3f0c00c00c00c0,0,0,0⟩,⟨12320768,0xfffffffffffffff000000000000000000000,0x0,0xfffffffffffffff000000000000000000000,0xfffffffffffffff000000000000000000000,0,0,0⟩,⟨50465865728,0xfff000000000000000000000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f00,0xff000000000000000000000000000000000000,0xfff00f00f00f00f00f00f00f00f00f00f00f00,0,0,0⟩,⟨1074008129,0xfff000000fff000000000fff,0x108108108108108108108108108108108108108,0xef7000000ef7000000000ef7,0x108108108108108ef7108108ef7108108108ef7,1,0,1⟩,⟨2148016258,0xfff000000fff000000000fff000,0x210210210210210210210210210210210210210,0xdef000000def000000000def000,0x210210210210def210210def210210210def210,0,0,0⟩,⟨4296032516,0xfff000000fff000000000000000000000000000,0x61061061061061061061061061061061061061,0xf9e000000f9e000000000000000000000000000,0xf9e061061f9e061061061061061061061061061,0,0,0⟩,⟨8592065032,0xfff000000000000000000000fff000000,0x482482482482482482482482482482482482482,0xb7d000000000000000000000b7d000000,0x482482b7d482482482482482482482b7d482482,0,0,0⟩,⟨34368260128,0xfff000000000000fff000000fff000000000,0x804804804804804804804804804804804804804,0x7fb0000000000007fb0000007fb000000000,0x8047fb8048048048047fb8048047fb804804804,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 50478382063 4307433987 46170948076 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 32 31 9)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_77 : checkNode 50478382063 4307433987 46170948076 0xfffffffffffffffffffffffffffffffffffffff 32 31 9 [(49404373934,10)] inpw_77 = true := by decide +kernel
lemma ok_77 : (rs_77).all (fn_77 9) = true := by decide +kernel
lemma sub_77 : SubRefute 50478382063 9 :=
  prove_submat chk_77 (ball_cons sub_61 (ball_nil)) ok_77
def inpw_78 : List W := [⟨55,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨3520,0x3fff0000000,0x7801e007801e007801e007801e007801e0078,0x3f870000000,0x7801e007801e007801e007801e3f8701e0078,0,0,0⟩,⟨225280,0xffffffffffc0000000000,0x18006001800600180060018006001800600180,0xf9ffe7ff9fc0000000000,0x18006001800600180f9ffe7ff9fc1800600180,0,0,0⟩,⟨14417920,0xffffffffffffff000000000000000000000,0x20008002000800200080020008002000800200,0xf7ffdfff7ffdff000000000000000000000,0x200f7ffdfff7ffdff080020008002000800200,0,0,0⟩,⟨59055800320,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0,0,0⟩,⟨1074008129,0x3fff0000000fffc0000003fff,0x40810204081020408102040810204081020408,0x3bf70000000efdc0000003bf7,0x40810204081023bf71020408efdc4081023bf7,1,0,1⟩,⟨2148016258,0xfffc0000003fff0000000fffc000,0x81020408102040810204081020408102040810,0xdfbc00000037ef0000000dfbc000,0x8102040810dfbc81020437ef2040810dfbc810,0,0,0⟩,⟨4296032516,0x3fff0003fff0000000000000000000000000000,0xa102840a102840a102840a102840a102840a1,0x3f5e0003f5e0000000000000000000000000000,0x3f5e0287f5e02840a102840a102840a102840a1,0,0,0⟩,⟨17184130064,0x0,0x13424d093424d093424d093424d093424d09342,0x0,0x13424d093424d093424d093424d093424d09342,0,0,0⟩,⟨34368260128,0xfffc0000000000fffc0000003fff0000000,0x200480120048012004801200480120048012004,0x7fec00000000007fec0000001ffb0000000,0x20047fee00480120047fee0048011ffb8012004,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 59070447095 4305336323 54765110772 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_78 : checkNode 59070447095 4305336323 54765110772 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(57996438966,9)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 9) = true := by decide +kernel
lemma sub_78 : SubRefute 59070447095 9 :=
  prove_submat chk_78 (ball_cons sub_62 (ball_nil)) ok_78
def inpw_79 : List W := [⟨59,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨3776,0xfffffff0000000,0x3800e003800e003800e003800e003800e0038,0xff1ffc70000000,0x3800e003800e003800e0038ff1ffc700e0038,0,0,0⟩,⟨241664,0x3ffffffffff00000000000000,0xc003000c003000c003000c003000c003000c0,0x3f3ffcfff3f00000000000000,0xc003000c00303f3ffcfff3f03000c003000c0,0,0,0⟩,⟨15466496,0x3fffffffffffffc000000000000000000000000,0x10004001000400100040010004001000400100,0x3efffbffefffbfc000000000000000000000000,0x3efffbffefffbfc100040010004001000400100,0,0,0⟩,⟨63350767616,0x0,0x3e00f803e00f803e00f803e00f803e00f803e00,0x0,0x3e00f803e00f803e00f803e00f803e00f803e00,0,0,0⟩,⟨1074008129,0xfffc0000003fff00000000003fff,0x20808202080820208082020808202080820208,0xf7dc0000003df700000000003df7,0x2080820208f7dc2080823df708202080823df7,1,0,1⟩,⟨2148016258,0x3fff0000000fffc0000000000fffc000,0x41010404101040410104041010404101040410,0x3bef0000000efbc0000000000efbc000,0x4101043bef1040410efbc4101040410efbc410,0,0,0⟩,⟨8592065032,0xfffc000000000000000000003fff0000000,0x84121048412104841210484121048412104841,0xdef80000000000000000000037be0000000,0x841def88412104841210484121077be2104841,0,0,0⟩,⟨17184130064,0x0,0x11a246891a246891a246891a246891a246891a2,0x0,0x11a246891a246891a246891a246891a246891a2,0,0,0⟩,⟨34368260128,0x3fff00000000003fff0000000fffc0000000000,0x200480120048012004801200480120048012004,0x1ffb00000000001ffb00000007fec0000000000,0x1ffb80120048011ffb80120047fee0048012004,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 63366479611 11418115 63355061496 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_79 : checkNode 63366479611 11418115 63355061496 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(62292471482,9)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79_0 : ((rs_79).take 3).all (fn_79 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79_1 : ((rs_79).drop 3).all (fn_79 9) = true := by decide +kernel
lemma ok_79 : (rs_79).all (fn_79 9) = true := by
  rw [← List.take_append_drop 3 rs_79, List.all_append, ok_79_0, ok_79_1]; rfl
lemma sub_79 : SubRefute 63366479611 9 :=
  prove_submat chk_79 (ball_cons sub_63 (ball_nil)) ok_79
def inpw_80 : List W := [⟨61,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,64,0,64⟩,⟨3904,0x1fffffff8000,0x38007000e001c0038007000e001c00380070,0x1fe3ffc78000,0x38007000e001c0038007000e1fe3ffc78070,0,0,0⟩,⟨249856,0x7ffffffe00000000000,0x1c0038007000e001c0038007000e001c00380,0x7c7ff8fe00000000000,0x1c0038007000e001c07c7ff8fe0e001c00380,0,0,0⟩,⟨15990784,0x7ffffffffffffff8000000000000000000,0x2000400080010002000400080010002000400,0x7bfff7ffefffdff8000000000000000000,0x2007bfff7ffefffdff8400080010002000400,0,0,0⟩,⟨65498251264,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0,0,0⟩,⟨1074008129,0x3fff8000fffe00000007fff,0x4080810102020404080810102020404080810,0x3bf78000efde000000077ef,0x408081010202043bf78810efde204040877ef,0,0,0⟩,⟨4296032516,0x3fff80000001fffc0000000000000000000000,0x5080a10142028405080a10142028405080a1,0x3faf00000001fd780000000000000000000000,0x3faf00a10143fd7805080a10142028405080a1,0,0,0⟩,⟨8592065032,0xfffe0000000000000000003fff8000,0x8811102220444088811102220444088811102,0xddfa000000000000000000377e8000,0x8811102ddfa440888111022204440b77e9102,0,0,0⟩,⟨17184130064,0x0,0x132226444c88991132226444c8899113222644,0x0,0x132226444c88991132226444c8899113222644,1,0,1⟩,⟨34368260128,0x7fff000000000007fff0001fffc0000000,0x20044008801100220044008801100220044008,0x3ff7000000000003ff70000ffdc0000000,0x20043ff7801100220043ff78010ffde0044008,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 65514495869 4306901505 61207594364 0x3fffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_80 : checkNode 65514495869 4306901505 61207594364 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10 [(48330365805,10),(65514495808,10)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 10) = true := by decide +kernel
lemma sub_80 : SubRefute 65514495869 10 :=
  prove_submat chk_80 (ball_cons sub_60 (ball_cons sub_58 (ball_nil))) ok_80
def inpw_81 : List W := [⟨62,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,64,0,64⟩,⟨3968,0x1fffffff8000,0x38007000e001c0038007000e001c00380070,0x1fe3ffc78000,0x38007000e001c0038007000e1fe3ffc78070,0,0,0⟩,⟨253952,0x7ffffffe00000000000,0x1c0038007000e001c0038007000e001c00380,0x7c7ff8fe00000000000,0x1c0038007000e001c07c7ff8fe0e001c00380,0,0,0⟩,⟨16252928,0x7ffffffffffffff8000000000000000000,0x2000400080010002000400080010002000400,0x7bfff7ffefffdff8000000000000000000,0x2007bfff7ffefffdff8400080010002000400,0,0,0⟩,⟨66571993088,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0,0,0⟩,⟨2148016258,0x3fff8000fffe00000007fff,0x4080810102020404080810102020404080810,0x3bf78000efde000000077ef,0x408081010202043bf78810efde204040877ef,0,0,0⟩,⟨4296032516,0x3fff80000001fffc0000000000000000000000,0x5080a10142028405080a10142028405080a1,0x3faf00000001fd780000000000000000000000,0x3faf00a10143fd7805080a10142028405080a1,0,0,0⟩,⟨8592065032,0xfffe0000000000000000003fff8000,0x8811102220444088811102220444088811102,0xddfa000000000000000000377e8000,0x8811102ddfa440888111022204440b77e9102,0,0,0⟩,⟨17184130064,0x0,0x132226444c88991132226444c8899113222644,0x0,0x132226444c88991132226444c8899113222644,1,0,1⟩,⟨34368260128,0x7fff000000000007fff0001fffc0000000,0x20044008801100220044008801100220044008,0x3ff7000000000003ff70000ffdc0000000,0x20043ff7801100220043ff78010ffde0044008,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 66588503998 4307167746 62281336252 0x3fffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_81 : checkNode 66588503998 4307167746 62281336252 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10 [(49404373934,10),(66588503936,10)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 10) = true := by decide +kernel
lemma sub_81 : SubRefute 66588503998 10 :=
  prove_submat chk_81 (ball_cons sub_61 (ball_cons sub_59 (ball_nil))) ok_81
def inpw_82 : List W := [⟨59,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨3776,0xfffffff0000000,0x3800e003800e003800e003800e003800e0038,0xff1ffc70000000,0x3800e003800e003800e0038ff1ffc700e0038,0,0,0⟩,⟨241664,0x3ffffffffff00000000000000,0xc003000c003000c003000c003000c003000c0,0x3f3ffcfff3f00000000000000,0xc003000c00303f3ffcfff3f03000c003000c0,0,0,0⟩,⟨989855744,0x3fffffffffffffc000000000000000000000000,0x10004001000400100040010004001000400100,0x3efffbffefffbfc000000000000000000000000,0x3efffbffefffbfc100040010004001000400100,0,0,0⟩,⟨63350767616,0x0,0x3e00f803e00f803e00f803e00f803e00f803e00,0x0,0x3e00f803e00f803e00f803e00f803e00f803e00,0,0,0⟩,⟨1090523201,0xfffc0000003fff00000000003fff,0x20808202080820208082020808202080820208,0xf7dc0000003df700000000003df7,0x2080820208f7dc2080823df708202080823df7,1,0,1⟩,⟨2181046402,0x3fff0000000fffc0000000000fffc000,0x41010404101040410104041010404101040410,0x3bef0000000efbc0000000000efbc000,0x4101043bef1040410efbc4101040410efbc410,0,0,0⟩,⟨8724185608,0xfffc000000000000000000003fff0000000,0x84121048412104841210484121048412104841,0xdef80000000000000000000037be0000000,0x841def88412104841210484121077be2104841,0,0,0⟩,⟨17448371216,0x0,0x11a246891a246891a246891a246891a246891a2,0x0,0x11a246891a246891a246891a246891a246891a2,0,0,0⟩,⟨34896742432,0x3fff00000000003fff0000000fffc0000000000,0x200480120048012004801200480120048012004,0x1ffb00000000001ffb00000007fec0000000000,0x1ffb80120048011ffb80120047fee0048012004,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 64340868859 721566211 63619302648 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_82 : checkNode 64340868859 721566211 63619302648 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(63250345658,9)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82_0 : ((rs_82).take 3).all (fn_82 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82_1 : ((rs_82).drop 3).all (fn_82 9) = true := by decide +kernel
lemma ok_82 : (rs_82).all (fn_82 9) = true := by
  rw [← List.take_append_drop 3 rs_82, List.all_append, ok_82_0, ok_82_1]; rfl
lemma sub_82 : SubRefute 64340868859 9 :=
  prove_submat chk_82 (ball_cons sub_66 (ball_nil)) ok_82
def inpw_83 : List W := [⟨63,0xffffff,0xf00f00f00f00f00f00f00f00f00f00f00f,0xff0ff0,0xf00f00f00f00f00f00f00f00f00fff0ff0,0,0,0⟩,⟨16515072,0xfffffffffffffff000000,0x10010010010010010010010010010010010,0xfeffeffeffeffef000000,0x10010010010010feffeffeffeffef010010,0,0,0⟩,⟨1056964608,0xffffffffffff000000000000000000000,0x60060060060060060060060060060060060,0xf9ff9ff9ff9f000000000000000000000,0x60f9ff9ff9ff9f060060060060060060060,0,0,0⟩,⟨67645734912,0xfff000000000000000000000000000000000,0xf80f80f80f80f80f80f80f80f80f80f80f80,0x7f000000000000000000000000000000000,0x7ff80f80f80f80f80f80f80f80f80f80f80,0,0,0⟩,⟨1090781185,0xfff000000000000fff000fff,0x80080080080080080080080080080080080,0xf7f000000000000f7f000f7f,0x80080080080f7f080080080080f7f080f7f,0,0,0⟩,⟨2181562370,0xfff000000000000fff000fff000,0x100100100100100100100100100100100100,0xeff000000000000eff000eff000,0x100100100eff100100100100eff100eff100,0,0,0⟩,⟨4363124740,0xfff000000000000000000fff000000000000,0x21021021021021021021021021021021021,0xfde000000000000000000fde000000000000,0xfde021021021021021021fde021021021021,0,0,0⟩,⟨8726249480,0xfff000000000fff000000000000000,0x202202202202202202202202202202202202,0xdfd000000000dfd000000000000000,0x202202dfd202202202dfd202202202202202,1,0,1⟩,⟨17452498960,0x0,0x454454454454454454454454454454454454,0x0,0x454454454454454454454454454454454454,0,0,0⟩,⟨34904997920,0xfff000000000fff000000000000000000,0x808808808808808808808808808808808808,0x7f70000000007f7000000000000000000,0x8087f78088088087f7808808808808808808,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 68719214655 5028708355 63690506300 0xffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_83 : checkNode 68719214655 5028708355 63690506300 0xffffffffffffffffffffffffffffffffffff 32 32 8 [(59992965175,8)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 8) = true := by decide +kernel
lemma sub_83 : SubRefute 68719214655 8 :=
  prove_submat chk_83 (ball_cons sub_68 (ball_nil)) ok_83
def inpw_84 : List W := [⟨31,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨1984,0x3fff0000000,0x7801e007801e007801e007801e007801e0078,0x3f870000000,0x7801e007801e007801e007801e3f8701e0078,0,0,0⟩,⟨8126464,0x3fffffffffffffc0000000000,0x8002000800200080020008002000800200080,0x3f7ffdfff7ffdfc0000000000,0x8002000800203f7ffdfff7ffdfc0800200080,0,0,0⟩,⟨520093696,0xffffffffffc000000000000000000000000,0x3000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0x300f3ffcfff3fc3000c003000c003000c00300,0,0,0⟩,⟨33285996544,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0,0,0⟩,⟨1090781249,0xfffc0000000000fffc0000003fff,0x40810204081020408102040810204081020408,0xefdc0000000000efdc0000003bf7,0x4081020408efdc4081020408efdc4081023bf7,1,0,1⟩,⟨2181562498,0x3fff00000000003fff0000000fffc000,0x81020408102040810204081020408102040810,0x37ef000000000037ef0000000dfbc000,0x81020437ef204081020437ef2040810dfbc810,0,0,0⟩,⟨4363124996,0x3fff00000000000000fffc00000000000000000,0x12104841210484121048412104841210484121,0x3ede00000000000000fb7800000000000000000,0x3ede04841210484121fb7812104841210484121,0,0,0⟩,⟨8726249992,0xfffc0000003fff00000000003fff0000000,0x100240090024009002400900240090024009002,0xbff40000002ffd00000000002ffd0000000,0x1002bff5002400affd4009002400affd4009002,0,0,0⟩,⟨17452499984,0x0,0x22c48b122c48b122c48b122c48b122c48b122c4,0x0,0x22c48b122c48b122c48b122c48b122c48b122c4,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 33814218719 4483449347 29330769372 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_84 : checkNode 33814218719 4483449347 29330769372 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(32723437470,9)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 9) = true := by decide +kernel
lemma sub_84 : SubRefute 33814218719 9 :=
  prove_submat chk_84 (ball_cons sub_69 (ball_nil)) ok_84
def inpw_85 : List W := [⟨55,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨3520,0x3fff0000000,0x7801e007801e007801e007801e007801e0078,0x3f870000000,0x7801e007801e007801e007801e3f8701e0078,0,0,0⟩,⟨14417920,0x3fffffffffffffc0000000000,0x8002000800200080020008002000800200080,0x3f7ffdfff7ffdfc0000000000,0x8002000800203f7ffdfff7ffdfc0800200080,0,0,0⟩,⟨922746880,0xffffffffffc000000000000000000000000,0x3000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0x300f3ffcfff3fc3000c003000c003000c00300,0,0,0⟩,⟨59055800320,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0,0,0⟩,⟨1090781249,0xfffc0000000000fffc0000003fff,0x40810204081020408102040810204081020408,0xefdc0000000000efdc0000003bf7,0x4081020408efdc4081020408efdc4081023bf7,1,0,1⟩,⟨2181562498,0x3fff00000000003fff0000000fffc000,0x81020408102040810204081020408102040810,0x37ef000000000037ef0000000dfbc000,0x81020437ef204081020437ef2040810dfbc810,0,0,0⟩,⟨4363124996,0x3fff00000000000000fffc00000000000000000,0x12104841210484121048412104841210484121,0x3ede00000000000000fb7800000000000000000,0x3ede04841210484121fb7812104841210484121,0,0,0⟩,⟨17452499984,0x0,0x12c24b092c24b092c24b092c24b092c24b092c2,0x0,0x12c24b092c24b092c24b092c24b092c24b092c2,0,0,0⟩,⟨34904999968,0xfffc0000003fff00000000003fff0000000,0x200480120048012004801200480120048012004,0x7fec0000001ffb00000000001ffb0000000,0x20047fee0048011ffb80120048011ffb8012004,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 59992968695 4892395523 55100573172 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_85 : checkNode 59992968695 4892395523 55100573172 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(58902187446,9)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 9) = true := by decide +kernel
lemma sub_85 : SubRefute 59992968695 9 :=
  prove_submat chk_85 (ball_cons sub_70 (ball_nil)) ok_85
def inpw_86 : List W := [⟨31,0x3ffffff,0x3801c00e007003801c00e007003801c00e007,0x3ff1ff8,0x3801c00e007003801c00e007003801fff1ff8,0,0,0⟩,⟨126976,0xffffffc000000,0x1c00e007003801c00e007003801c00e0070038,0xfe3ff1c000000,0x1c00e007003801c00e0070038fe3ff1c070038,1,0,1⟩,⟨8126464,0xfffffffffffff0000000000000,0x20010008004002001000800400200100080040,0xfdffefff7ffbf0000000000000,0x200100080040fdffefff7ffbf0200100080040,0,0,0⟩,⟨520093696,0x7fffffffff00000000000000000000000000,0xc006003001800c006003001800c00600300180,0x79ffcffe7f00000000000000000000000000,0xc079ffcffe7f0c006003001800c00600300180,0,0,0⟩,⟨33285996544,0xfff800000000000000000000000000000000000,0xf007803c01e00f007803c01e00f007803c01e00,0xff800000000000000000000000000000000000,0xfff803c01e00f007803c01e00f007803c01e00,0,0,0⟩,⟨1090785281,0x1fff0000000001fff0007ffc001fff,0x100080040020010008004002001000800400200,0x1dff0000000001dff00077fc001dff,0x1000800401dff1000800401dff10077fc401dff,0,0,0⟩,⟨2181570562,0x3ffe0000000003ffe000fff8003ffe000,0x200100080040020010008004002001000800400,0x37fe00000000037fe000dff80037fe000,0x20010037fe40020010037fe400dff90037fe400,0,0,0⟩,⟨4363141124,0xfff80000000000007ffc0000000000000000000,0x44822411208904482241120890448224112089,0xfbb00000000000007dd80000000000000000000,0xfbb0224112089044fdd81120890448224112089,0,0,0⟩,⟨8726282248,0x7ffc000000fff80000000000000000000000,0x409204902481240920490248124092049024812,0x5fb4000000bf680000000000000000000000,0x4095fb5024812bf6a0490248124092049024812,0,0,0⟩,⟨17452564496,0x0,0x8b245922c91648b245922c91648b245922c9164,0x0,0x8b245922c91648b245922c91648b245922c9164,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 33814343711 4483461123 29330882588 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_86 : checkNode 33814343711 4483461123 29330882588 0xfffffffffffffffffffffffffffffffffffffff 32 32 8 [(33814216735,8)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 8) = true := by decide +kernel
lemma sub_86 : SubRefute 33814343711 8 :=
  prove_submat chk_86 (ball_cons sub_67 (ball_nil)) ok_86
def inpw_87 : List W := [⟨47,0xfffff,0x701c0701c0701c0701c0701c0701c0701c07,0xfe3f8,0x701c0701c0701c0701c0701c0701c07fe3f8,0,0,0⟩,⟨192512,0x3fffffff00000,0x1806018060180601806018060180601806018,0x3e7f9fe700000,0x1806018060180601806018063e7f9fe706018,0,0,0⟩,⟨12320768,0xffffffffffffc000000000000,0x0,0xffffffffffffc000000000000,0xffffffffffffc000000000000,0,0,0⟩,⟨788529152,0xffffffffff0000000000000000000000000,0x2008020080200802008020080200802008020,0xf7fdff7fdf0000000000000000000000000,0x20f7fdff7fdf0802008020080200802008020,0,0,0⟩,⟨50465865728,0x3ff00000000000000000000000000000000000,0x3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0,0x3f00000000000000000000000000000000000,0x3ff03c0f03c0f03c0f03c0f03c0f03c0f03c0,0,0,0⟩,⟨1090785281,0x3ff0000000000ffc00003ff003ff,0x4010040100401004010040100401004010040,0x3bf0000000000efc00003bf003bf,0x4010040103bf1004010040efc40103bf103bf,1,0,1⟩,⟨2181570562,0xffc0000000003ff00000ffc00ffc00,0x8020080200802008020080200802008020080,0xdfc00000000037f00000dfc00dfc00,0x8020080dfc80200802037f20080dfc80dfc80,0,0,0⟩,⟨4363141124,0x3ff000000000000000ffc00000000000000000,0x290a4290a4290a4290a4290a4290a4290a429,0x3d6000000000000000f5800000000000000000,0x3d60a4290a4290a429f58290a4290a4290a429,0,0,0⟩,⟨8726282248,0x3ff00000003ff00000000000000000000,0x11244912449124491244912449124491244912,0x2ed00000002ed00000000000000000000,0x11244aed4491244aed44912449124491244912,0,0,0⟩,⟨34905128992,0xffc0000000ffc0000000003ff0000000000,0x20481204812048120481204812048120481204,0x7ec00000007ec0000000001fb0000000000,0x2047ee04812047ee0481204811fb8120481204,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 51266908207 5028851715 46238056492 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 31 8)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_87 : checkNode 51266908207 5028851715 46238056492 0x3fffffffffffffffffffffffffffffffffffff 32 31 8 [(50176122926,9)] inpw_87 = true := by decide +kernel
lemma ok_87 : (rs_87).all (fn_87 8) = true := by decide +kernel
lemma sub_87 : SubRefute 51266908207 8 :=
  prove_submat chk_87 (ball_cons sub_71 (ball_nil)) ok_87
def inpw_88 : List W := [⟨62,0x3fff,0xf003c00f003c00f003c00f003c00f003c00f,0x3ff0,0xf003c00f003c00f003c00f003c00f003fff0,0,0,0⟩,⟨253952,0x3ffffffc000,0x7001c007001c007001c007001c007001c0070,0x3f8ffe3c000,0x7001c007001c007001c007001c3f8ffe3c070,0,0,0⟩,⟨16252928,0x3fffffffffffffc0000000000,0x8002000800200080020008002000800200080,0x3f7ffdfff7ffdfc0000000000,0x8002000800203f7ffdfff7ffdfc0800200080,0,0,0⟩,⟨1040187392,0xffffffffffc000000000000000000000000,0x3000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0x300f3ffcfff3fc3000c003000c003000c00300,0,0,0⟩,⟨66571993088,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0,0,0⟩,⟨2181570562,0xfffc0000000000fffc000fffffff,0x40010004001000400100040010004001000400,0xeffc0000000000effc000efffbff,0x4001000400effc4001000400effc400efffbff,0,0,0⟩,⟨4363141124,0x3fff000000000000000003fff00000000000000,0x11104441110444111044411104441110444111,0x3eee000000000000000003eee00000000000000,0x3eee044411104441110447eee04441110444111,0,0,0⟩,⟨8726282248,0x3fff0000000fffc00000000000000000,0x82220888222088822208882220888222088822,0x37dd0000000df7400000000000000000,0x822208b7dd2088822df7482220888222088822,0,0,0⟩,⟨17452564496,0x0,0x12c44b112c44b112c44b112c44b112c44b112c4,0x0,0x12c44b112c44b112c44b112c44b112c44b112c4,1,0,1⟩,⟨34905128992,0xfffc0000003fff00000000003fff0000000,0x200880220088022008802200880220088022008,0x7fdc0000001ff700000000001ff70000000,0x20087fde0088021ff780220088021ff78022008,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 67628687422 5011808258 62616879164 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_88 : checkNode 67628687422 5011808258 62616879164 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(50176122926,9)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 9) = true := by decide +kernel
lemma sub_88 : SubRefute 67628687422 9 :=
  prove_submat chk_88 (ball_cons sub_71 (ball_nil)) ok_88
def inpw_89 : List W := [⟨45,0x7ff,0x700e01c0380700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c0380700e01c03ff8,0,0,0⟩,⟨2880,0x1fffff800,0x180300600c0180300600c0180300600c018,0x1f9ff3800,0x180300600c0180300600c018031f9ff3818,0,0,0⟩,⟨184320,0x7ffffe00000000,0x600c0180300600c0180300600c018030060,0x79ff3e00000000,0x600c0180300600c01803079ff3e18030060,0,0,0⟩,⟨11796480,0x7ffffffffff80000000000000,0x0,0x7ffffffffff80000000000000,0x7ffffffffff80000000000000,64,0,64⟩,⟨754974720,0xffffffff8000000000000000000000000,0x80100200400801002004008010020040080,0xeffdffbf8000000000000000000000000,0x80effdffbf8801002004008010020040080,1,0,1⟩,⟨48318382080,0x7ff000000000000000000000000000000000,0x700e01c0380700e01c0380700e01c0380700,0xff000000000000000000000000000000000,0xffe01c0380700e01c0380700e01c0380700,0,0,0⟩,⟨1090785345,0x3ff800000003ff800ffe000007ff,0x108210420841082104208410821042084108,0x37b8000000037b800dee000006f7,0x1082104237b9082104237b908dee420846f7,0,0,0⟩,⟨4363141380,0x7ff00000000000001ffc0000000000000000,0xb11622c4588b11622c4588b11622c4588b1,0x74e00000000000001d380000000000000000,0x74e1622c4588b1163d38588b11622c4588b1,0,0,0⟩,⟨8726282760,0x1ffc00000ffe00000000000003ff800,0x242484909212424849092124248490921242,0x16f400000b7a00000000000002de800,0x2424856f521242b7a9092124248490adea42,0,0,0⟩,⟨34905131040,0xffe000007ff000000007ff001ffc00000,0x404809012024048090120240480901202404,0x7f6000003fb000000003fb000fec00000,0x4047f7012023fb809012023fb808fee02404,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 49085340525 4994767361 44090573164 0x7fffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_89 : checkNode 49085340525 4994767361 44090573164 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10 [(48330365805,10),(49073544045,10)] inpw_89 = true := by decide +kernel
lemma ok_89 : (rs_89).all (fn_89 10) = true := by decide +kernel
lemma sub_89 : SubRefute 49085340525 10 :=
  prove_submat chk_89 (ball_cons sub_60 (ball_cons sub_64 (ball_nil))) ok_89
def inpw_90 : List W := [⟨46,0x7ff,0x700e01c0380700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c0380700e01c03ff8,0,0,0⟩,⟨2944,0x1fffff800,0x180300600c0180300600c0180300600c018,0x1f9ff3800,0x180300600c0180300600c018031f9ff3818,0,0,0⟩,⟨188416,0x7ffffe00000000,0x600c0180300600c0180300600c018030060,0x79ff3e00000000,0x600c0180300600c01803079ff3e18030060,0,0,0⟩,⟨12058624,0x7ffffffffff80000000000000,0x0,0x7ffffffffff80000000000000,0x7ffffffffff80000000000000,64,0,64⟩,⟨771751936,0xffffffff8000000000000000000000000,0x80100200400801002004008010020040080,0xeffdffbf8000000000000000000000000,0x80effdffbf8801002004008010020040080,1,0,1⟩,⟨49392123904,0x7ff000000000000000000000000000000000,0x700e01c0380700e01c0380700e01c0380700,0xff000000000000000000000000000000000,0xffe01c0380700e01c0380700e01c0380700,0,0,0⟩,⟨2181570690,0x3ff800000003ff800ffe000007ff,0x108210420841082104208410821042084108,0x37b8000000037b800dee000006f7,0x1082104237b9082104237b908dee420846f7,0,0,0⟩,⟨4363141380,0x7ff00000000000001ffc0000000000000000,0xb11622c4588b11622c4588b11622c4588b1,0x74e00000000000001d380000000000000000,0x74e1622c4588b1163d38588b11622c4588b1,0,0,0⟩,⟨8726282760,0x1ffc00000ffe00000000000003ff800,0x242484909212424849092124248490921242,0x16f400000b7a00000000000002de800,0x2424856f521242b7a9092124248490adea42,0,0,0⟩,⟨34905131040,0xffe000007ff000000007ff001ffc00000,0x404809012024048090120240480901202404,0x7f6000003fb000000003fb000fec00000,0x4047f7012023fb809012023fb808fee02404,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 50176125870 5011810818 45164315052 0x7fffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_90 : checkNode 50176125870 5011810818 45164315052 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10 [(49404373934,10),(50164067246,10)] inpw_90 = true := by decide +kernel
lemma ok_90 : (rs_90).all (fn_90 10) = true := by decide +kernel
lemma sub_90 : SubRefute 50176125870 10 :=
  prove_submat chk_90 (ball_cons sub_61 (ball_cons sub_65 (ball_nil))) ok_90
def inpw_91 : List W := [⟨63,0xfffffff,0x3c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f,0xffc3ff0,0x3c00f003c00f003c00f003c00f003c00f003c00f003c00fffc3ff0,0,0,0⟩,⟨4032,0xfffffff0000000,0x3c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f0,0xfc3ff0f0000000,0x3c00f003c00f003c00f003c00f003c00f003c00f0fc3ff0f03c00f0,0,0,0⟩,⟨258048,0x3ffffffffff00000000000000,0x1c007001c007001c007001c007001c007001c007001c007001c00700,0x38ffe3ff8ff00000000000000,0x1c007001c007001c007001c007001c038ffe3ff8ff1c007001c00700,0,0,0⟩,⟨16515072,0xfffffffffffffffffc000000000000000000000000,0x20008002000800200080020008002000800200080020008002000800,0xdfff7ffdfff7ffdffc000000000000000000000000,0x20008002000800dfff7ffdfff7ffdffc800200080020008002000800,0,0,0⟩,⟨1056964608,0xffffffffffffff000000000000000000000000000000000000000000,0xc003000c003000c003000c003000c003000c003000c003000c003000,0x3ffcfff3ffcfff000000000000000000000000000000000000000000,0x3ffcfff3ffcfffc003000c003000c003000c003000c003000c003000,0,0,0⟩,⟨17043521,0x3fff00000000000000fffc0000003fff00000000003fff,0x400100040010004001000400100040010004001000400100040010,0x3fef00000000000000ffbc0000003fef00000000003fef,0x400100043fef00400100040010ffbc0100043fef00400100043fef,64,0,64⟩,⟨34087042,0xfffc00000000000003fff0000000fffc0000000000fffc000,0x800200080020008002000800200080020008002000800200080020,0xff7c00000000000003fdf0000000ff7c0000000000ff7c000,0x80020ff7c02000800200083fdf0080020ff7c0200080020ff7c020,0,0,0⟩,⟨68174084,0xfffc0000000000000000000000000000000,0x45051414505141450514145051414505141450514145051414505141,0xbaf80000000000000000000000000000000,0x450514145051414505141baf91414505141450514145051414505141,0,0,0⟩,⟨136348168,0x3fff00000000003fff0000000000000000000000003fff0000000,0x8082020808202080820208082020808202080820208082020808202,0x3dfd00000000003dfd0000000000000000000000003dfd0000000,0x80bdfd0808202080bdfd080820208082020808202080bdfd0808202,0,0,0⟩,⟨272696336,0x0,0xb212c84b212c84b212c84b212c84b212c84b212c84b212c84b212c84,0x0,0xb212c84b212c84b212c84b212c84b212c84b212c84b212c84b212c84,1,0,1⟩,⟨545392672,0xfffc0000000000fffc00000000000003fff0000000fffc0000000000,0x200080020008002000800200080020008002000800200080020008,0xffdc0000000000ffdc00000000000003ff70000000ffdc0000000000,0xffdc0080020008ffdc00800200080023ff70020008ffdc0080020008,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 1073741823 733886979 339854844 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_91 : checkNode 1073741823 733886979 339854844 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 10 [(801045487,10),(1056698302,10)] inpw_91 = true := by decide +kernel
lemma ok_91 : (rs_91).all (fn_91 10) = true := by decide +kernel
lemma sub_91 : SubRefute 1073741823 10 :=
  prove_submat chk_91 (ball_cons sub_72 (ball_cons sub_73 (ball_nil))) ok_91
def inpw_92 : List W := [⟨63,0x3ffffffff,0xf00078003c001e000f00078003c001e000f00078003c001e000f,0x3ffe1fff0,0xf00078003c001e000f00078003c001e000f00078003fffe1fff0,0x1000000000000,0,0x1000000000000⟩,⟨4032,0xffffffffc00000000,0xf00078003c001e000f00078003c001e000f00078003c001e000f0,0xff87ffc3c00000000,0xf00078003c001e000f00078003c001e000f0ff87ffc3c01e000f0,0,0,0⟩,⟨258048,0x7ffffffffffff00000000000000000,0x700038001c000e000700038001c000e000700038001c000e000700,0x7e3fff1fff8ff00000000000000000,0x700038001c000e00070003807e3fff1fff8ff038001c000e000700,0x40000000000,0,0x40000000000⟩,⟨16515072,0xfffffffffffffffffffff800000000000000000000000000000,0x800040002000100008000400020001000080004000200010000800,0xfbfffdfffeffff7fffbff800000000000000000000000000000,0x800fbfffdfffeffff7fffbff820001000080004000200010000800,0x40000000,0,0x40000000⟩,⟨67645734912,0x1ffff000000000000000000000000000000000000000000000000000,0x1f000f8007c003e001f000f8007c003e001f000f8007c003e001f000,0xfff000000000000000000000000000000000000000000000000000,0xffff8007c003e001f000f8007c003e001f000f8007c003e001f000,0x1000000000,0,0x1000000000⟩,⟨1074008129,0xffff800000001ffff0000000000001ffff,0x1010080804040202010100808040402020101008080404020201010,0xf7f7800000001efef0000000000001efef,0x101008080404020201010f7f7840402021efef0808040402021efef,1,0,1⟩,⟨2148016258,0x1ffff000000003fffe0000000000003fffe0000,0x2020101008080404020201010080804040202010100808040402020,0x1dfdf000000003bfbe0000000000003bfbe0000,0x20201010080804041dfdf101008083bfbe2020101008083bfbe2020,64,0,64⟩,⟨4296032516,0x1ffff000000003fffe00000000000000000000000000000000000000,0x14100a0805040282014100a0805040282014100a08050402820141,0x1febe000000003fd7c00000000000000000000000000000000000000,0x1febe00a080507fd7c014100a0805040282014100a08050402820141,4096,0,4096⟩,⟨8592065032,0x7fffc000000000000000000000000000007fffc00000000,0x4202210110808840442022101108088404420221011080884044202,0x6f7f4000000000000000000000000000006f7f400000000,0x420221016f7f4840442022101108088404420221016f7f484044202,0x1000000,0,0x1000000⟩,⟨17184130064,0x0,0x8c8446422321119088c8446422321119088c8446422321119088c84,0x0,0x8c8446422321119088c8446422321119088c8446422321119088c84,0x1000040000,0,0x1000040000⟩,⟨34368260128,0xffff800000000000000007fffc00000000ffff8000000000000,0x10008800440022001100088004400220011000880044002200110008,0x7ffb800000000000000003ffdc000000007ffb8000000000000,0x100087ffbc00220011000880043ffde001100087ffbc002200110008,0x1040000000000,0,0x1040000000000⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 67662512127 4307433987 63355078140 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a2861861820 11)).map (fun l => ⟨0, Nat.sub 0x228a2861861820 (sumC l), l⟩)
lemma chk_92 : checkNode 67662512127 4307433987 63355078140 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a2861861820 11 [(66588503998,11),(65514495869,11),(63366479611,10),(50478382063,10),(59070447095,10),(67645997055,10),(12516335,9),(33294125023,9),(33294251968,9)] inpw_92 = true := by decide +kernel
abbrev rs_92_1 : List St := rs_92.drop 2
abbrev rs_92_2 : List St := rs_92_1.drop 2
abbrev rs_92_3 : List St := rs_92_2.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92_r0 : (rs_92.take 2).all (fn_92 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92_r1 : (rs_92_1.take 2).all (fn_92 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92_r2 : (rs_92_2.take 1).all (fn_92 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92_r3 : (rs_92_3).all (fn_92 11) = true := by decide +kernel
lemma ok_92_rt2 : (rs_92_2).all (fn_92 11) = true := by
  rw [← List.take_append_drop 1 rs_92_2, List.all_append, ok_92_r2, ok_92_r3]; rfl
lemma ok_92_rt1 : (rs_92_1).all (fn_92 11) = true := by
  rw [← List.take_append_drop 2 rs_92_1, List.all_append, ok_92_r1, ok_92_rt2]; rfl
lemma ok_92 : (rs_92).all (fn_92 11) = true := by
  rw [← List.take_append_drop 2 rs_92, List.all_append, ok_92_r0, ok_92_rt1]; rfl
lemma sub_92 : SubRefute 67662512127 11 :=
  prove_submat chk_92 (ball_cons sub_81 (ball_cons sub_80 (ball_cons sub_79 (ball_cons sub_77 (ball_cons sub_78 (ball_cons sub_74 (ball_cons sub_52 (ball_cons sub_55 (ball_cons sub_57 (ball_nil)))))))))) ok_92
def inpw_93 : List W := [⟨63,0x3fffffff,0x3c007800f001e003c007800f001e003c007800f001e003c007800f,0x3ff87ff0,0x3c007800f001e003c007800f001e003c007800f001e003fff87ff0,0,0,0⟩,⟨258048,0x7ffffffffffc0000000,0x1c0038007000e001c0038007000e001c0038007000e001c00380070,0x7f8fff1ffe3c0000000,0x1c0038007000e001c0038007000e001c00387f8fff1ffe3c0380070,0x40000,0,0x40000⟩,⟨16515072,0x3ffffffffffffffffff8000000000000000000,0x2000400080010002000400080010002000400080010002000400080,0x3fbfff7ffefffdfffbf8000000000000000000,0x200040008001000203fbfff7ffefffdfffbf8080010002000400080,0,0,0⟩,⟨1056964608,0x3ffffffffffffffc0000000000000000000000000000000000000,0xc00180030006000c00180030006000c00180030006000c001800300,0x3e7ffcfff9fff3fc0000000000000000000000000000000000000,0xc03e7ffcfff9fff3fc180030006000c00180030006000c001800300,4096,0,4096⟩,⟨67645734912,0x1fffc0000000000000000000000000000000000000000000000000000,0x1f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00,0xffc0000000000000000000000000000000000000000000000000000,0xfffe007c00f801f003e007c00f801f003e007c00f801f003e007c00,0,0,0⟩,⟨1090785281,0x1fffc000000000000003fff80000001fffc0007fff,0x10002000400080010002000400080010002000400080010002000400,0x1effc000000000000003dff80000001effc0007bff,0x100020004000801effc200040008001003dff84000801effc2007bff,1,0,1⟩,⟨2181570562,0xfffe000000000000001fffc0000000fffe0003fff8000,0x20004000800100020004000800100020004000800100020004000800,0xeffe000000000000001dffc0000000effe0003bff8000,0x20004000800effe200040008001001dffc4000800effe2003bff8800,0,0,0⟩,⟨4363141124,0x1fffc0000000000000000000000fffe00000000000000000000000000,0x4440888111022204440888111022204440888111022204440888111,0x1fbb80000000000000000000000fddc00000000000000000000000000,0x1fbb80888111022204440888111fddc04440888111022204440888111,0,0,0⟩,⟨8726282248,0x7fff000000000007fff000000000000000000000000000000,0x40888111022204440888111022204440888111022204440888111022,0x6fdd000000000006fdd000000000000000000000000000000,0x40888116fdd204440888116fdd204440888111022204440888111022,0,0,0⟩,⟨17452564496,0x0,0x8b1116222c445888b1116222c445888b1116222c445888b1116222c4,0x0,0x8b1116222c445888b1116222c445888b1116222c445888b1116222c4,64,0,64⟩,⟨34905128992,0x3fff800000000003fff8000000000000007fff000000000000000,0x100220044008801100220044008801100220044008801100220044008,0x1ffb800000000001ffb8000000000000003ff7000000000000000,0x10021ffbc00880110021ffbc008801100220043ff7801100220044008,0x1000000,0,0x1000000⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 68719472703 5028851715 63690620988 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x21861860 10)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
lemma chk_93 : checkNode 68719472703 5028851715 63690620988 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x21861860 10 [(67628687422,10),(51266908207,9),(67662508095,9),(68719214655,9),(33814343711,9)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93_0 : ((rs_93).take 3).all (fn_93 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93_1 : ((rs_93).drop 3).all (fn_93 10) = true := by decide +kernel
lemma ok_93 : (rs_93).all (fn_93 10) = true := by
  rw [← List.take_append_drop 3 rs_93, List.all_append, ok_93_0, ok_93_1]; rfl
lemma sub_93 : SubRefute 68719472703 10 :=
  prove_submat chk_93 (ball_cons sub_88 (ball_cons sub_87 (ball_cons sub_75 (ball_cons sub_83 (ball_cons sub_86 (ball_nil)))))) ok_93
def inpw_94 : List W := [⟨4032,0x3fffffff,0x3c007800f001e003c007800f001e003c007800f001e003c007800f,0x3ff87ff0,0x3c007800f001e003c007800f001e003c007800f001e003fff87ff0,0,0,0⟩,⟨258048,0x7ffffffffffc0000000,0x1c0038007000e001c0038007000e001c0038007000e001c00380070,0x7f8fff1ffe3c0000000,0x1c0038007000e001c0038007000e001c00387f8fff1ffe3c0380070,0,0,0⟩,⟨16515072,0x3ffffffffffffffffff8000000000000000000,0x2000400080010002000400080010002000400080010002000400080,0x3fbfff7ffefffdfffbf8000000000000000000,0x200040008001000203fbfff7ffefffdfffbf8080010002000400080,0,0,0⟩,⟨1056964608,0x3ffffffffffffffc0000000000000000000000000000000000000,0xc00180030006000c00180030006000c00180030006000c001800300,0x3e7ffcfff9fff3fc0000000000000000000000000000000000000,0xc03e7ffcfff9fff3fc180030006000c00180030006000c001800300,1,0,1⟩,⟨67645734912,0x1fffc0000000000000000000000000000000000000000000000000000,0x1f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00,0xffc0000000000000000000000000000000000000000000000000000,0xfffe007c00f801f003e007c00f801f003e007c00f801f003e007c00,0,0,0⟩,⟨1090785344,0x1fffc000000000000003fff80000001fffc0000000,0x10042008401080210042008401080210042008401080210042008401,0x1eff8000000000000003dff00000001eff80000000,0x100420084010803eff8200840108021007dff04010803eff82008401,0,0,0⟩,⟨2181570688,0xfffe000000000000001fffc0000000fffe00000000000,0x20084010802100420084010802100420084010802100420084010802,0xeffa000000000000001dff40000000effa00000000000,0x20084010802effa200840108021005dff44010802effa20084010802,0,0,0⟩,⟨4363141376,0x1fffc0000000000000000000000fffe00000000000000000000000000,0x45008a01140228045008a01140228045008a01140228045008a0114,0x1fbac0000000000000000000000fdd600000000000000000000000000,0x1fbac08a01140228045008a0114fdd6045008a01140228045008a0114,0,0,0⟩,⟨8726282752,0x7fff000000000007fff000000000000000000000000007fff,0x40808101020204040808101020204040808101020204040808101020,0x6fdf000000000006fdf000000000000000000000000006fdf,0x40808106fdf204040808106fdf204040808101020204040808106fdf,0,0,0⟩,⟨17452565504,0x0,0x8b2116422c845908b2116422c845908b2116422c845908b2116422c8,0x0,0x8b2116422c845908b2116422c845908b2116422c845908b2116422c8,0,0,0⟩,⟨34905131008,0x3fff800000000003fff8000000000000007fff00000003fff8000,0x100020004000800100020004000800100020004000800100020004000,0x1fff800000000001fff8000000000000003fff00000001fff8000,0x10001fffc00080010001fffc000800100020003fff80010001fffc000,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 68719476672 5028854272 63690622400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_94 : checkNode 68719476672 5028854272 63690622400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 10 [(67662512064,10)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 10) = true := by decide +kernel
lemma sub_94 : SubRefute 68719476672 10 :=
  prove_submat chk_94 (ball_cons sub_76 (ball_nil)) ok_94
def inpw_95 : List W := [⟨47,0x3ffffff,0x7003801c00e007003801c00e007003801c00e007003801c00e007,0x3ff1ff8,0x7003801c00e007003801c00e007003801c00e007003801fff1ff8,0,0,0⟩,⟨3008,0xffffffc000000,0x3801c00e007003801c00e007003801c00e007003801c00e0070038,0xfe3ff1c000000,0x3801c00e007003801c00e007003801c00e0070038fe3ff1c070038,0,0,0⟩,⟨192512,0x7fffffffff0000000000000,0xc006003001800c006003001800c006003001800c006003001800c0,0x7cffe7ff3f0000000000000,0xc006003001800c006003001800c00607cffe7ff3f06003001800c0,0,0,0⟩,⟨12320768,0xffffffffffffffff80000000000000000000000,0x0,0xffffffffffffffff80000000000000000000000,0xffffffffffffffff80000000000000000000000,0,0,0⟩,⟨788529152,0xfffffffffffff000000000000000000000000000000000000000,0x1000800400200100080040020010008004002001000800400200100,0xf7ffbffdffeff000000000000000000000000000000000000000,0x100f7ffbffdffeff080040020010008004002001000800400200100,0,0,0⟩,⟨50465865728,0x1fff0000000000000000000000000000000000000000000000000000,0x1e00f007803c01e00f007803c01e00f007803c01e00f007803c01e00,0x1ff0000000000000000000000000000000000000000000000000000,0x1fff007803c01e00f007803c01e00f007803c01e00f007803c01e00,0,0,0⟩,⟨1090785345,0x1fff0000000000000fff8000001fff0000000001fff,0x2081040820410208104082041020810408204102081040820410208,0x1df70000000000000efb8000001df70000000001df7,0x2081040820411df71040820410208efb8820411df71040820411df7,1,0,1⟩,⟨2181570690,0x3ffe0000000000001fff0000003ffe0000000003ffe000,0x4102081040820410208104082041020810408204102081040820410,0x37de0000000000001bef00000037de00000000037de000,0x41020810437de4102081040821bef20810437de41020810437de410,0,0,0⟩,⟨4363141380,0x1fff00000000000000000003ffe00000000000000000000000000000,0x1610b085842c21610b085842c21610b085842c21610b085842c2161,0x1e9e00000000000000000003d3c00000000000000000000000000000,0x1e9e0b085842c21610b08587d3c1610b085842c21610b085842c2161,0,0,0⟩,⟨8726282760,0x7ffc0000000007ffc00000000000000000000007ffc000000,0x8824412209104882441220910488244122091048824412209104882,0x5df40000000005df400000000000000000000005df4000000,0x8824415df51048824415df510488244122091048824415df5104882,0,0,0⟩,⟨34905131040,0xfff8000000000fff80000000000007ffc000000fff8000000000,0x10048024012009004802401200900480240120090048024012009004,0x7fd80000000007fd80000000000003fec0000007fd8000000000,0x10047fdc0120090047fdc0120090048023fee0090047fdc012009004,0,0,0⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 51266911215 5028854275 46238056940 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 31 10)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_95 : checkNode 51266911215 5028854275 46238056940 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 31 10 [(50176125870,11)] inpw_95 = true := by decide +kernel
lemma ok_95 : (rs_95).all (fn_95 10) = true := by decide +kernel
lemma sub_95 : SubRefute 51266911215 10 :=
  prove_submat chk_95 (ball_cons sub_90 (ball_nil)) ok_95
def inpw_96 : List W := [⟨61,0x1ffff,0xf00078003c001e000f00078003c001e000f00078003c001e000f,0x1fff0,0xf00078003c001e000f00078003c001e000f00078003c001ffff0,0,0,0⟩,⟨3904,0x7fffffffe0000,0x700038001c000e000700038001c000e000700038001c000e00070,0x7fe3fff1e0000,0x700038001c000e000700038001c000e0007000387fe3fff1e0070,0,0,0⟩,⟨249856,0x1ffffffff8000000000000,0x38001c000e000700038001c000e000700038001c000e0007000380,0x1fc7ffe3f8000000000000,0x38001c000e000700038001c000e000701fc7ffe3f80e0007000380,0,0,0⟩,⟨15990784,0x1ffffffffffffffffe000000000000000000000,0x400020001000080004000200010000800040002000100008000400,0x1fbfffdfffeffff7fe000000000000000000000,0x4000200010000801fbfffdfffeffff7fe040002000100008000400,0,0,0⟩,⟨1023410176,0xffffffffffffe00000000000000000000000000000000000000,0x18000c0006000300018000c0006000300018000c000600030001800,0xf3fff9fffcffe00000000000000000000000000000000000000,0x1800f3fff9fffcffe18000c0006000300018000c000600030001800,64,0,64⟩,⟨65498251264,0x1ffff000000000000000000000000000000000000000000000000000,0x1e000f00078003c001e000f00078003c001e000f00078003c001e000,0x1fff000000000000000000000000000000000000000000000000000,0x1ffff00078003c001e000f00078003c001e000f00078003c001e000,0,0,0⟩,⟨1090785345,0x3fffe0000000000003fffe0000ffff800000001ffff,0x2010100808040402020101008080404020201010080804040202010,0x3bfde0000000000003bfde0000eff7800000001dfef,0x2010100808043bfde2010100808043bfde2010eff7880404021dfef,0,0,0⟩,⟨4363141380,0x1ffff0000000000000000000007fffc0000000000000000000000000,0x8a1045082284114208a1045082284114208a1045082284114208a1,0x1f75e0000000000000000000007dd780000000000000000000000000,0x1f75e045082284114208a10450fdd78114208a1045082284114208a1,0,0,0⟩,⟨8726282760,0x7fffc00000000ffff8000000000000000000003fffe0000,0x4102208110408820441022081104088204410220811040882044102,0x6fbf400000000df7e80000000000000000000037dfa0000,0x410220816fbf482044102df7e904088204410220811040b7dfa4102,0,0,0⟩,⟨17452565520,0x0,0x96444b22259112c8896444b22259112c8896444b22259112c889644,0x0,0x96444b22259112c8896444b22259112c8896444b22259112c889644,1,0,1⟩,⟨34905131040,0xffff800000001ffff0000000000001ffff00007fffc00000000,0x10008800440022001100088004400220011000880044002200110008,0x7ffb800000000fff70000000000000fff700003ffdc00000000,0x100087ffbc00220010fff78004400220010fff780043ffde00110008,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 66537906045 4994767361 61543138684 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_96 : checkNode 66537906045 4994767361 61543138684 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11 [(49085340525,11),(65514495869,11)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 11) = true := by decide +kernel
lemma sub_96 : SubRefute 66537906045 11 :=
  prove_submat chk_96 (ball_cons sub_89 (ball_cons sub_80 (ball_nil))) ok_96
def inpw_97 : List W := [⟨62,0x1ffff,0xf00078003c001e000f00078003c001e000f00078003c001e000f,0x1fff0,0xf00078003c001e000f00078003c001e000f00078003c001ffff0,0,0,0⟩,⟨3968,0x7fffffffe0000,0x700038001c000e000700038001c000e000700038001c000e00070,0x7fe3fff1e0000,0x700038001c000e000700038001c000e0007000387fe3fff1e0070,0,0,0⟩,⟨253952,0x1ffffffff8000000000000,0x38001c000e000700038001c000e000700038001c000e0007000380,0x1fc7ffe3f8000000000000,0x38001c000e000700038001c000e000701fc7ffe3f80e0007000380,0,0,0⟩,⟨16252928,0x1ffffffffffffffffe000000000000000000000,0x400020001000080004000200010000800040002000100008000400,0x1fbfffdfffeffff7fe000000000000000000000,0x4000200010000801fbfffdfffeffff7fe040002000100008000400,0,0,0⟩,⟨1040187392,0xffffffffffffe00000000000000000000000000000000000000,0x18000c0006000300018000c0006000300018000c000600030001800,0xf3fff9fffcffe00000000000000000000000000000000000000,0x1800f3fff9fffcffe18000c0006000300018000c000600030001800,64,0,64⟩,⟨66571993088,0x1ffff000000000000000000000000000000000000000000000000000,0x1e000f00078003c001e000f00078003c001e000f00078003c001e000,0x1fff000000000000000000000000000000000000000000000000000,0x1ffff00078003c001e000f00078003c001e000f00078003c001e000,0,0,0⟩,⟨2181570690,0x3fffe0000000000003fffe0000ffff800000001ffff,0x2010100808040402020101008080404020201010080804040202010,0x3bfde0000000000003bfde0000eff7800000001dfef,0x2010100808043bfde2010100808043bfde2010eff7880404021dfef,0,0,0⟩,⟨4363141380,0x1ffff0000000000000000000007fffc0000000000000000000000000,0x8a1045082284114208a1045082284114208a1045082284114208a1,0x1f75e0000000000000000000007dd780000000000000000000000000,0x1f75e045082284114208a10450fdd78114208a1045082284114208a1,0,0,0⟩,⟨8726282760,0x7fffc00000000ffff8000000000000000000003fffe0000,0x4102208110408820441022081104088204410220811040882044102,0x6fbf400000000df7e80000000000000000000037dfa0000,0x410220816fbf482044102df7e904088204410220811040b7dfa4102,0,0,0⟩,⟨17452565520,0x0,0x96444b22259112c8896444b22259112c8896444b22259112c889644,0x0,0x96444b22259112c8896444b22259112c8896444b22259112c889644,1,0,1⟩,⟨34905131040,0xffff800000001ffff0000000000001ffff00007fffc00000000,0x10008800440022001100088004400220011000880044002200110008,0x7ffb800000000fff70000000000000fff700003ffdc00000000,0x100087ffbc00220010fff78004400220010fff780043ffde00110008,0,0,0⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 67628691390 5011810818 62616880572 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_97 : checkNode 67628691390 5011810818 62616880572 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11 [(50176125870,11),(66588503998,11)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 11) = true := by decide +kernel
lemma sub_97 : SubRefute 67628691390 11 :=
  prove_submat chk_97 (ball_cons sub_90 (ball_cons sub_81 (ball_nil))) ok_97
def inpw_98 : List W := [⟨63,0x3fffffffff,0xf0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f,0x3fff87fff0,0xf0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003ffff87fff0,0x40000000,0,0x40000000⟩,⟨4032,0xfffffffffc000000000,0xf0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0,0xffe1fffc3c000000000,0xf0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0ffe1fffc3c0078000f0,0x1000000000,0,0x1000000000⟩,⟨258048,0x1ffffffffffffff0000000000000000000,0x70000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c00038000700,0x1fe3fffc7fff8ff0000000000000000000,0x70000e0001c0003800070000e0001c0003800070000e01fe3fffc7fff8ff00e0001c00038000700,0x41000000000000,0,0x41000000000000⟩,⟨16515072,0xfffffffffffffffffffffffe000000000000000000000000000000000,0x8000100002000040000800010000200004000080001000020000400008000100002000040000800,0xfeffffdffffbffff7fffeffe000000000000000000000000000000000,0x8000100002000040000800feffffdffffbffff7fffeffe020000400008000100002000040000800,0x40000000000,0,0x40000000000⟩,⟨1056964608,0xfffffffffffffffffff000000000000000000000000000000000000000000000000000000000,0x3000060000c000180003000060000c000180003000060000c000180003000060000c000180003000,0xf9ffff3fffe7fffcfff000000000000000000000000000000000000000000000000000000000,0x3000f9ffff3fffe7fffcfff060000c000180003000060000c000180003000060000c000180003000,4096,0,4096⟩,⟨67645734912,0x7ffff0000000000000000000000000000000000000000000000000000000000000000000000000000,0x7c000f8001f0003e0007c000f8001f0003e0007c000f8001f0003e0007c000f8001f0003e0007c000,0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000,0x3ffff8001f0003e0007c000f8001f0003e0007c000f8001f0003e0007c000f8001f0003e0007c000,0x1000000,0,0x1000000⟩,⟨1090785345,0x7ffff0000000000000000000ffffe0000000007ffff000000000000007ffff,0x40100802010040200804010080201004020080401008020100402008040100802010040200804010,0x7bfef0000000000000000000f7fde0000000007bfef000000000000007bfef,0x4010080201004020087bfef0802010040200804010f7fde1004020087bfef080201004020087bfef,1,0,1⟩,⟨2181570690,0x3ffff80000000000000000007ffff0000000003ffff800000000000003ffff80000,0x80201004020080401008020100402008040100802010040200804010080201004020080401008020,0x3bfef800000000000000000077fdf0000000003bfef800000000000003bfef80000,0x80201004020083bfef880201004020080401077fdf1004020083bfef880201004020083bfef88020,64,0,64⟩,⟨4363141380,0x7ffff00000000000000000000000000003ffff8000000000000000000000000000000000000000000,0x1141022820450408a081141022820450408a081141022820450408a081141022820450408a081141,0x7eebe00000000000000000000000000003f75f0000000000000000000000000000000000000000000,0x7eebe022820450408a0811410228204507f75f01141022820450408a081141022820450408a081141,0x40000000000,0,0x40000000000⟩,⟨8726282760,0x1ffffc00000000000001ffffc000000000000000000000000000000001ffffc000000000,0x102022040440808810110202204044080881011020220404408088101102022040440808810110202,0x1bf7f400000000000001bf7f4000000000000000000000000000000001bf7f4000000000,0x1020220405bf7f481011020220405bf7f4810110202204044080881011020220405bf7f4810110202,0x1000000000000,0,0x1000000000000⟩,⟨17452565520,0x0,0x22c84459088b211164222c84459088b211164222c84459088b211164222c84459088b211164222c84,0x0,0x22c84459088b211164222c84459088b211164222c84459088b211164222c84459088b211164222c84,0x40000,0,0x40000⟩,⟨34905131040,0xffffe00000000000000ffffe0000000000000000001ffffc000000000ffffe00000000000000,0x400088001100022000440008800110002200044000880011000220004400088001100022000440008,0x7ffee000000000000007ffee0000000000000000000fffdc0000000007ffee00000000000000,0x400087ffef000220004400087ffef0002200044000880010fffde0004400087ffef00022000440008,0x40000000000000,0,0x40000000000000⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5028854275 63690622460 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a1861860820 12)).map (fun l => ⟨0, Nat.sub 0x8a28a1861860820 (sumC l), l⟩)
lemma chk_98 : checkNode 68719476735 5028854275 63690622460 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a28a1861860820 12 [(67628691390,12),(66537906045,12),(67662512127,12),(51266911215,11),(1073741823,11),(68719476672,11),(68719472703,11),(64340868859,10),(59992968695,10),(33814218719,10)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_98 (ball_cons sub_97 (ball_cons sub_96 (ball_cons sub_92 (ball_cons sub_95 (ball_cons sub_91 (ball_cons sub_94 (ball_cons sub_93 (ball_cons sub_82 (ball_cons sub_85 (ball_cons sub_84 (ball_nil))))))))))) ok_98

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (5028854275 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

end CircP
end PEqualNP.Outside.V_meta_124877__k13_aux

namespace PEqualNP.Outside.V_meta_124877__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.and, [1, 12]⟩,
      ⟨GateOp.or, [5, 13]⟩,
      ⟨GateOp.or, [10, 14]⟩,
      ⟨GateOp.or, [3, 12]⟩,
      ⟨GateOp.and, [2, 9]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [14, 16]⟩,
      ⟨GateOp.and, [18, 19]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [15, 21]⟩,
      ⟨GateOp.not, [22]⟩,
      ⟨GateOp.or, [20, 23]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma maxNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124877__k13.Wit

open PEqualNP.Outside.V_meta_124877__k13.Wit in
theorem PEqualNP.Outside.V_meta_124877__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5028854275 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5028854275 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, maxNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124877__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
