import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124941__k13_aux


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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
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
def TARGET_FULL : ℕ := 16945144207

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
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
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
lemma hGOAL_eq : enc (allCells.map (fun p => (16945144207 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨21,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1344,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨352321536,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16777281,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨67109124,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨268436496,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 352322901 268435717 83887184 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 352322901 268435717 83887184 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5) = true := by decide +kernel
lemma sub_0 : SubRefute 352322901 5 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨21,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨86016,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨352321536,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16781313,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨67125252,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨268501008,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 352407573 268451845 83955728 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 352407573 268451845 83955728 0xfffff 0 0 5 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 5) = true := by decide +kernel
lemma sub_1 : SubRefute 352407573 5 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨28,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1792,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨469762048,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨67109124,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨134218248,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨268436496,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 469763868 268435724 201328144 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 469763868 268435724 201328144 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5) = true := by decide +kernel
lemma sub_2 : SubRefute 469763868 5 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨28,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨114688,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨469762048,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨67125252,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨134250504,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨268501008,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 469876764 268451852 201424912 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 469876764 268451852 201424912 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 469876764 5 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨37,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2368,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨620756992,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16777281,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨67109124,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨536872992,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 620759397 536871173 83888224 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 620759397 536871173 83888224 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 620759397 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨37,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨151552,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨620756992,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨16781313,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨67125252,0xff0,0x88888,0x770,0x88778,0,0,0⟩,⟨537002016,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 620908581 537018373 83890208 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 620908581 537018373 83890208 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5) = true := by decide +kernel
lemma sub_5 : SubRefute 620908581 5 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨44,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2816,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨738197504,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨67109124,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨134218248,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨536872992,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 738200364 536871180 201329184 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 738200364 536871180 201329184 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 738200364 5 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨44,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨180224,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨738197504,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨67125252,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨134250504,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩,⟨537002016,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 738377772 537018380 201359392 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 738377772 537018380 201359392 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 738377772 5 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨49,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨200704,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨822083584,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨16781313,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨268501008,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨537002016,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 822284337 805437441 16846896 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 822284337 805437441 16846896 0xfffff 0 0 5 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 5) = true := by decide +kernel
lemma sub_8 : SubRefute 822284337 5 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := [⟨52,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨212992,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨872415232,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨67125252,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨268501008,0xf000,0x55555,0xa000,0x5a555,0,0,0⟩,⟨537002016,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 872628276 805453828 67174448 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 872628276 805453828 67174448 0xfffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 872628276 5 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨3328,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨212992,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨872415232,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨67125504,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨268502016,0xf000,0x55555,0xa000,0x5a555,0,0,0⟩,⟨537004032,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 872631552 805454080 67177472 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 872631552 805454080 67177472 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 872631552 5 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := [⟨56,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨229376,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨939524096,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨134250504,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨268501008,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨537002016,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 939753528 805437448 134316080 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 939753528 805437448 134316080 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5) = true := by decide +kernel
lemma sub_11 : SubRefute 939753528 5 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := [⟨1344,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨352321536,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨22548578304,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1090519104,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨4362076416,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩,⟨17448305664,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 22900901184 5637144832 17263756352 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 22900901184 5637144832 17263756352 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 22900901184 5 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨86016,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨352321536,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨22548578304,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1090523136,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨4362092544,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩,⟨17448370176,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 22900985856 5637160960 17263824896 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 22900985856 5637160960 17263824896 0xfffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 22900985856 5 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨1792,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨469762048,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨30064771072,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨4362076416,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨8724152832,0xf8000,0x4a529,0xb0000,0xb2529,0,0,0⟩,⟨17448305664,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 30534534912 13153337600 17381197312 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 30534534912 13153337600 17381197312 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 30534534912 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨114688,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨469762048,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨30064771072,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨4362092544,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨8724185088,0xf8000,0x4a529,0xb0000,0xb2529,0,0,0⟩,⟨17448370176,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 30534647808 13153353728 17381294080 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 30534647808 13153353728 17381294080 0xfffff 0 0 5 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 30534647808 5 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨2368,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨620756992,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨39728447488,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1090519104,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨4362076416,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩,⟨34896611328,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 40349206848 5905580288 34443626560 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 40349206848 5905580288 34443626560 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 40349206848 5 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨151552,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨620756992,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨39728447488,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1090523136,0xf000,0x33333,0xc000,0x3c333,0,0,0⟩,⟨4362092544,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩,⟨34896740352,0xff0,0x88888,0x770,0x88778,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 40349356032 5905727488 34443628544 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 40349356032 5905727488 34443628544 0xfffff 0 0 5 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5) = true := by decide +kernel
lemma sub_17 : SubRefute 40349356032 5 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := [⟨2816,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨738197504,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨47244640256,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨4362076416,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨8724152832,0xf8000,0x4a529,0xb0000,0xb2529,0,0,0⟩,⟨34896611328,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 47982840576 13421773056 34561067520 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 47982840576 13421773056 34561067520 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5) = true := by decide +kernel
lemma sub_18 : SubRefute 47982840576 5 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨180224,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨738197504,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨47244640256,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨4362092544,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8724185088,0xf0000,0x55555,0xa0000,0xa5555,0,0,0⟩,⟨34896740352,0xff0,0x88888,0x770,0x88778,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 47983017984 13421920256 34561097728 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 47983017984 13421920256 34561097728 0xfffff 0 0 5 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5) = true := by decide +kernel
lemma sub_19 : SubRefute 47983017984 5 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨200704,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨822083584,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨52613349376,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1090523136,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨17448370176,0x3e0,0x5294a,0x2a0,0x52aaa,0,0,0⟩,⟨34896740352,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 53435633664 1879179264 51556454400 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 53435633664 1879179264 51556454400 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 53435633664 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨212992,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨872415232,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨55834574848,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨4362092544,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨17448370176,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨34896740352,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 56707203072 5100421120 51606781952 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 56707203072 5100421120 51606781952 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 56707203072 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨229376,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨939524096,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨60129542144,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨8724185088,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨17448370176,0x3e0,0x5294a,0x2a0,0x52aaa,0,0,0⟩,⟨34896740352,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 61069295616 9395372032 51673923584 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 61069295616 9395372032 51673923584 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5) = true := by decide +kernel
lemma sub_22 : SubRefute 61069295616 5 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨23,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨1472,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨385875968,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨16777281,0x1f,0x294a5294a,0x15,0x294a52955,0,0,0⟩,⟨33554562,0x3e0f83e0,0x0,0x3e0f83e0,0x3e0f83e0,1,0,1⟩,⟨67109124,0x1f07c00,0x421084210,0xf03c00,0x420f83e10,0,0,0⟩,⟨268436496,0x7c0000000,0x14a5294a5,0x680000000,0x68a5294a5,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 385877463 301990279 83887184 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 385877463 301990279 83887184 0x7ffffffff 32 32 6 [(352322901,6)] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 6) = true := by decide +kernel
lemma sub_23 : SubRefute 385877463 6 :=
  prove_submat chk_23 (ball_cons sub_0 (ball_nil)) ok_23
def inpw_24 : List W := [⟨23,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨94208,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨385875968,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨16781313,0x1f,0x294a5294a,0x15,0x294a52955,0,0,0⟩,⟨33562626,0x3e0f83e0,0x0,0x3e0f83e0,0x3e0f83e0,1,0,1⟩,⟨67125252,0x1f07c00,0x421084210,0xf03c00,0x420f83e10,0,0,0⟩,⟨268501008,0x7c0000000,0x14a5294a5,0x680000000,0x68a5294a5,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 385970199 302014471 83955728 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 385970199 302014471 83955728 0x7ffffffff 32 32 6 [(352407573,6)] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 6) = true := by decide +kernel
lemma sub_24 : SubRefute 385970199 6 :=
  prove_submat chk_24 (ball_cons sub_1 (ball_nil)) ok_24
def inpw_25 : List W := [⟨30,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨1920,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨503316480,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨33554562,0x3e0f801f,0x0,0x3e0f801f,0x3e0f801f,1,0,1⟩,⟨67109124,0x1f003e0,0x210842108,0x17002e0,0x2117422e8,0,0,0⟩,⟨134218248,0x7c00,0x4a5294a52,0x3400,0x4a5293652,0,0,0⟩,⟨268436496,0x7c0000000,0x14a5294a5,0x680000000,0x68a5294a5,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 503318430 301990286 201328144 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 503318430 301990286 201328144 0x7ffffffff 32 32 6 [(469763868,6)] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 6) = true := by decide +kernel
lemma sub_25 : SubRefute 503318430 6 :=
  prove_submat chk_25 (ball_cons sub_2 (ball_nil)) ok_25
def inpw_26 : List W := [⟨30,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨122880,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨503316480,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨33562626,0x3e0f801f,0x0,0x3e0f801f,0x3e0f801f,1,0,1⟩,⟨67125252,0x1f003e0,0x210842108,0x17002e0,0x2117422e8,0,0,0⟩,⟨134250504,0x7c00,0x4a5294a52,0x3400,0x4a5293652,0,0,0⟩,⟨268501008,0x7c0000000,0x14a5294a5,0x680000000,0x68a5294a5,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 503439390 302014478 201424912 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 503439390 302014478 201424912 0x7ffffffff 32 32 6 [(469876764,6)] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 6) = true := by decide +kernel
lemma sub_26 : SubRefute 503439390 6 :=
  prove_submat chk_26 (ball_cons sub_3 (ball_nil)) ok_26
def inpw_27 : List W := [⟨37,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨2368,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨151552,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,1,0,1⟩,⟨620756992,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨16781377,0x3f,0x69a69a69a,0x25,0x69a69a6a5,0,0,0⟩,⟨67125508,0xffffc0,0x820820820,0x7df7c0,0x8207df7e0,0,0,0⟩,⟨537004064,0xfff000000,0x145145145,0xeba000000,0xeba145145,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 620910949 537018629 83892320 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 620910949 537018629 83892320 0xfffffffff 32 32 6 [(620759397,6)] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 6) = true := by decide +kernel
lemma sub_27 : SubRefute 620910949 6 :=
  prove_submat chk_27 (ball_cons sub_4 (ball_nil)) ok_27
def inpw_28 : List W := [⟨37,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨151552,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨9699328,0x0,0x1c3870e1c,0x0,0x1c3870e1c,1,0,1⟩,⟨620756992,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨17043457,0x7f,0x264c99326,0x59,0x264c99359,0,0,0⟩,⟨68173828,0x1fff80,0x489122448,0xddb80,0x4890ddbc8,0,0,0⟩,⟨545390624,0x7ffe00000,0x112244891,0x6edc00000,0x6edc44891,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 630607909 537018373 93589536 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 630607909 537018373 93589536 0x7ffffffff 32 32 6 [(620908581,6)] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 6) = true := by decide +kernel
lemma sub_28 : SubRefute 630607909 6 :=
  prove_submat chk_28 (ball_cons sub_5 (ball_nil)) ok_28
def inpw_29 : List W := [⟨44,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨2816,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨180224,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,1,0,1⟩,⟨738197504,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨67125508,0xfff03f,0x410410410,0xbef02f,0x410bef42f,0,0,0⟩,⟨134251016,0xfc0,0xaaaaaaaaa,0x540,0xaaaaaa56a,0,0,0⟩,⟨537004064,0xfff000000,0x145145145,0xeba000000,0xeba145145,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 738380588 537018636 201361952 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 738380588 537018636 201361952 0xfffffffff 32 32 6 [(738200364,6)] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 6) = true := by decide +kernel
lemma sub_29 : SubRefute 738380588 6 :=
  prove_submat chk_29 (ball_cons sub_6 (ball_nil)) ok_29
def inpw_30 : List W := [⟨44,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨180224,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨11534336,0x0,0x1c3870e1c,0x0,0x1c3870e1c,1,0,1⟩,⟨738197504,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨68173828,0x1fc07f,0x244891224,0x16c05b,0x24496d25b,0,0,0⟩,⟨136347656,0x3f80,0x4a952a54a,0x1a80,0x4a9529aca,0,0,0⟩,⟨545390624,0x7ffe00000,0x112244891,0x6edc00000,0x6edc44891,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 749912108 537018380 212893728 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 749912108 537018380 212893728 0x7ffffffff 32 32 6 [(738377772,6)] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 6) = true := by decide +kernel
lemma sub_30 : SubRefute 749912108 6 :=
  prove_submat chk_30 (ball_cons sub_7 (ball_nil)) ok_30
def inpw_31 : List W := [⟨51,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨208896,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨855638016,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨16781313,0x1f,0x5294a5294,0xb,0x5294a528b,0,0,0⟩,⟨33562626,0x1f07fe0,0x0,0x1f07fe0,0x1f07fe0,1,0,1⟩,⟨268501008,0x3e000000,0x25294a529,0x2c000000,0x26c94a529,0,0,0⟩,⟨537002016,0x7c00f8000,0x84210842,0x7400e8000,0x7442e8842,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 855846963 839000067 16846896 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 855846963 839000067 16846896 0x7ffffffff 32 32 6 [(822284337,6)] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 6) = true := by decide +kernel
lemma sub_31 : SubRefute 855846963 6 :=
  prove_submat chk_31 (ball_cons sub_8 (ball_nil)) ok_31
def inpw_32 : List W := [⟨3328,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨212992,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨13631488,0x0,0x3870e1c38,0x0,0x3870e1c38,1,0,1⟩,⟨872415232,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨68174080,0x3fff,0x489122448,0x1bb7,0x489121bb7,0,0,0⟩,⟨272696320,0xfe00000,0x152a54a95,0xd400000,0x15d454a95,0,0,0⟩,⟨545392640,0x7f01fc000,0x224489122,0x5d0174000,0x5d4575122,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 886263040 805454080 80808960 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 886263040 805454080 80808960 0x7ffffffff 32 32 6 [(872631552,6)] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 6) = true := by decide +kernel
lemma sub_32 : SubRefute 886263040 6 :=
  prove_submat chk_32 (ball_cons sub_10 (ball_nil)) ok_32
def inpw_33 : List W := [⟨53,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨217088,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨889192448,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨16781313,0x3f,0x514514514,0x2b,0x51451452b,262144,0,262144⟩,⟨67125252,0x3ffc0,0x820820820,0x1f7c0,0x82081f7e0,4096,0,4096⟩,⟨268501008,0x3f000000,0x249249249,0x36000000,0x276249249,64,0,64⟩,⟨537002016,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,1,0,1⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 889409589 805453829 83955760 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 889409589 805453829 83955760 0xfffffffff 8521760 8788065 7 [(352407573,6),(620908581,6),(822284337,6),(872628276,6)] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 7) = true := by decide +kernel
lemma sub_33 : SubRefute 889409589 7 :=
  prove_submat chk_33 (ball_cons sub_1 (ball_cons sub_5 (ball_cons sub_8 (ball_cons sub_9 (ball_nil))))) ok_33
def inpw_34 : List W := [⟨3392,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨217088,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨889192448,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨16781376,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨67125504,0x3fff,0x408102040,0x1fbf,0x408101fbf,0,0,0⟩,⟨268502016,0xfe00000,0x122448912,0xda00000,0x12da48912,0,0,0⟩,⟨537004032,0x7f01fc000,0x40810204,0x7b01ec000,0x7b09ec204,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 889412928 805454080 83958848 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 889412928 805454080 83958848 0x7ffffffff 32 32 6 [(872631552,6)] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 6) = true := by decide +kernel
lemma sub_34 : SubRefute 889412928 6 :=
  prove_submat chk_34 (ball_cons sub_10 (ball_nil)) ok_34
def inpw_35 : List W := [⟨3456,0xff,0x33333333,0xcc,0x333333cc,0,0,0⟩,⟨221184,0xfff00,0x44444444,0xbbb00,0x444bbb44,0,0,0⟩,⟨905969664,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨33562752,0xf00f0f,0x0,0xf00f0f,0xf00f0f,1,0,1⟩,⟨67125504,0xf0f0,0x88888888,0x7070,0x88887878,0,0,0⟩,⟨268502016,0xf000000,0x55555555,0xa000000,0x5a555555,0,0,0⟩,⟨537004032,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 906194304 839016832 67177472 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 906194304 839016832 67177472 0xffffffff 32 32 6 [(872631552,6)] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 6) = true := by decide +kernel
lemma sub_35 : SubRefute 906194304 6 :=
  prove_submat chk_35 (ball_cons sub_10 (ball_nil)) ok_35
def inpw_36 : List W := [⟨58,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨237568,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨973078528,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨33562626,0x1f07c1f,0x0,0x1f07c1f,0x1f07c1f,1,0,1⟩,⟨134250504,0x3e0,0x5294a5294,0x160,0x5294a5174,0,0,0⟩,⟨268501008,0x3e000000,0x25294a529,0x2c000000,0x26c94a529,0,0,0⟩,⟨537002016,0x7c00f8000,0x84210842,0x7400e8000,0x7442e8842,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 973316154 839000074 134316080 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 973316154 839000074 134316080 0x7ffffffff 32 32 6 [(939753528,6)] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 6) = true := by decide +kernel
lemma sub_36 : SubRefute 973316154 6 :=
  prove_submat chk_36 (ball_cons sub_11 (ball_nil)) ok_36
def inpw_37 : List W := [⟨60,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨245760,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨1006632960,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨67125252,0x3f03f,0x410410410,0x2f02f,0x41042f42f,262144,0,262144⟩,⟨134250504,0xfc0,0x924924924,0x6c0,0x9249246e4,4096,0,4096⟩,⟨268501008,0x3f000000,0x249249249,0x36000000,0x276249249,64,0,64⟩,⟨537002016,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,1,0,1⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 1006878780 805453836 201424944 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 1006878780 805453836 201424944 0xfffffffff 8521760 8788065 7 [(469876764,6),(738377772,6),(872628276,6),(939753528,6)] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 7) = true := by decide +kernel
lemma sub_37 : SubRefute 1006878780 7 :=
  prove_submat chk_37 (ball_cons sub_3 (ball_cons sub_7 (ball_cons sub_9 (ball_cons sub_11 (ball_nil))))) ok_37
def inpw_38 : List W := [⟨1472,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨385875968,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨24696061952,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨1090519104,0x1f00000,0x14a5294a5,0x1a00000,0x14ba294a5,0,0,0⟩,⟨2181038208,0x3e007c1f,0x0,0x3e007c1f,0x3e007c1f,1,0,1⟩,⟨4362076416,0x7c00003e0,0x210842108,0x5c00002e0,0x5d08422e8,0,0,0⟩,⟨17448305664,0xf8000,0x4a5294a52,0x68000,0x4a526ca52,0,0,0⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 25081939392 7818183040 17263756352 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 25081939392 7818183040 17263756352 0x7ffffffff 32 32 6 [(22900901184,6)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 6) = true := by decide +kernel
lemma sub_38 : SubRefute 25081939392 6 :=
  prove_submat chk_38 (ball_cons sub_12 (ball_nil)) ok_38
def inpw_39 : List W := [⟨94208,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨385875968,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨24696061952,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨1090523136,0x1f00000,0x14a5294a5,0x1a00000,0x14ba294a5,0,0,0⟩,⟨2181046272,0x3e007c1f,0x0,0x3e007c1f,0x3e007c1f,1,0,1⟩,⟨4362092544,0x7c00003e0,0x210842108,0x5c00002e0,0x5d08422e8,0,0,0⟩,⟨17448370176,0xf8000,0x4a5294a52,0x68000,0x4a526ca52,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 25082032128 7818207232 17263824896 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 25082032128 7818207232 17263824896 0x7ffffffff 32 32 6 [(22900985856,6)] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 6) = true := by decide +kernel
lemma sub_39 : SubRefute 25082032128 6 :=
  prove_submat chk_39 (ball_cons sub_13 (ball_nil)) ok_39
def inpw_40 : List W := [⟨1920,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨503316480,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨32212254720,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨2181038208,0x1f07c1f,0x0,0x1f07c1f,0x1f07c1f,1,0,1⟩,⟨4362076416,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨8724152832,0x7c0000000,0x25294a529,0x580000000,0x59294a529,0,0,0⟩,⟨17448305664,0xf8000,0x4a5294a52,0x68000,0x4a526ca52,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 32715573120 15334375808 17381197312 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 32715573120 15334375808 17381197312 0x7ffffffff 32 32 6 [(30534534912,6)] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 6) = true := by decide +kernel
lemma sub_40 : SubRefute 32715573120 6 :=
  prove_submat chk_40 (ball_cons sub_14 (ball_nil)) ok_40
def inpw_41 : List W := [⟨122880,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨503316480,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨32212254720,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨2181046272,0x1f07c1f,0x0,0x1f07c1f,0x1f07c1f,1,0,1⟩,⟨4362092544,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨8724185088,0x7c0000000,0x25294a529,0x580000000,0x59294a529,0,0,0⟩,⟨17448370176,0xf8000,0x4a5294a52,0x68000,0x4a526ca52,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 32715694080 15334400000 17381294080 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 32715694080 15334400000 17381294080 0x7ffffffff 32 32 6 [(30534647808,6)] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 6) = true := by decide +kernel
lemma sub_41 : SubRefute 32715694080 6 :=
  prove_submat chk_41 (ball_cons sub_15 (ball_nil)) ok_41
def inpw_42 : List W := [⟨2368,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨151552,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,1,0,1⟩,⟨620756992,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨39728447488,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨1090523200,0x3f000000,0x34d34d34d,0x32000000,0x37234d34d,0,0,0⟩,⟨4362092800,0xfc0000fff,0x410410410,0xbc0000bef,0xbd0410bef,0,0,0⟩,⟨34896742400,0xfff000,0x8a28a28a2,0x75d000,0x8a275d8a2,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 40349358400 5905727744 34443630656 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 40349358400 5905727744 34443630656 0xfffffffff 32 32 6 [(40349206848,6)] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 6) = true := by decide +kernel
lemma sub_42 : SubRefute 40349358400 6 :=
  prove_submat chk_42 (ball_cons sub_16 (ball_nil)) ok_42
def inpw_43 : List W := [⟨151552,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨9699328,0x0,0xe1c3870e,0x0,0xe1c3870e,1,0,1⟩,⟨620756992,0x1fc000,0x3060c1830,0x13c000,0x30613d830,0,0,0⟩,⟨39728447488,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨1090785280,0xfe00000,0x13264c993,0xd800000,0x13d84c993,0,0,0⟩,⟨4363141120,0x7f000007f,0x244891224,0x5b000005b,0x5b489125b,0,0,0⟩,⟨34905128960,0x1fff80,0x489122448,0xddb80,0x4890ddbc8,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 40359055360 5905727488 34453327872 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 40359055360 5905727488 34453327872 0x7ffffffff 32 32 6 [(40349356032,6)] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 6) = true := by decide +kernel
lemma sub_43 : SubRefute 40359055360 6 :=
  prove_submat chk_43 (ball_cons sub_17 (ball_nil)) ok_43
def inpw_44 : List W := [⟨2816,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨180224,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,1,0,1⟩,⟨738197504,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨47244640256,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨4362092800,0x3f000fff,0x208208208,0x37000df7,0x237208df7,0,0,0⟩,⟨8724185600,0xfc0000000,0x555555555,0xa80000000,0xa95555555,0,0,0⟩,⟨34896742400,0xfff000,0x8a28a28a2,0x75d000,0x8a275d8a2,0,0,0⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 47983020800 13421920512 34561100288 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 47983020800 13421920512 34561100288 0xfffffffff 32 32 6 [(47982840576,6)] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 6) = true := by decide +kernel
lemma sub_44 : SubRefute 47983020800 6 :=
  prove_submat chk_44 (ball_cons sub_18 (ball_nil)) ok_44
def inpw_45 : List W := [⟨180224,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨11534336,0x0,0xe1c3870e,0x0,0xe1c3870e,1,0,1⟩,⟨738197504,0x1fc000,0x3060c1830,0x13c000,0x30613d830,0,0,0⟩,⟨47244640256,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨4363141120,0xfe0007f,0x122448912,0xda0006d,0x12da4896d,0,0,0⟩,⟨8726282240,0x7f0000000,0x254a952a5,0x5a0000000,0x5a4a952a5,0,0,0⟩,⟨34905128960,0x1fff80,0x489122448,0xddb80,0x4890ddbc8,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 47994552320 13421920256 34572632064 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 47994552320 13421920256 34572632064 0x7ffffffff 32 32 6 [(47983017984,6)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 6) = true := by decide +kernel
lemma sub_45 : SubRefute 47994552320 6 :=
  prove_submat chk_45 (ball_cons sub_19 (ball_nil)) ok_45
def inpw_46 : List W := [⟨208896,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨855638016,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨54760833024,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨1090523136,0x3e000000,0x14a5294a5,0x34000000,0x1745294a5,0,0,0⟩,⟨2181046272,0x7c0007c1f,0x0,0x7c0007c1f,0x7c0007c1f,1,0,1⟩,⟨17448370176,0xf8000,0x294a5294a,0xa8000,0x294aaa94a,0,0,0⟩,⟨34896740352,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 55616679936 4060225536 51556454400 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 55616679936 4060225536 51556454400 0x7ffffffff 32 32 6 [(53435633664,6)] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 55616679936 6 :=
  prove_submat chk_46 (ball_cons sub_20 (ball_nil)) ok_46
def inpw_47 : List W := [⟨217088,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨889192448,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨56908316672,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1090523136,0x3f000000,0x145145145,0x3a000000,0x17a145145,262144,0,262144⟩,⟨4362092544,0xfc000003f,0x208208208,0xdc0000037,0xdc8208237,4096,0,4096⟩,⟨17448370176,0x3f000,0x492492492,0x2d000,0x4924ad492,64,0,64⟩,⟨34896740352,0xfc0fc0,0x820820820,0x7c07c0,0x8207e07e0,1,0,1⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 57797726208 6174162944 51623563264 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 57797726208 6174162944 51623563264 0xfffffffff 8521760 8788065 7 [(22900985856,6),(40349356032,6),(53435633664,6),(56707203072,6)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 7) = true := by decide +kernel
lemma sub_47 : SubRefute 57797726208 7 :=
  prove_submat chk_47 (ball_cons sub_13 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_21 (ball_nil))))) ok_47
def inpw_48 : List W := [⟨245760,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨1006632960,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨64424509440,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨4362092544,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,262144,0,262144⟩,⟨8724185088,0xfc0000000,0x249249249,0xd80000000,0xd89249249,4096,0,4096⟩,⟨17448370176,0x3f000,0x492492492,0x2d000,0x4924ad492,64,0,64⟩,⟨34896740352,0xfc0fc0,0x820820820,0x7c07c0,0x8207e07e0,1,0,1⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 65431388160 13690355712 51741032448 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 65431388160 13690355712 51741032448 0xfffffffff 8521760 8788065 7 [(30534647808,6),(47983017984,6),(56707203072,6),(61069295616,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 7) = true := by decide +kernel
lemma sub_48 : SubRefute 65431388160 7 :=
  prove_submat chk_48 (ball_cons sub_15 (ball_cons sub_19 (ball_cons sub_21 (ball_cons sub_22 (ball_nil))))) ok_48
def inpw_49 : List W := [⟨37,0x3ffff,0x201008040201,0x3fdfe,0x20100807fdfe,0,0,0⟩,⟨2368,0x7fc0000,0xc06030180c06,0x7e40000,0xc06037e40c06,0,0,0⟩,⟨151552,0x1ffff8000000,0x1008040201008,0x1f7fb8000000,0x11f7fb8201008,0,0,0⟩,⟨9699328,0x0,0xe070381c0e070,0x0,0xe070381c0e070,1,0,1⟩,⟨620756992,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,0,0,0⟩,⟨17043521,0x1ff,0x1349a4d269349a,0x165,0x1349a4d2693565,0,0,0⟩,⟨68174084,0xffffffe00,0x24120904824120,0x6fb7dbe00,0x241206fb7dbf20,0,0,0⟩,⟨545392672,0x3ffff000000000,0x8a45229148a45,0x375ba000000000,0x375ba229148a45,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 630610277 537018629 93591648 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 630610277 537018629 93591648 0x3fffffffffffff 32 32 7 [(620910949,7)] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 7) = true := by decide +kernel
lemma sub_49 : SubRefute 630610277 7 :=
  prove_submat chk_49 (ball_cons sub_27 (ball_nil)) ok_49
def inpw_50 : List W := [⟨44,0x3ffff,0x201008040201,0x3fdfe,0x20100807fdfe,0,0,0⟩,⟨2816,0x7fc0000,0xc06030180c06,0x7e40000,0xc06037e40c06,0,0,0⟩,⟨180224,0x1ffff8000000,0x1008040201008,0x1f7fb8000000,0x11f7fb8201008,0,0,0⟩,⟨11534336,0x0,0xe070381c0e070,0x0,0xe070381c0e070,1,0,1⟩,⟨738197504,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,0,0,0⟩,⟨68174084,0xffffc01ff,0x12090482412090,0xb7dbc016f,0x12090b7dbd216f,0,0,0⟩,⟨136348168,0x3fe00,0x2552a954aa552a,0x1aa00,0x2552a954a9ab2a,0,0,0⟩,⟨545392672,0x3ffff000000000,0x8a45229148a45,0x375ba000000000,0x375ba229148a45,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 749914924 537018636 212896288 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 749914924 537018636 212896288 0x3fffffffffffff 32 32 7 [(738380588,7)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 7) = true := by decide +kernel
lemma sub_50 : SubRefute 749914924 7 :=
  prove_submat chk_50 (ball_cons sub_29 (ball_nil)) ok_50
def inpw_51 : List W := [⟨55,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨3520,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨922746880,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨16777281,0x7f,0x48912244891224,0x5b,0x4891224489125b,0,0,0⟩,⟨33554562,0x3f80fe03f80,0x0,0x3f80fe03f80,0x3f80fe03f80,0,0,0⟩,⟨67109124,0x7f01fc000,0x81020408102040,0x3f00fc000,0x810203f80fe040,0,0,0⟩,⟨268436496,0x1fc0000000000,0x12244891224489,0x1d80000000000,0x13d84891224489,0,0,0⟩,⟨536872992,0xfe000000000000,0x24489122448912,0xda000000000000,0xda489122448912,1,0,1⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 922750455 838861191 83889264 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 922750455 838861191 83889264 0xffffffffffffff 32 32 7 [(385877463,7)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 7) = true := by decide +kernel
lemma sub_51 : SubRefute 922750455 7 :=
  prove_submat chk_51 (ball_cons sub_23 (ball_nil)) ok_51
def inpw_52 : List W := [⟨55,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨225280,0xffffc0000,0xc30c30c30c30c,0xcf3cc0000,0xc30ccf3ccc30c,0,0,0⟩,⟨922746880,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩,⟨16781313,0x3f,0x14514514514514,0x2b,0x1451451451452b,0,0,0⟩,⟨33562626,0x3f000fc0fc0,0x0,0x3f000fc0fc0,0x3f000fc0fc0,1,0,1⟩,⟨67125252,0x3f03f000,0x20820820820820,0x1f01f000,0x2082081f81f820,0,0,0⟩,⟨268501008,0xfc0000000000,0x9249249249249,0xd80000000000,0x9d89249249249,0,0,0⟩,⟨537002016,0x3f000fc0000000,0x2082082082082,0x3d000f40000000,0x3d082f42082082,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 922972215 839016455 83955760 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 922972215 839016455 83955760 0x3fffffffffffff 32 32 8 [(889409589,8)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 8) = true := by decide +kernel
lemma sub_52 : SubRefute 922972215 8 :=
  prove_submat chk_52 (ball_cons sub_33 (ball_nil)) ok_52
def inpw_53 : List W := [⟨3520,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨225280,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨922746880,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨16781376,0x0,0x52a54a952a54a9,0x0,0x52a54a952a54a9,0,0,0⟩,⟨33562752,0x3f8001fc07f,0x0,0x3f8001fc07f,0x3f8001fc07f,1,0,1⟩,⟨67125504,0xfe03f80,0x81020408102040,0x7e01f80,0x81020407f01fc0,0,0,0⟩,⟨268502016,0x1fc0000000000,0x24489122448912,0x1b40000000000,0x25b49122448912,0,0,0⟩,⟨537004032,0xfe0007f0000000,0x8102040810204,0xf60007b0000000,0xf61027b0810204,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 922975680 839016832 83958848 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 922975680 839016832 83958848 0xffffffffffffff 32 32 7 [(889412928,7)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 7) = true := by decide +kernel
lemma sub_53 : SubRefute 922975680 7 :=
  prove_submat chk_53 (ball_cons sub_34 (ball_nil)) ok_53
def inpw_54 : List W := [⟨59,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨241664,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨989855744,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨16781313,0x7f,0x48912244891224,0x5b,0x4891224489125b,0,0,0⟩,⟨33562626,0x3f80fe03f80,0x0,0x3f80fe03f80,0x3f80fe03f80,0,0,0⟩,⟨134250504,0x1fc000,0x91224489122448,0xdc000,0x912244890de448,1,0,1⟩,⟨268501008,0x1fc0000000000,0x22448912244891,0x1b80000000000,0x23b88912244891,0,0,0⟩,⟨537002016,0xfe0007f0000000,0x4081020408102,0xfa0007d0000000,0xfa0817d0408102,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 990097467 839000075 151097392 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 990097467 839000075 151097392 0xffffffffffffff 32 32 7 [(855846963,7)] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 7) = true := by decide +kernel
lemma sub_54 : SubRefute 990097467 7 :=
  prove_submat chk_54 (ball_cons sub_31 (ball_nil)) ok_54
def inpw_55 : List W := [⟨62,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨3968,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨1040187392,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨33554562,0x3f80fe0007f,0x0,0x3f80fe0007f,0x3f80fe0007f,0,0,0⟩,⟨67109124,0x7f0003f80,0x40810204081020,0x5f0002f80,0x408105f4082fa0,0,0,0⟩,⟨134218248,0x1fc000,0x89122448912244,0xec000,0x891224488ee244,0,0,0⟩,⟨268436496,0x1fc0000000000,0x12244891224489,0x1d80000000000,0x13d84891224489,0,0,0⟩,⟨536872992,0xfe000000000000,0x24489122448912,0xda000000000000,0xda489122448912,1,0,1⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 1040191422 838861198 201330224 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 1040191422 838861198 201330224 0xffffffffffffff 32 32 7 [(503318430,7)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 7) = true := by decide +kernel
lemma sub_55 : SubRefute 1040191422 7 :=
  prove_submat chk_55 (ball_cons sub_25 (ball_nil)) ok_55
def inpw_56 : List W := [⟨62,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨253952,0xffffc0000,0xc30c30c30c30c,0xcf3cc0000,0xc30ccf3ccc30c,0,0,0⟩,⟨1040187392,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩,⟨33562626,0x3f000fc003f,0x0,0x3f000fc003f,0x3f000fc003f,1,0,1⟩,⟨67125252,0x3f000fc0,0x10410410410410,0x2f000bc0,0x1041042f410bd0,0,0,0⟩,⟨134250504,0x3f000,0x24924924924924,0x1b000,0x2492492491b924,0,0,0⟩,⟨268501008,0xfc0000000000,0x9249249249249,0xd80000000000,0x9d89249249249,0,0,0⟩,⟨537002016,0x3f000fc0000000,0x2082082082082,0x3d000f40000000,0x3d082f42082082,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 1040441406 839016462 201424944 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 1040441406 839016462 201424944 0x3fffffffffffff 32 32 8 [(1006878780,8)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 8) = true := by decide +kernel
lemma sub_56 : SubRefute 1040441406 8 :=
  prove_submat chk_56 (ball_cons sub_37 (ball_nil)) ok_56
def inpw_57 : List W := [⟨3968,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨253952,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨1040187392,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨33562752,0x3f8001fc07f,0x0,0x3f8001fc07f,0x3f8001fc07f,0,0,0⟩,⟨67125504,0xfe03f80,0x40810204081020,0xbe02f80,0x4081020be82fa0,0,0,0⟩,⟨134251008,0x0,0x93264c993264c9,0x0,0x93264c993264c9,1,0,1⟩,⟨268502016,0x1fc0000000000,0x24489122448912,0x1b40000000000,0x25b49122448912,0,0,0⟩,⟨537004032,0xfe0007f0000000,0x8102040810204,0xf60007b0000000,0xf61027b0810204,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 1040445312 839016832 201428480 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 1040445312 839016832 201428480 0xffffffffffffff 32 32 7 [(906194304,7)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 7) = true := by decide +kernel
lemma sub_57 : SubRefute 1040445312 7 :=
  prove_submat chk_57 (ball_cons sub_35 (ball_nil)) ok_57
def inpw_58 : List W := [⟨2368,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨151552,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨9699328,0x0,0x70381c0e07038,0x0,0x70381c0e07038,1,0,1⟩,⟨620756992,0xff8000000,0x180c06030180c0,0x9f8000000,0x180c09fb0180c0,0,0,0⟩,⟨39728447488,0x3ffff000000000,0x20100804020100,0x1feff000000000,0x1feff804020100,0,0,0⟩,⟨1090785344,0x1ff000000000,0x9a4d269349a4d,0x1b2000000000,0x9bb2269349a4d,0,0,0⟩,⟨4363141376,0x3fe0000003ffff,0x12090482412090,0x2de0000002df6f,0x2de9048242df6f,0,0,0⟩,⟨34905131008,0xffffc0000,0x245229148a4522,0x6eb740000,0x245226eb764522,0,0,0⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 40359057728 5905727744 34453329984 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 40359057728 5905727744 34453329984 0x3fffffffffffff 32 32 7 [(40349358400,7)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 7) = true := by decide +kernel
lemma sub_58 : SubRefute 40359057728 7 :=
  prove_submat chk_58 (ball_cons sub_42 (ball_nil)) ok_58
def inpw_59 : List W := [⟨2816,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨180224,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨11534336,0x0,0x70381c0e07038,0x0,0x70381c0e07038,1,0,1⟩,⟨738197504,0xff8000000,0x180c06030180c0,0x9f8000000,0x180c09fb0180c0,0,0,0⟩,⟨47244640256,0x3ffff000000000,0x20100804020100,0x1feff000000000,0x1feff804020100,0,0,0⟩,⟨4363141376,0x1ff00003ffff,0x9048241209048,0x1b7000036fb7,0x91b7241236fb7,0,0,0⟩,⟨8726282752,0x3fe00000000000,0x12a954aa552a95,0x2d400000000000,0x2d4954aa552a95,0,0,0⟩,⟨34905131008,0xffffc0000,0x245229148a4522,0x6eb740000,0x245226eb764522,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 47994555136 13421920512 34572634624 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 47994555136 13421920512 34572634624 0x3fffffffffffff 32 32 7 [(47983020800,7)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 7) = true := by decide +kernel
lemma sub_59 : SubRefute 47994555136 7 :=
  prove_submat chk_59 (ball_cons sub_44 (ball_nil)) ok_59
def inpw_60 : List W := [⟨3520,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨922746880,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨59055800320,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨1090519104,0x3f800000000,0x12244891224489,0x3b000000000,0x1227b091224489,0,0,0⟩,⟨2181038208,0x1fc00001fc07f,0x0,0x1fc00001fc07f,0x1fc00001fc07f,0,0,0⟩,⟨4362076416,0xfe000000003f80,0x20408102040810,0xde000000003780,0xde408102043790,0,0,0⟩,⟨17448305664,0xfe00000,0x44891224489122,0xba00000,0x4489122ba89122,0,0,0⟩,⟨34896611328,0x7f0000000,0x89122448912244,0x3b0000000,0x891223b8912244,1,0,1⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 59978550720 8355053952 51623496768 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 59978550720 8355053952 51623496768 0xffffffffffffff 32 32 7 [(25081939392,7)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 7) = true := by decide +kernel
lemma sub_60 : SubRefute 59978550720 7 :=
  prove_submat chk_60 (ball_cons sub_38 (ball_nil)) ok_60
def inpw_61 : List W := [⟨225280,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨922746880,0xffffc0000,0xc30c30c30c30c,0xcf3cc0000,0xc30ccf3ccc30c,0,0,0⟩,⟨59055800320,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩,⟨1090523136,0x3f000000000,0x5145145145145,0x3a000000000,0x517a145145145,0,0,0⟩,⟨2181046272,0xfc0000fc003f,0x0,0xfc0000fc003f,0xfc0000fc003f,1,0,1⟩,⟨4362092544,0x3f000000000fc0,0x8208208208208,0x37000000000dc0,0x37208208208dc8,0,0,0⟩,⟨17448370176,0x3f000000,0x12492492492492,0x2d000000,0x124924ad492492,0,0,0⟩,⟨34896740352,0xfc003f000,0x20820820820820,0x7c001f000,0x208207e081f820,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 59978772480 8355209216 51623563264 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 59978772480 8355209216 51623563264 0x3fffffffffffff 32 32 8 [(57797726208,8)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 8) = true := by decide +kernel
lemma sub_61 : SubRefute 59978772480 8 :=
  prove_submat chk_61 (ball_cons sub_47 (ball_nil)) ok_61
def inpw_62 : List W := [⟨241664,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨989855744,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨63350767616,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨1090523136,0x3f800000000,0x12244891224489,0x3b000000000,0x1227b091224489,0,0,0⟩,⟨2181046272,0x1fc00001fc07f,0x0,0x1fc00001fc07f,0x1fc00001fc07f,0,0,0⟩,⟨8724185088,0xfe000000000000,0x24489122448912,0xda000000000000,0xda489122448912,1,0,1⟩,⟨17448370176,0xfe00000,0x48912244891224,0xb600000,0x4891224b691224,0,0,0⟩,⟨34896740352,0x7f0003f80,0x81020408102040,0x3f0001f80,0x810203f8101fc0,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 64340865024 12650160128 51690704896 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 64340865024 12650160128 51690704896 0xffffffffffffff 32 32 7 [(55616679936,7)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 7) = true := by decide +kernel
lemma sub_62 : SubRefute 64340865024 7 :=
  prove_submat chk_62 (ball_cons sub_46 (ball_nil)) ok_62
def inpw_63 : List W := [⟨3968,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨1040187392,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨66571993088,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨2181038208,0x3f8001fc07f,0x0,0x3f8001fc07f,0x3f8001fc07f,0,0,0⟩,⟨4362076416,0x1fc0000003f80,0x10204081020408,0x1dc0000003b80,0x11dc4081023b88,0,0,0⟩,⟨8724152832,0xfe000000000000,0x22448912244891,0xdc000000000000,0xdc448912244891,0,0,0⟩,⟨17448305664,0xfe00000,0x44891224489122,0xba00000,0x4489122ba89122,0,0,0⟩,⟨34896611328,0x7f0000000,0x89122448912244,0x3b0000000,0x891223b8912244,1,0,1⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 67612184448 15871246720 51740937728 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 67612184448 15871246720 51740937728 0xffffffffffffff 32 32 7 [(32715573120,7)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 7) = true := by decide +kernel
lemma sub_63 : SubRefute 67612184448 7 :=
  prove_submat chk_63 (ball_cons sub_40 (ball_nil)) ok_63
def inpw_64 : List W := [⟨253952,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨1040187392,0xffffc0000,0xc30c30c30c30c,0xcf3cc0000,0xc30ccf3ccc30c,0,0,0⟩,⟨66571993088,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩,⟨2181046272,0x3f000fc003f,0x0,0x3f000fc003f,0x3f000fc003f,1,0,1⟩,⟨4362092544,0xfc0000000fc0,0x4104104104104,0xec0000000ec0,0x4ec4104104ec4,0,0,0⟩,⟨8724185088,0x3f000000000000,0x9249249249249,0x36000000000000,0x36249249249249,0,0,0⟩,⟨17448370176,0x3f000000,0x12492492492492,0x2d000000,0x124924ad492492,0,0,0⟩,⟨34896740352,0xfc003f000,0x20820820820820,0x7c001f000,0x208207e081f820,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 67612434432 15871401984 51741032448 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 67612434432 15871401984 51741032448 0x3fffffffffffff 32 32 8 [(65431388160,8)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 8) = true := by decide +kernel
lemma sub_64 : SubRefute 67612434432 8 :=
  prove_submat chk_64 (ball_cons sub_48 (ball_nil)) ok_64
def inpw_65 : List W := [⟨23,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨1472,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨6029312,0x0,0x1e0f0783c1e0f078,0x0,0x1e0f0783c1e0f078,1,0,1⟩,⟨385875968,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17039425,0x1ff,0x229148a45229148a,0x175,0x229148a452291575,0,0,0⟩,⟨34078850,0x3fe00ff803fe00,0x402010080402010,0x3de00f7803de00,0x43de10f7843de10,0,0,0⟩,⟨68157700,0x1ff007fc0000,0x4824120904824120,0xdf0037c0000,0x48240df9037e4120,0,0,0⟩,⟨272630800,0x7fc0000000000000,0x1148a45229148a45,0x6e80000000000000,0x6e88a45229148a45,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 391906775 301990279 89916496 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 391906775 301990279 89916496 0x7fffffffffffffff 32 32 7 [(385877463,7)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 7) = true := by decide +kernel
lemma sub_65 : SubRefute 391906775 7 :=
  prove_submat chk_65 (ball_cons sub_23 (ball_nil)) ok_65
def inpw_66 : List W := [⟨23,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨94208,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨6029312,0x0,0x1e0f0783c1e0f078,0x0,0x1e0f0783c1e0f078,1,0,1⟩,⟨385875968,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17043457,0x1ff,0x229148a45229148a,0x175,0x229148a452291575,0,0,0⟩,⟨34086914,0x3fe00ff803fe00,0x402010080402010,0x3de00f7803de00,0x43de10f7843de10,0,0,0⟩,⟨68173828,0x1ff007fc0000,0x4824120904824120,0xdf0037c0000,0x48240df9037e4120,0,0,0⟩,⟨272695312,0x7fc0000000000000,0x1148a45229148a45,0x6e80000000000000,0x6e88a45229148a45,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 391999511 302014471 89985040 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 391999511 302014471 89985040 0x7fffffffffffffff 32 32 7 [(385970199,7)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 7) = true := by decide +kernel
lemma sub_66 : SubRefute 391999511 7 :=
  prove_submat chk_66 (ball_cons sub_24 (ball_nil)) ok_66
def inpw_67 : List W := [⟨30,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨1920,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨7864320,0x0,0x1e0f0783c1e0f078,0x0,0x1e0f0783c1e0f078,1,0,1⟩,⟨503316480,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34078850,0x3fe00ff80001ff,0x201008040201008,0x3ee00fb80001f7,0x23ee08fb82011f7,0,0,0⟩,⟨68157700,0x1ff00003fe00,0x2412090482412090,0x16f00002de00,0x241216f48242de90,0,0,0⟩,⟨136315400,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,0,0,0⟩,⟨272630800,0x7fc0000000000000,0x1148a45229148a45,0x6e80000000000000,0x6e88a45229148a45,0,0,0⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 511182750 301990286 209192464 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 511182750 301990286 209192464 0x7fffffffffffffff 32 32 7 [(503318430,7)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 7) = true := by decide +kernel
lemma sub_67 : SubRefute 511182750 7 :=
  prove_submat chk_67 (ball_cons sub_25 (ball_nil)) ok_67
def inpw_68 : List W := [⟨30,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨122880,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨7864320,0x0,0x1e0f0783c1e0f078,0x0,0x1e0f0783c1e0f078,1,0,1⟩,⟨503316480,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34086914,0x3fe00ff80001ff,0x201008040201008,0x3ee00fb80001f7,0x23ee08fb82011f7,0,0,0⟩,⟨68173828,0x1ff00003fe00,0x2412090482412090,0x16f00002de00,0x241216f48242de90,0,0,0⟩,⟨136347656,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,0,0,0⟩,⟨272695312,0x7fc0000000000000,0x1148a45229148a45,0x6e80000000000000,0x6e88a45229148a45,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 511303710 302014478 209289232 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 511303710 302014478 209289232 0x7fffffffffffffff 32 32 7 [(503439390,7)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 7) = true := by decide +kernel
lemma sub_68 : SubRefute 511303710 7 :=
  prove_submat chk_68 (ball_cons sub_26 (ball_nil)) ok_68
def inpw_69 : List W := [⟨39,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨159744,0xffffff000000,0x202020202020202,0xfdfdfd000000,0x202fdfdfd020202,0,0,0⟩,⟨10223616,0x0,0x3c3c3c3c3c3c3c3c,0x0,0x3c3c3c3c3c3c3c3c,0,0,0⟩,⟨654311424,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨17043457,0xff,0x4646464646464646,0xb9,0x46464646464646b9,0,0,0⟩,⟨34086914,0xff0000ff00ff00,0x808080808080808,0xf70000f700f700,0x8f70808f708f708,1,0,1⟩,⟨68173828,0xff00ff0000,0x9090909090909090,0x6f006f0000,0x9090906f906f9090,0,0,0⟩,⟨545390624,0xff00ff0000000000,0x2121212121212121,0xde00de0000000000,0xde21de2121212121,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 664694823 570580999 94113824 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 664694823 570580999 94113824 0xffffffffffffffff 32 32 7 [(630607909,7)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 7) = true := by decide +kernel
lemma sub_69 : SubRefute 664694823 7 :=
  prove_submat chk_69 (ball_cons sub_28 (ball_nil)) ok_69
def inpw_70 : List W := [⟨46,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨188416,0xffffff000000,0x202020202020202,0xfdfdfd000000,0x202fdfdfd020202,0,0,0⟩,⟨12058624,0x0,0x3c3c3c3c3c3c3c3c,0x0,0x3c3c3c3c3c3c3c3c,0,0,0⟩,⟨771751936,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨34086914,0xff0000ff0000ff,0x404040404040404,0xfb0000fb0000fb,0x4fb0404fb0404fb,1,0,1⟩,⟨68173828,0xff0000ff00,0x4848484848484848,0xb70000b700,0x484848b74848b748,0,0,0⟩,⟨136347656,0xff0000,0x9292929292929292,0x6d0000,0x92929292926d9292,0,0,0⟩,⟨545390624,0xff00ff0000000000,0x2121212121212121,0xde00de0000000000,0xde21de2121212121,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 783999022 570581006 213418016 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 783999022 570581006 213418016 0xffffffffffffffff 32 32 7 [(749912108,7)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 7) = true := by decide +kernel
lemma sub_70 : SubRefute 783999022 7 :=
  prove_submat chk_70 (ball_cons sub_30 (ball_nil)) ok_70
def inpw_71 : List W := [⟨51,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨208896,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨13369344,0x0,0x3c1e0f0783c1e0f0,0x0,0x3c1e0f0783c1e0f0,1,0,1⟩,⟨855638016,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨17043457,0x1ff,0x45229148a4522914,0xeb,0x45229148a45228eb,0,0,0⟩,⟨34086914,0x1ff007fffe00,0x804020100804020,0x1df0077fbe00,0x8041df1077fbe20,0,0,0⟩,⟨272695312,0x3fe00000000000,0x1249249249249249,0x36c00000000000,0x1276c49249249249,0,0,0⟩,⟨545390624,0x7fc0000ff8000000,0x2090482412090482,0x5f40000be8000000,0x5f50482bea090482,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 869216307 839000067 30216240 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 869216307 839000067 30216240 0x7fffffffffffffff 32 32 7 [(855846963,7)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 7) = true := by decide +kernel
lemma sub_71 : SubRefute 869216307 7 :=
  prove_submat chk_71 (ball_cons sub_31 (ball_nil)) ok_71
def inpw_72 : List W := [⟨53,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨3392,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,1,0,1⟩,⟨217088,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨889192448,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨16781377,0x1ff,0x29148a45229148a4,0x15b,0x29148a452291495b,0,0,0⟩,⟨67125508,0xffffffe00,0x4020100804020100,0x7fbfdfe00,0x40201007fbfdff00,0,0,0⟩,⟨268502032,0x3fe00000000000,0x1249249249249249,0x36c00000000000,0x1276c49249249249,0,0,0⟩,⟨537004064,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 889412981 805454085 83958896 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 889412981 805454085 83958896 0x7fffffffffffffff 32 32 8 [(889409589,8)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 8) = true := by decide +kernel
lemma sub_72 : SubRefute 889412981 8 :=
  prove_submat chk_72 (ball_cons sub_33 (ball_nil)) ok_72
def inpw_73 : List W := [⟨3456,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨221184,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,0,0,0⟩,⟨14155776,0x0,0x7878787878787878,0x0,0x7878787878787878,0,0,0⟩,⟨905969664,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨34087040,0xff0000ff00ff,0x808080808080808,0xf70000f700f7,0x808f70808f708f7,1,0,1⟩,⟨68174080,0xff00ff00,0x9090909090909090,0x6f006f00,0x909090906f906f90,0,0,0⟩,⟨272696320,0xff000000000000,0x2525252525252525,0xda000000000000,0x25da252525252525,0,0,0⟩,⟨545392640,0xff0000ff00000000,0x4242424242424242,0xbd0000bd00000000,0xbd4242bd42424242,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 920350080 839016832 81333248 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 920350080 839016832 81333248 0xffffffffffffffff 32 32 7 [(886263040,7)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 7) = true := by decide +kernel
lemma sub_73 : SubRefute 920350080 7 :=
  prove_submat chk_73 (ball_cons sub_32 (ball_nil)) ok_73
def inpw_74 : List W := [⟨58,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨237568,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨15204352,0x0,0x3c1e0f0783c1e0f0,0x0,0x3c1e0f0783c1e0f0,1,0,1⟩,⟨973078528,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨34086914,0x1ff007fc01ff,0x402010080402010,0x1ef007bc01ef,0x4021ef087bc21ef,0,0,0⟩,⟨136347656,0x3fe00,0x4924924924924924,0x1b600,0x492492492491b724,0,0,0⟩,⟨272695312,0x3fe00000000000,0x1249249249249249,0x36c00000000000,0x1276c49249249249,0,0,0⟩,⟨545390624,0x7fc0000ff8000000,0x2090482412090482,0x5f40000be8000000,0x5f50482bea090482,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 988520506 839000074 149520432 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 988520506 839000074 149520432 0x7fffffffffffffff 32 32 7 [(973316154,7)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 7) = true := by decide +kernel
lemma sub_74 : SubRefute 988520506 7 :=
  prove_submat chk_74 (ball_cons sub_36 (ball_nil)) ok_74
def inpw_75 : List W := [⟨60,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨3840,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,1,0,1⟩,⟨245760,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨1006632960,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨67125508,0xffffc01ff,0x2010080402010080,0xbfdfc017f,0x2010080bfdfd017f,0,0,0⟩,⟨134251016,0x3fe00,0x4924924924924924,0x1b600,0x492492492491b724,0,0,0⟩,⟨268502032,0x3fe00000000000,0x1249249249249249,0x36c00000000000,0x1276c49249249249,0,0,0⟩,⟨537004064,0x7fc01ff000000000,0x482412090482412,0x7b401ed000000000,0x7b425ed090482412,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 1006882620 805454092 201428528 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 1006882620 805454092 201428528 0x7fffffffffffffff 32 32 8 [(1006878780,8)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 8) = true := by decide +kernel
lemma sub_75 : SubRefute 1006882620 8 :=
  prove_submat chk_75 (ball_cons sub_37 (ball_nil)) ok_75
def inpw_76 : List W := [⟨1472,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨6029312,0x0,0xf0783c1e0f0783c,0x0,0xf0783c1e0f0783c,1,0,1⟩,⟨385875968,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0,0,0⟩,⟨24696061952,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨1090781248,0x1ff000000000,0x1148a45229148a45,0x1ba000000000,0x1148bba229148a45,0,0,0⟩,⟨2181562496,0x3fe00007fc01ff,0x201008040201008,0x3ee00007dc01f7,0x23ee08047dc11f7,0,0,0⟩,⟨4363124992,0x7fc000000003fe00,0x2412090482412090,0x5bc000000002de00,0x5bd209048242de90,0,0,0⟩,⟨17452499968,0xff8000000,0x48a45229148a4522,0x6e8000000,0x48a45226ec8a4522,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 25087968704 7818183040 17269785664 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 25087968704 7818183040 17269785664 0x7fffffffffffffff 32 32 7 [(25081939392,7)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 7) = true := by decide +kernel
lemma sub_76 : SubRefute 25087968704 7 :=
  prove_submat chk_76 (ball_cons sub_38 (ball_nil)) ok_76
def inpw_77 : List W := [⟨94208,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨6029312,0x0,0xf0783c1e0f0783c,0x0,0xf0783c1e0f0783c,1,0,1⟩,⟨385875968,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0,0,0⟩,⟨24696061952,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨1090785280,0x1ff000000000,0x1148a45229148a45,0x1ba000000000,0x1148bba229148a45,0,0,0⟩,⟨2181570560,0x3fe00007fc01ff,0x201008040201008,0x3ee00007dc01f7,0x23ee08047dc11f7,0,0,0⟩,⟨4363141120,0x7fc000000003fe00,0x2412090482412090,0x5bc000000002de00,0x5bd209048242de90,0,0,0⟩,⟨17452564480,0xff8000000,0x48a45229148a4522,0x6e8000000,0x48a45226ec8a4522,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 25088061440 7818207232 17269854208 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 25088061440 7818207232 17269854208 0x7fffffffffffffff 32 32 7 [(25082032128,7)] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 7) = true := by decide +kernel
lemma sub_77 : SubRefute 25088061440 7 :=
  prove_submat chk_77 (ball_cons sub_39 (ball_nil)) ok_77
def inpw_78 : List W := [⟨1920,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨7864320,0x0,0xf0783c1e0f0783c,0x0,0xf0783c1e0f0783c,1,0,1⟩,⟨503316480,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0,0,0⟩,⟨32212254720,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨2181562496,0x1ff007fc01ff,0x100804020100804,0x1fb007ec01fb,0x1009fb027ec09fb,0,0,0⟩,⟨4363124992,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0,0,0⟩,⟨8726249984,0x7fc0000000000000,0x245229148a452291,0x5b80000000000000,0x5b9229148a452291,0,0,0⟩,⟨17452499968,0xff8000000,0x48a45229148a4522,0x6e8000000,0x48a45226ec8a4522,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 32723437440 15334375808 17389061632 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 32723437440 15334375808 17389061632 0x7fffffffffffffff 32 32 7 [(32715573120,7)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 7) = true := by decide +kernel
lemma sub_78 : SubRefute 32723437440 7 :=
  prove_submat chk_78 (ball_cons sub_40 (ball_nil)) ok_78
def inpw_79 : List W := [⟨122880,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨7864320,0x0,0xf0783c1e0f0783c,0x0,0xf0783c1e0f0783c,1,0,1⟩,⟨503316480,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0,0,0⟩,⟨32212254720,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨2181570560,0x1ff007fc01ff,0x100804020100804,0x1fb007ec01fb,0x1009fb027ec09fb,0,0,0⟩,⟨4363141120,0x3fe0000003fe00,0x1209048241209048,0x36e00000036e00,0x1236e48241236e48,0,0,0⟩,⟨8726282240,0x7fc0000000000000,0x245229148a452291,0x5b80000000000000,0x5b9229148a452291,0,0,0⟩,⟨17452564480,0xff8000000,0x48a45229148a4522,0x6e8000000,0x48a45226ec8a4522,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 32723558400 15334400000 17389158400 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 32723558400 15334400000 17389158400 0x7fffffffffffffff 32 32 7 [(32715694080,7)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 7) = true := by decide +kernel
lemma sub_79 : SubRefute 32723558400 7 :=
  prove_submat chk_79 (ball_cons sub_41 (ball_nil)) ok_79
def inpw_80 : List W := [⟨159744,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨10223616,0x0,0x1e1e1e1e1e1e1e1e,0x0,0x1e1e1e1e1e1e1e1e,0,0,0⟩,⟨654311424,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0,0,0⟩,⟨41875931136,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨1090785280,0xff0000000000,0x2323232323232323,0xdc0000000000,0x2323dc2323232323,0,0,0⟩,⟨2181570560,0xff0000ff0000ff,0x404040404040404,0xfb0000fb0000fb,0x4fb0404fb0404fb,1,0,1⟩,⟨4363141120,0xff0000000000ff00,0x4848484848484848,0xb70000000000b700,0xb74848484848b748,0,0,0⟩,⟨34905128960,0xff00ff0000,0x9090909090909090,0x6f006f0000,0x9090906f906f9090,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 42540625920 8086773760 34453852160 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 42540625920 8086773760 34453852160 0xffffffffffffffff 32 32 7 [(40359055360,7)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 7) = true := by decide +kernel
lemma sub_80 : SubRefute 42540625920 7 :=
  prove_submat chk_80 (ball_cons sub_43 (ball_nil)) ok_80
def inpw_81 : List W := [⟨188416,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨12058624,0x0,0x1e1e1e1e1e1e1e1e,0x0,0x1e1e1e1e1e1e1e1e,0,0,0⟩,⟨771751936,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0,0,0⟩,⟨49392123904,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨2181570560,0xff00ff0000ff,0x202020202020202,0xfd00fd0000fd,0x202fd02fd0202fd,1,0,1⟩,⟨4363141120,0xff00000000ff00,0x2424242424242424,0xdb00000000db00,0x24db24242424db24,0,0,0⟩,⟨8726282240,0xff00000000000000,0x4949494949494949,0xb600000000000000,0xb649494949494949,0,0,0⟩,⟨34905128960,0xff00ff0000,0x9090909090909090,0x6f006f0000,0x9090906f906f9090,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 50176122880 15602966528 34573156352 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 50176122880 15602966528 34573156352 0xffffffffffffffff 32 32 7 [(47994552320,7)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 7) = true := by decide +kernel
lemma sub_81 : SubRefute 50176122880 7 :=
  prove_submat chk_81 (ball_cons sub_45 (ball_nil)) ok_81
def inpw_82 : List W := [⟨3392,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,1,0,1⟩,⟨217088,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨889192448,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨56908316672,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨1090523200,0x3fe00000000000,0xa45229148a45229,0x3ac00000000000,0xa7ac29148a45229,0,0,0⟩,⟨4362092800,0x7fc000000003ffff,0x1008040201008040,0x6fc0000000037fbf,0x6fc8040201037fbf,0,0,0⟩,⟨17448371200,0xff8000000,0x2492492492492492,0xb68000000,0x2492492b6a492492,0,0,0⟩,⟨34896742400,0x1ff007fc0000,0x4120904824120904,0xfb003ec0000,0x41208fb823ee0904,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 57797729600 6174163200 51623566400 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 57797729600 6174163200 51623566400 0x7fffffffffffffff 32 32 8 [(57797726208,8)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 8) = true := by decide +kernel
lemma sub_82 : SubRefute 57797729600 8 :=
  prove_submat chk_82 (ball_cons sub_47 (ball_nil)) ok_82
def inpw_83 : List W := [⟨3840,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,1,0,1⟩,⟨245760,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨1006632960,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨64424509440,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨4362092800,0x3fe0000003ffff,0x804020100804020,0x3be0000003bfdf,0x83be2010083bfdf,0,0,0⟩,⟨8724185600,0x7fc0000000000000,0x1249249249249249,0x6d80000000000000,0x6d89249249249249,0,0,0⟩,⟨17448371200,0xff8000000,0x2492492492492492,0xb68000000,0x2492492b6a492492,0,0,0⟩,⟨34896742400,0x1ff007fc0000,0x4120904824120904,0xfb003ec0000,0x41208fb823ee0904,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 65431392000 13690355968 51741036032 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 65431392000 13690355968 51741036032 0x7fffffffffffffff 32 32 8 [(65431388160,8)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 8) = true := by decide +kernel
lemma sub_83 : SubRefute 65431392000 8 :=
  prove_submat chk_83 (ball_cons sub_48 (ball_nil)) ok_83
def inpw_84 : List W := [⟨37,0xfffff,0x401004010040100401,0xffbfe,0x4010040100401ffbfe,0,0,0⟩,⟨2368,0x3ff00000,0x1806018060180601806,0x3f900000,0x18060180601bf901806,0,0,0⟩,⟨151552,0x3ffffc0000000,0x2008020080200802008,0x3f7fdc0000000,0x2008023f7fdc0802008,0,0,0⟩,⟨9699328,0x0,0x1c0701c0701c0701c070,0x0,0x1c0701c0701c0701c070,0,0,0⟩,⟨620756992,0xffc000000000000,0x60180601806018060180,0x9fc000000000000,0x601809fd806018060180,0,0,0⟩,⟨39728447488,0xfffff000000000000000,0x80200802008020080200,0x7fdff000000000000000,0x7fdff802008020080200,1,0,1⟩,⟨1090785345,0x3ff0000000000003ff,0x2689a2689a2689a2689a,0x365000000000000365,0x26b652689a2689a26b65,0,0,0⟩,⟨4363141380,0xffc0000000fffffffc00,0x48120481204812048120,0xb7c0000000b7edfb7c00,0xb7d2048120b7edfb7d20,0,0,0⟩,⟨34905131040,0xfffff0000000000,0x91645916459164591645,0x6e9ba0000000000,0x916456e9ba9164591645,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 40359057765 5905727749 34453330016 0xffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 40359057765 5905727749 34453330016 0xffffffffffffffffffff 32 32 8 [(630610277,8)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 8) = true := by decide +kernel
lemma sub_84 : SubRefute 40359057765 8 :=
  prove_submat chk_84 (ball_cons sub_49 (ball_nil)) ok_84
def inpw_85 : List W := [⟨44,0xfffff,0x401004010040100401,0xffbfe,0x4010040100401ffbfe,0,0,0⟩,⟨2816,0x3ff00000,0x1806018060180601806,0x3f900000,0x18060180601bf901806,0,0,0⟩,⟨180224,0x3ffffc0000000,0x2008020080200802008,0x3f7fdc0000000,0x2008023f7fdc0802008,0,0,0⟩,⟨11534336,0x0,0x1c0701c0701c0701c070,0x0,0x1c0701c0701c0701c070,0,0,0⟩,⟨738197504,0xffc000000000000,0x60180601806018060180,0x9fc000000000000,0x601809fd806018060180,0,0,0⟩,⟨47244640256,0xfffff000000000000000,0x80200802008020080200,0x7fdff000000000000000,0x7fdff802008020080200,1,0,1⟩,⟨4363141380,0x3ff00000fffff003ff,0x24090240902409024090,0x36f00000dbf6f0036f,0x2436f24090dbf6f2436f,0,0,0⟩,⟨8726282760,0xffc000000000000ffc00,0x4a92a4a92a4a92a4a92a,0xb54000000000000b5400,0xb552a4a92a4a92ab552a,0,0,0⟩,⟨34905131040,0xfffff0000000000,0x91645916459164591645,0x6e9ba0000000000,0x916456e9ba9164591645,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 47994555180 13421920524 34572634656 0xffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 47994555180 13421920524 34572634656 0xffffffffffffffffffff 32 32 8 [(749914924,8)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 8) = true := by decide +kernel
lemma sub_85 : SubRefute 47994555180 8 :=
  prove_submat chk_85 (ball_cons sub_50 (ball_nil)) ok_85
def inpw_86 : List W := [⟨39,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,0,0,0⟩,⟨2496,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,0,0,0⟩,⟨159744,0xfffffffc000000000000,0x200802008020080200802008,0xfdff7fdc000000000000,0x2008fdff7fdc080200802008,0,0,0⟩,⟨10223616,0x0,0x3c0f03c0f03c0f03c0f03c0f0,0x0,0x3c0f03c0f03c0f03c0f03c0f0,0,0,0⟩,⟨654311424,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,0,0,0⟩,⟨17043521,0x3ff,0x4691a4691a4691a4691a4691a,0x2e5,0x4691a4691a4691a4691a46ae5,0,0,0⟩,⟨34087042,0x3ff00000ffc00ffc00ffc00,0x802008020080200802008020,0x3df00000f7c00f7c00f7c00,0x83df08020f7c20f7c20f7c20,1,0,1⟩,⟨68174084,0x3ff003ff003ff00000,0x9024090240902409024090240,0x1bf001bf001bf00000,0x90240901bf901bf901bf90240,0,0,0⟩,⟨545392672,0xffc00ffc00000000000000000,0x2148521485214852148521485,0xde800de800000000000000000,0xde885de885214852148521485,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 664697319 570581383 94115936 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 664697319 570581383 94115936 0xfffffffffffffffffffffffff 32 32 8 [(630610277,8)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 8) = true := by decide +kernel
lemma sub_86 : SubRefute 664697319 8 :=
  prove_submat chk_86 (ball_cons sub_49 (ball_nil)) ok_86
def inpw_87 : List W := [⟨46,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,0,0,0⟩,⟨2944,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,0,0,0⟩,⟨188416,0xfffffffc000000000000,0x200802008020080200802008,0xfdff7fdc000000000000,0x2008fdff7fdc080200802008,0,0,0⟩,⟨12058624,0x0,0x3c0f03c0f03c0f03c0f03c0f0,0x0,0x3c0f03c0f03c0f03c0f03c0f0,0,0,0⟩,⟨771751936,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,0,0,0⟩,⟨34087042,0x3ff00000ffc00ffc00003ff,0x401004010040100401004010,0x3ef00000fbc00fbc00003ef,0x43ef04010fbc10fbc10043ef,1,0,1⟩,⟨68174084,0x3ff003ff00000ffc00,0x4812048120481204812048120,0x2df002df00000b7c00,0x48120482df482df48120b7d20,0,0,0⟩,⟨136348168,0x3ff00000,0x92a4a92a4a92a4a92a4a92a4a,0x1b500000,0x92a4a92a4a92a4a929b592a4a,0,0,0⟩,⟨545392672,0xffc00ffc00000000000000000,0x2148521485214852148521485,0xde800de800000000000000000,0xde885de885214852148521485,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 784001966 570581390 213420576 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 784001966 570581390 213420576 0xfffffffffffffffffffffffff 32 32 8 [(749914924,8)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 8) = true := by decide +kernel
lemma sub_87 : SubRefute 784001966 8 :=
  prove_submat chk_87 (ball_cons sub_50 (ball_nil)) ok_87
def inpw_88 : List W := [⟨55,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0,0,0⟩,⟨3520,0x1ffff8000000,0x70381c0e070381c0e070381c,0x1e3f18000000,0x70381c0e07039e3f1870381c,1,0,1⟩,⟨225280,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,0,0,0⟩,⟨922746880,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,0,0,0⟩,⟨16781377,0x1ff,0x29148a45229148a45229148a4,0x15b,0x29148a45229148a452291495b,0,0,0⟩,⟨33562754,0x1ff00003fe00ff803fe00,0x0,0x1ff00003fe00ff803fe00,0x1ff00003fe00ff803fe00,0,0,0⟩,⟨67125508,0x7fc01ff007fc0000,0x4020100804020100804020100,0x3fc00ff003fc0000,0x4020100803fe00ff803fe0100,0,0,0⟩,⟨268502032,0x3fe00000000000000000000,0x1249249249249249249249249,0x36c00000000000000000000,0x1276c49249249249249249249,0,0,0⟩,⟨537004064,0x7fc0000ff8000000000000000,0x482412090482412090482412,0x7b40000f68000000000000000,0x7b42412f68482412090482412,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 922975735 839016839 83958896 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 922975735 839016839 83958896 0x7ffffffffffffffffffffffff 32 32 9 [(922972215,9)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 9) = true := by decide +kernel
lemma sub_88 : SubRefute 922975735 9 :=
  prove_submat chk_88 (ball_cons sub_52 (ball_nil)) ok_88
def inpw_89 : List W := [⟨55,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨3520,0xffffff000000000,0x1c01c01c01c01c01c01c01c,0xfe3fe3000000000,0x1c01c01cfe3fe301c01c01c,0,0,0⟩,⟨14417920,0x0,0x3e03e03e03e03e03e03e03e0,0x0,0x3e03e03e03e03e03e03e03e0,1,0,1⟩,⟨922746880,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨17039425,0xfff,0x424424424424424424424424,0xbdb,0x424424424424424424424bdb,0,0,0⟩,⟨34078850,0xfff000fff000fff000,0x40040040040040040040040,0xfbf000fbf000fbf000,0x40040fbf040fbf040fbf040,0,0,0⟩,⟨68157700,0xfff000fff000000,0x880880880880880880880880,0x77f00077f000000,0x88088088077f88077f880880,0,0,0⟩,⟨272630800,0xfff000000000000000000,0x109109109109109109109109,0xef6000000000000000000,0x109ef6109109109109109109,0,0,0⟩,⟨545261600,0xfff000000000000000000000,0x212212212212212212212212,0xded000000000000000000000,0xded212212212212212212212,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 937168375 838861191 98307184 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 937168375 838861191 98307184 0xffffffffffffffffffffffff 32 32 8 [(922750455,8)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 8) = true := by decide +kernel
lemma sub_89 : SubRefute 937168375 8 :=
  prove_submat chk_89 (ball_cons sub_51 (ball_nil)) ok_89
def inpw_90 : List W := [⟨55,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨225280,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,0,0,0⟩,⟨14417920,0x0,0x1f03e07c0f81f03e07c0f81f0,0x0,0x1f03e07c0f81f03e07c0f81f0,65,0,65⟩,⟨922746880,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,0,0,0⟩,⟨17043457,0x7ff,0x2144288510a2144288510a214,0x5eb,0x2144288510a2144288510a5eb,0,0,0⟩,⟨34086914,0x1ffc00000ffe003ff800,0x200400801002004008010020,0x1f7c00000fbe003ef800,0x20041f7c10020fbe083ef820,64,0,64⟩,⟨68173828,0x7ff001ffc00000,0x4408811022044088110220440,0x3bf000efc00000,0x440881102203bf880efe20440,0,0,0⟩,⟨272695312,0xffe0000000000000000000,0x891122244488911222444889,0xeec0000000000000000000,0x89eec2244488911222444889,262144,0,262144⟩,⟨545390624,0x7ff000003ff80000000000000,0x1022044088110220440881102,0x6fd0000037e80000000000000,0x6fd20440b7e90220440881102,4096,0,4096⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 937390135 839016455 98373680 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 937390135 839016455 98373680 0x7ffffffffffffffffffffffff 8521760 8788064 9 [(922972215,9),(889409589,8),(391999511,8),(664694823,8)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 9) = true := by decide +kernel
lemma sub_90 : SubRefute 937390135 9 :=
  prove_submat chk_90 (ball_cons sub_52 (ball_cons sub_33 (ball_cons sub_66 (ball_cons sub_69 (ball_nil))))) ok_90
def inpw_91 : List W := [⟨3520,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨225280,0xfffffffff000000,0x18018018018018018018018,0xfe7fe7fe7000000,0x18018018fe7fe7fe7018018,0,0,0⟩,⟨14417920,0x0,0x3e03e03e03e03e03e03e03e0,0x0,0x3e03e03e03e03e03e03e03e0,1,0,1⟩,⟨922746880,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨17043520,0x0,0x429429429429429429429429,0x0,0x429429429429429429429429,0,0,0⟩,⟨34087040,0xfff000000fff000fff,0x40040040040040040040040,0xfbf000000fbf000fbf,0x40040fbf040040fbf040fbf,0,0,0⟩,⟨68174080,0xfff000fff000,0x880880880880880880880880,0x77f00077f000,0x88088088088077f88077f880,0,0,0⟩,⟨272696320,0xfff000000000000000000,0x112112112112112112112112,0xeed000000000000000000,0x112eed112112112112112112,0,0,0⟩,⟨545392640,0xfff000000fff000000000000,0x204204204204204204204204,0xdfb000000dfb000000000000,0xdfb204204dfb204204204204,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 937393600 839016832 98376768 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 937393600 839016832 98376768 0xffffffffffffffffffffffff 32 32 8 [(922975680,8)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 8) = true := by decide +kernel
lemma sub_91 : SubRefute 937393600 8 :=
  prove_submat chk_91 (ball_cons sub_53 (ball_nil)) ok_91
def inpw_92 : List W := [⟨59,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨241664,0xffffff000000000,0x1c01c01c01c01c01c01c01c,0xfe3fe3000000000,0x1c01c01cfe3fe301c01c01c,0,0,0⟩,⟨15466496,0x0,0x3e03e03e03e03e03e03e03e0,0x0,0x3e03e03e03e03e03e03e03e0,1,0,1⟩,⟨989855744,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨17043457,0xfff,0x424424424424424424424424,0xbdb,0x424424424424424424424bdb,0,0,0⟩,⟨34086914,0xfff000fff000fff000,0x40040040040040040040040,0xfbf000fbf000fbf000,0x40040fbf040fbf040fbf040,0,0,0⟩,⟨136347656,0xfff000000,0x888888888888888888888888,0x777000000,0x888888888888888777888888,0,0,0⟩,⟨272695312,0xfff000000000000000000,0x111111111111111111111111,0xeee000000000000000000,0x111eee111111111111111111,0,0,0⟩,⟨545390624,0xfff000000fff000000000000,0x202202202202202202202202,0xdfd000000dfd000000000000,0xdfd202202dfd202202202202,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 1005563963 839000075 166563888 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 1005563963 839000075 166563888 0xffffffffffffffffffffffff 32 32 8 [(990097467,8)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 8) = true := by decide +kernel
lemma sub_92 : SubRefute 1005563963 8 :=
  prove_submat chk_92 (ball_cons sub_54 (ball_nil)) ok_92
def inpw_93 : List W := [⟨62,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0,0,0⟩,⟨3968,0x1ffff8000000,0x70381c0e070381c0e070381c,0x1e3f18000000,0x70381c0e07039e3f1870381c,1,0,1⟩,⟨253952,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,0,0,0⟩,⟨1040187392,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,0,0,0⟩,⟨33562754,0x1ff00003fe00ff80001ff,0x0,0x1ff00003fe00ff80001ff,0x1ff00003fe00ff80001ff,0,0,0⟩,⟨67125508,0x7fc01ff00003fe00,0x2010080402010080402010080,0x5fc017f00002fe00,0x2010080405fd017f40202fe80,0,0,0⟩,⟨134251016,0x7fc0000,0x4924924924924924924924924,0x36c0000,0x49249249249249249236e4924,0,0,0⟩,⟨268502032,0x3fe00000000000000000000,0x1249249249249249249249249,0x36c00000000000000000000,0x1276c49249249249249249249,0,0,0⟩,⟨537004064,0x7fc0000ff8000000000000000,0x482412090482412090482412,0x7b40000f68000000000000000,0x7b42412f68482412090482412,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 1040445374 839016846 201428528 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 1040445374 839016846 201428528 0x7ffffffffffffffffffffffff 32 32 9 [(1040441406,9)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 9) = true := by decide +kernel
lemma sub_93 : SubRefute 1040445374 9 :=
  prove_submat chk_93 (ball_cons sub_56 (ball_nil)) ok_93
def inpw_94 : List W := [⟨62,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨3968,0xffffff000000000,0x1c01c01c01c01c01c01c01c,0xfe3fe3000000000,0x1c01c01cfe3fe301c01c01c,0,0,0⟩,⟨16252928,0x0,0x3e03e03e03e03e03e03e03e0,0x0,0x3e03e03e03e03e03e03e03e0,1,0,1⟩,⟨1040187392,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨34078850,0xfff000fff000000fff,0x20020020020020020020020,0xfdf000fdf000000fdf,0x20020fdf020fdf020020fdf,0,0,0⟩,⟨68157700,0xfff000000fff000,0x440440440440440440440440,0xbbf000000bbf000,0x440440440bbf440440bbf440,0,0,0⟩,⟨136315400,0xfff000000,0x884884884884884884884884,0x77b000000,0x88488488488488477b884884,0,0,0⟩,⟨272630800,0xfff000000000000000000,0x109109109109109109109109,0xef6000000000000000000,0x109ef6109109109109109109,0,0,0⟩,⟨545261600,0xfff000000000000000000000,0x212212212212212212212212,0xded000000000000000000000,0xded212212212212212212212,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 1056444350 838861198 217583152 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 1056444350 838861198 217583152 0xffffffffffffffffffffffff 32 32 8 [(1040191422,8)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 8) = true := by decide +kernel
lemma sub_94 : SubRefute 1056444350 8 :=
  prove_submat chk_94 (ball_cons sub_55 (ball_nil)) ok_94
def inpw_95 : List W := [⟨62,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨253952,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,0,0,0⟩,⟨16252928,0x0,0x1f03e07c0f81f03e07c0f81f0,0x0,0x1f03e07c0f81f03e07c0f81f0,65,0,65⟩,⟨1040187392,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,0,0,0⟩,⟨34086914,0x1ffc00000ffe000007ff,0x100200400801002004008010,0x1fbc00000fde000007ef,0x10021fbc08010fde040087ef,64,0,64⟩,⟨68173828,0x7ff000003ff800,0x2204408811022044088110220,0x5df000002ef800,0x220440881105df440882efa20,0,0,0⟩,⟨136347656,0x1ffc00000,0x4448891122244488911222444,0xeec00000,0x44488911222444888eee22444,0,0,0⟩,⟨272695312,0xffe0000000000000000000,0x891122244488911222444889,0xeec0000000000000000000,0x89eec2244488911222444889,262144,0,262144⟩,⟨545390624,0x7ff000003ff80000000000000,0x1022044088110220440881102,0x6fd0000037e80000000000000,0x6fd20440b7e90220440881102,4096,0,4096⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 1056694334 839016462 217677872 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 1056694334 839016462 217677872 0x7ffffffffffffffffffffffff 8521760 8788064 9 [(1040441406,9),(1006878780,8),(511303710,8),(783999022,8)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 9) = true := by decide +kernel
lemma sub_95 : SubRefute 1056694334 9 :=
  prove_submat chk_95 (ball_cons sub_56 (ball_cons sub_37 (ball_cons sub_68 (ball_cons sub_70 (ball_nil))))) ok_95
def inpw_96 : List W := [⟨3968,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨253952,0xfffffffff000000,0x18018018018018018018018,0xfe7fe7fe7000000,0x18018018fe7fe7fe7018018,0,0,0⟩,⟨16252928,0x0,0x3e03e03e03e03e03e03e03e0,0x0,0x3e03e03e03e03e03e03e03e0,1,0,1⟩,⟨1040187392,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨34087040,0xfff000000fff000fff,0x20020020020020020020020,0xfdf000000fdf000fdf,0x20020fdf020020fdf020fdf,0,0,0⟩,⟨68174080,0xfff000fff000,0x440440440440440440440440,0xbbf000bbf000,0x440440440440bbf440bbf440,0,0,0⟩,⟨136348160,0x0,0x889889889889889889889889,0x0,0x889889889889889889889889,0,0,0⟩,⟨272696320,0xfff000000000000000000,0x112112112112112112112112,0xeed000000000000000000,0x112eed112112112112112112,0,0,0⟩,⟨545392640,0xfff000000fff000000000000,0x204204204204204204204204,0xdfb000000dfb000000000000,0xdfb204204dfb204204204204,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 1056698240 839016832 217681408 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 1056698240 839016832 217681408 0xffffffffffffffffffffffff 32 32 8 [(1040445312,8)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 8) = true := by decide +kernel
lemma sub_96 : SubRefute 1056698240 8 :=
  prove_submat chk_96 (ball_cons sub_57 (ball_nil)) ok_96
def inpw_97 : List W := [⟨2496,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,0,0,0⟩,⟨159744,0x3fffffff00000,0x100401004010040100401004,0x3fbfeffb00000,0x100401004013fbfeffb01004,0,0,0⟩,⟨10223616,0x0,0x1e0781e0781e0781e0781e078,0x0,0x1e0781e0781e0781e0781e078,0,0,0⟩,⟨654311424,0x3ffffc000000000000,0x6018060180601806018060180,0x27f9fc000000000000,0x601806027f9fd806018060180,0,0,0⟩,⟨41875931136,0xfffffffc00000000000000000,0x8020080200802008020080200,0x7fdff7fc00000000000000000,0x7fdff7fe00802008020080200,0,0,0⟩,⟨1090785344,0xffc00000000000000000,0x2348d2348d2348d2348d2348d,0xdc800000000000000000,0x2348ddc88d2348d2348d2348d,0,0,0⟩,⟨2181570688,0x3ff00000ffc00003ff003ff,0x401004010040100401004010,0x3ef00000fbc00003ef003ef,0x43ef04010fbc10043ef043ef,1,0,1⟩,⟨4363141376,0xffc000000000000ffc00ffc00,0x4812048120481204812048120,0xb7c000000000000b7c00b7c00,0xb7d204812048120b7d20b7d20,0,0,0⟩,⟨34905131008,0x3ff003ff0000000000,0x90a4290a4290a4290a4290a42,0x1bd001bd0000000000,0x90a42909bd909bd90a4290a42,0,0,0⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 42540628416 8086774144 34453854272 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 42540628416 8086774144 34453854272 0xfffffffffffffffffffffffff 32 32 8 [(40359057728,8)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 8) = true := by decide +kernel
lemma sub_97 : SubRefute 42540628416 8 :=
  prove_submat chk_97 (ball_cons sub_58 (ball_nil)) ok_97
def inpw_98 : List W := [⟨2944,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,0,0,0⟩,⟨188416,0x3fffffff00000,0x100401004010040100401004,0x3fbfeffb00000,0x100401004013fbfeffb01004,0,0,0⟩,⟨12058624,0x0,0x1e0781e0781e0781e0781e078,0x0,0x1e0781e0781e0781e0781e078,0,0,0⟩,⟨771751936,0x3ffffc000000000000,0x6018060180601806018060180,0x27f9fc000000000000,0x601806027f9fd806018060180,0,0,0⟩,⟨49392123904,0xfffffffc00000000000000000,0x8020080200802008020080200,0x7fdff7fc00000000000000000,0x7fdff7fe00802008020080200,0,0,0⟩,⟨2181570688,0xffc00ffc00003ff003ff,0x200802008020080200802008,0xfdc00fdc00003f7003f7,0x2008fdc08fdc08023f7023f7,1,0,1⟩,⟨4363141376,0x3ff0000000000ffc00ffc00,0x2409024090240902409024090,0x36f0000000000dbc00dbc00,0x2436f2409024090dbc90dbc90,0,0,0⟩,⟨8726282752,0xffc0000000000000000000000,0x4952549525495254952549525,0xb680000000000000000000000,0xb692549525495254952549525,0,0,0⟩,⟨34905131008,0x3ff003ff0000000000,0x90a4290a4290a4290a4290a42,0x1bd001bd0000000000,0x90a42909bd909bd90a4290a42,0,0,0⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 50176125824 15602966912 34573158912 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 50176125824 15602966912 34573158912 0xfffffffffffffffffffffffff 32 32 8 [(47994555136,8)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 8) = true := by decide +kernel
lemma sub_98 : SubRefute 50176125824 8 :=
  prove_submat chk_98 (ball_cons sub_59 (ball_nil)) ok_98
def inpw_99 : List W := [⟨51,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,0,0,0⟩,⟨208896,0xfffffc00000,0xc0180300600c0180300600c,0xfe7fcc00000,0xc0180300600cfe7fcc0600c,0,0,0⟩,⟨13369344,0x0,0xf01e03c0780f01e03c0780f0,0x0,0xf01e03c0780f01e03c0780f0,0,0,0⟩,⟨855638016,0x1ffffffff00000000000,0x1002004008010020040080100,0x1bff7feff00000000000,0x100201bff7feff20040080100,0,0,0⟩,⟨54760833024,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,1,0,1⟩,⟨1090785281,0xffe00000000000000007ff,0x1142284508a1142284508a114,0xdd600000000000000006eb,0x114dd64508a1142284508a6eb,0,0,0⟩,⟨2181570562,0x7ff000000007ff001fffff800,0x200400801002004008010020,0x7df000000007df001f7fef800,0x7df040080107df041f7fef820,0,0,0⟩,⟨17452564496,0x3ff80000000000000,0x24949292524a4949292524a49,0x2db00000000000000,0x249492926db24949292524a49,0,0,0⟩,⟨34905128992,0x1ffc00000ffe00000000,0x48290520a4148290520a41482,0xdf4000006fa00000000,0x482904df6414826fb20a41482,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 55630049331 4060225539 51569823792 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 55630049331 4060225539 51569823792 0x7ffffffffffffffffffffffff 32 32 8 [(869216307,8)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 8) = true := by decide +kernel
lemma sub_99 : SubRefute 55630049331 8 :=
  prove_submat chk_99 (ball_cons sub_71 (ball_nil)) ok_99
def inpw_100 : List W := [⟨53,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,262208,0,262208⟩,⟨3392,0x1ffc00000,0x1c0380700e01c0380700e01c,0x1f8c00000,0x1c0380700e01c039f8c0e01c,266240,0,266240⟩,⟨217088,0x7ffffe00000000,0x600c0180300600c018030060,0x79ff3e00000000,0x600c01803079ff3e18030060,0,0,0⟩,⟨889192448,0x1fffff80000000000000,0x180300600c0180300600c0180,0x19ff3f80000000000000,0x1803019ff3f980300600c0180,0,0,0⟩,⟨56908316672,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,4097,0,4097⟩,⟨1090523201,0xffe00000000000000007ff,0xa4148290520a4148290520a4,0xeb6000000000000000075b,0xa4eb6290520a41482905275b,0,0,0⟩,⟨4362092804,0x7ff00000000000ffffffff800,0x1002004008010020040080100,0x6ff00000000000dffbff7f800,0x6ff20040080100dffbff7f900,0,0,0⟩,⟨17448371216,0x3ff80000000000000,0x24949292524a4949292524a49,0x2db00000000000000,0x249492926db24949292524a49,0,0,0⟩,⟨34896742432,0x1ffc007ff00000000000,0x41282504a0941282504a09412,0xfb4003ed00000000000,0x412824fb6093ed82504a09412,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 57797729653 6174163205 51623566448 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 57797729653 6174163205 51623566448 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(889412981,9),(57797729600,9),(889409589,8),(57797726208,8)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 9) = true := by decide +kernel
lemma sub_100 : SubRefute 57797729653 9 :=
  prove_submat chk_100 (ball_cons sub_72 (ball_cons sub_82 (ball_cons sub_33 (ball_cons sub_47 (ball_nil))))) ok_100
def inpw_101 : List W := [⟨3520,0x3ffff,0x1c0e070381c0e070381c0e07,0x3f1f8,0x1c0e070381c0e070381ff1f8,1,0,1⟩,⟨225280,0x1ffffffc0000,0x6030180c06030180c0603018,0x1e7f3f9c0000,0x6030180c06031e7f3f9c3018,0,0,0⟩,⟨922746880,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,0,0,0⟩,⟨59055800320,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,0,0,0⟩,⟨1090523200,0x1ff000000000000000000,0xa45229148a45229148a45229,0x1d6000000000000000000,0xa453d6148a45229148a45229,0,0,0⟩,⟨2181046400,0x3fe0000003fe00007fc01ff,0x0,0x3fe0000003fe00007fc01ff,0x3fe0000003fe00007fc01ff,0,0,0⟩,⟨4362092800,0x7fc0000000000000ff803fe00,0x1008040201008040201008040,0x6fc0000000000000df8037e00,0x6fc8040201008040df9037e40,0,0,0⟩,⟨17448371200,0x7fc0000000000000,0x2492492492492492492492492,0x5b40000000000000,0x2492492495b52492492492492,0,0,0⟩,⟨34896742400,0xff80001ff000000000,0x4120904824120904824120904,0x7d80000fb000000000,0x41209047dc1208fb824120904,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 59978776000 8355209600 51623566400 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 59978776000 8355209600 51623566400 0x7ffffffffffffffffffffffff 32 32 9 [(59978772480,9)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 9) = true := by decide +kernel
lemma sub_101 : SubRefute 59978776000 9 :=
  prove_submat chk_101 (ball_cons sub_61 (ball_nil)) ok_101
def inpw_102 : List W := [⟨3520,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨14417920,0x0,0xf80f80f80f80f80f80f80f8,0x0,0xf80f80f80f80f80f80f80f8,1,0,1⟩,⟨922746880,0xfffffffff000000,0x300300300300300300300300,0xcffcffcff000000,0x300300300cffcffcff300300,0,0,0⟩,⟨59055800320,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨1090781248,0xfff000000000000000,0x109109109109109109109109,0xef6000000000000000,0x109109ef6109109109109109,0,0,0⟩,⟨2181562496,0xfff000000000fff000fff,0x10010010010010010010010,0xfef000000000fef000fef,0x10fef010010010fef010fef,0,0,0⟩,⟨4363124992,0xfff000000000000000fff000,0x220220220220220220220220,0xddf000000000000000ddf000,0xddf220220220220220ddf220,0,0,0⟩,⟨17452499968,0xfff000000000,0x442442442442442442442442,0xbbd000000000,0x442442442442bbd442442442,0,0,0⟩,⟨34904999936,0xfff000000000000,0x884884884884884884884884,0x77b000000000000,0x88488488477b884884884884,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 59992968640 8355053952 51637914688 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 59992968640 8355053952 51637914688 0xffffffffffffffffffffffff 32 32 8 [(59978550720,8)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 8) = true := by decide +kernel
lemma sub_102 : SubRefute 59992968640 8 :=
  prove_submat chk_102 (ball_cons sub_60 (ball_nil)) ok_102
def inpw_103 : List W := [⟨225280,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨14417920,0x0,0x7c0f81f03e07c0f81f03e07c,0x0,0x7c0f81f03e07c0f81f03e07c,65,0,65⟩,⟨922746880,0x3fffffffe00000000,0x180300600c0180300600c0180,0x33fe7fcfe00000000,0x1803006033fe7fcfe600c0180,0,0,0⟩,⟨59055800320,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,0,0,0⟩,⟨1090785280,0x1ffc0000000000000000,0x8510a2144288510a21442885,0x1de80000000000000000,0x8510bde84288510a21442885,0,0,0⟩,⟨2181570560,0xffe00000000ffe000007ff,0x80100200400801002004008,0xfee00000000fee000007f7,0x8fee02004008fee020047f7,64,0,64⟩,⟨4363141120,0x7ff00000000000000003ff800,0x1102204408811022044088110,0x6ef0000000000000000377800,0x6ef2204408811022044377910,0,0,0⟩,⟨17452564480,0x7ff00000000000,0x2224448891122244488911222,0x5dd00000000000,0x222444889115dd44488911222,262144,0,262144⟩,⟨34905128960,0x3ff800001ffc00000,0x4408811022044088110220440,0x1df800000efc00000,0x440881101dfc40880efe20440,4096,0,4096⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 59993190400 8355209216 51637981184 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 59993190400 8355209216 51637981184 0x7ffffffffffffffffffffffff 8521760 8788064 9 [(59978772480,9),(57797726208,8),(25088061440,8),(42540625920,8)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 9) = true := by decide +kernel
lemma sub_103 : SubRefute 59993190400 9 :=
  prove_submat chk_103 (ball_cons sub_61 (ball_cons sub_47 (ball_cons sub_77 (ball_cons sub_80 (ball_nil))))) ok_103
def inpw_104 : List W := [⟨58,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,0,0,0⟩,⟨237568,0xfffffc00000,0xc0180300600c0180300600c,0xfe7fcc00000,0xc0180300600cfe7fcc0600c,0,0,0⟩,⟨15204352,0x0,0xf01e03c0780f01e03c0780f0,0x0,0xf01e03c0780f01e03c0780f0,0,0,0⟩,⟨973078528,0x1ffffffff00000000000,0x1002004008010020040080100,0x1bff7feff00000000000,0x100201bff7feff20040080100,0,0,0⟩,⟨62277025792,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,1,0,1⟩,⟨2181570562,0xffe000007ff001ffc007ff,0x100200400801002004008010,0xfde000007ef001fbc007ef,0x10fde040087ef021fbc087ef,0,0,0⟩,⟨8726282248,0x7ff00000000000000003ff800,0x1242484909212424849092124,0x6db000000000000000036d800,0x6db248490921242484936d924,0,0,0⟩,⟨17452564496,0x3ff80000000000000,0x24949292524a4949292524a49,0x2db00000000000000,0x249492926db24949292524a49,0,0,0⟩,⟨34905128992,0x1ffc00000ffe00000000,0x48290520a4148290520a41482,0xdf4000006fa00000000,0x482904df6414826fb20a41482,0,0,0⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 63265546298 11576418314 51689127984 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 63265546298 11576418314 51689127984 0x7ffffffffffffffffffffffff 32 32 8 [(988520506,8)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 8) = true := by decide +kernel
lemma sub_104 : SubRefute 63265546298 8 :=
  prove_submat chk_104 (ball_cons sub_74 (ball_nil)) ok_104
def inpw_105 : List W := [⟨59,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0,0,0⟩,⟨241664,0x1ffff8000000,0x70381c0e070381c0e070381c,0x1e3f18000000,0x70381c0e07039e3f1870381c,0,0,0⟩,⟨989855744,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,0,0,0⟩,⟨63350767616,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,1,0,1⟩,⟨1090523137,0x1ff0000000000000001ff,0x904824120904824120904824,0x1db0000000000000001db,0x9049db1209048241209049db,0,0,0⟩,⟨2181046274,0x3fe0000003fe00ff803fe00,0x0,0x3fe0000003fe00ff803fe00,0x3fe0000003fe00ff803fe00,0,0,0⟩,⟨8724185096,0x7fc0000000000000007fc0000,0x1209048241209048241209048,0x6dc0000000000000006dc0000,0x6dc9048241209048246dc9048,0,0,0⟩,⟨17448370192,0x7fc0000000000000,0x245229148a45229148a452291,0x5b80000000000000,0x245229148db9229148a452291,0,0,0⟩,⟨34896740384,0xff80001ff000000000,0x40a05028140a05028140a0502,0x7e80000fd000000000,0x40a05027ec0a04fd8140a0502,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 64340865083 12650160139 51690704944 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 64340865083 12650160139 51690704944 0x7ffffffffffffffffffffffff 32 32 8 [(990097467,8)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 8) = true := by decide +kernel
lemma sub_105 : SubRefute 64340865083 8 :=
  prove_submat chk_105 (ball_cons sub_54 (ball_nil)) ok_105
def inpw_106 : List W := [⟨241664,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨15466496,0x0,0xf80f80f80f80f80f80f80f8,0x0,0xf80f80f80f80f80f80f80f8,1,0,1⟩,⟨989855744,0xfffffffff000000,0x300300300300300300300300,0xcffcffcff000000,0x300300300cffcffcff300300,0,0,0⟩,⟨63350767616,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨1090785280,0xfff000000000000000,0x109109109109109109109109,0xef6000000000000000,0x109109ef6109109109109109,0,0,0⟩,⟨2181570560,0xfff000000000fff000fff,0x10010010010010010010010,0xfef000000000fef000fef,0x10fef010010010fef010fef,0,0,0⟩,⟨8726282240,0xfff000000000000000000000,0x222222222222222222222222,0xddd000000000000000000000,0xddd222222222222222222222,0,0,0⟩,⟨17452564480,0xfff000000000,0x444444444444444444444444,0xbbb000000000,0x444444444444bbb444444444,0,0,0⟩,⟨34905128960,0xfff000000fff000,0x880880880880880880880880,0x77f00000077f000,0x88088088077f88088077f880,0,0,0⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 64356331520 12650160128 51706171392 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 64356331520 12650160128 51706171392 0xffffffffffffffffffffffff 32 32 8 [(64340865024,8)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 8) = true := by decide +kernel
lemma sub_106 : SubRefute 64356331520 8 :=
  prove_submat chk_106 (ball_cons sub_62 (ball_nil)) ok_106
def inpw_107 : List W := [⟨60,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,262208,0,262208⟩,⟨3840,0x1ffc00000,0x1c0380700e01c0380700e01c,0x1f8c00000,0x1c0380700e01c039f8c0e01c,266240,0,266240⟩,⟨245760,0x7ffffe00000000,0x600c0180300600c018030060,0x79ff3e00000000,0x600c01803079ff3e18030060,0,0,0⟩,⟨1006632960,0x1fffff80000000000000,0x180300600c0180300600c0180,0x19ff3f80000000000000,0x1803019ff3f980300600c0180,0,0,0⟩,⟨64424509440,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,4097,0,4097⟩,⟨4362092804,0xffe00000000fffffc007ff,0x801002004008010020040080,0xefe00000000effdfc0077f,0x80efe20040080effdfc4077f,0,0,0⟩,⟨8724185608,0x7ff00000000000000003ff800,0x1242484909212424849092124,0x6db000000000000000036d800,0x6db248490921242484936d924,0,0,0⟩,⟨17448371216,0x3ff80000000000000,0x24949292524a4949292524a49,0x2db00000000000000,0x249492926db24949292524a49,0,0,0⟩,⟨34896742432,0x1ffc007ff00000000000,0x41282504a0941282504a09412,0xfb4003ed00000000000,0x412824fb6093ed82504a09412,0,0,0⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 65431392060 13690355980 51741036080 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 65431392060 13690355980 51741036080 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(1006882620,9),(65431392000,9),(1006878780,8),(65431388160,8)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 9) = true := by decide +kernel
lemma sub_107 : SubRefute 65431392060 9 :=
  prove_submat chk_107 (ball_cons sub_75 (ball_cons sub_83 (ball_cons sub_37 (ball_cons sub_48 (ball_nil))))) ok_107
def inpw_108 : List W := [⟨3968,0x3ffff,0x1c0e070381c0e070381c0e07,0x3f1f8,0x1c0e070381c0e070381ff1f8,1,0,1⟩,⟨253952,0x1ffffffc0000,0x6030180c06030180c0603018,0x1e7f3f9c0000,0x6030180c06031e7f3f9c3018,0,0,0⟩,⟨1040187392,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,0,0,0⟩,⟨66571993088,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,0,0,0⟩,⟨2181046400,0x1ff00003fe00007fc01ff,0x0,0x1ff00003fe00007fc01ff,0x1ff00003fe00007fc01ff,0,0,0⟩,⟨4362092800,0x3fe00000000000ff803fe00,0x804020100804020100804020,0x3be00000000000ef803be00,0x83be20100804020ef883be20,0,0,0⟩,⟨8724185600,0x7fc0000000000000000000000,0x1249249249249249249249249,0x6d80000000000000000000000,0x6d89249249249249249249249,0,0,0⟩,⟨17448371200,0x7fc0000000000000,0x2492492492492492492492492,0x5b40000000000000,0x2492492495b52492492492492,0,0,0⟩,⟨34896742400,0xff80001ff000000000,0x4120904824120904824120904,0x7d80000fb000000000,0x41209047dc1208fb824120904,0,0,0⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 67612438400 15871402368 51741036032 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 67612438400 15871402368 51741036032 0x7ffffffffffffffffffffffff 32 32 9 [(67612434432,9)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 9) = true := by decide +kernel
lemma sub_108 : SubRefute 67612438400 9 :=
  prove_submat chk_108 (ball_cons sub_64 (ball_nil)) ok_108
def inpw_109 : List W := [⟨3968,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨16252928,0x0,0xf80f80f80f80f80f80f80f8,0x0,0xf80f80f80f80f80f80f80f8,1,0,1⟩,⟨1040187392,0xfffffffff000000,0x300300300300300300300300,0xcffcffcff000000,0x300300300cffcffcff300300,0,0,0⟩,⟨66571993088,0xfffffffff000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000,0x3ff3ff3ffc00c00c00c00c00,0,0,0⟩,⟨2181562496,0xfff000000fff000fff,0x8008008008008008008008,0xff7000000ff7000ff7,0x8008ff7008008ff7008ff7,0,0,0⟩,⟨4363124992,0xfff000000000000fff000,0x110110110110110110110110,0xeef000000000000eef000,0x110eef110110110110eef110,0,0,0⟩,⟨8726249984,0xfff000000000000000000000,0x221221221221221221221221,0xdde000000000000000000000,0xdde221221221221221221221,0,0,0⟩,⟨17452499968,0xfff000000000,0x442442442442442442442442,0xbbd000000000,0x442442442442bbd442442442,0,0,0⟩,⟨34904999936,0xfff000000000000,0x884884884884884884884884,0x77b000000000000,0x88488488477b884884884884,0,0,0⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 67628437376 15871246720 51757190656 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 67628437376 15871246720 51757190656 0xffffffffffffffffffffffff 32 32 8 [(67612184448,8)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 8) = true := by decide +kernel
lemma sub_109 : SubRefute 67628437376 8 :=
  prove_submat chk_109 (ball_cons sub_63 (ball_nil)) ok_109
def inpw_110 : List W := [⟨253952,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨16252928,0x0,0x7c0f81f03e07c0f81f03e07c,0x0,0x7c0f81f03e07c0f81f03e07c,65,0,65⟩,⟨1040187392,0x3fffffffe00000000,0x180300600c0180300600c0180,0x33fe7fcfe00000000,0x1803006033fe7fcfe600c0180,0,0,0⟩,⟨66571993088,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,0,0,0⟩,⟨2181570560,0x1ffc00000ffe000007ff,0x40080100200400801002004,0x1fec00000ff6000007fb,0x4009fec02004ff6010027fb,64,0,64⟩,⟨4363141120,0xffe00000000000003ff800,0x881102204408811022044088,0xeee00000000000003bb800,0x88eee22044088110223bb888,0,0,0⟩,⟨8726282240,0x7ff0000000000000000000000,0x1112224448891122244488911,0x6ee0000000000000000000000,0x6ee2224448891122244488911,0,0,0⟩,⟨17452564480,0x7ff00000000000,0x2224448891122244488911222,0x5dd00000000000,0x222444889115dd44488911222,262144,0,262144⟩,⟨34905128960,0x3ff800001ffc00000,0x4408811022044088110220440,0x1df800000efc00000,0x440881101dfc40880efe20440,4096,0,4096⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 67628687360 15871401984 51757285376 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 67628687360 15871401984 51757285376 0x7ffffffffffffffffffffffff 8521760 8788064 9 [(67612434432,9),(65431388160,8),(32723558400,8),(50176122880,8)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 9) = true := by decide +kernel
lemma sub_110 : SubRefute 67628687360 9 :=
  prove_submat chk_110 (ball_cons sub_64 (ball_cons sub_48 (ball_cons sub_79 (ball_cons sub_81 (ball_nil))))) ok_110
def inpw_111 : List W := [⟨23,0xfffffffff,0x1001001001001001001001001001001001,0xffeffeffe,0x1001001001001001001001001ffeffeffe,0,0,0⟩,⟨1472,0xffffff000000000,0x6006006006006006006006006006006006,0xff9ff9000000000,0x6006006006006006006ff9ff9006006006,0,0,0⟩,⟨94208,0xffffff000000000000000,0x18018018018018018018018018018018018,0xfe7fe7000000000000000,0x18018018018018fe7fe7018018018018018,1,0,1⟩,⟨6029312,0x0,0x1e01e01e01e01e01e01e01e01e01e01e01e0,0x0,0x1e01e01e01e01e01e01e01e01e01e01e01e0,0,0,0⟩,⟨385875968,0xffffff000000000000000000000,0x600600600600600600600600600600600600,0x9ff9ff000000000000000000000,0x6006006009ff9ff600600600600600600600,0,0,0⟩,⟨24696061952,0xfffffffff000000000000000000000000000,0x800800800800800800800800800800800800,0x7ff7ff7ff000000000000000000000000000,0x7ff7ff7ff800800800800800800800800800,1,0,1⟩,⟨1090785345,0xfff000000000000000000000000fff,0x22a22a22a22a22a22a22a22a22a22a22a22a,0xdd5000000000000000000000000dd5,0x22a22add522a22a22a22a22a22a22a22add5,0,0,0⟩,⟨2181570690,0xfff000000fff000fff000fff000fff000,0x40040040040040040040040040040040040,0xfbf000000fbf000fbf000fbf000fbf000,0x40fbf040040fbf040fbf040fbf040fbf040,0,0,0⟩,⟨4363141380,0xfff000000000000fff000fff000fff000000,0x480480480480480480480480480480480480,0xb7f000000000000b7f000b7f000b7f000000,0xb7f480480480480b7f480b7f480b7f480480,0,0,0⟩,⟨17452565520,0xfff000000000000000000000000,0x915915915915915915915915915915915915,0x6ea000000000000000000000000,0x9159159156ea915915915915915915915915,0,0,0⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 25088062935 7818207623 17269855312 0xffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 25088062935 7818207623 17269855312 0xffffffffffffffffffffffffffffffffffff 32 32 8 [(391906775,8)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 8) = true := by decide +kernel
lemma sub_111 : SubRefute 25088062935 8 :=
  prove_submat chk_111 (ball_cons sub_65 (ball_nil)) ok_111
def inpw_112 : List W := [⟨39,0x1ffffffff,0x1002004008010020040080100200400801,0x1ffbff7fe,0x10020040080100200400801003ffbff7fe,0,0,0⟩,⟨2496,0x7ffffe00000000,0x600c0180300600c0180300600c01803006,0x7f9ff200000000,0x600c0180300600c018037f9ff201803006,0,0,0⟩,⟨159744,0xffffffff80000000000000,0x8010020040080100200400801002004008,0xfeffdffb80000000000000,0x801002004008feffdffb80801002004008,0,0,0⟩,⟨10223616,0x0,0xf01e03c0780f01e03c0780f01e03c0780f0,0x0,0xf01e03c0780f01e03c0780f01e03c0780f0,0,0,0⟩,⟨654311424,0x3fffff0000000000000000000000,0x300600c0180300600c0180300600c0180300,0x27fcff0000000000000000000000,0x300600c027fcff600c0180300600c0180300,0,0,0⟩,⟨41875931136,0x7fffffffc000000000000000000000000000,0x400801002004008010020040080100200400,0x3ff7feffc000000000000000000000000000,0x3ff7feffe004008010020040080100200400,0,0,0⟩,⟨1090785345,0x1ffc0000000000000000000000007ff,0x11a2344688d11a2344688d11a2344688d11a,0x1b940000000000000000000000006e5,0x11a235b948d11a2344688d11a2344688d6e5,0,0,0⟩,⟨2181570690,0xffe000007ff000003ff800ffe003ff800,0x20040080100200400801002004008010020,0xfbe000007df000003ef800fbe003ef800,0x20fbe080107df040083ef820fbe083ef820,1,0,1⟩,⟨4363141380,0x7ff00000000000001ffc007ff001ffc00000,0x240480901202404809012024048090120240,0x5bf000000000000016fc005bf0016fc00000,0x5bf480901202404816fd205bf4816fd20240,0,0,0⟩,⟨34905131040,0x3ff800ffe0000000000000000000,0x48590b21642c8590b21642c8590b21642c85,0x1bd0006f40000000000000000000,0x48590b215bd4856f521642c8590b21642c85,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 42540628455 8086774151 34453854304 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 42540628455 8086774151 34453854304 0x7fffffffffffffffffffffffffffffffffff 32 32 9 [(40359057765,9)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 9) = true := by decide +kernel
lemma sub_112 : SubRefute 42540628455 9 :=
  prove_submat chk_112 (ball_cons sub_84 (ball_nil)) ok_112
def inpw_113 : List W := [⟨46,0x1ffffffff,0x1002004008010020040080100200400801,0x1ffbff7fe,0x10020040080100200400801003ffbff7fe,0,0,0⟩,⟨2944,0x7ffffe00000000,0x600c0180300600c0180300600c01803006,0x7f9ff200000000,0x600c0180300600c018037f9ff201803006,0,0,0⟩,⟨188416,0xffffffff80000000000000,0x8010020040080100200400801002004008,0xfeffdffb80000000000000,0x801002004008feffdffb80801002004008,0,0,0⟩,⟨12058624,0x0,0xf01e03c0780f01e03c0780f01e03c0780f0,0x0,0xf01e03c0780f01e03c0780f01e03c0780f0,0,0,0⟩,⟨771751936,0x3fffff0000000000000000000000,0x300600c0180300600c0180300600c0180300,0x27fcff0000000000000000000000,0x300600c027fcff600c0180300600c0180300,0,0,0⟩,⟨49392123904,0x7fffffffc000000000000000000000000000,0x400801002004008010020040080100200400,0x3ff7feffc000000000000000000000000000,0x3ff7feffe004008010020040080100200400,0,0,0⟩,⟨2181570690,0x1ffc007ff000003ff800ffe000007ff,0x10020040080100200400801002004008010,0x1fbc007ef000003f7800fde000007ef,0x10021fbc087ef020043f7810fde040087ef,1,0,1⟩,⟨4363141380,0xffe00000000001ffc007ff000003ff800,0x120240480901202404809012024048090120,0xdbe00000000001b7c006df0000036f800,0x120dbe48090120241b7c906df2404836f920,0,0,0⟩,⟨8726282760,0x7ff0000000000000000000000001ffc00000,0x24a4949292524a4949292524a4949292524a,0x5b500000000000000000000000016d400000,0x5b54949292524a4949292524a4956d52524a,0,0,0⟩,⟨34905131040,0x3ff800ffe0000000000000000000,0x48590b21642c8590b21642c8590b21642c85,0x1bd0006f40000000000000000000,0x48590b215bd4856f521642c8590b21642c85,0,0,0⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 50176125870 15602966926 34573158944 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 50176125870 15602966926 34573158944 0x7fffffffffffffffffffffffffffffffffff 32 32 9 [(47994555180,9)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 9) = true := by decide +kernel
lemma sub_113 : SubRefute 50176125870 9 :=
  prove_submat chk_113 (ball_cons sub_85 (ball_nil)) ok_113
def inpw_114 : List W := [⟨63,0xffffffffff,0xc0300c0300c0300c0300c0300c0300c03,0xff3fcff3fc,0xc0300c0300c0300c0300c03ff3fcff3fc,0,0,0⟩,⟨258048,0x3fffffff0000000000,0x701c0701c0701c0701c0701c0701c0701c,0x3e3f8fe30000000000,0x701c0701c0701c073e3f8fe30701c0701c,0,0,0⟩,⟨1056964608,0xfffffffc00000000000000000,0x380e0380e0380e0380e0380e0380e0380e0,0xc7f1fc7c00000000000000000,0x380e0380e0c7f1fc7ce0380e0380e0380e0,0,0,0⟩,⟨67645734912,0xffffffffff0000000000000000000000000,0xc0300c0300c0300c0300c0300c0300c0300,0x3fcff3fcff0000000000000000000000000,0x3fcff3fcffc0300c0300c0300c0300c0300,1,0,1⟩,⟨1090523137,0x3ff00000000000000000000003ff,0x9024090240902409024090240902409024,0x3db00000000000000000000003db,0x9024093db09024090240902409024093db,0,0,0⟩,⟨2181046274,0xffc0000000ffc00003ff00000ffc00,0x0,0xffc0000000ffc00003ff00000ffc00,0xffc0000000ffc00003ff00000ffc00,0,0,0⟩,⟨4362092548,0x3ff000000000000000ffc00003ff00000,0x10040100401004010040100401004010040,0x3bf000000000000000efc00003bf00000,0x103bf100401004010040efc40103bf10040,0,0,0⟩,⟨8724185096,0xffc0000000000000000000000ffc0000000,0x22088220882208822088220882208822088,0xddc0000000000000000000000ddc0000000,0xddc8822088220882208822088ddc8822088,1,0,1⟩,⟨17448370192,0x3ff00000000000000000000,0x44511445114451144511445114451144511,0x2ee00000000000000000000,0x4451144511446ee44511445114451144511,0,0,0⟩,⟨34896740384,0xffc00003ff000000000000000,0x80a0280a0280a0280a0280a0280a0280a02,0x7f400001fd000000000000000,0x80a0280a027f602809fd80a0280a0280a02,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 68702957631 16945143823 51757813808 0xfffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 68702957631 16945143823 51757813808 0xfffffffffffffffffffffffffffffffffff 32 32 9 [(922972215,9)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 9) = true := by decide +kernel
lemma sub_114 : SubRefute 68702957631 9 :=
  prove_submat chk_114 (ball_cons sub_52 (ball_nil)) ok_114
def inpw_115 : List W := [⟨31,0xfffffffffffffff,0x8001000200040008001000200040008001,0xfffdfffbfff7ffe,0x8001000200040008001fffdfffbfff7ffe,0,0,0⟩,⟨1984,0x3fffffff000000000000000,0x7000e001c0038007000e001c0038007000e,0x3ff8fff1000000000000000,0x7000e001c003bff8fff1001c0038007000e,0,0,0⟩,⟨126976,0xfffffffc0000000000000000000000,0x38007000e001c0038007000e001c00380070,0xff1ffe3c0000000000000000000000,0x380070ff1ffe3c038007000e001c00380070,1,0,1⟩,⟨8126464,0x0,0x7c00f801f003e007c00f801f003e007c00f80,0x0,0x7c00f801f003e007c00f801f003e007c00f80,0,0,0⟩,⟨520093696,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0,0,0⟩,⟨17043521,0x7fff,0x8491092212442488491092212442488491092,0x6f6d,0x8491092212442488491092212442488496f6d,0,0,0⟩,⟨34087042,0x7fff0001fffc0007fff00000003fff8000,0x800100020004000800100020004000800100,0x7eff0001fbfc0007eff00000003f7f8000,0x807eff0201fbfc0807eff02000403f7f8100,0,0,0⟩,⟨68174084,0xfffe0003fff80000001fffc0000000,0x11002200440088011002200440088011002200,0xbbfe0002eff8000000177fc0000000,0x11002200bbfe8802effa200440177fd1002200,0,0,0⟩,⟨136348168,0xfffe00000000000,0x22124424884910922124424884910922124424,0x77b600000000000,0x2212442488491092212442477b710922124424,1,0,1⟩,⟨272696336,0x3fff8000000000000000000000000000000000,0x4248849109221244248849109221244248849,0x3bdb0000000000000000000000000000000000,0x3bdb0849109221244248849109221244248849,0,0,0⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 528349151 302014863 226334288 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 528349151 302014863 226334288 0x3fffffffffffffffffffffffffffffffffffff 32 32 8 [(391906775,8)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 8) = true := by decide +kernel
lemma sub_115 : SubRefute 528349151 8 :=
  prove_submat chk_115 (ball_cons sub_65 (ball_nil)) ok_115
def inpw_116 : List W := [⟨55,0x3ffffffffff,0x3000c003000c003000c003000c003000c003,0x3ffcfff3ffc,0x3000c003000c003000c003000fffcfff3ffc,0,0,0⟩,⟨3520,0x3ffffffc0000000000,0x1c007001c007001c007001c007001c007001c,0x3fe3ff8c0000000000,0x1c007001c007001c0073fe3ff8c01c007001c,4160,0,4160⟩,⟨225280,0xffffffffffc00000000000000000,0x6001800600180060018006001800600180060,0xfe7ff9ffe7c00000000000000000,0x600180060fe7ff9ffe7c06001800600180060,0,0,0⟩,⟨14417920,0x0,0xf803e00f803e00f803e00f803e00f803e00f80,0x0,0xf803e00f803e00f803e00f803e00f803e00f80,266241,0,266241⟩,⟨922746880,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,0,0,0⟩,⟨17043521,0x3fff,0x10a442910a442910a442910a442910a442910a4,0x2f5b,0x10a442910a442910a442910a442910a44292f5b,0,0,0⟩,⟨34087042,0x3fff0000000fffc000fffc000fffc000,0x10004001000400100040010004001000400100,0x3eff0000000fbfc000fbfc000fbfc000,0x1000403eff0400100fbfc100fbfc100fbfc100,262144,0,262144⟩,⟨68174084,0x3fff0003fff0003fff0000000,0x220088022008802200880220088022008802200,0x1dff0001dff0001dff0000000,0x220088022008801dff8801dff8801dff8802200,0,0,0⟩,⟨272696336,0xfffc0000000000000000000000000000000,0x44911244491124449112444911244491124449,0xeed80000000000000000000000000000000,0x449eed84491124449112444911244491124449,0,0,0⟩,⟨545392672,0x3fff0000000fffc000000000000000000000000,0x81220488122048812204881220488122048812,0x37ed0000000dfb4000000000000000000000000,0x37ed2048812dfb4812204881220488122048812,0,0,0⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 937393655 839016839 98376816 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 937393655 839016839 98376816 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(922975735,10),(937390135,10),(922972215,9),(889412981,9)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 10) = true := by decide +kernel
lemma sub_116 : SubRefute 937393655 10 :=
  prove_submat chk_116 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_52 (ball_cons sub_72 (ball_nil))))) ok_116
def inpw_117 : List W := [⟨61,0x7ffffffffffff,0x18000c0006000300018000c00060003,0x7fff3fff9fffc,0x18000c000600030001ffff3fff9fffc,0,0,0⟩,⟨3904,0xffff8000000000000,0x1e000f00078003c001e000f00078003c,0xffe18000000000000,0x1e000f00078003cffe1800f00078003c,0,0,0⟩,⟨249856,0x3ffffffff00000000000000000,0xe000700038001c000e000700038001c0,0x3fc7ffe3f00000000000000000,0xe000703fc7ffe3f00e000700038001c0,0,0,0⟩,⟨15990784,0x0,0x1f000f8007c003e001f000f8007c003e00,0x0,0x1f000f8007c003e001f000f8007c003e00,1,0,1⟩,⟨1023410176,0xffffffffc0000000000000000000000000,0xe000700038001c000e000700038001c000,0x1fff8fffc0000000000000000000000000,0x1fff8ffff8001c000e000700038001c000,0,0,0⟩,⟨17043521,0x1ffff,0x2122109108488424421221091084884244,0x1bdbb,0x212210910848842442122109108489bdbb,0,0,0⟩,⟨68174084,0x1ffffffff80003fffe0000,0x4200210010800840042002100108008400,0x17bffbdff80002f7fe0000,0x42002100108017bffbdffa1002f7fe8400,0,0,0⟩,⟨136348168,0x7fffc00000000,0x8444422221111088884444222211110888,0x3dddc00000000,0x8444422221111088884443ddde11110888,1,0,1⟩,⟨272696336,0x7fffc0000000000000000000000000,0x888844442222111108888444422221111,0x7bbb80000000000000000000000000,0x888fbbb82222111108888444422221111,0,0,0⟩,⟨545392672,0xffff80003fffe000000000000000000000,0x1011080884044202210110808840442022,0xefee80003bfba000000000000000000000,0xefee8808bbfba202210110808840442022,0,0,0⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 1039654781 805454093 234200688 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 1039654781 805454093 234200688 0xffffffffffffffffffffffffffffffffff 32 32 9 [(889412981,9)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 9) = true := by decide +kernel
lemma sub_117 : SubRefute 1039654781 9 :=
  prove_submat chk_117 (ball_cons sub_72 (ball_nil)) ok_117
def inpw_118 : List W := [⟨62,0x3ffffffffff,0x3000c003000c003000c003000c003000c003,0x3ffcfff3ffc,0x3000c003000c003000c003000fffcfff3ffc,0,0,0⟩,⟨3968,0x3ffffffc0000000000,0x1c007001c007001c007001c007001c007001c,0x3fe3ff8c0000000000,0x1c007001c007001c0073fe3ff8c01c007001c,4160,0,4160⟩,⟨253952,0xffffffffffc00000000000000000,0x6001800600180060018006001800600180060,0xfe7ff9ffe7c00000000000000000,0x600180060fe7ff9ffe7c06001800600180060,0,0,0⟩,⟨16252928,0x0,0xf803e00f803e00f803e00f803e00f803e00f80,0x0,0xf803e00f803e00f803e00f803e00f803e00f80,266241,0,266241⟩,⟨1040187392,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,0,0,0⟩,⟨34087042,0x3fff0000000fffc000fffc0000003fff,0x8002000800200080020008002000800200080,0x3f7f0000000fdfc000fdfc0000003f7f,0x800203f7f0200080fdfc080fdfc0800203f7f,262144,0,262144⟩,⟨68174084,0x3fff0003fff0000000fffc000,0x110044011004401100440110044011004401100,0x2eff0002eff0000000bbfc000,0x110044011004402eff4402eff4401100bbfd100,0,0,0⟩,⟨136348168,0x3fff0000000,0x222488922248892224889222488922248892224,0x1ddb0000000,0x22248892224889222488922248891ddb8892224,0,0,0⟩,⟨272696336,0xfffc0000000000000000000000000000000,0x44911244491124449112444911244491124449,0xeed80000000000000000000000000000000,0x449eed84491124449112444911244491124449,0,0,0⟩,⟨545392672,0x3fff0000000fffc000000000000000000000000,0x81220488122048812204881220488122048812,0x37ed0000000dfb4000000000000000000000000,0x37ed2048812dfb4812204881220488122048812,0,0,0⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 1056698302 839016846 217681456 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 1056698302 839016846 217681456 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(1040445374,10),(1056694334,10),(1040441406,9),(1006882620,9)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 10) = true := by decide +kernel
lemma sub_118 : SubRefute 1056698302 10 :=
  prove_submat chk_118 (ball_cons sub_93 (ball_cons sub_95 (ball_cons sub_56 (ball_cons sub_75 (ball_nil))))) ok_118
def inpw_119 : List W := [⟨1984,0x3fffffff,0x38007000e001c0038007000e001c0038007,0x3ffc7ff8,0x38007000e001c0038007000e001fffc7ff8,0,0,0⟩,⟨126976,0xfffffffc0000000,0x1c0038007000e001c0038007000e001c0038,0xff8fff1c0000000,0x1c0038007000e001c0038ff8fff1c01c0038,1,0,1⟩,⟨8126464,0x0,0x3e007c00f801f003e007c00f801f003e007c0,0x0,0x3e007c00f801f003e007c00f801f003e007c0,0,0,0⟩,⟨520093696,0x3fffffff000000000000000,0x1c0038007000e001c0038007000e001c003800,0x23ffc7ff000000000000000,0x1c0038007000e0023ffc7ff7000e001c003800,0,0,0⟩,⟨33285996544,0x3ffffffffffffffc0000000000000000000000,0x20004000800100020004000800100020004000,0x1fffbfff7ffefffc0000000000000000000000,0x1fffbfff7ffefffe0004000800100020004000,0,0,0⟩,⟨1090785344,0x1fffc0000000000000000000000,0x4248849109221244248849109221244248849,0x1ded80000000000000000000000,0x42488491093ded84248849109221244248849,0,0,0⟩,⟨2181570688,0xfffe00000007fff0001fffc0007fff,0x400080010002000400080010002000400080,0xfefe00000007f7f0001fdfc0007f7f,0x400080fefe02000407f7f0101fdfc0407f7f,0,0,0⟩,⟨4363141376,0x7fff000000000000000fffe0003fff8000,0x8801100220044008801100220044008801100,0x6eff000000000000000ddfe000377f8000,0x8806eff220044008801100ddfe440377f9100,0,0,0⟩,⟨8726282752,0x3fff8000000000000000000000000000000000,0x11092212442488491092212442488491092212,0x2ef68000000000000000000000000000000000,0x2ef6a212442488491092212442488491092212,1,0,1⟩,⟨17452565504,0x3fff8000000000000000000,0x22124424884910922124424884910922124424,0x1ded8000000000000000000,0x2212442488491091dedc424884910922124424,0,0,0⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 33814345664 16408142208 17406203456 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 33814345664 16408142208 17406203456 0x3fffffffffffffffffffffffffffffffffffff 32 32 8 [(25087968704,8)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 8) = true := by decide +kernel
lemma sub_119 : SubRefute 33814345664 8 :=
  prove_submat chk_119 (ball_cons sub_76 (ball_nil)) ok_119
def inpw_120 : List W := [⟨55,0x1ffffffff,0x180300600c0180300600c0180300600c01803,0x1ff3fe7fc,0x180300600c0180300600c01803007ff3fe7fc,4096,0,4096⟩,⟨3520,0x7ffffe00000000,0xe01c0380700e01c0380700e01c0380700e01c,0x7e3fc600000000,0xe01c0380700e01c0380700e7e3fc60700e01c,262144,0,262144⟩,⟨225280,0xffffffff80000000000000,0x300600c0180300600c0180300600c018030060,0xf3fe7fcf80000000000000,0x300600c018030060f3fe7fcf8600c018030060,0,0,0⟩,⟨922746880,0x1ffffffff0000000000000000000000,0xc0180300600c0180300600c0180300600c0180,0x19ff3fe7f0000000000000000000000,0xc01803019ff3fe7f300600c0180300600c0180,0,0,0⟩,⟨59055800320,0x3fffffffe000000000000000000000000000000,0x300600c0180300600c0180300600c0180300600,0xff9ff3fe000000000000000000000000000000,0xff9ff3ff80300600c0180300600c0180300600,262145,0,262145⟩,⟨1090523201,0xffe0000000000000000000000000007ff,0x520a4148290520a4148290520a4148290520a4,0xeb600000000000000000000000000075b,0x520a4eb6290520a4148290520a41482905275b,0,0,0⟩,⟨2181046402,0x7ff000000007ff000003ff800ffe003ff800,0x0,0x7ff000000007ff000003ff800ffe003ff800,0x7ff000000007ff000003ff800ffe003ff800,64,0,64⟩,⟨4362092804,0x3ff80000000000000001ffc007ff001ffc00000,0x80100200400801002004008010020040080100,0x37f80000000000000001bfc006ff001bfc00000,0x37f90020040080100201bfc806ff201bfc80100,0,0,0⟩,⟨17448371216,0x3ff8000000000000000000000000,0x124a4949292524a4949292524a4949292524a49,0x2db0000000000000000000000000,0x124a49492926db24949292524a4949292524a49,0,0,0⟩,⟨34896742432,0x1ffc00000ffe0000000000000000000,0x20941282504a0941282504a0941282504a09412,0xfb4000007da0000000000000000000,0x209412824fb6094127db04a0941282504a09412,0,0,0⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 59978776055 8355209607 51623566448 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8783904 10)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 59978776055 8355209607 51623566448 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8783904 10 [(922975735,10),(57797729653,10),(59978776000,10),(922972215,9)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 10) = true := by decide +kernel
lemma sub_120 : SubRefute 59978776055 10 :=
  prove_submat chk_120 (ball_cons sub_88 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_52 (ball_nil))))) ok_120
def inpw_121 : List W := [⟨3520,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,4160,0,4160⟩,⟨225280,0x3ffffffffff0000000,0x1800600180060018006001800600180060018,0x3fe7ff9ffe70000000,0x18006001800600180063fe7ff9ffe70060018,0,0,0⟩,⟨14417920,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,266241,0,266241⟩,⟨922746880,0xffffffffffc00000000000000000,0xc003000c003000c003000c003000c003000c00,0xcfff3ffcffc00000000000000000,0xc003000c00cfff3ffcffcc003000c003000c00,0,0,0⟩,⟨59055800320,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,0,0,0⟩,⟨1090785344,0x3fff0000000000000000000000000000,0x42910a442910a442910a442910a442910a4429,0x3bd60000000000000000000000000000,0x42910a7bd610a442910a442910a442910a4429,0,0,0⟩,⟨2181570688,0xfffc0000000000fffc0000003fff0003fff,0x4001000400100040010004001000400100040,0xfefc0000000000fefc0000003fbf0003fbf,0x40fefc0400100040fefc0400103fbf0103fbf,262144,0,262144⟩,⟨4363141376,0x3fff000000000000000000000fffc000fffc000,0x88022008802200880220088022008802200880,0x377f000000000000000000000ddfc000ddfc000,0x377f220088022008802200880ddfc880ddfc880,0,0,0⟩,⟨17452565504,0x3fff000000000000000000000,0x111244491124449112444911244491124449112,0x2eed000000000000000000000,0x11124449112444aeed444911244491124449112,0,0,0⟩,⟨34905131008,0xfffc0000003fff00000000000000,0x220488122048812204881220488122048812204,0x77ec0000001dfb00000000000000,0x2204881220477ee2048811dfb88122048812204,0,0,0⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 59993193920 8355209600 51637984320 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 59993193920 8355209600 51637984320 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(59978776000,10),(59993190400,10),(59978772480,9),(57797729600,9)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 10) = true := by decide +kernel
lemma sub_121 : SubRefute 59993193920 10 :=
  prove_submat chk_121 (ball_cons sub_101 (ball_cons sub_103 (ball_cons sub_61 (ball_cons sub_82 (ball_nil))))) ok_121
def inpw_122 : List W := [⟨59,0x3ffffffffff,0x3000c003000c003000c003000c003000c003,0x3ffcfff3ffc,0x3000c003000c003000c003000fffcfff3ffc,0,0,0⟩,⟨241664,0x3ffffffc0000000000,0x1c007001c007001c007001c007001c007001c,0x3fe3ff8c0000000000,0x1c007001c007001c0073fe3ff8c01c007001c,0,0,0⟩,⟨15466496,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,262144,0,262144⟩,⟨989855744,0xffffffffffc00000000000000000,0xc003000c003000c003000c003000c003000c00,0xcfff3ffcffc00000000000000000,0xc003000c00cfff3ffcffcc003000c003000c00,0,0,0⟩,⟨63350767616,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,1,0,1⟩,⟨1090785281,0x3fff0000000000000000000000003fff,0x42410904241090424109042410904241090424,0x3bdb0000000000000000000000003bdb,0x4241093bdb1090424109042410904241093bdb,4096,0,4096⟩,⟨2181570562,0xfffc0000000000fffc000fffc000fffc000,0x4001000400100040010004001000400100040,0xfefc0000000000fefc000fefc000fefc000,0x40fefc0400100040fefc040fefc040fefc040,0,0,0⟩,⟨8726282248,0x3fff0000000000000000000000003fff0000000,0x88822208882220888222088822208882220888,0x377700000000000000000000000037770000000,0x377722208882220888222088822237772220888,64,0,64⟩,⟨17452564496,0x3fff000000000000000000000,0x111144451114445111444511144451114445111,0x2eee000000000000000000000,0x111144451114446eee444511144451114445111,0,0,0⟩,⟨34905128992,0xfffc0000003fff00000000000000,0x2202880a202880a202880a202880a202880a202,0x77f40000001dfd00000000000000,0x2202880a20277f62028809dfd880a202880a202,0,0,0⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 64356331579 12650160139 51706171440 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 9)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 64356331579 12650160139 51706171440 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 9 [(1005563963,9),(55630049331,9),(63265546298,9),(64340865083,9)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 9) = true := by decide +kernel
lemma sub_122 : SubRefute 64356331579 9 :=
  prove_submat chk_122 (ball_cons sub_92 (ball_cons sub_99 (ball_cons sub_104 (ball_cons sub_105 (ball_nil))))) ok_122
def inpw_123 : List W := [⟨3904,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨249856,0x7fffffffe0000,0x38001c000e000700038001c000e00070,0x7fe3fff1e0000,0x38001c000e0007000387fe3fff1e0070,0,0,0⟩,⟨15990784,0x0,0x7c003e001f000f8007c003e001f000f80,0x0,0x7c003e001f000f8007c003e001f000f80,1,0,1⟩,⟨1023410176,0x1ffffffff8000000000000,0x38001c000e000700038001c000e0007000,0x18fffc7ff8000000000000,0x38001c000e0018fffc7ff9c000e0007000,0,0,0⟩,⟨65498251264,0xffffffffffffe000000000000000000000,0xc0006000300018000c0006000300018000,0x3fff9fffcfffe000000000000000000000,0x3fff9fffcffff8000c0006000300018000,0,0,0⟩,⟨1090785344,0x3fffe000000000000000000000,0x848842442122109108488424421221091,0x3dedc000000000000000000000,0x84884247dedc109108488424421221091,0,0,0⟩,⟨4363141376,0x7fffc00000000000000003ffffffff,0x1080084004200210010800840042002100,0x77bfc00000000000000003bdffdeff,0x108077bfc42002100108008403bdffdeff,0,0,0⟩,⟨8726282752,0xffff800000000000000000000000000000,0x2111108888444422221111088884444222,0xdeee800000000000000000000000000000,0xdeee908888444422221111088884444222,1,0,1⟩,⟨17452565504,0xffff8000000000000,0x4222211110888844442222111108888444,0xbddd8000000000000,0x42222111108888444bddda111108888444,0,0,0⟩,⟨34905131008,0x1ffff00007fffc00000000,0x8404420221011080884044202210110808,0xf7f700003dfdc00000000,0x8404420221010f7f784043dfde10110808,0,0,0⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 66537905984 14764097792 51773808192 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 66537905984 14764097792 51773808192 0xffffffffffffffffffffffffffffffffff 32 32 9 [(57797729600,9)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 9) = true := by decide +kernel
lemma sub_123 : SubRefute 66537905984 9 :=
  prove_submat chk_123 (ball_cons sub_82 (ball_nil)) ok_123
def inpw_124 : List W := [⟨62,0x1ffffffff,0x180300600c0180300600c0180300600c01803,0x1ff3fe7fc,0x180300600c0180300600c01803007ff3fe7fc,4096,0,4096⟩,⟨3968,0x7ffffe00000000,0xe01c0380700e01c0380700e01c0380700e01c,0x7e3fc600000000,0xe01c0380700e01c0380700e7e3fc60700e01c,262144,0,262144⟩,⟨253952,0xffffffff80000000000000,0x300600c0180300600c0180300600c018030060,0xf3fe7fcf80000000000000,0x300600c018030060f3fe7fcf8600c018030060,0,0,0⟩,⟨1040187392,0x1ffffffff0000000000000000000000,0xc0180300600c0180300600c0180300600c0180,0x19ff3fe7f0000000000000000000000,0xc01803019ff3fe7f300600c0180300600c0180,0,0,0⟩,⟨66571993088,0x3fffffffe000000000000000000000000000000,0x300600c0180300600c0180300600c0180300600,0xff9ff3fe000000000000000000000000000000,0xff9ff3ff80300600c0180300600c0180300600,262145,0,262145⟩,⟨2181046402,0xffe000007ff000003ff800ffe000007ff,0x0,0xffe000007ff000003ff800ffe000007ff,0xffe000007ff000003ff800ffe000007ff,64,0,64⟩,⟨4362092804,0x7ff00000000000001ffc007ff000003ff800,0x40080100200400801002004008010020040080,0x77f00000000000001dfc0077f000003bf800,0x4077f10020040080101dfc4077f100203bf880,0,0,0⟩,⟨8724185608,0x3ff8000000000000000000000000001ffc00000,0x92124248490921242484909212424849092124,0x36d8000000000000000000000000001b6c00000,0x36d9242484909212424849092124249b6c92124,0,0,0⟩,⟨17448371216,0x3ff8000000000000000000000000,0x124a4949292524a4949292524a4949292524a49,0x2db0000000000000000000000000,0x124a49492926db24949292524a4949292524a49,0,0,0⟩,⟨34896742432,0x1ffc00000ffe0000000000000000000,0x20941282504a0941282504a0941282504a09412,0xfb4000007da0000000000000000000,0x209412824fb6094127db04a0941282504a09412,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 67612438462 15871402382 51741036080 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8783904 10)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 67612438462 15871402382 51741036080 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8783904 10 [(1040445374,10),(65431392060,10),(67612438400,10),(1040441406,9)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 10) = true := by decide +kernel
lemma sub_124 : SubRefute 67612438462 10 :=
  prove_submat chk_124 (ball_cons sub_93 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_56 (ball_nil))))) ok_124
def inpw_125 : List W := [⟨3968,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,4160,0,4160⟩,⟨253952,0x3ffffffffff0000000,0x1800600180060018006001800600180060018,0x3fe7ff9ffe70000000,0x18006001800600180063fe7ff9ffe70060018,0,0,0⟩,⟨16252928,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,0x0,0x3e00f803e00f803e00f803e00f803e00f803e0,266241,0,266241⟩,⟨1040187392,0xffffffffffc00000000000000000,0xc003000c003000c003000c003000c003000c00,0xcfff3ffcffc00000000000000000,0xc003000c00cfff3ffcffcc003000c003000c00,0,0,0⟩,⟨66571993088,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,0,0,0⟩,⟨2181570688,0x3fff0000000fffc0000003fff0003fff,0x2000800200080020008002000800200080020,0x3fdf0000000ff7c0000003fdf0003fdf,0x200083fdf0080020ff7c0200083fdf0083fdf,262144,0,262144⟩,⟨4363141376,0xfffc00000000000000000fffc000fffc000,0x44011004401100440110044011004401100440,0xeefc00000000000000000eefc000eefc000,0x440eefc44011004401100440eefc440eefc440,0,0,0⟩,⟨8726282752,0x3fff00000000000000000000000000000000000,0x88922248892224889222488922248892224889,0x377600000000000000000000000000000000000,0x377622248892224889222488922248892224889,0,0,0⟩,⟨17452565504,0x3fff000000000000000000000,0x111244491124449112444911244491124449112,0x2eed000000000000000000000,0x11124449112444aeed444911244491124449112,0,0,0⟩,⟨34905131008,0xfffc0000003fff00000000000000,0x220488122048812204881220488122048812204,0x77ec0000001dfb00000000000000,0x2204881220477ee2048811dfb88122048812204,0,0,0⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 67628691328 15871402368 51757288960 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 67628691328 15871402368 51757288960 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(67612438400,10),(67628687360,10),(67612434432,9),(65431392000,9)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 10) = true := by decide +kernel
lemma sub_125 : SubRefute 67628691328 10 :=
  prove_submat chk_125 (ball_cons sub_108 (ball_cons sub_110 (ball_cons sub_64 (ball_cons sub_83 (ball_nil))))) ok_125
def inpw_126 : List W := [⟨63,0xffffffffffffffffff,0xc00030000c00030000c00030000c00030000c00030000c0003,0xffff3fffcffff3fffc,0xc00030000c00030000c00030000c0003ffff3fffcffff3fffc,5846028850068810208508502610309436167038844272640,0,5846028850068810208508502610309436167038844272640⟩,⟨4032,0xfffffffff000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c,0xfff0fffc3000000000000000000,0xf0003c000f0003c000f0003cfff0fffc3000f0003c000f0003c,98103659859670164142402015975434292524746436949510979584,0,98103659859670164142402015975434292524746436949510979584⟩,⟨258048,0x3fffffffffffff000000000000000000000000000,0x70001c00070001c00070001c00070001c00070001c00070001c0,0x3fe3fff8fffe3f000000000000000000000000000,0x70001c000703fe3fff8fffe3f0070001c00070001c00070001c0,1532869776629246351830566678412837838156711150896545792,0,1532869776629246351830566678412837838156711150896545792⟩,⟨16515072,0x0,0x1f8007e001f8007e001f8007e001f8007e001f8007e001f8007e00,0x0,0x1f8007e001f8007e001f8007e001f8007e001f8007e001f8007e00,5938800298545191319930875096277809071802516770816,0,5938800298545191319930875096277809071802516770816⟩,⟨1056964608,0xfffffffffffffc0000000000000000000000000000000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038000,0x1fffc7fff1fffc0000000000000000000000000000000000000000,0x1fffc7fff1ffff8000e00038000e00038000e00038000e00038000,0,0,0⟩,⟨17043521,0x3ffff,0x209108244209108244209108244209108244209108244209108244,0x37dbb,0x209108244209108244209108244209108244209108244209137dbb,99612216093633182895932765847870629282716965693407887424,0,99612216093633182895932765847870629282716965693407887424⟩,⟨34087042,0xffffc000000003ffff00003ffff000000000ffffc0000,0x10000400010000400010000400010000400010000400010000400,0xfeffc000000003fbff00003fbff000000000feffc0000,0x10000400feffc040001003fbff01003fbff010000400feffc0400,5530938459648469086464426235783666466816,0,5530938459648469086464426235783666466816⟩,⟨68174084,0xffffc0000ffffc000000003ffff000000000,0x420010800420010800420010800420010800420010800420010800,0xbdffc0000bdffc000000002f7ff000000000,0x420010800420010800bdffd0800bdffd080042002f7ff420010800,1427247692705959882296226008734875411281870848,0,1427247692705959882296226008734875411281870848⟩,⟨136348168,0xffffc0000000000000,0x842221088842221088842221088842221088842221088842221088,0x7bddc0000000000000,0x8422210888422210888422210888422210887bdde1088842221088,24319387267835503992527897432921458049239868412006401,0,24319387267835503992527897432921458049239868412006401⟩,⟨272696336,0x3ffff000000000000000000000000000000000000000000000,0x84442111084442111084442111084442111084442111084442111,0x3deee000000000000000000000000000000000000000000000,0x8447deee084442111084442111084442111084442111084442111,5529588462465250036075990829930716856320,0,5529588462465250036075990829930716856320⟩,⟨545392672,0xffffc000000003ffff000000000000000000000000000000000000,0x100884022100884022100884022100884022100884022100884022,0xeff74000000003bfdd000000000000000000000000000000000000,0xeff7440221008bbfdd100884022100884022100884022100884022,99636529543527962017851790598940154311391900815469838336,0,99636529543527962017851790598940154311391900815469838336⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 1073741823 839016847 234724976 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242104905445728419432887721108854675488 11)).map (fun l => ⟨0, Nat.sub 3487278741881489313242104905445728419432887721108854675488 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 1073741823 839016847 234724976 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242104905445728419432887721108854675488 11 [(937393655,11),(1056698302,11),(922975735,10),(937390135,10),(1040445374,10),(1056694334,10),(1039654781,10),(922972215,9),(1040441406,9),(889412981,9),(1006882620,9),(664697319,9),(784001966,9),(937168375,9),(937393600,9),(1005563963,9),(1056444350,9),(1056698240,9),(528349151,9),(889409589,8),(1006878780,8),(630610277,8),(749914924,8),(922750455,8),(922975680,8),(990097467,8),(1040191422,8),(1040445312,8),(391906775,8),(391999511,8),(511182750,8),(511303710,8)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p0 : ((rs_126).take 1).all (fn_126 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p1 : (((rs_126).drop 1).take 1).all (fn_126 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p2 : (((rs_126).drop 2).take 1).all (fn_126 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p3 : (((rs_126).drop 3).take 1).all (fn_126 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p4 : (((rs_126).drop 4).take 1).all (fn_126 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126_p5 : ((rs_126).drop 5).all (fn_126 11) = true := by decide +kernel
lemma ok_126 : (rs_126).all (fn_126 11) = true :=
  all_first rs_126 (fn_126 11) 1 ok_126_p0 (all_next rs_126 (fn_126 11) 1 1 ok_126_p1 (all_next rs_126 (fn_126 11) 2 1 ok_126_p2 (all_next rs_126 (fn_126 11) 3 1 ok_126_p3 (all_next rs_126 (fn_126 11) 4 1 ok_126_p4 (ok_126_p5)))))
lemma sub_126 : SubRefute 1073741823 11 :=
  prove_submat chk_126 (ball_cons sub_116 (ball_cons sub_118 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_93 (ball_cons sub_95 (ball_cons sub_117 (ball_cons sub_52 (ball_cons sub_56 (ball_cons sub_72 (ball_cons sub_75 (ball_cons sub_86 (ball_cons sub_87 (ball_cons sub_89 (ball_cons sub_91 (ball_cons sub_92 (ball_cons sub_94 (ball_cons sub_96 (ball_cons sub_115 (ball_cons sub_33 (ball_cons sub_37 (ball_cons sub_49 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_57 (ball_cons sub_65 (ball_cons sub_66 (ball_cons sub_67 (ball_cons sub_68 (ball_nil))))))))))))))))))))))))))))))))) ok_126
def inpw_127 : List W := [⟨31,0xffffffffffffffff,0x10001000100010001000100010001000100010001000100010001,0xfffefffefffefffe,0x1000100010001000100010001000100010001fffefffefffefffe,0,0,0⟩,⟨1984,0xffffffff0000000000000000,0xe000e000e000e000e000e000e000e000e000e000e000e000e000e,0xfff1fff10000000000000000,0xe000e000e000e000e000e000e000efff1fff1000e000e000e000e,0,0,0⟩,⟨126976,0xffffffff000000000000000000000000,0x700070007000700070007000700070007000700070007000700070,0xff8fff8f000000000000000000000000,0x7000700070007000700070ff8fff8f007000700070007000700070,0,0,0⟩,⟨8126464,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,0,0,0⟩,⟨520093696,0xffffffff00000000000000000000000000000000,0x70007000700070007000700070007000700070007000700070007000,0x8fff8fff00000000000000000000000000000000,0x70007000700070008fff8fff70007000700070007000700070007000,0,0,0⟩,⟨33285996544,0xffffffffffffffff0000000000000000000000000000000000000000,0x80008000800080008000800080008000800080008000800080008000,0x7fff7fff7fff7fff0000000000000000000000000000000000000000,0x7fff7fff7fff7fff8000800080008000800080008000800080008000,0,0,0⟩,⟨1090785345,0xffff000000000000000000000000000000000000ffff,0x10921092109210921092109210921092109210921092109210921092,0xef6d000000000000000000000000000000000000ef6d,0x109210921092ef6d109210921092109210921092109210921092ef6d,0,0,0⟩,⟨2181570690,0xffff00000000ffff0000ffff0000ffff00000000ffff0000,0x1000100010001000100010001000100010001000100010001000100,0xfeff00000000feff0000feff0000feff00000000feff0000,0x1000100feff01000100feff0100feff0100feff01000100feff0100,0,0,0⟩,⟨4363141380,0xffff0000000000000000ffff0000ffff00000000ffff00000000,0x22002200220022002200220022002200220022002200220022002200,0xddff0000000000000000ddff0000ddff00000000ddff00000000,0x2200ddff2200220022002200ddff2200ddff22002200ddff22002200,0,0,0⟩,⟨8726282760,0xffff000000000000000000000000000000000000ffff000000000000,0x44244424442444244424442444244424442444244424442444244424,0xbbdb000000000000000000000000000000000000bbdb000000000000,0xbbdb442444244424442444244424442444244424bbdb442444244424,1,0,1⟩,⟨17452565520,0xffff000000000000000000000000000000000000,0x88498849884988498849884988498849884988498849884988498849,0x77b6000000000000000000000000000000000000,0x884988498849884977b6884988498849884988498849884988498849,0,0,0⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 33814345695 16408142223 17406203472 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 33814345695 16408142223 17406203472 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 9 [(25088062935,9)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 9) = true := by decide +kernel
lemma sub_127 : SubRefute 33814345695 9 :=
  prove_submat chk_127 (ball_cons sub_111 (ball_nil)) ok_127
def inpw_128 : List W := [⟨55,0xffffffffffff,0x30003000300030003000300030003000300030003000300030003,0xfffcfffcfffc,0x30003000300030003000300030003000300030003fffcfffcfffc,4096,0,4096⟩,⟨3520,0xffffffff000000000000,0x1c001c001c001c001c001c001c001c001c001c001c001c001c001c,0xffe3ffe3000000000000,0x1c001c001c001c001c001c001c001c001cffe3ffe3001c001c001c,0,0,0⟩,⟨225280,0xffffffffffff00000000000000000000,0x600060006000600060006000600060006000600060006000600060,0xff9fff9fff9f00000000000000000000,0x6000600060006000600060ff9fff9fff9f00600060006000600060,0,0,0⟩,⟨14417920,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,262208,0,262208⟩,⟨922746880,0xffffffffffff00000000000000000000000000000000,0x30003000300030003000300030003000300030003000300030003000,0xcfffcfffcfff00000000000000000000000000000000,0x300030003000cfffcfffcfff30003000300030003000300030003000,0,0,0⟩,⟨59055800320,0xffffffffffff00000000000000000000000000000000000000000000,0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000,0x3fff3fff3fff00000000000000000000000000000000000000000000,0x3fff3fff3fffc000c000c000c000c000c000c000c000c000c000c000,262145,0,262145⟩,⟨1090785345,0xffff0000000000000000000000000000000000000000ffff,0x10a410a410a410a410a410a410a410a410a410a410a410a410a410a4,0xef5b0000000000000000000000000000000000000000ef5b,0x10a410a4ef5b10a410a410a410a410a410a410a410a410a410a4ef5b,0,0,0⟩,⟨2181570690,0xffff000000000000ffff00000000ffff0000ffff0000ffff0000,0x1000100010001000100010001000100010001000100010001000100,0xfeff000000000000feff00000000feff0000feff0000feff0000,0x100feff010001000100feff01000100feff0100feff0100feff0100,0,0,0⟩,⟨4363141380,0xffff000000000000000000000000ffff0000ffff0000ffff00000000,0x22002200220022002200220022002200220022002200220022002200,0xddff000000000000000000000000ddff0000ddff0000ddff00000000,0xddff220022002200220022002200ddff2200ddff2200ddff22002200,0,0,0⟩,⟨17452565520,0xffff000000000000000000000000000000000000,0x44494449444944494449444944494449444944494449444944494449,0xbbb6000000000000000000000000000000000000,0x4449444944494449bbb6444944494449444944494449444944494449,0,0,0⟩,⟨34905131040,0xffff00000000ffff0000000000000000000000000000,0x88128812881288128812881288128812881288128812881288128812,0x77ed0000000077ed0000000000000000000000000000,0x88128812881277ed8812881277ed8812881288128812881288128812,0,0,0⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 59993193975 8355209607 51637984368 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 59993193975 8355209607 51637984368 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11 [(937393655,11),(59978776055,11),(59993193920,11),(922975735,10)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 11) = true := by decide +kernel
lemma sub_128 : SubRefute 59993193975 11 :=
  prove_submat chk_128 (ball_cons sub_116 (ball_cons sub_120 (ball_cons sub_121 (ball_cons sub_88 (ball_nil))))) ok_128
def inpw_129 : List W := [⟨61,0x1ffffffffffffff,0xc000180003000060000c000180003000060000c000180003,0x1ffff3fffe7fffc,0xc000180003000060000c00018000300007ffff3fffe7fffc,0,0,0⟩,⟨3904,0xffffe00000000000000,0xf0001e0003c00078000f0001e0003c00078000f0001e0003c,0xfff8600000000000000,0xf0001e0003c00078000f0001e0003cfff86000f0001e0003c,0,0,0⟩,⟨249856,0x3fffffffff0000000000000000000,0x70000e0001c0003800070000e0001c0003800070000e0001c0,0x3ff1fffe3f0000000000000000000,0x70000e0001c00038000703ff1fffe3f003800070000e0001c0,0,0,0⟩,⟨15990784,0x0,0xf8001f0003e0007c000f8001f0003e0007c000f8001f0003e00,0x0,0xf8001f0003e0007c000f8001f0003e0007c000f8001f0003e00,1,0,1⟩,⟨1023410176,0xfffffffffc0000000000000000000000000000,0x70000e0001c0003800070000e0001c0003800070000e0001c000,0xc7fff8fffc0000000000000000000000000000,0x70000e0001c000c7fff8fffce0001c0003800070000e0001c000,0,0,0⟩,⟨65498251264,0x1ffffffffffffff00000000000000000000000000000000000000,0x180003000060000c000180003000060000c000180003000060000,0x7fffcffff9ffff00000000000000000000000000000000000000,0x7fffcffff9ffffc000180003000060000c000180003000060000,0,0,0⟩,⟨1090785345,0x7ffff0000000000000000000000000000000007ffff,0x1091021220424408488109102122042440848810910212204244,0x7bdbb0000000000000000000000000000000007bdbb,0x1091021227bdbb0848810910212204244084881091021227bdbb,0,0,0⟩,⟨4363141380,0x3ffff80000000000000000007ffffffffe00003ffff80000,0x2100042000840010800210004200084001080021000420008400,0x3bdff800000000000000000077bffef7fe00003bdff80000,0x21003bdff884001080021000420077bffef7fe21003bdff88400,0,0,0⟩,⟨8726282760,0x1ffffc000000000000000000000000000000001ffffc000000000,0x4222084441088821110422208444108882111042220844410888,0x1bdddc000000000000000000000000000000001bdddc000000000,0x1bdddc844410888211104222084441088821111bdddc844410888,1,0,1⟩,⟨17452565520,0x1ffffc0000000000000000000000000000,0x844450888a111142222844450888a111142222844450888a1111,0x17bbb80000000000000000000000000000,0x844450888a1111422237bbb90888a111142222844450888a1111,0,0,0⟩,⟨34905131040,0xffffe00003ffff800000000000000000000000,0x10808a101142022840450808a101142022840450808a101142022,0x7bfba00001efee800000000000000000000000,0x10808a1011420227bfbb08089efeec2022840450808a101142022,0,0,0⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 66537906045 14764097805 51773808240 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 66537906045 14764097805 51773808240 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 10 [(57797729653,10)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 10) = true := by decide +kernel
lemma sub_129 : SubRefute 66537906045 10 :=
  prove_submat chk_129 (ball_cons sub_100 (ball_nil)) ok_129
def inpw_130 : List W := [⟨62,0xffffffffffff,0x30003000300030003000300030003000300030003000300030003,0xfffcfffcfffc,0x30003000300030003000300030003000300030003fffcfffcfffc,4096,0,4096⟩,⟨3968,0xffffffff000000000000,0x1c001c001c001c001c001c001c001c001c001c001c001c001c001c,0xffe3ffe3000000000000,0x1c001c001c001c001c001c001c001c001cffe3ffe3001c001c001c,0,0,0⟩,⟨253952,0xffffffffffff00000000000000000000,0x600060006000600060006000600060006000600060006000600060,0xff9fff9fff9f00000000000000000000,0x6000600060006000600060ff9fff9fff9f00600060006000600060,0,0,0⟩,⟨16252928,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,0x0,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f80,262208,0,262208⟩,⟨1040187392,0xffffffffffff00000000000000000000000000000000,0x30003000300030003000300030003000300030003000300030003000,0xcfffcfffcfff00000000000000000000000000000000,0x300030003000cfffcfffcfff30003000300030003000300030003000,0,0,0⟩,⟨66571993088,0xffffffffffff00000000000000000000000000000000000000000000,0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000,0x3fff3fff3fff00000000000000000000000000000000000000000000,0x3fff3fff3fffc000c000c000c000c000c000c000c000c000c000c000,262145,0,262145⟩,⟨2181570690,0xffff00000000ffff00000000ffff0000ffff00000000ffff,0x800080008000800080008000800080008000800080008000800080,0xff7f00000000ff7f00000000ff7f0000ff7f00000000ff7f,0x800080ff7f00800080ff7f00800080ff7f0080ff7f00800080ff7f,0,0,0⟩,⟨4363141380,0xffff00000000000000000000ffff0000ffff00000000ffff0000,0x11001100110011001100110011001100110011001100110011001100,0xeeff00000000000000000000eeff0000eeff00000000eeff0000,0x1100eeff11001100110011001100eeff1100eeff11001100eeff1100,0,0,0⟩,⟨8726282760,0xffff0000000000000000000000000000000000000000ffff00000000,0x22242224222422242224222422242224222422242224222422242224,0xdddb0000000000000000000000000000000000000000dddb00000000,0xdddb2224222422242224222422242224222422242224dddb22242224,0,0,0⟩,⟨17452565520,0xffff000000000000000000000000000000000000,0x44494449444944494449444944494449444944494449444944494449,0xbbb6000000000000000000000000000000000000,0x4449444944494449bbb6444944494449444944494449444944494449,0,0,0⟩,⟨34905131040,0xffff00000000ffff0000000000000000000000000000,0x88128812881288128812881288128812881288128812881288128812,0x77ed0000000077ed0000000000000000000000000000,0x88128812881277ed8812881277ed8812881288128812881288128812,0,0,0⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 67628691390 15871402382 51757289008 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 67628691390 15871402382 51757289008 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11 [(1056698302,11),(67612438462,11),(67628691328,11),(1040445374,10)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 11) = true := by decide +kernel
lemma sub_130 : SubRefute 67628691390 11 :=
  prove_submat chk_130 (ball_cons sub_118 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_93 (ball_nil))))) ok_130
def inpw_131 : List W := [⟨63,0xfffffffffffffffff,0x300018000c0006000300018000c0006000300018000c00060003,0xfffe7fff3fff9fffc,0x300018000c0006000300018000c00060003fffe7fff3fff9fffc,0,0,0⟩,⟨4032,0x3ffffffff00000000000000000,0x3c001e000f00078003c001e000f00078003c001e000f00078003c,0x3ff87ffc300000000000000000,0x3c001e000f00078003c001e000f3ff87ffc3001e000f00078003c,0,0,0⟩,⟨16515072,0x0,0xfc007e003f001f800fc007e003f001f800fc007e003f001f800fc0,0x0,0xfc007e003f001f800fc007e003f001f800fc007e003f001f800fc0,0,0,0⟩,⟨1056964608,0x1ffffffffffffc0000000000000000000000000,0x700038001c000e000700038001c000e000700038001c000e0007000,0x18fffc7ffe3ffc0000000000000000000000000,0x700038001c000e0018fffc7ffe3ffce000700038001c000e0007000,0,0,0⟩,⟨67645734912,0x1ffffffffffffffffe00000000000000000000000000000000000000,0x18000c0006000300018000c0006000300018000c0006000300018000,0x7fff3fff9fffcfffe00000000000000000000000000000000000000,0x7fff3fff9fffcffff8000c0006000300018000c0006000300018000,1,0,1⟩,⟨1090781249,0x3fffe0000000000000000000000000000000001ffff,0x1044082204110208810440822041102088104408220411020881044,0x3df760000000000000000000000000000000001efbb,0x1044082204113df761044082204110208810440822041102089efbb,0,0,0⟩,⟨2181562498,0x7fffc0000000000007fffc0001ffff000000003fffe0000,0x80004000200010000800040002000100008000400020001000080,0x7fdfc0000000000007fdfc0001ff7f000000003fefe0000,0x8000407fdfc0100008000407fdfc0101ff7f004000203fefe0080,0,0,0⟩,⟨4363124996,0xffff8000000000000000000003fffe000000007fffc00000000,0x2100108008400420021001080084004200210010800840042002100,0xef7f8000000000000000000003bdfe0000000077bfc00000000,0x2100ef7f8840042002100108008403bdfe2100108077bfc42002100,0,0,0⟩,⟨8726249992,0x1ffff0000000000000000000000000000000000ffff8000000000000,0x4208210410820841042082104108208410420821041082084104208,0x1bdf70000000000000000000000000000000000defb8000000000000,0x1bdf72104108208410420821041082084104208defb9082084104208,1,0,1⟩,⟨17452499984,0xffff800000000000000000000000000000,0x84114208a1045082284114208a1045082284114208a104508228411,0xbdf7000000000000000000000000000000,0x84114208a104508228411bdf721045082284114208a104508228411,0,0,0⟩,⟨34904999968,0x1ffff0000000000000000000000000000000000,0x1082284114208a1045082284114208a1045082284114208a10450822,0xf7dd0000000000000000000000000000000000,0x1082284114208a1044f7dd84114208a1045082284114208a10450822,0,0,0⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 68719218687 16944988559 51774230128 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 68719218687 16944988559 51774230128 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 9 [(937168375,9)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 9) = true := by decide +kernel
lemma sub_131 : SubRefute 68719218687 9 :=
  prove_submat chk_131 (ball_cons sub_89 (ball_nil)) ok_131
def inpw_132 : List W := [⟨63,0xffffffffffffffff,0x30003000300030003000300030003000300030003000300030003,0xfffcfffcfffcfffc,0x3000300030003000300030003000300030003fffcfffcfffcfffc,266240,0,266240⟩,⟨258048,0xffffffffffff0000000000000000,0x1c001c001c001c001c001c001c001c001c001c001c001c001c001c,0xffe3ffe3ffe30000000000000000,0x1c001c001c001c001c001c001cffe3ffe3ffe3001c001c001c001c,0,0,0⟩,⟨16515072,0x0,0x7e007e007e007e007e007e007e007e007e007e007e007e007e007e0,0x0,0x7e007e007e007e007e007e007e007e007e007e007e007e007e007e0,0,0,0⟩,⟨1056964608,0xffffffffffff0000000000000000000000000000,0x38003800380038003800380038003800380038003800380038003800,0xc7ffc7ffc7ff0000000000000000000000000000,0x3800380038003800c7ffc7ffc7ff3800380038003800380038003800,0,0,0⟩,⟨67645734912,0xffffffffffffffff0000000000000000000000000000000000000000,0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000,0x3fff3fff3fff3fff0000000000000000000000000000000000000000,0x3fff3fff3fff3fffc000c000c000c000c000c000c000c000c000c000,65,0,65⟩,⟨1090785281,0xffff000000000000000000000000000000000000ffff,0x8240824082408240824082408240824082408240824082408240824,0xf7db000000000000000000000000000000000000f7db,0x82408240824f7db082408240824082408240824082408240824f7db,262208,0,262208⟩,⟨2181570562,0xffff000000000000ffff00000000ffff00000000ffff0000,0x400040004000400040004000400040004000400040004000400040,0xffbf000000000000ffbf00000000ffbf00000000ffbf0000,0x400040ffbf004000400040ffbf00400040ffbf00400040ffbf0040,0,0,0⟩,⟨4363141124,0xffff000000000000000000000000ffff00000000ffff00000000,0x10801080108010801080108010801080108010801080108010801080,0xef7f000000000000000000000000ef7f00000000ef7f00000000,0x1080ef7f108010801080108010801080ef7f10801080ef7f10801080,0,0,0⟩,⟨8726282248,0xffff000000000000000000000000000000000000ffff000000000000,0x21082108210821082108210821082108210821082108210821082108,0xdef7000000000000000000000000000000000000def7000000000000,0xdef7210821082108210821082108210821082108def7210821082108,4097,0,4097⟩,⟨17452564496,0xffff00000000000000000000000000000000,0x42114211421142114211421142114211421142114211421142114211,0xbdee00000000000000000000000000000000,0x42114211421142114211bdee42114211421142114211421142114211,0,0,0⟩,⟨34905128992,0xffff00000000ffff000000000000000000000000,0x84028402840284028402840284028402840284028402840284028402,0x7bfd000000007bfd000000000000000000000000,0x84028402840284027bfd840284027bfd840284028402840284028402,0,0,0⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 68719472703 16945143823 51774328880 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 68719472703 16945143823 51774328880 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(937390135,10),(1056694334,10),(59993190400,10),(67628687360,10)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 10) = true := by decide +kernel
lemma sub_132 : SubRefute 68719472703 10 :=
  prove_submat chk_132 (ball_cons sub_90 (ball_cons sub_95 (ball_cons sub_103 (ball_cons sub_110 (ball_nil))))) ok_132
def inpw_133 : List W := [⟨4032,0xfffffffff,0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f,0xfffc3fff0,0x3c000f0003c000f0003c000f0003c000f0003c000ffffc3fff0,1532495632209741192889776677327828926068980363917787136,0,1532495632209741192889776677327828926068980363917787136⟩,⟨258048,0x3fffffffffffff000000000,0x1c00070001c00070001c00070001c00070001c00070001c00070,0x3ff8fffe3fff8f000000000,0x1c00070001c00070001c00070001c3ff8fffe3fff8f001c00070,98103665705676713464663696677556969119377906640359522304,0,98103665705676713464663696677556969119377906640359522304⟩,⟨16515072,0x0,0x7e001f8007e001f8007e001f8007e001f8007e001f8007e001f80,0x0,0x7e001f8007e001f8007e001f8007e001f8007e001f8007e001f80,5938777654880437524731997005343775784076595695616,0,5938777654880437524731997005343775784076595695616⟩,⟨1056964608,0xfffffffffffffc0000000000000000000000,0x38000e00038000e00038000e00038000e00038000e00038000e000,0xc7fff1fffc7ffc0000000000000000000000,0x38000e00038000e000c7fff1fffc7ffce00038000e00038000e000,0,0,0⟩,⟨67645734912,0xffffffffffffffffff000000000000000000000000000000000000,0xc00030000c00030000c00030000c00030000c00030000c00030000,0x3fffcffff3fffcffff000000000000000000000000000000000000,0x3fffcffff3fffcffffc00030000c00030000c00030000c00030000,374144419162240735522608567211444443861849447858176,0,374144419162240735522608567211444443861849447858176⟩,⟨1090785344,0x3ffff000000000000000000000000000000000000,0x82442091082442091082442091082442091082442091082442091,0x3df6e000000000000000000000000000000000000,0x8244209108247df6e082442091082442091082442091082442091,98080094605864899160738577120239909439905714596216832064,0,98080094605864899160738577120239909439905714596216832064⟩,⟨2181570688,0xffffc0000000000000ffffc000000003ffff00003ffff,0x4000100004000100004000100004000100004000100004000100,0xffbfc0000000000000ffbfc000000003feff00003feff,0x4000100ffbfc0100004000100ffbfc010000403feff00403feff,22649195692254847347177398459523509587542016,0,22649195692254847347177398459523509587542016⟩,⟨4363141376,0x3ffff000000000000000000000000000ffffc0000ffffc0000,0x108004200108004200108004200108004200108004200108004200,0x3bdff000000000000000000000000000ef7fc0000ef7fc0000,0x10803bdff108004200108004200108004200ef7fc4200ef7fc4200,91343852333181432466958464559032026322039734272,0,91343852333181432466958464559032026322039734272⟩,⟨8726282752,0xffffc0000000000000000000000000000000000000000000000000,0x210888422210888422210888422210888422210888422210888422,0xdef740000000000000000000000000000000000000000000000000,0xdef748422210888422210888422210888422210888422210888422,1556814929538671309858304183718578119016371973576200193,0,1556814929538671309858304183718578119016371973576200193⟩,⟨17452565504,0x3ffff000000000000000000000000000,0x421110844421110844421110844421110844421110844421110844,0x2f7bb000000000000000000000000000,0x42111084442111084442112f7bb421110844421110844421110844,22649194342257664147767258439396216243486720,0,22649194342257664147767258439396216243486720⟩,⟨34905131008,0xffffc000000003ffff000000000000000000,0x840221008840221008840221008840221008840221008840221008,0x7bfdc000000001eff7000000000000000000,0x8402210088402210087bfde100884021eff7840221008840221008,99636155399108805306704730455622978942938868896738836480,0,99636155399108805306704730455622978942938868896738836480⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 68719476672 16945144192 51774332480 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242104905445728419432887721108854675488 11)).map (fun l => ⟨0, Nat.sub 3487278741881489313242104905445728419432887721108854675488 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 68719476672 16945144192 51774332480 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242104905445728419432887721108854675488 11 [(59993193920,11),(67628691328,11),(59978776000,10),(59993190400,10),(67612438400,10),(67628687360,10),(66537905984,10),(59978772480,9),(67612434432,9),(57797729600,9),(65431392000,9),(937393600,9),(1056698240,9),(42540628416,9),(50176125824,9),(59992968640,9),(64356331520,9),(67628437376,9),(33814345664,9),(57797726208,8),(65431388160,8),(922975680,8),(1040445312,8),(40359057728,8),(47994555136,8),(59978550720,8),(64340865024,8),(67612184448,8),(920350080,8),(25087968704,8),(25088061440,8),(32723437440,8)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133_p0 : ((rs_133).take 2).all (fn_133 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133_p1 : (((rs_133).drop 2).take 1).all (fn_133 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133_p2 : (((rs_133).drop 3).take 1).all (fn_133 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133_p3 : (((rs_133).drop 4).take 1).all (fn_133 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133_p4 : ((rs_133).drop 5).all (fn_133 11) = true := by decide +kernel
lemma ok_133 : (rs_133).all (fn_133 11) = true :=
  all_first rs_133 (fn_133 11) 2 ok_133_p0 (all_next rs_133 (fn_133 11) 2 1 ok_133_p1 (all_next rs_133 (fn_133 11) 3 1 ok_133_p2 (all_next rs_133 (fn_133 11) 4 1 ok_133_p3 (ok_133_p4))))
lemma sub_133 : SubRefute 68719476672 11 :=
  prove_submat chk_133 (ball_cons sub_121 (ball_cons sub_125 (ball_cons sub_101 (ball_cons sub_103 (ball_cons sub_108 (ball_cons sub_110 (ball_cons sub_123 (ball_cons sub_61 (ball_cons sub_64 (ball_cons sub_82 (ball_cons sub_83 (ball_cons sub_91 (ball_cons sub_96 (ball_cons sub_97 (ball_cons sub_98 (ball_cons sub_102 (ball_cons sub_106 (ball_cons sub_109 (ball_cons sub_119 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_53 (ball_cons sub_57 (ball_cons sub_58 (ball_cons sub_59 (ball_cons sub_60 (ball_cons sub_62 (ball_cons sub_63 (ball_cons sub_73 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_78 (ball_nil))))))))))))))))))))))))))))))))) ok_133
def inpw_134 : List W := [⟨63,0xffffffffffffffffffff,0x3000030000300003000030000300003000030000300003000030000300003000030000300003,0xffffcffffcffffcffffc,0x30000300003000030000300003000030000300003000030000300003ffffcffffcffffcffffc,5846006549410011822129914921943541945481342222336,0,5846006549410011822129914921943541945481342222336⟩,⟨4032,0xffffffffff00000000000000000000,0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,0xfffc3fffc300000000000000000000,0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003cfffc3fffc30003c0003c0003c0003c,99612210247648928956743436025668451335356075272929542144,0,99612210247648928956743436025668451335356075272929542144⟩,⟨258048,0xfffffffffffffff000000000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0,0xffe3fffe3fffe3f000000000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0ffe3fffe3fffe3f001c0001c0001c0001c0001c0001c0,23945242826029513411849172299223580994042798784118784,0,23945242826029513411849172299223580994042798784118784⟩,⟨16515072,0x0,0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e00,0x0,0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e00,99612210156305076539841089720980598799571162409530818560,0,99612210156305076539841089720980598799571162409530818560⟩,⟨1056964608,0xfffffffffffffff000000000000000000000000000000000000000000000,0x38000380003800038000380003800038000380003800038000380003800038000380003800038000,0xc7fffc7fffc7fff000000000000000000000000000000000000000000000,0x38000380003800038000c7fffc7fffc7fff380003800038000380003800038000380003800038000,0,0,0⟩,⟨67645734912,0xffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000,0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000,0x3ffff3ffff3ffff3ffff000000000000000000000000000000000000000000000000000000000000,0x3ffff3ffff3ffff3ffffc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000,99612210157710023485998516647085972710888138948040720385,0,99612210157710023485998516647085972710888138948040720385⟩,⟨1090785345,0xfffff0000000000000000000000000000000000000000000000000000000fffff,0x8244082440824408244082440824408244082440824408244082440824408244082440824408244,0xf7dbb0000000000000000000000000000000000000000000000000000000f7dbb,0x82440824408244f7dbb0824408244082440824408244082440824408244082440824408244f7dbb,98079714615417235470498525693317328148876405070192709632,0,98079714615417235470498525693317328148876405070192709632⟩,⟨2181570690,0xfffff000000000000000fffff0000000000fffff00000fffff0000000000fffff00000,0x400004000040000400004000040000400004000040000400004000040000400004000040000400,0xffbff000000000000000ffbff0000000000ffbff00000ffbff0000000000ffbff00000,0x40000400ffbff004000040000400ffbff0040000400ffbff00400ffbff0040000400ffbff00400,5847433797016338401962459918660512954843580596224,0,5847433797016338401962459918660512954843580596224⟩,⟨4363141380,0xfffff000000000000000000000000000000fffff00000fffff0000000000fffff0000000000,0x10800108001080010800108001080010800108001080010800108001080010800108001080010800,0xef7ff000000000000000000000000000000ef7ff00000ef7ff0000000000ef7ff0000000000,0x10800ef7ff108001080010800108001080010800ef7ff10800ef7ff1080010800ef7ff1080010800,91343852333181432387730302044767688728495783936,0,91343852333181432387730302044767688728495783936⟩,⟨8726282760,0xfffff0000000000000000000000000000000000000000000000000000000fffff000000000000000,0x21088210882108821088210882108821088210882108821088210882108821088210882108821088,0xdef770000000000000000000000000000000000000000000000000000000def77000000000000000,0xdef772108821088210882108821088210882108821088210882108821088def77210882108821088,1532495540865894302876547430550253405342575760573988928,0,1532495540865894302876547430550253405342575760573988928⟩,⟨17452565520,0xfffff00000000000000000000000000000000000000000000000000,0x42111421114211142111421114211142111421114211142111421114211142111421114211142111,0xbdeee00000000000000000000000000000000000000000000000000,0x4211142111421114211142111bdeee42111421114211142111421114211142111421114211142111,353893661597776002001909591729038939914240,0,353893661597776002001909591729038939914240⟩,⟨34905131040,0xfffff0000000000fffff0000000000000000000000000000000000000000,0x84022840228402284022840228402284022840228402284022840228402284022840228402284022,0x7bfdd00000000007bfdd0000000000000000000000000000000000000000,0x840228402284022840227bfdd84022840227bfdd8402284022840228402284022840228402284022,374144419156711147060143317175368453031918731001856,0,374144419156711147060143317175368453031918731001856⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 68719476735 16945144207 51774332528 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487254416555443822942766213733986892852007227527767656480 12)).map (fun l => ⟨0, Nat.sub 3487254416555443822942766213733986892852007227527767656480 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 68719476735 16945144207 51774332528 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487254416555443822942766213733986892852007227527767656480 12 [(1073741823,12),(59993193975,12),(67628691390,12),(68719476672,12),(937393655,11),(1056698302,11),(59978776055,11),(59993193920,11),(67612438462,11),(67628691328,11),(66537906045,11),(68719472703,11),(922975735,10),(937390135,10),(1040445374,10),(1056694334,10),(57797729653,10),(59978776000,10),(59993190400,10),(65431392060,10),(67612438400,10),(67628687360,10),(42540628455,10),(50176125870,10),(68702957631,10),(1039654781,10),(64356331579,10),(66537905984,10),(33814345695,10),(68719218687,10),(922972215,9),(1040441406,9)] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_134 (ball_cons sub_126 (ball_cons sub_128 (ball_cons sub_130 (ball_cons sub_133 (ball_cons sub_116 (ball_cons sub_118 (ball_cons sub_120 (ball_cons sub_121 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_129 (ball_cons sub_132 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_93 (ball_cons sub_95 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_103 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_110 (ball_cons sub_112 (ball_cons sub_113 (ball_cons sub_114 (ball_cons sub_117 (ball_cons sub_122 (ball_cons sub_123 (ball_cons sub_127 (ball_cons sub_131 (ball_cons sub_52 (ball_cons sub_56 (ball_nil))))))))))))))))))))))))))))))))) ok_134

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (16945144207 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124941__k13_aux

namespace PEqualNP.Outside.V_meta_124941__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [13, 7]⟩,
      ⟨GateOp.or, [6, 9]⟩,
      ⟨GateOp.or, [15, 8]⟩,
      ⟨GateOp.or, [16, 14]⟩,
      ⟨GateOp.or, [15, 10]⟩,
      ⟨GateOp.and, [18, 12]⟩,
      ⟨GateOp.or, [19, 3]⟩,
      ⟨GateOp.and, [16, 4]⟩,
      ⟨GateOp.or, [21, 20]⟩,
      ⟨GateOp.not, [22]⟩,
      ⟨GateOp.and, [23, 17]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124941__k13.Wit

open PEqualNP.Outside.V_meta_124941__k13.Wit in
theorem PEqualNP.Outside.V_meta_124941__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16945144207 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16945144207 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124941__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
