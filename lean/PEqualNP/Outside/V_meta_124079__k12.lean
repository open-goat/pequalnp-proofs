import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124079__k12
namespace Lower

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

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 29081037

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (29081037 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP

def tableClosed (M target ngoal cuts guard budget K : Nat) (ws : List W) : Bool :=
  ((ws.sublists.filter (okRoot cuts guard budget K)).map (fun l => (⟨0, Nat.sub budget (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal cuts guard K s.ls s.pz s.ws)

theorem verifiedTable (M target ngoal cuts guard budget K : Nat) (lanes : List (Nat × Nat)) (ws : List W)
    (checked : (checkNode M target ngoal cuts guard budget K lanes ws && tableClosed M target ngoal cuts guard budget K ws) = true)
    (small : ∀ v ∈ lanes, SubRefute v.1 (v.2 - 1)) : SubRefute M K :=
  prove_submat (Bool.and_eq_true_iff.mp checked).1 small (Bool.and_eq_true_iff.mp checked).2

def inputs0 : List W := [⟨0x7,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0xe0,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x700000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x100021,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨0x200042,0x381c0,0x9249,0x30180,0x31389,0x0,0x0,0x0⟩,⟨0x400084,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded0 : SubRefute 7340263 5 :=
  verifiedTable 0x7000e7 0x3000c5 0x400022 0x3ffff 0x0 0x0 5 [] inputs0 (by decide +kernel) ball_nil

def inputs1 : List W := [⟨0x15,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x2a0,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨0x1500000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x100021,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨0x400084,0xff0,0x88888,0x770,0x88778,0x0,0x0,0x0⟩,⟨0x1000210,0xf0000,0x55555,0xa0000,0xa5555,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded1 : SubRefute 22020789 5 :=
  verifiedTable 0x15002b5 0x1100085 0x400230 0xfffff 0x0 0x0 5 [] inputs1 (by decide +kernel) ball_nil

def inputs2 : List W := [⟨0x16,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x2c0,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0x1600000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x200042,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x400084,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x1000210,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded2 : SubRefute 23069398 5 :=
  verifiedTable 0x16002d6 0x12000c4 0x400212 0xfffff 0x0 0x0 5 [] inputs2 (by decide +kernel) ball_nil

def inputs3 : List W := [⟨0x17,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0x1700000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x100001,0x1c7,0x0,0x1c7,0x1c7,0x0,0x0,0x0⟩,⟨0x200002,0xe00,0x1249,0xc00,0x1c49,0x0,0x0,0x0⟩,⟨0x400004,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x1000010,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded3 : SubRefute 24117271 4 :=
  verifiedTable 0x1700017 0x1300005 0x400012 0x7fff 0x0 0x0 4 [] inputs3 (by decide +kernel) ball_nil

def inputs4 : List W := [⟨0x2e0,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0x1700000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x100020,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x200040,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x400080,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x1000200,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded4 : SubRefute 24117984 4 :=
  verifiedTable 0x17002e0 0x13000c0 0x400220 0x7fff 0x0 0x0 4 [] inputs4 (by decide +kernel) ball_nil

def inputs5 : List W := [⟨0x7,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xe0,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x21,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x42,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x84,0xcc,0x0,0xcc,0xcc,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded5 : SubRefute 231 3 :=
  verifiedTable 0xe7 0xc5 0x22 0xff 0x0 0x0 3 [] inputs5 (by decide +kernel) ball_nil

def inputs6 : List W := [⟨0x3,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x300000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x100021,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x200042,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded6 : SubRefute 3145827 3 :=
  verifiedTable 0x300063 0x300041 0x22 0xff 0x0 0x0 3 [] inputs6 (by decide +kernel) ball_nil

def inputs7 : List W := [⟨0x5,0xf,0x0,0xf,0xf,0x0,0x0,0x0⟩,⟨0xa0,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x500000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x100021,0xc3,0x55,0x82,0x96,0x0,0x0,0x0⟩,⟨0x400084,0x3c,0xaa,0x14,0x96,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded7 : SubRefute 5243045 3 :=
  verifiedTable 0x5000a5 0x100085 0x400020 0xff 0x0 0x0 3 [] inputs7 (by decide +kernel) ball_nil

def inputs8 : List W := [⟨0x6,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xc0,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x600000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x200042,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x400084,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded8 : SubRefute 6291654 3 :=
  verifiedTable 0x6000c6 0x2000c4 0x400002 0xff 0x0 0x0 3 [] inputs8 (by decide +kernel) ball_nil

def inputs9 : List W := [⟨0x7,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x700000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x100001,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x200002,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩,⟨0x400004,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded9 : SubRefute 7340039 3 :=
  verifiedTable 0x700007 0x300005 0x400002 0xff 0x0 0x0 3 [] inputs9 (by decide +kernel) ball_nil

def inputs10 : List W := [⟨0xe0,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x700000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x100020,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x200040,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x400080,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded10 : SubRefute 7340256 3 :=
  verifiedTable 0x7000e0 0x3000c0 0x400020 0xff 0x0 0x0 3 [] inputs10 (by decide +kernel) ball_nil

def inputs11 : List W := [⟨0x14,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x280,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0x1400000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x400084,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x1000210,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded11 : SubRefute 20972180 3 :=
  verifiedTable 0x1400294 0x1000084 0x400210 0x1ff 0x0 0x0 3 [] inputs11 (by decide +kernel) ball_nil

def inputs12 : List W := [⟨0x15,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1500000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x100001,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x400004,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1000010,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded12 : SubRefute 22020117 3 :=
  verifiedTable 0x1500015 0x1100005 0x400010 0xff 0x0 0x0 3 [] inputs12 (by decide +kernel) ball_nil

def inputs13 : List W := [⟨0x2a0,0x7,0xdb,0x4,0xdc,0x0,0x0,0x0⟩,⟨0x1500000,0x1f8,0x124,0xd8,0xdc,0x0,0x0,0x0⟩,⟨0x100020,0x38,0x49,0x30,0x71,0x0,0x0,0x0⟩,⟨0x400080,0x7,0x124,0x3,0x123,0x0,0x0,0x0⟩,⟨0x1000200,0x1c0,0x92,0x140,0x152,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded13 : SubRefute 22020768 3 :=
  verifiedTable 0x15002a0 0x1100080 0x400220 0x1ff 0x0 0x0 3 [] inputs13 (by decide +kernel) ball_nil

def inputs14 : List W := [⟨0x16,0x7,0xdb,0x4,0xdc,0x0,0x0,0x0⟩,⟨0x1600000,0x1f8,0x124,0xd8,0xdc,0x0,0x0,0x0⟩,⟨0x200002,0x38,0x49,0x30,0x71,0x0,0x0,0x0⟩,⟨0x400004,0x7,0x124,0x3,0x123,0x0,0x0,0x0⟩,⟨0x1000010,0x1c0,0x92,0x140,0x152,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded14 : SubRefute 23068694 3 :=
  verifiedTable 0x1600016 0x1200004 0x400012 0x1ff 0x0 0x0 3 [] inputs14 (by decide +kernel) ball_nil

def inputs15 : List W := [⟨0x2c0,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1600000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x200040,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x400080,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1000200,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded15 : SubRefute 23069376 3 :=
  verifiedTable 0x16002c0 0x12000c0 0x400200 0xff 0x0 0x0 3 [] inputs15 (by decide +kernel) ball_nil

def inputs16 : List W := [⟨0x17,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x40040001000000001000000,0x0,0x40040001000000001000000⟩,⟨0x2e0,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x1001000040000000040000,0x0,0x1001000040000000040000⟩,⟨0x1700000,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x40000000,0x0,0x40000000⟩,⟨0x100021,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0x41000040001000000001000,0x0,0x41000040001000000001000⟩,⟨0x200042,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0x41040000040000000040,0x0,0x41040000040000000040⟩,⟨0x400084,0xf83e0,0x421084210,0x781e0,0x42107c1f0,0x1000000000,0x0,0x1000000000⟩,⟨0x1000210,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0x1041041040000001,0x0,0x1041041040000001⟩]

set_option maxHeartbeats 0 in
theorem excluded16 : SubRefute 24118007 6 :=
  verifiedTable 0x17002f7 0x13000c5 0x400232 0x7ffffffff 0x820820820820820820820820 0x8a28a28a28a28a28a1860820 6 [(7340263,6),(22020789,6),(23069398,6),(24117271,5),(24117984,5),(231,4),(3145827,4),(5243045,4),(6291654,4),(7340039,4),(7340256,4),(20972180,4),(22020117,4),(22020768,4),(23068694,4),(23069376,4)] inputs16 (by decide +kernel) (ball_cons excluded0 (ball_cons excluded1 (ball_cons excluded2 (ball_cons excluded3 (ball_cons excluded4 (ball_cons excluded5 (ball_cons excluded6 (ball_cons excluded7 (ball_cons excluded8 (ball_cons excluded9 (ball_cons excluded10 (ball_cons excluded11 (ball_cons excluded12 (ball_cons excluded13 (ball_cons excluded14 (ball_cons excluded15 ball_nil))))))))))))))))

def inputs17 : List W := [⟨0x16,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x5800,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0x1600000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x200802,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x401004,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x1004010,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded17 : SubRefute 23091222 5 :=
  verifiedTable 0x1605816 0x1201804 0x404012 0xfffff 0x0 0x0 5 [] inputs17 (by decide +kernel) ball_nil

def inputs18 : List W := [⟨0x15,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x5400,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1500000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x100401,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x401004,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x1004010,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded18 : SubRefute 22041621 4 :=
  verifiedTable 0x1505415 0x1101405 0x404010 0x3ffff 0x0 0x0 4 [] inputs18 (by decide +kernel) ball_nil

def inputs19 : List W := [⟨0x6,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x1800,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x600000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x200802,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x401004,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded19 : SubRefute 6297606 3 :=
  verifiedTable 0x601806 0x201804 0x400002 0xff 0x0 0x0 3 [] inputs19 (by decide +kernel) ball_nil

def inputs20 : List W := [⟨0x14,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x5000,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0x1400000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x401004,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x1004010,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded20 : SubRefute 20992020 3 :=
  verifiedTable 0x1405014 0x1001004 0x404010 0x1ff 0x0 0x0 3 [] inputs20 (by decide +kernel) ball_nil

def inputs21 : List W := [⟨0x5400,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1500000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x100400,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x401000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1004000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded21 : SubRefute 22041600 3 :=
  verifiedTable 0x1505400 0x1101400 0x404000 0xff 0x0 0x0 3 [] inputs21 (by decide +kernel) ball_nil

def inputs22 : List W := [⟨0x5800,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1600000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x200800,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x401000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1004000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded22 : SubRefute 23091200 3 :=
  verifiedTable 0x1605800 0x1201800 0x404000 0xff 0x0 0x0 3 [] inputs22 (by decide +kernel) ball_nil

def inputs23 : List W := [⟨0x7,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x1c00,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x700000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x100401,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x200802,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩,⟨0x401004,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded23 : SubRefute 7347207 3 :=
  verifiedTable 0x701c07 0x301c05 0x400002 0x3fff 0x0 0x0 3 [] inputs23 (by decide +kernel) ball_nil

def inputs24 : List W := [⟨0x5c00,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0x1700000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x100400,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x200800,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x401000,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x1004000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded24 : SubRefute 24140800 3 :=
  verifiedTable 0x1705c00 0x1301c00 0x404000 0xfff 0x0 0x0 3 [] inputs24 (by decide +kernel) ball_nil

def inputs25 : List W := [⟨0x17,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x5c00,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0x1700000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x100401,0xf00f0f,0x0,0xf00f0f,0xf00f0f,0x41000040040001,0x0,0x41000040040001⟩,⟨0x200802,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0x41040000040,0x0,0x41040000040⟩,⟨0x401004,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x1004010,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded25 : SubRefute 24140823 6 :=
  verifiedTable 0x1705c17 0x1301c05 0x404012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(23091222,6),(22041621,5),(24117271,5),(6297606,4),(7340039,4),(20992020,4),(22020117,4),(22041600,4),(23068694,4),(23091200,4),(7347207,4),(24140800,4)] inputs25 (by decide +kernel) (ball_cons excluded17 (ball_cons excluded18 (ball_cons excluded3 (ball_cons excluded19 (ball_cons excluded9 (ball_cons excluded20 (ball_cons excluded12 (ball_cons excluded21 (ball_cons excluded14 (ball_cons excluded22 (ball_cons excluded23 (ball_cons excluded24 ball_nil))))))))))))

def inputs26 : List W := [⟨0x2a0,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x5400,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0x1500000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x100420,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x401080,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x1004200,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded26 : SubRefute 22042272 5 :=
  verifiedTable 0x15056a0 0x1101480 0x404220 0xfffff 0x0 0x0 5 [] inputs26 (by decide +kernel) ball_nil

def inputs27 : List W := [⟨0x2c0,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x5800,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1600000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x200840,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x401080,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x1004200,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded27 : SubRefute 23091904 4 :=
  verifiedTable 0x1605ac0 0x12018c0 0x404200 0x3ffff 0x0 0x0 4 [] inputs27 (by decide +kernel) ball_nil

def inputs28 : List W := [⟨0xa0,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x1400,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x500000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x100420,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x401080,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded28 : SubRefute 5248160 3 :=
  verifiedTable 0x5014a0 0x101480 0x400020 0xff 0x0 0x0 3 [] inputs28 (by decide +kernel) ball_nil

def inputs29 : List W := [⟨0x280,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x5000,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0x1400000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x401080,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x1004200,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded29 : SubRefute 20992640 3 :=
  verifiedTable 0x1405280 0x1001080 0x404200 0x1ff 0x0 0x0 3 [] inputs29 (by decide +kernel) ball_nil

def inputs30 : List W := [⟨0xe0,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x1c00,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x700000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x100420,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x200840,0x30c3,0x0,0x30c3,0x30c3,0x0,0x0,0x0⟩,⟨0x401080,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded30 : SubRefute 7347424 3 :=
  verifiedTable 0x701ce0 0x301cc0 0x400020 0x3fff 0x0 0x0 3 [] inputs30 (by decide +kernel) ball_nil

def inputs31 : List W := [⟨0x2e0,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x5c00,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0x1700000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x100420,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x200840,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x41040040001,0x0,0x41040040001⟩,⟨0x401080,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x1004200,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded31 : SubRefute 24141536 6 :=
  verifiedTable 0x1705ee0 0x1301cc0 0x404220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(22042272,6),(23091904,5),(24117984,5),(5248160,4),(7340256,4),(20992640,4),(22020768,4),(22041600,4),(23069376,4),(23091200,4),(7347424,4),(24140800,4)] inputs31 (by decide +kernel) (ball_cons excluded26 (ball_cons excluded27 (ball_cons excluded4 (ball_cons excluded28 (ball_cons excluded10 (ball_cons excluded29 (ball_cons excluded13 (ball_cons excluded21 (ball_cons excluded15 (ball_cons excluded22 (ball_cons excluded30 (ball_cons excluded24 ball_nil))))))))))))

def inputs32 : List W := [⟨0x7,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0xe0,0xfc0,0x2492492,0xb40,0x2492b52,0x0,0x0,0x0⟩,⟨0x1c00,0x1ff000,0x0,0x1ff000,0x1ff000,0x0,0x0,0x0⟩,⟨0x700000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x100421,0xe07007,0x2492492,0xa05005,0x2a95495,0x0,0x0,0x0⟩,⟨0x200842,0x70381c0,0x1249249,0x6030180,0x6271389,0x0,0x0,0x0⟩,⟨0x401084,0x1c0e38,0x4924924,0xc0618,0x48e471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded32 : SubRefute 7347431 5 :=
  verifiedTable 0x701ce7 0x301cc5 0x400022 0x7ffffff 0x0 0x0 5 [] inputs32 (by decide +kernel) ball_nil

def inputs33 : List W := [⟨0x13,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨0x260,0x3e0,0x318c6318c,0x260,0x318c6326c,0x0,0x0,0x0⟩,⟨0x4c00,0xffc00,0x421084210,0x7bc00,0x42107be10,0x0,0x0,0x0⟩,⟨0x1300000,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0x0,0x0,0x0⟩,⟨0x100421,0x1f07c1f,0x108421084,0x1b06c1b,0x109b26c9b,0x0,0x0,0x0⟩,⟨0x200842,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨0x1004210,0x7c0000000,0x6b5ad6b5a,0x140000000,0x175ad6b5a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded33 : SubRefute 19943027 5 :=
  verifiedTable 0x1304e73 0x1300c41 0x4232 0x7ffffffff 0x0 0x0 5 [] inputs33 (by decide +kernel) ball_nil

def inputs34 : List W := [⟨0x15,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨0x2a0,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0x0,0x0,0x0⟩,⟨0x5400,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨0x1500000,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨0x100421,0x3e0f801f,0x84210842,0x3a0e801d,0xba2e885d,0x0,0x0,0x0⟩,⟨0x401084,0x1f07fe0,0x421084210,0xf03de0,0x420f83df0,0x0,0x0,0x0⟩,⟨0x1004210,0x7c0000000,0x35ad6b5ad,0x480000000,0x49ad6b5ad,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded34 : SubRefute 22042293 5 :=
  verifiedTable 0x15056b5 0x1101485 0x404230 0x7ffffffff 0x0 0x0 5 [] inputs34 (by decide +kernel) ball_nil

def inputs35 : List W := [⟨0x16,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨0x2c0,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨0x5800,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨0x1600000,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨0x200842,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨0x401084,0x1f07c1f,0x421084210,0xf03c0f,0x420f83e0f,0x0,0x0,0x0⟩,⟨0x1004210,0x7c0000000,0x39ce739ce,0x440000000,0x45ce739ce,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded35 : SubRefute 23091926 5 :=
  verifiedTable 0x1605ad6 0x12018c4 0x404212 0x7ffffffff 0x0 0x0 5 [] inputs35 (by decide +kernel) ball_nil

def inputs36 : List W := [⟨0x17,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x40001000,0x0,0x40001000⟩,⟨0x2e0,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x40000000040,0x0,0x40000000040⟩,⟨0x5c00,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x1001040001,0x0,0x1001040001⟩,⟨0x1700000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x0,0x0,0x0⟩,⟨0x100421,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,0x40000041000000000,0x0,0x40000041000000000⟩,⟨0x200842,0x3f000fc003f000,0x41041041041041,0x3e000f8003e000,0x7e041f8107e041,0x1000000041000000,0x0,0x1000000041000000⟩,⟨0x401084,0x3f000fc0fc0,0x820820820820820,0x1f0007c07c0,0x82081f8207e07e0,0x40000000000000,0x0,0x40000000000000⟩,⟨0x1004210,0xfc0000000000000,0x69a69a69a69a69a,0x940000000000000,0x95a69a69a69a69a,0x1000000040000,0x0,0x1000000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded36 : SubRefute 24141559 8 :=
  verifiedTable 0x1705ef7 0x1301cc5 0x404232 0xfffffffffffffff 0x820820820820820820 0x8a28a28a28a28a1861 8 [(24118007,7),(24140823,7),(24141536,7),(7340263,6),(22020789,6),(22042272,6),(23069398,6),(23091222,6),(7347431,6),(19943027,6),(22042293,6),(23091926,6)] inputs36 (by decide +kernel) (ball_cons excluded16 (ball_cons excluded25 (ball_cons excluded31 (ball_cons excluded0 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded32 (ball_cons excluded33 (ball_cons excluded34 (ball_cons excluded35 ball_nil))))))))))))

def inputs37 : List W := [⟨0x14,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x280,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xa0000,0xfc0,0x0,0xfc0,0xfc0,0x0,0x0,0x0⟩,⟨0x1400000,0x7000,0x4924,0x3000,0x3924,0x0,0x0,0x0⟩,⟨0x420084,0x1ff,0x4924,0xdb,0x48db,0x0,0x0,0x0⟩,⟨0x1080210,0x7e00,0x36db,0x4800,0x48db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded37 : SubRefute 21627540 4 :=
  verifiedTable 0x14a0294 0x10a0084 0x400210 0x7fff 0x0 0x0 4 [] inputs37 (by decide +kernel) ball_nil

def inputs38 : List W := [⟨0x2a0,0x7,0x1b6db,0x4,0x1b6dc,0x0,0x0,0x0⟩,⟨0xa8000,0xff8,0x0,0xff8,0xff8,0x0,0x0,0x0⟩,⟨0x1500000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x108020,0x7038,0x9249,0x6030,0xe271,0x0,0x0,0x0⟩,⟨0x420080,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x1080200,0x38e00,0x12492,0x28a00,0x2aa92,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded38 : SubRefute 22708896 4 :=
  verifiedTable 0x15a82a0 0x11a8080 0x400220 0x3ffff 0x0 0x0 4 [] inputs38 (by decide +kernel) ball_nil

def inputs39 : List W := [⟨0xa0,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x28000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x500000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x108020,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x420080,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded39 : SubRefute 5406880 3 :=
  verifiedTable 0x5280a0 0x128080 0x400020 0xff 0x0 0x0 3 [] inputs39 (by decide +kernel) ball_nil

def inputs40 : List W := [⟨0x14,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xa0000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1400000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x420004,0xf,0xaa,0x5,0xa5,0x0,0x0,0x0⟩,⟨0x1080010,0xf0,0x55,0xa0,0xa5,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded40 : SubRefute 21626900 3 :=
  verifiedTable 0x14a0014 0x10a0004 0x400010 0xff 0x0 0x0 3 [] inputs40 (by decide +kernel) ball_nil

def inputs41 : List W := [⟨0x280,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xa0000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1400000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x420080,0xf,0xaa,0x5,0xa5,0x0,0x0,0x0⟩,⟨0x1080200,0xf0,0x55,0xa0,0xa5,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded41 : SubRefute 21627520 3 :=
  verifiedTable 0x14a0280 0x10a0080 0x400200 0xff 0x0 0x0 3 [] inputs41 (by decide +kernel) ball_nil

def inputs42 : List W := [⟨0x5,0xf,0x0,0xf,0xf,0x0,0x0,0x0⟩,⟨0xa0,0x30,0x555,0x20,0x565,0x0,0x0,0x0⟩,⟨0x28000,0x3c0,0x0,0x3c0,0x3c0,0x0,0x0,0x0⟩,⟨0x500000,0xc00,0xaaa,0x400,0x6aa,0x0,0x0,0x0⟩,⟨0x108021,0xcc3,0x555,0x882,0x996,0x0,0x0,0x0⟩,⟨0x420084,0x33c,0xaaa,0x114,0x996,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded42 : SubRefute 5406885 3 :=
  verifiedTable 0x5280a5 0x128085 0x400020 0xfff 0x0 0x0 3 [] inputs42 (by decide +kernel) ball_nil

def inputs43 : List W := [⟨0x15,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xa8000,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x1500000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x108001,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x420004,0xcc,0x2aaa,0x44,0x2a66,0x0,0x0,0x0⟩,⟨0x1080010,0x3300,0x1555,0x2200,0x2655,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded43 : SubRefute 22708245 3 :=
  verifiedTable 0x15a8015 0x11a8005 0x400010 0x3fff 0x0 0x0 3 [] inputs43 (by decide +kernel) ball_nil

def inputs44 : List W := [⟨0x15,0xff,0x11111111,0xee,0x111111ee,0x40040001001000,0x0,0x40040001001000⟩,⟨0x2a0,0xf00,0x66666666,0x900,0x66666966,0x40001001000000000,0x0,0x40001001000000000⟩,⟨0xa8000,0xfff000,0x0,0xfff000,0xfff000,0x41000040040001,0x0,0x41000040040001⟩,⟨0x1500000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x108021,0xf00f00f,0x22222222,0xd00d00d,0x2d22d22d,0x41040000040,0x0,0x41040000040⟩,⟨0x420084,0xf0ff0,0x88888888,0x70770,0x88878778,0x0,0x0,0x0⟩,⟨0x1080210,0xf0f00000,0x55555555,0xa0a00000,0xa5a55555,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded44 : SubRefute 22708917 6 :=
  verifiedTable 0x15a82b5 0x11a8085 0x400230 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(22020789,6),(21627540,5),(22708896,5),(5243045,4),(5406880,4),(20972180,4),(21626900,4),(21627520,4),(22020117,4),(22020768,4),(5406885,4),(22708245,4)] inputs44 (by decide +kernel) (ball_cons excluded1 (ball_cons excluded37 (ball_cons excluded38 (ball_cons excluded7 (ball_cons excluded39 (ball_cons excluded11 (ball_cons excluded40 (ball_cons excluded41 (ball_cons excluded12 (ball_cons excluded13 (ball_cons excluded42 (ball_cons excluded43 ball_nil))))))))))))

def inputs45 : List W := [⟨0x16,0x7,0x1b6db,0x4,0x1b6dc,0x0,0x0,0x0⟩,⟨0xb0000,0xff8,0x0,0xff8,0xff8,0x0,0x0,0x0⟩,⟨0x1600000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x210002,0x7038,0x9249,0x6030,0xe271,0x0,0x0,0x0⟩,⟨0x420004,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x1080010,0x38e00,0x12492,0x28a00,0x2aa92,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded45 : SubRefute 23789590 4 :=
  verifiedTable 0x16b0016 0x12b0004 0x400012 0x3ffff 0x0 0x0 4 [] inputs45 (by decide +kernel) ball_nil

def inputs46 : List W := [⟨0x6,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x30000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x600000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x210002,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x420004,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded46 : SubRefute 6488070 3 :=
  verifiedTable 0x630006 0x230004 0x400002 0xff 0x0 0x0 3 [] inputs46 (by decide +kernel) ball_nil

def inputs47 : List W := [⟨0x6,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0xc0,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x30000,0x3c0,0x0,0x3c0,0x3c0,0x0,0x0,0x0⟩,⟨0x600000,0xc00,0xaaa,0x400,0x6aa,0x0,0x0,0x0⟩,⟨0x210042,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩,⟨0x420084,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded47 : SubRefute 6488262 3 :=
  verifiedTable 0x6300c6 0x2300c4 0x400002 0xfff 0x0 0x0 3 [] inputs47 (by decide +kernel) ball_nil

def inputs48 : List W := [⟨0x2c0,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xb0000,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x1600000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x210040,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x420080,0xcc,0x2aaa,0x44,0x2a66,0x0,0x0,0x0⟩,⟨0x1080200,0x3300,0x1555,0x2200,0x2655,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded48 : SubRefute 23790272 3 :=
  verifiedTable 0x16b02c0 0x12b00c0 0x400200 0x3fff 0x0 0x0 3 [] inputs48 (by decide +kernel) ball_nil

def inputs49 : List W := [⟨0x16,0xf,0x33333333,0xc,0x3333333c,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x2c0,0xff0,0x44444444,0xbb0,0x44444bb4,0x1001001001000,0x0,0x1001001001000⟩,⟨0xb0000,0xfff000,0x0,0xfff000,0xfff000,0x41000040040001,0x0,0x41000040040001⟩,⟨0x1600000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x210042,0xf00f0f0,0x11111111,0xe00e0e0,0x1e11e1e1,0x41040000040,0x0,0x41040000040⟩,⟨0x420084,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x1080210,0xf0f00000,0x66666666,0x90900000,0x96966666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded49 : SubRefute 23790294 6 :=
  verifiedTable 0x16b02d6 0x12b00c4 0x400212 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(23069398,6),(21627540,5),(23789590,5),(6291654,4),(6488070,4),(20972180,4),(21626900,4),(21627520,4),(23068694,4),(23069376,4),(6488262,4),(23790272,4)] inputs49 (by decide +kernel) (ball_cons excluded2 (ball_cons excluded37 (ball_cons excluded45 (ball_cons excluded8 (ball_cons excluded46 (ball_cons excluded11 (ball_cons excluded40 (ball_cons excluded41 (ball_cons excluded14 (ball_cons excluded15 (ball_cons excluded47 (ball_cons excluded48 ball_nil))))))))))))

def inputs50 : List W := [⟨0x7,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0xe0,0xfc0,0x2492492,0xb40,0x2492b52,0x0,0x0,0x0⟩,⟨0x38000,0x1ff000,0x0,0x1ff000,0x1ff000,0x0,0x0,0x0⟩,⟨0x700000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x108021,0xe07007,0x2492492,0xa05005,0x2a95495,0x0,0x0,0x0⟩,⟨0x210042,0x70381c0,0x1249249,0x6030180,0x6271389,0x0,0x0,0x0⟩,⟨0x420084,0x1c0e38,0x4924924,0xc0618,0x48e471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded50 : SubRefute 7569639 5 :=
  verifiedTable 0x7380e7 0x3380c5 0x400022 0x7ffffff 0x0 0x0 5 [] inputs50 (by decide +kernel) ball_nil

def inputs51 : List W := [⟨0x17,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨0x2e0,0xff00,0xcccccccc,0x3300,0xcccc33cc,0x0,0x0,0x0⟩,⟨0xb8000,0xffff0000,0x0,0xffff0000,0xffff0000,0x0,0x0,0x0⟩,⟨0x8021,0xf000f,0x44444444,0xb000b,0x444b444b,0x0,0x0,0x0⟩,⟨0x10042,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨0x20084,0xf00f0f0,0x0,0xf00f0f0,0xf00f0f0,0x0,0x0,0x0⟩,⟨0x80210,0xf0000000,0xaaaaaaaa,0x50000000,0x5aaaaaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded51 : SubRefute 754423 4 :=
  verifiedTable 0xb82f7 0xb80c5 0x232 0xffffffff 0x0 0x0 4 [] inputs51 (by decide +kernel) ball_nil

def inputs52 : List W := [⟨0x13,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨0x260,0xf0,0xcccccccc,0x30,0xcccccc3c,0x0,0x0,0x0⟩,⟨0x98000,0xfff00,0x0,0xfff00,0xfff00,0x0,0x0,0x0⟩,⟨0x1300000,0xfff00000,0x0,0xfff00000,0xfff00000,0x0,0x0,0x0⟩,⟨0x108021,0xf00f0f,0x44444444,0xb00b0b,0x44b44b4b,0x0,0x0,0x0⟩,⟨0x210042,0xf00f0f0,0x11111111,0xe00e0e0,0x1e11e1e1,0x0,0x0,0x0⟩,⟨0x1080210,0xf00f0000,0xaaaaaaaa,0x50050000,0x5aa5aaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded52 : SubRefute 20546163 4 :=
  verifiedTable 0x1398273 0x1398041 0x232 0xffffffff 0x0 0x0 4 [] inputs52 (by decide +kernel) ball_nil

def inputs53 : List W := [⟨0x17,0x3f,0x36db6db,0x24,0x36db6e4,0x0,0x0,0x0⟩,⟨0xb8000,0x3ffc0,0x0,0x3ffc0,0x3ffc0,0x0,0x0,0x0⟩,⟨0x1700000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108001,0x1c01c7,0x0,0x1c01c7,0x1c01c7,0x0,0x0,0x0⟩,⟨0x210002,0xe00e00,0x1249249,0xc00c00,0x1c49c49,0x0,0x0,0x0⟩,⟨0x420004,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x1080010,0x7038000,0x2492492,0x5028000,0x54aa492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded53 : SubRefute 24870935 4 :=
  verifiedTable 0x17b8017 0x13b8005 0x400012 0x7ffffff 0x0 0x0 4 [] inputs53 (by decide +kernel) ball_nil

def inputs54 : List W := [⟨0x2e0,0x3f,0x36db6db,0x24,0x36db6e4,0x0,0x0,0x0⟩,⟨0xb8000,0x3ffc0,0x0,0x3ffc0,0x3ffc0,0x0,0x0,0x0⟩,⟨0x1700000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108020,0x1c01c0,0x1249249,0x180180,0x1389389,0x0,0x0,0x0⟩,⟨0x210040,0xe00e07,0x0,0xe00e07,0xe00e07,0x0,0x0,0x0⟩,⟨0x420080,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x1080200,0x7038000,0x2492492,0x5028000,0x54aa492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded54 : SubRefute 24871648 4 :=
  verifiedTable 0x17b82e0 0x13b80c0 0x400220 0x7ffffff 0x0 0x0 4 [] inputs54 (by decide +kernel) ball_nil

def inputs55 : List W := [⟨0x17,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x40000040001000000000000,0x0,0x40000040001000000000000⟩,⟨0x2e0,0xffc00,0x318c6318c6318c,0x9cc00,0x318c6318c9cd8c,0x1000001040000000000000,0x0,0x1000001040000000000000⟩,⟨0xb8000,0xfffff00000,0x0,0xfffff00000,0xfffff00000,0x41000000041041000,0x0,0x41000000041041000⟩,⟨0x1700000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1000000000000000000,0x0,0x1000000000000000000⟩,⟨0x108021,0x1f0001f0001f,0x10842108421084,0x1b0001b0001b,0x109b2109b2109b,0x40040040000040,0x0,0x40040040000040⟩,⟨0x210042,0x3e0003e007c00,0x4210842108421,0x3c0003c007800,0x7c1087c10f821,0x1040001000001,0x0,0x1040001000001⟩,⟨0x420084,0x7c00f83e0,0x42108421084210,0x3c00781e0,0x421083e107c1f0,0x40000000000000000000,0x0,0x40000000000000000000⟩,⟨0x1080210,0x7c00f800000000,0x294a5294a5294a,0x5400a800000000,0x554aaa94a5294a,0x1000040000,0x0,0x1000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded55 : SubRefute 24871671 7 :=
  verifiedTable 0x17b82f7 0x13b80c5 0x400232 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a1861860820 7 [(22708917,7),(23790294,7),(24118007,7),(7340263,6),(22020789,6),(23069398,6),(7569639,6),(21627540,5),(22708896,5),(23789590,5),(24117271,5),(24117984,5),(754423,5),(20546163,5),(24870935,5),(24871648,5)] inputs55 (by decide +kernel) (ball_cons excluded44 (ball_cons excluded49 (ball_cons excluded16 (ball_cons excluded0 (ball_cons excluded1 (ball_cons excluded2 (ball_cons excluded50 (ball_cons excluded37 (ball_cons excluded38 (ball_cons excluded45 (ball_cons excluded3 (ball_cons excluded4 (ball_cons excluded51 (ball_cons excluded52 (ball_cons excluded53 (ball_cons excluded54 ball_nil))))))))))))))))

def inputs56 : List W := [⟨0x280,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x5000,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xa0000,0xfc0,0x0,0xfc0,0xfc0,0x0,0x0,0x0⟩,⟨0x1400000,0x7000,0x4924,0x3000,0x3924,0x0,0x0,0x0⟩,⟨0x421080,0x1ff,0x4924,0xdb,0x48db,0x0,0x0,0x0⟩,⟨0x1084200,0x7e00,0x36db,0x4800,0x48db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded56 : SubRefute 21648000 4 :=
  verifiedTable 0x14a5280 0x10a1080 0x404200 0x7fff 0x0 0x0 4 [] inputs56 (by decide +kernel) ball_nil

def inputs57 : List W := [⟨0x5000,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xa0000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1400000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x421000,0xf,0xaa,0x5,0xa5,0x0,0x0,0x0⟩,⟨0x1084000,0xf0,0x55,0xa0,0xa5,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded57 : SubRefute 21647360 3 :=
  verifiedTable 0x14a5000 0x10a1000 0x404000 0xff 0x0 0x0 3 [] inputs57 (by decide +kernel) ball_nil

def inputs58 : List W := [⟨0xa0,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x1400,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x28000,0x3c0,0x0,0x3c0,0x3c0,0x0,0x0,0x0⟩,⟨0x500000,0xc00,0xaaa,0x400,0x6aa,0x0,0x0,0x0⟩,⟨0x108420,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩,⟨0x421080,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded58 : SubRefute 5412000 3 :=
  verifiedTable 0x5294a0 0x129480 0x400020 0xfff 0x0 0x0 3 [] inputs58 (by decide +kernel) ball_nil

def inputs59 : List W := [⟨0x5400,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xa8000,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x1500000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x108400,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x421000,0xcc,0x2aaa,0x44,0x2a66,0x0,0x0,0x0⟩,⟨0x1084000,0x3300,0x1555,0x2200,0x2655,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded59 : SubRefute 22729728 3 :=
  verifiedTable 0x15ad400 0x11a9400 0x404000 0x3fff 0x0 0x0 3 [] inputs59 (by decide +kernel) ball_nil

def inputs60 : List W := [⟨0x2a0,0xf,0x33333333,0xc,0x3333333c,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x5400,0xff0,0x44444444,0xbb0,0x44444bb4,0x1001001001000,0x0,0x1001001001000⟩,⟨0xa8000,0xfff000,0x0,0xfff000,0xfff000,0x41000040040001,0x0,0x41000040040001⟩,⟨0x1500000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x108420,0xf00f0f0,0x11111111,0xe00e0e0,0x1e11e1e1,0x41040000040,0x0,0x41040000040⟩,⟨0x421080,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x1084200,0xf0f00000,0x66666666,0x90900000,0x96966666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded60 : SubRefute 22730400 6 :=
  verifiedTable 0x15ad6a0 0x11a9480 0x404220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(22042272,6),(21648000,5),(22708896,5),(5248160,4),(5406880,4),(20992640,4),(21627520,4),(21647360,4),(22020768,4),(22041600,4),(5412000,4),(22729728,4)] inputs60 (by decide +kernel) (ball_cons excluded26 (ball_cons excluded56 (ball_cons excluded38 (ball_cons excluded28 (ball_cons excluded39 (ball_cons excluded29 (ball_cons excluded41 (ball_cons excluded57 (ball_cons excluded13 (ball_cons excluded21 (ball_cons excluded58 (ball_cons excluded59 ball_nil))))))))))))

def inputs61 : List W := [⟨0x14,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x5000,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xa0000,0xfc0,0x0,0xfc0,0xfc0,0x0,0x0,0x0⟩,⟨0x1400000,0x7000,0x4924,0x3000,0x3924,0x0,0x0,0x0⟩,⟨0x421004,0x1ff,0x4924,0xdb,0x48db,0x0,0x0,0x0⟩,⟨0x1084010,0x7e00,0x36db,0x4800,0x48db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded61 : SubRefute 21647380 4 :=
  verifiedTable 0x14a5014 0x10a1004 0x404010 0x7fff 0x0 0x0 4 [] inputs61 (by decide +kernel) ball_nil

def inputs62 : List W := [⟨0x6,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x1800,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x30000,0x3c0,0x0,0x3c0,0x3c0,0x0,0x0,0x0⟩,⟨0x600000,0xc00,0xaaa,0x400,0x6aa,0x0,0x0,0x0⟩,⟨0x210802,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩,⟨0x421004,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded62 : SubRefute 6494214 3 :=
  verifiedTable 0x631806 0x231804 0x400002 0xfff 0x0 0x0 3 [] inputs62 (by decide +kernel) ball_nil

def inputs63 : List W := [⟨0x5800,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xb0000,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x1600000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x210800,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x421000,0xcc,0x2aaa,0x44,0x2a66,0x0,0x0,0x0⟩,⟨0x1084000,0x3300,0x1555,0x2200,0x2655,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded63 : SubRefute 23812096 3 :=
  verifiedTable 0x16b5800 0x12b1800 0x404000 0x3fff 0x0 0x0 3 [] inputs63 (by decide +kernel) ball_nil

def inputs64 : List W := [⟨0x16,0xf,0x33333333,0xc,0x3333333c,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x5800,0xff0,0x44444444,0xbb0,0x44444bb4,0x1001001001000,0x0,0x1001001001000⟩,⟨0xb0000,0xfff000,0x0,0xfff000,0xfff000,0x41000040040001,0x0,0x41000040040001⟩,⟨0x1600000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x210802,0xf00f0f0,0x11111111,0xe00e0e0,0x1e11e1e1,0x41040000040,0x0,0x41040000040⟩,⟨0x421004,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x1084010,0xf0f00000,0x66666666,0x90900000,0x96966666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded64 : SubRefute 23812118 6 :=
  verifiedTable 0x16b5816 0x12b1804 0x404012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(23091222,6),(21647380,5),(23789590,5),(6297606,4),(6488070,4),(20992020,4),(21626900,4),(21647360,4),(23068694,4),(23091200,4),(6494214,4),(23812096,4)] inputs64 (by decide +kernel) (ball_cons excluded17 (ball_cons excluded61 (ball_cons excluded45 (ball_cons excluded19 (ball_cons excluded46 (ball_cons excluded20 (ball_cons excluded40 (ball_cons excluded57 (ball_cons excluded14 (ball_cons excluded22 (ball_cons excluded62 (ball_cons excluded63 ball_nil))))))))))))

def inputs65 : List W := [⟨0x13,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨0x260,0x3e0,0x318c6318c,0x260,0x318c6326c,0x0,0x0,0x0⟩,⟨0x4c00,0xffc00,0x421084210,0x7bc00,0x42107be10,0x0,0x0,0x0⟩,⟨0x98000,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0x0,0x0,0x0⟩,⟨0x8421,0x1f07c1f,0x108421084,0x1b06c1b,0x109b26c9b,0x0,0x0,0x0⟩,⟨0x10842,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨0x84210,0x7c0000000,0x6b5ad6b5a,0x140000000,0x175ad6b5a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded65 : SubRefute 642675 5 :=
  verifiedTable 0x9ce73 0x98c41 0x4232 0x7ffffffff 0x0 0x0 5 [] inputs65 (by decide +kernel) ball_nil

def inputs66 : List W := [⟨0x13,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨0x260,0x3e0,0x6318c,0x260,0x6326c,0x0,0x0,0x0⟩,⟨0x4c00,0xffc00,0x84210,0x7bc00,0x7be10,0x0,0x0,0x0⟩,⟨0x421,0x7c1f,0x21084,0x6c1b,0x26c9b,0x0,0x0,0x0⟩,⟨0x842,0xf83e0,0x8421,0xf03c0,0xf07c1,0x0,0x0,0x0⟩,⟨0x4210,0x0,0xd6b5a,0x0,0xd6b5a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded66 : SubRefute 20083 4 :=
  verifiedTable 0x4e73 0xc41 0x4232 0xfffff 0x0 0x0 4 [] inputs66 (by decide +kernel) ball_nil

def inputs67 : List W := [⟨0x3,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0xc00,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x421,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x842,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded67 : SubRefute 3171 3 :=
  verifiedTable 0xc63 0xc41 0x22 0xff 0x0 0x0 3 [] inputs67 (by decide +kernel) ball_nil

def inputs68 : List W := [⟨0x3,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x18000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x8021,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x10042,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded68 : SubRefute 98403 3 :=
  verifiedTable 0x18063 0x18041 0x22 0xff 0x0 0x0 3 [] inputs68 (by decide +kernel) ball_nil

def inputs69 : List W := [⟨0x3,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0xc00,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x18000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x8421,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩,⟨0x10842,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded69 : SubRefute 101475 3 :=
  verifiedTable 0x18c63 0x18c41 0x22 0xfff 0x0 0x0 3 [] inputs69 (by decide +kernel) ball_nil

def inputs70 : List W := [⟨0x13,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x260,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨0x98000,0xfff00,0x0,0xfff00,0xfff00,0x0,0x0,0x0⟩,⟨0x8021,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨0x10042,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x80210,0xf0000,0xaaaaa,0x50000,0x5aaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded70 : SubRefute 623219 3 :=
  verifiedTable 0x98273 0x98041 0x232 0xfffff 0x0 0x0 3 [] inputs70 (by decide +kernel) ball_nil

def inputs71 : List W := [⟨0x3,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0xc00,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x300000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x100421,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩,⟨0x200842,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded71 : SubRefute 3148899 3 :=
  verifiedTable 0x300c63 0x300c41 0x22 0xfff 0x0 0x0 3 [] inputs71 (by decide +kernel) ball_nil

def inputs72 : List W := [⟨0x3,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0x18000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x300000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x108021,0x333,0xaaa,0x111,0x999,0x0,0x0,0x0⟩,⟨0x210042,0xccc,0x555,0x888,0x999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded72 : SubRefute 3244131 3 :=
  verifiedTable 0x318063 0x318041 0x22 0xfff 0x0 0x0 3 [] inputs72 (by decide +kernel) ball_nil

def inputs73 : List W := [⟨0x13,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x260,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨0x1300000,0xfff00,0x0,0xfff00,0xfff00,0x0,0x0,0x0⟩,⟨0x100021,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨0x200042,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x1000210,0xf0000,0xaaaaa,0x50000,0x5aaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded73 : SubRefute 19923571 3 :=
  verifiedTable 0x1300273 0x1300041 0x232 0xfffff 0x0 0x0 3 [] inputs73 (by decide +kernel) ball_nil

def inputs74 : List W := [⟨0x3,0x3,0x5555,0x2,0x5556,0x0,0x0,0x0⟩,⟨0x60,0xc,0xaaaa,0x4,0xaaa6,0x0,0x0,0x0⟩,⟨0xc00,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x18000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x300000,0xf000,0x0,0xf000,0xf000,0x0,0x0,0x0⟩,⟨0x108421,0x3333,0xaaaa,0x1111,0x9999,0x0,0x0,0x0⟩,⟨0x210842,0xcccc,0x5555,0x8888,0x9999,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded74 : SubRefute 3247203 3 :=
  verifiedTable 0x318c63 0x318c41 0x22 0xffff 0x0 0x0 3 [] inputs74 (by decide +kernel) ball_nil

def inputs75 : List W := [⟨0x11,0xf,0x111111,0xe,0x11111e,0x0,0x0,0x0⟩,⟨0x220,0x0,0x666666,0x0,0x666666,0x0,0x0,0x0⟩,⟨0x4400,0xf0,0x888888,0x70,0x888878,0x0,0x0,0x0⟩,⟨0x88000,0xff00,0x0,0xff00,0xff00,0x0,0x0,0x0⟩,⟨0x1100000,0xff0000,0x0,0xff0000,0xff0000,0x0,0x0,0x0⟩,⟨0x108421,0xf0fff,0x222222,0xd0ddd,0x2d2ddd,0x0,0x0,0x0⟩,⟨0x1084210,0xf0f000,0xdddddd,0x202000,0x2d2ddd,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded75 : SubRefute 18400817 3 :=
  verifiedTable 0x118c631 0x1188401 0x4230 0xffffff 0x0 0x0 3 [] inputs75 (by decide +kernel) ball_nil

def inputs76 : List W := [⟨0x12,0x0,0x333333,0x0,0x333333,0x0,0x0,0x0⟩,⟨0x240,0xf,0x444444,0xb,0x44444b,0x0,0x0,0x0⟩,⟨0x4800,0xf0,0x888888,0x70,0x888878,0x0,0x0,0x0⟩,⟨0x90000,0xff00,0x0,0xff00,0xff00,0x0,0x0,0x0⟩,⟨0x1200000,0xff0000,0x0,0xff0000,0xff0000,0x0,0x0,0x0⟩,⟨0x210842,0xf0fff,0x111111,0xe0eee,0x1e1eee,0x0,0x0,0x0⟩,⟨0x1084210,0xf0f000,0xeeeeee,0x101000,0x1e1eee,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded76 : SubRefute 19483218 3 :=
  verifiedTable 0x1294a52 0x1290840 0x4212 0xffffff 0x0 0x0 3 [] inputs76 (by decide +kernel) ball_nil

def inputs77 : List W := [⟨0x13,0x7,0x36db6db,0x4,0x36db6dc,0x0,0x0,0x0⟩,⟨0x4c00,0x1f8,0x4924924,0xd8,0x49248dc,0x0,0x0,0x0⟩,⟨0x98000,0x3fe00,0x0,0x3fe00,0x3fe00,0x0,0x0,0x0⟩,⟨0x1300000,0x7fc0000,0x0,0x7fc0000,0x7fc0000,0x0,0x0,0x0⟩,⟨0x108401,0x1c0e3f,0x0,0x1c0e3f,0x1c0e3f,0x0,0x0,0x0⟩,⟨0x210802,0xe071c0,0x1249249,0xc06180,0x1c4e389,0x0,0x0,0x0⟩,⟨0x1084010,0x7038000,0x6db6db6,0x1008000,0x1d8edb6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded77 : SubRefute 20565011 3 :=
  verifiedTable 0x139cc13 0x1398c01 0x4012 0x7ffffff 0x0 0x0 3 [] inputs77 (by decide +kernel) ball_nil

def inputs78 : List W := [⟨0x13,0x1f,0x6318c6318c63,0x1c,0x6318c6318c7c,0x0,0x0,0x0⟩,⟨0x260,0x3e0,0x18c6318c6318c,0x260,0x18c6318c6326c,0x40000000000000000000000,0x0,0x40000000000000000000000⟩,⟨0x4c00,0xffc00,0x2108421084210,0x7bc00,0x210842107be10,0x41001001041000000,0x0,0x41001001041000000⟩,⟨0x98000,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0x40040000040041040,0x0,0x40040000040041040⟩,⟨0x1300000,0x3fff800000000,0x0,0x3fff800000000,0x3fff800000000,0x1040001041001,0x0,0x1040001041001⟩,⟨0x108421,0xf801f07c1f,0x842108421084,0xd801b06c1b,0x84d909b26c9b,0x1000000000000000000000,0x0,0x1000000000000000000000⟩,⟨0x210842,0x1f003e0f83e0,0x210842108421,0x1e003c0f03c0,0x3e087c1f07c1,0x40000000000000000000,0x0,0x40000000000000000000⟩,⟨0x1084210,0x3e007c0000000,0x35ad6b5ad6b5a,0xa00140000000,0xbad175ad6b5a,0x1001040040041040000,0x0,0x1001040040041040000⟩]

set_option maxHeartbeats 0 in
theorem excluded78 : SubRefute 20565619 6 :=
  verifiedTable 0x139ce73 0x1398c41 0x4232 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18a28a1820 6 [(642675,6),(19943027,6),(20083,5),(3171,4),(98403,4),(3145827,4),(20546163,5),(101475,4),(623219,4),(3148899,4),(3244131,4),(19923571,4),(3247203,4),(18400817,4),(19483218,4),(20565011,4)] inputs78 (by decide +kernel) (ball_cons excluded65 (ball_cons excluded33 (ball_cons excluded66 (ball_cons excluded67 (ball_cons excluded68 (ball_cons excluded6 (ball_cons excluded52 (ball_cons excluded69 (ball_cons excluded70 (ball_cons excluded71 (ball_cons excluded72 (ball_cons excluded73 (ball_cons excluded74 (ball_cons excluded75 (ball_cons excluded76 (ball_cons excluded77 ball_nil))))))))))))))))

def inputs79 : List W := [⟨0x15,0x3ff,0x210842108421,0x3de,0x2108421087de,0x40001040040040000040040,0x0,0x40001040040040000040040⟩,⟨0x2a0,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,0x1000000001001000000000,0x0,0x1000000001001000000000⟩,⟨0x5400,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,0x41001040000040001001,0x0,0x41001040000040001001⟩,⟨0xa8000,0xfffe000000,0x0,0xfffe000000,0xfffe000000,0x41040041001000001041000,0x0,0x41040041001000001041000⟩,⟨0x1500000,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,0x0,0x0,0x0⟩,⟨0x108421,0x1f003e0f801f,0x421084210842,0x1d003a0e801d,0x5d10ba2e885d,0x41040000000041040000000,0x0,0x41040000000041040000000⟩,⟨0x421084,0x7c1f07fe0,0x2108421084210,0x3c0f03de0,0x21083e0f83df0,0x0,0x0,0x0⟩,⟨0x1084210,0x3e0f800000000,0x1ad6b5ad6b5ad,0x2409000000000,0x24d935ad6b5ad,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded79 : SubRefute 22730421 6 :=
  verifiedTable 0x15ad6b5 0x11a9485 0x404230 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(22708917,7),(22730400,7),(22020789,6),(22042272,6),(22042293,6),(21627540,5),(21647380,5),(21648000,5),(22041621,5),(22708896,5),(5243045,4),(5248160,4),(5406880,4),(20972180,4),(20992020,4),(20992640,4)] inputs79 (by decide +kernel) (ball_cons excluded44 (ball_cons excluded60 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded34 (ball_cons excluded37 (ball_cons excluded61 (ball_cons excluded56 (ball_cons excluded18 (ball_cons excluded38 (ball_cons excluded7 (ball_cons excluded28 (ball_cons excluded39 (ball_cons excluded11 (ball_cons excluded20 (ball_cons excluded29 ball_nil))))))))))))))))

def inputs80 : List W := [⟨0x16,0x1f,0x6318c6318c63,0x1c,0x6318c6318c7c,0x40000000001040000000000,0x0,0x40000000001040000000000⟩,⟨0x2c0,0x7fe0,0x842108421084,0x6f60,0x842108426f64,0x1001040040001000040040,0x0,0x1001040040001000040040⟩,⟨0x5800,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,0x41001040000040001001,0x0,0x41001040000040001001⟩,⟨0xb0000,0xfffe000000,0x0,0xfffe000000,0xfffe000000,0x41040041001000001041000,0x0,0x41040041001000001041000⟩,⟨0x1600000,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,0x0,0x0,0x0⟩,⟨0x210842,0x1f003e0f83e0,0x210842108421,0x1e003c0f03c0,0x3e087c1f07c1,0x41040000000041040000000,0x0,0x41040000000041040000000⟩,⟨0x421084,0x7c1f07c1f,0x2108421084210,0x3c0f03c0f,0x21083e0f83e0f,0x0,0x0,0x0⟩,⟨0x1084210,0x3e0f800000000,0x1ce739ce739ce,0x2208800000000,0x22e8b9ce739ce,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded80 : SubRefute 23812822 6 :=
  verifiedTable 0x16b5ad6 0x12b18c4 0x404212 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(23790294,7),(23812118,7),(23069398,6),(23091222,6),(23091926,6),(21627540,5),(21647380,5),(21648000,5),(23091904,5),(23789590,5),(6291654,4),(6297606,4),(6488070,4),(20972180,4),(20992020,4),(20992640,4)] inputs80 (by decide +kernel) (ball_cons excluded49 (ball_cons excluded64 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded35 (ball_cons excluded37 (ball_cons excluded61 (ball_cons excluded56 (ball_cons excluded27 (ball_cons excluded45 (ball_cons excluded8 (ball_cons excluded19 (ball_cons excluded46 (ball_cons excluded11 (ball_cons excluded20 (ball_cons excluded29 ball_nil))))))))))))))))

def inputs81 : List W := [⟨0x17,0xff,0x333333333333,0xcc,0x3333333333cc,0x1001000000000000000000,0x0,0x1001000000000000000000⟩,⟨0x5c00,0xfff00,0x444444444444,0xbbb00,0x4444444bbb44,0x40040040041001040000000,0x0,0x40040040041001040000000⟩,⟨0xb8000,0xffff00000,0x0,0xffff00000,0xffff00000,0x41040001040041001001040,0x0,0x41040001040041001001040⟩,⟨0x1700000,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,0x0,0x0,0x0⟩,⟨0x108401,0xf000f00f0f,0x0,0xf000f00f0f,0xf000f00f0f,0x40001041001040040041001,0x0,0x40001041001040040041001⟩,⟨0x210802,0xf000f00f000,0x111111111111,0xe000e00e000,0x1e111e11e111,0x1041041000000001040000,0x0,0x1041041000000001040000⟩,⟨0x421004,0xf00f00f0,0x888888888888,0x70070070,0x888878878878,0x0,0x0,0x0⟩,⟨0x1084010,0xf00f00000000,0x666666666666,0x900900000000,0x966966666666,0x41040000000000,0x0,0x41040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded81 : SubRefute 24894487 6 :=
  verifiedTable 0x17bdc17 0x13b9c05 0x404012 0xffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(23812118,7),(24140823,7),(23091222,6),(21647380,5),(22041621,5),(23789590,5),(24117271,5),(6297606,4),(6488070,4),(7340039,4),(20992020,4),(21626900,4),(21647360,4),(22020117,4),(22041600,4),(23068694,4)] inputs81 (by decide +kernel) (ball_cons excluded64 (ball_cons excluded25 (ball_cons excluded17 (ball_cons excluded61 (ball_cons excluded18 (ball_cons excluded45 (ball_cons excluded3 (ball_cons excluded19 (ball_cons excluded46 (ball_cons excluded9 (ball_cons excluded20 (ball_cons excluded40 (ball_cons excluded57 (ball_cons excluded12 (ball_cons excluded21 (ball_cons excluded14 ball_nil))))))))))))))))

def inputs82 : List W := [⟨0x2e0,0xff,0x333333333333,0xcc,0x3333333333cc,0x1001000000000000000000,0x0,0x1001000000000000000000⟩,⟨0x5c00,0xfff00,0x444444444444,0xbbb00,0x4444444bbb44,0x40040040041001001000000,0x0,0x40040040041001001000000⟩,⟨0xb8000,0xffff00000,0x0,0xffff00000,0xffff00000,0x41040001040041040001040,0x0,0x41040001040041040001040⟩,⟨0x1700000,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,0x0,0x0,0x0⟩,⟨0x108420,0xf000f00f00,0x111111111111,0xe000e00e00,0x11e111e11e11,0x40001041000000040040000,0x0,0x40001041000000040040000⟩,⟨0x210840,0xf000f00f00f,0x0,0xf000f00f00f,0xf000f00f00f,0x1041041001040001041001,0x0,0x1041041001040001041001⟩,⟨0x421080,0xf00f00f0,0x888888888888,0x70070070,0x888878878878,0x0,0x0,0x0⟩,⟨0x1084200,0xf00f00000000,0x666666666666,0x900900000000,0x966966666666,0x41040000000000,0x0,0x41040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded82 : SubRefute 24895200 6 :=
  verifiedTable 0x17bdee0 0x13b9cc0 0x404220 0xffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(22730400,7),(24141536,7),(22042272,6),(21648000,5),(22708896,5),(23091904,5),(24117984,5),(5248160,4),(5406880,4),(7340256,4),(20992640,4),(21627520,4),(21647360,4),(22020768,4),(22041600,4),(23069376,4)] inputs82 (by decide +kernel) (ball_cons excluded60 (ball_cons excluded31 (ball_cons excluded26 (ball_cons excluded56 (ball_cons excluded38 (ball_cons excluded27 (ball_cons excluded4 (ball_cons excluded28 (ball_cons excluded39 (ball_cons excluded10 (ball_cons excluded29 (ball_cons excluded41 (ball_cons excluded57 (ball_cons excluded13 (ball_cons excluded21 (ball_cons excluded15 ball_nil))))))))))))))))

def inputs83 : List W := [⟨0x17,0xfff,0xc30c30c30c30c30c30c3,0xf3c,0xc30c30c30c30c30c3f3c,0x40000001000000040000,0x0,0x40000001000000040000⟩,⟨0x2e0,0xfff000,0x30c30c30c30c30c30c30c,0xcf3000,0x30c30c30c30c30ccf330c,0x1000000040040000000,0x0,0x1000000040040000000⟩,⟨0x5c00,0x3ffff000000,0x410410410410410410410,0x2fbef000000,0x41041041042fbef410410,0x1001001040,0x0,0x1001001040⟩,⟨0xb8000,0x3fffffc0000000000,0x0,0x3fffffc0000000000,0x3fffffc0000000000,0x1041000000001,0x0,0x1041000000001⟩,⟨0x1700000,0xffffc0000000000000000,0x820820820820820820820,0x7df7c0000000000000000,0x7df7e0820820820820820,0x0,0x0,0x0⟩,⟨0x108421,0xfc0000fc003f00003f,0x104104104104104104104,0xec0000ec003b00003b,0x104ec4104ec413b10413b,0x40000000041000000,0x0,0x40000000041000000⟩,⟨0x210842,0x3f00003f000fc003f000,0x41041041041041041041,0x3e00003e000f8003e000,0x7e04107e041f8107e041,0x1000000000041000,0x0,0x1000000000041000⟩,⟨0x421084,0xfc003f000fc0fc0,0x820820820820820820820,0x7c001f0007c07c0,0x8208207e081f8207e07e0,0x40000000000000,0x0,0x40000000000000⟩,⟨0x1084210,0xfc003f000000000000000,0x69a69a69a69a69a69a69a,0x940025000000000000000,0x95a6a569a69a69a69a69a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded83 : SubRefute 24895223 9 :=
  verifiedTable 0x17bdef7 0x13b9cc5 0x404232 0xfffffffffffffffffffff 0x820820820820820820820 0x8a28a28a28a28a28a2860 9 [(24141559,9),(24871671,8),(22708917,7),(22730400,7),(23790294,7),(23812118,7),(24118007,7),(24140823,7),(24141536,7),(20565619,7),(22730421,7),(23812822,7),(24894487,7),(24895200,7)] inputs83 (by decide +kernel) (ball_cons excluded36 (ball_cons excluded55 (ball_cons excluded44 (ball_cons excluded60 (ball_cons excluded49 (ball_cons excluded64 (ball_cons excluded16 (ball_cons excluded25 (ball_cons excluded31 (ball_cons excluded78 (ball_cons excluded79 (ball_cons excluded80 (ball_cons excluded81 (ball_cons excluded82 ball_nil))))))))))))))

def inputs84 : List W := [⟨0xb,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x160,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x58000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x8021,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨0x10042,0x381c0,0x9249,0x30180,0x31389,0x0,0x0,0x0⟩,⟨0x40108,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded84 : SubRefute 360811 5 :=
  verifiedTable 0x5816b 0x18149 0x40022 0x3ffff 0x0 0x0 5 [] inputs84 (by decide +kernel) ball_nil

def inputs85 : List W := [⟨0x19,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x320,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨0xc8000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x8021,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨0x40108,0xff0,0x88888,0x770,0x88778,0x0,0x0,0x0⟩,⟨0x80210,0xf0000,0x55555,0xa0000,0xa5555,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded85 : SubRefute 820025 5 :=
  verifiedTable 0xc8339 0x88109 0x40230 0xfffff 0x0 0x0 5 [] inputs85 (by decide +kernel) ball_nil

def inputs86 : List W := [⟨0x1a,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x340,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0xd0000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x10042,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x40108,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x80210,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded86 : SubRefute 852826 5 :=
  verifiedTable 0xd035a 0x90148 0x40212 0xfffff 0x0 0x0 5 [] inputs86 (by decide +kernel) ball_nil

def inputs87 : List W := [⟨0x1b,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0xd8000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x8001,0x1c7,0x0,0x1c7,0x1c7,0x0,0x0,0x0⟩,⟨0x10002,0xe00,0x1249,0xc00,0x1c49,0x0,0x0,0x0⟩,⟨0x40008,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x80010,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded87 : SubRefute 884763 4 :=
  verifiedTable 0xd801b 0x98009 0x40012 0x7fff 0x0 0x0 4 [] inputs87 (by decide +kernel) ball_nil

def inputs88 : List W := [⟨0x360,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0xd8000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x8020,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x10040,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x40100,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x80200,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded88 : SubRefute 885600 4 :=
  verifiedTable 0xd8360 0x98140 0x40220 0x7fff 0x0 0x0 4 [] inputs88 (by decide +kernel) ball_nil

def inputs89 : List W := [⟨0xb,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x160,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x21,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x42,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x108,0xcc,0x0,0xcc,0xcc,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded89 : SubRefute 363 3 :=
  verifiedTable 0x16b 0x149 0x22 0xff 0x0 0x0 3 [] inputs89 (by decide +kernel) ball_nil

def inputs90 : List W := [⟨0x9,0xf,0x0,0xf,0xf,0x0,0x0,0x0⟩,⟨0x120,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x48000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x8021,0xc3,0x55,0x82,0x96,0x0,0x0,0x0⟩,⟨0x40108,0x3c,0xaa,0x14,0x96,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded90 : SubRefute 295209 3 :=
  verifiedTable 0x48129 0x8109 0x40020 0xff 0x0 0x0 3 [] inputs90 (by decide +kernel) ball_nil

def inputs91 : List W := [⟨0xa,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x140,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x50000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x10042,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x40108,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded91 : SubRefute 328010 3 :=
  verifiedTable 0x5014a 0x10148 0x40002 0xff 0x0 0x0 3 [] inputs91 (by decide +kernel) ball_nil

def inputs92 : List W := [⟨0xb,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x58000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x8001,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x10002,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩,⟨0x40008,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded92 : SubRefute 360459 3 :=
  verifiedTable 0x5800b 0x18009 0x40002 0xff 0x0 0x0 3 [] inputs92 (by decide +kernel) ball_nil

def inputs93 : List W := [⟨0x160,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x58000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x8020,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x10040,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x40100,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded93 : SubRefute 360800 3 :=
  verifiedTable 0x58160 0x18140 0x40020 0xff 0x0 0x0 3 [] inputs93 (by decide +kernel) ball_nil

def inputs94 : List W := [⟨0x18,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x300,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x40108,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x80210,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded94 : SubRefute 787224 3 :=
  verifiedTable 0xc0318 0x80108 0x40210 0x1ff 0x0 0x0 3 [] inputs94 (by decide +kernel) ball_nil

def inputs95 : List W := [⟨0x19,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xc8000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x8001,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x40008,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x80010,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded95 : SubRefute 819225 3 :=
  verifiedTable 0xc8019 0x88009 0x40010 0xff 0x0 0x0 3 [] inputs95 (by decide +kernel) ball_nil

def inputs96 : List W := [⟨0x320,0x7,0xdb,0x4,0xdc,0x0,0x0,0x0⟩,⟨0xc8000,0x1f8,0x124,0xd8,0xdc,0x0,0x0,0x0⟩,⟨0x8020,0x38,0x49,0x30,0x71,0x0,0x0,0x0⟩,⟨0x40100,0x7,0x124,0x3,0x123,0x0,0x0,0x0⟩,⟨0x80200,0x1c0,0x92,0x140,0x152,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded96 : SubRefute 820000 3 :=
  verifiedTable 0xc8320 0x88100 0x40220 0x1ff 0x0 0x0 3 [] inputs96 (by decide +kernel) ball_nil

def inputs97 : List W := [⟨0x1a,0x7,0xdb,0x4,0xdc,0x0,0x0,0x0⟩,⟨0xd0000,0x1f8,0x124,0xd8,0xdc,0x0,0x0,0x0⟩,⟨0x10002,0x38,0x49,0x30,0x71,0x0,0x0,0x0⟩,⟨0x40008,0x7,0x124,0x3,0x123,0x0,0x0,0x0⟩,⟨0x80010,0x1c0,0x92,0x140,0x152,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded97 : SubRefute 851994 3 :=
  verifiedTable 0xd001a 0x90008 0x40012 0x1ff 0x0 0x0 3 [] inputs97 (by decide +kernel) ball_nil

def inputs98 : List W := [⟨0x340,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xd0000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x10040,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x40100,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x80200,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded98 : SubRefute 852800 3 :=
  verifiedTable 0xd0340 0x90140 0x40200 0xff 0x0 0x0 3 [] inputs98 (by decide +kernel) ball_nil

def inputs99 : List W := [⟨0x1b,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x40040001000000001000000,0x0,0x40040001000000001000000⟩,⟨0x360,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x1001000040000000040000,0x0,0x1001000040000000040000⟩,⟨0xd8000,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x40000000,0x0,0x40000000⟩,⟨0x8021,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0x41000040001000000001000,0x0,0x41000040001000000001000⟩,⟨0x10042,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0x41040000040000000040,0x0,0x41040000040000000040⟩,⟨0x40108,0xf83e0,0x421084210,0x781e0,0x42107c1f0,0x1000000000,0x0,0x1000000000⟩,⟨0x80210,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0x1041041040000001,0x0,0x1041041040000001⟩]

set_option maxHeartbeats 0 in
theorem excluded99 : SubRefute 885627 6 :=
  verifiedTable 0xd837b 0x98149 0x40232 0x7ffffffff 0x820820820820820820820820 0x8a28a28a28a28a28a1860820 6 [(360811,6),(820025,6),(852826,6),(884763,5),(885600,5),(363,4),(98403,4),(295209,4),(328010,4),(360459,4),(360800,4),(787224,4),(819225,4),(820000,4),(851994,4),(852800,4)] inputs99 (by decide +kernel) (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded86 (ball_cons excluded87 (ball_cons excluded88 (ball_cons excluded89 (ball_cons excluded68 (ball_cons excluded90 (ball_cons excluded91 (ball_cons excluded92 (ball_cons excluded93 (ball_cons excluded94 (ball_cons excluded95 (ball_cons excluded96 (ball_cons excluded97 (ball_cons excluded98 ball_nil))))))))))))))))

def inputs100 : List W := [⟨0x1a,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x6800,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0xd0000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x10802,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x42008,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x84010,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded100 : SubRefute 878618 5 :=
  verifiedTable 0xd681a 0x92808 0x44012 0xfffff 0x0 0x0 5 [] inputs100 (by decide +kernel) ball_nil

def inputs101 : List W := [⟨0x19,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x6400,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xc8000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x8401,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x42008,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x84010,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded101 : SubRefute 844825 4 :=
  verifiedTable 0xce419 0x8a409 0x44010 0x3ffff 0x0 0x0 4 [] inputs101 (by decide +kernel) ball_nil

def inputs102 : List W := [⟨0xa,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x2800,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x50000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x10802,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x42008,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded102 : SubRefute 337930 3 :=
  verifiedTable 0x5280a 0x12808 0x40002 0xff 0x0 0x0 3 [] inputs102 (by decide +kernel) ball_nil

def inputs103 : List W := [⟨0x18,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x6000,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x42008,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x84010,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded103 : SubRefute 811032 3 :=
  verifiedTable 0xc6018 0x82008 0x44010 0x1ff 0x0 0x0 3 [] inputs103 (by decide +kernel) ball_nil

def inputs104 : List W := [⟨0x6400,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xc8000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x8400,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x42000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x84000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded104 : SubRefute 844800 3 :=
  verifiedTable 0xce400 0x8a400 0x44000 0xff 0x0 0x0 3 [] inputs104 (by decide +kernel) ball_nil

def inputs105 : List W := [⟨0x6800,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xd0000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x10800,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x42000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x84000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded105 : SubRefute 878592 3 :=
  verifiedTable 0xd6800 0x92800 0x44000 0xff 0x0 0x0 3 [] inputs105 (by decide +kernel) ball_nil

def inputs106 : List W := [⟨0xb,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x2c00,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x58000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x8401,0xc33,0x0,0xc33,0xc33,0x0,0x0,0x0⟩,⟨0x10802,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩,⟨0x42008,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded106 : SubRefute 371723 3 :=
  verifiedTable 0x5ac0b 0x1ac09 0x40002 0x3fff 0x0 0x0 3 [] inputs106 (by decide +kernel) ball_nil

def inputs107 : List W := [⟨0x6c00,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0xd8000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x8400,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x10800,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x42000,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x84000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded107 : SubRefute 912384 3 :=
  verifiedTable 0xdec00 0x9ac00 0x44000 0xfff 0x0 0x0 3 [] inputs107 (by decide +kernel) ball_nil

def inputs108 : List W := [⟨0x1b,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x6c00,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0xd8000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x8401,0xf00f0f,0x0,0xf00f0f,0xf00f0f,0x41000040040001,0x0,0x41000040040001⟩,⟨0x10802,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0x41040000040,0x0,0x41040000040⟩,⟨0x42008,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x84010,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded108 : SubRefute 912411 6 :=
  verifiedTable 0xdec1b 0x9ac09 0x44012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(878618,6),(844825,5),(884763,5),(337930,4),(360459,4),(811032,4),(819225,4),(844800,4),(851994,4),(878592,4),(371723,4),(912384,4)] inputs108 (by decide +kernel) (ball_cons excluded100 (ball_cons excluded101 (ball_cons excluded87 (ball_cons excluded102 (ball_cons excluded92 (ball_cons excluded103 (ball_cons excluded95 (ball_cons excluded104 (ball_cons excluded97 (ball_cons excluded105 (ball_cons excluded106 (ball_cons excluded107 ball_nil))))))))))))

def inputs109 : List W := [⟨0x320,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x6400,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0xc8000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x8420,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨0x42100,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨0x84200,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded109 : SubRefute 845600 5 :=
  verifiedTable 0xce720 0x8a500 0x44220 0xfffff 0x0 0x0 5 [] inputs109 (by decide +kernel) ball_nil

def inputs110 : List W := [⟨0x340,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x6800,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xd0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x10840,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x42100,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x84200,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded110 : SubRefute 879424 4 :=
  verifiedTable 0xd6b40 0x92940 0x44200 0x3ffff 0x0 0x0 4 [] inputs110 (by decide +kernel) ball_nil

def inputs111 : List W := [⟨0x120,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x2400,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x48000,0xc0,0xaa,0x40,0x6a,0x0,0x0,0x0⟩,⟨0x8420,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩,⟨0x42100,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded111 : SubRefute 304416 3 :=
  verifiedTable 0x4a520 0xa500 0x40020 0xff 0x0 0x0 3 [] inputs111 (by decide +kernel) ball_nil

def inputs112 : List W := [⟨0x300,0x7,0x49,0x6,0x4e,0x0,0x0,0x0⟩,⟨0x6000,0x38,0x92,0x28,0xaa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x124,0xc0,0xe4,0x0,0x0,0x0⟩,⟨0x42100,0x3f,0x124,0x1b,0x11b,0x0,0x0,0x0⟩,⟨0x84200,0x1c0,0xdb,0x100,0x11b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded112 : SubRefute 811776 3 :=
  verifiedTable 0xc6300 0x82100 0x44200 0x1ff 0x0 0x0 3 [] inputs112 (by decide +kernel) ball_nil

def inputs113 : List W := [⟨0x160,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x2c00,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x58000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x8420,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x10840,0x30c3,0x0,0x30c3,0x30c3,0x0,0x0,0x0⟩,⟨0x42100,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded113 : SubRefute 372064 3 :=
  verifiedTable 0x5ad60 0x1ad40 0x40020 0x3fff 0x0 0x0 3 [] inputs113 (by decide +kernel) ball_nil

def inputs114 : List W := [⟨0x360,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x6c00,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0xd8000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x8420,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x10840,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x41040040001,0x0,0x41040040001⟩,⟨0x42100,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x84200,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded114 : SubRefute 913248 6 :=
  verifiedTable 0xdef60 0x9ad40 0x44220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(845600,6),(879424,5),(885600,5),(304416,4),(360800,4),(811776,4),(820000,4),(844800,4),(852800,4),(878592,4),(372064,4),(912384,4)] inputs114 (by decide +kernel) (ball_cons excluded109 (ball_cons excluded110 (ball_cons excluded88 (ball_cons excluded111 (ball_cons excluded93 (ball_cons excluded112 (ball_cons excluded96 (ball_cons excluded104 (ball_cons excluded98 (ball_cons excluded105 (ball_cons excluded113 (ball_cons excluded107 ball_nil))))))))))))

def inputs115 : List W := [⟨0xb,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0x160,0xfc0,0x2492492,0xb40,0x2492b52,0x0,0x0,0x0⟩,⟨0x2c00,0x1ff000,0x0,0x1ff000,0x1ff000,0x0,0x0,0x0⟩,⟨0x58000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x8421,0xe07007,0x2492492,0xa05005,0x2a95495,0x0,0x0,0x0⟩,⟨0x10842,0x70381c0,0x1249249,0x6030180,0x6271389,0x0,0x0,0x0⟩,⟨0x42108,0x1c0e38,0x4924924,0xc0618,0x48e471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded115 : SubRefute 372075 5 :=
  verifiedTable 0x5ad6b 0x1ad49 0x40022 0x7ffffff 0x0 0x0 5 [] inputs115 (by decide +kernel) ball_nil

def inputs116 : List W := [⟨0x19,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨0x320,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0x0,0x0,0x0⟩,⟨0x6400,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨0xc8000,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨0x8421,0x3e0f801f,0x84210842,0x3a0e801d,0xba2e885d,0x0,0x0,0x0⟩,⟨0x42108,0x1f07fe0,0x421084210,0xf03de0,0x420f83df0,0x0,0x0,0x0⟩,⟨0x84210,0x7c0000000,0x35ad6b5ad,0x480000000,0x49ad6b5ad,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded116 : SubRefute 845625 5 :=
  verifiedTable 0xce739 0x8a509 0x44230 0x7ffffffff 0x0 0x0 5 [] inputs116 (by decide +kernel) ball_nil

def inputs117 : List W := [⟨0x1a,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨0x340,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨0x6800,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨0xd0000,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨0x10842,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨0x42108,0x1f07c1f,0x421084210,0xf03c0f,0x420f83e0f,0x0,0x0,0x0⟩,⟨0x84210,0x7c0000000,0x39ce739ce,0x440000000,0x45ce739ce,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded117 : SubRefute 879450 5 :=
  verifiedTable 0xd6b5a 0x92948 0x44212 0x7ffffffff 0x0 0x0 5 [] inputs117 (by decide +kernel) ball_nil

def inputs118 : List W := [⟨0x1b,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x40001000,0x0,0x40001000⟩,⟨0x360,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x40000000040,0x0,0x40000000040⟩,⟨0x6c00,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x1001040001,0x0,0x1001040001⟩,⟨0xd8000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x0,0x0,0x0⟩,⟨0x8421,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,0x40000041000000000,0x0,0x40000041000000000⟩,⟨0x10842,0x3f000fc003f000,0x41041041041041,0x3e000f8003e000,0x7e041f8107e041,0x1000000041000000,0x0,0x1000000041000000⟩,⟨0x42108,0x3f000fc0fc0,0x820820820820820,0x1f0007c07c0,0x82081f8207e07e0,0x40000000000000,0x0,0x40000000000000⟩,⟨0x84210,0xfc0000000000000,0x69a69a69a69a69a,0x940000000000000,0x95a69a69a69a69a,0x1000000040000,0x0,0x1000000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded118 : SubRefute 913275 8 :=
  verifiedTable 0xdef7b 0x9ad49 0x44232 0xfffffffffffffff 0x820820820820820820 0x8a28a28a28a28a1861 8 [(885627,7),(912411,7),(913248,7),(360811,6),(820025,6),(845600,6),(852826,6),(878618,6),(372075,6),(642675,6),(845625,6),(879450,6)] inputs118 (by decide +kernel) (ball_cons excluded99 (ball_cons excluded108 (ball_cons excluded114 (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded115 (ball_cons excluded65 (ball_cons excluded116 (ball_cons excluded117 ball_nil))))))))))))

def inputs119 : List W := [⟨0x18,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x300,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x4924,0xc0,0x48e4,0x0,0x0,0x0⟩,⟨0x1800000,0x7e00,0x0,0x7e00,0x7e00,0x0,0x0,0x0⟩,⟨0x840108,0xe3f,0x4924,0x61b,0x471b,0x0,0x0,0x0⟩,⟨0x1080210,0x71c0,0x36db,0x4100,0x471b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded119 : SubRefute 25953048 4 :=
  verifiedTable 0x18c0318 0x1880108 0x40210 0x7fff 0x0 0x0 4 [] inputs119 (by decide +kernel) ball_nil

def inputs120 : List W := [⟨0x320,0x7,0x1b6db,0x4,0x1b6dc,0x0,0x0,0x0⟩,⟨0xc8000,0x1f8,0x24924,0xd8,0x248dc,0x0,0x0,0x0⟩,⟨0x1900000,0x3fe00,0x0,0x3fe00,0x3fe00,0x0,0x0,0x0⟩,⟨0x108020,0xe38,0x9249,0xc30,0x9c71,0x0,0x0,0x0⟩,⟨0x840100,0x7007,0x24924,0x3003,0x23923,0x0,0x0,0x0⟩,⟨0x1080200,0x381c0,0x12492,0x28140,0x2a552,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded120 : SubRefute 27034400 4 :=
  verifiedTable 0x19c8320 0x1988100 0x40220 0x3ffff 0x0 0x0 4 [] inputs120 (by decide +kernel) ball_nil

def inputs121 : List W := [⟨0x120,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x48000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x900000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x108020,0x3c,0x55,0x28,0x69,0x0,0x0,0x0⟩,⟨0x840100,0xc3,0xaa,0x41,0x69,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded121 : SubRefute 9732384 3 :=
  verifiedTable 0x948120 0x908100 0x40020 0xff 0x0 0x0 3 [] inputs121 (by decide +kernel) ball_nil

def inputs122 : List W := [⟨0x18,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xc0000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1800000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x840008,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x1080010,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded122 : SubRefute 25952280 3 :=
  verifiedTable 0x18c0018 0x1880008 0x40010 0xff 0x0 0x0 3 [] inputs122 (by decide +kernel) ball_nil

def inputs123 : List W := [⟨0x300,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xc0000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1800000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x840100,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x1080200,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded123 : SubRefute 25953024 3 :=
  verifiedTable 0x18c0300 0x1880100 0x40200 0xff 0x0 0x0 3 [] inputs123 (by decide +kernel) ball_nil

def inputs124 : List W := [⟨0x9,0xf,0x0,0xf,0xf,0x0,0x0,0x0⟩,⟨0x120,0x30,0x555,0x20,0x565,0x0,0x0,0x0⟩,⟨0x48000,0xc0,0xaaa,0x40,0xa6a,0x0,0x0,0x0⟩,⟨0x900000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x108021,0x3c3,0x555,0x282,0x696,0x0,0x0,0x0⟩,⟨0x840108,0xc3c,0xaaa,0x414,0x696,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded124 : SubRefute 9732393 3 :=
  verifiedTable 0x948129 0x908109 0x40020 0xfff 0x0 0x0 3 [] inputs124 (by decide +kernel) ball_nil

def inputs125 : List W := [⟨0x19,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xc8000,0xf0,0x2aaa,0x50,0x2a5a,0x0,0x0,0x0⟩,⟨0x1900000,0x3f00,0x0,0x3f00,0x3f00,0x0,0x0,0x0⟩,⟨0x108001,0x333,0x0,0x333,0x333,0x0,0x0,0x0⟩,⟨0x840008,0xc0c,0x2aaa,0x404,0x26a6,0x0,0x0,0x0⟩,⟨0x1080010,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded125 : SubRefute 27033625 3 :=
  verifiedTable 0x19c8019 0x1988009 0x40010 0x3fff 0x0 0x0 3 [] inputs125 (by decide +kernel) ball_nil

def inputs126 : List W := [⟨0x19,0xff,0x11111111,0xee,0x111111ee,0x40041000001000,0x0,0x40041000001000⟩,⟨0x320,0xf00,0x66666666,0x900,0x66666966,0x40001000040000000,0x0,0x40001000040000000⟩,⟨0xc8000,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨0x1900000,0xfff00000,0x0,0xfff00000,0xfff00000,0x1041040001,0x0,0x1041040001⟩,⟨0x108021,0xf0f00f,0x22222222,0xd0d00d,0x22d2d22d,0x41000001000040,0x0,0x41000001000040⟩,⟨0x840108,0xf000ff0,0x88888888,0x7000770,0x87888778,0x0,0x0,0x0⟩,⟨0x1080210,0xf00f0000,0x55555555,0xa00a0000,0xa55a5555,0x1000040000040000,0x0,0x1000040000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded126 : SubRefute 27034425 6 :=
  verifiedTable 0x19c8339 0x1988109 0x40230 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(820025,6),(25953048,5),(27034400,5),(295209,4),(787224,4),(819225,4),(820000,4),(9732384,4),(25952280,4),(25953024,4),(9732393,4),(27033625,4)] inputs126 (by decide +kernel) (ball_cons excluded85 (ball_cons excluded119 (ball_cons excluded120 (ball_cons excluded90 (ball_cons excluded94 (ball_cons excluded95 (ball_cons excluded96 (ball_cons excluded121 (ball_cons excluded122 (ball_cons excluded123 (ball_cons excluded124 (ball_cons excluded125 ball_nil))))))))))))

def inputs127 : List W := [⟨0x1a,0x7,0x1b6db,0x4,0x1b6dc,0x0,0x0,0x0⟩,⟨0xd0000,0x1f8,0x24924,0xd8,0x248dc,0x0,0x0,0x0⟩,⟨0x1a00000,0x3fe00,0x0,0x3fe00,0x3fe00,0x0,0x0,0x0⟩,⟨0x210002,0xe38,0x9249,0xc30,0x9c71,0x0,0x0,0x0⟩,⟨0x840008,0x7007,0x24924,0x3003,0x23923,0x0,0x0,0x0⟩,⟨0x1080010,0x381c0,0x12492,0x28140,0x2a552,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded127 : SubRefute 28114970 4 :=
  verifiedTable 0x1ad001a 0x1a90008 0x40012 0x3ffff 0x0 0x0 4 [] inputs127 (by decide +kernel) ball_nil

def inputs128 : List W := [⟨0xa,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0x50000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0xa00000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x210002,0x3c,0x55,0x28,0x69,0x0,0x0,0x0⟩,⟨0x840008,0xc3,0xaa,0x41,0x69,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded128 : SubRefute 10813450 3 :=
  verifiedTable 0xa5000a 0xa10008 0x40002 0xff 0x0 0x0 3 [] inputs128 (by decide +kernel) ball_nil

def inputs129 : List W := [⟨0xa,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x140,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x50000,0xc0,0xaaa,0x40,0xa6a,0x0,0x0,0x0⟩,⟨0xa00000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x210042,0x3cc,0x555,0x288,0x699,0x0,0x0,0x0⟩,⟨0x840108,0xc33,0xaaa,0x411,0x699,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded129 : SubRefute 10813770 3 :=
  verifiedTable 0xa5014a 0xa10148 0x40002 0xfff 0x0 0x0 3 [] inputs129 (by decide +kernel) ball_nil

def inputs130 : List W := [⟨0x340,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xd0000,0xf0,0x2aaa,0x50,0x2a5a,0x0,0x0,0x0⟩,⟨0x1a00000,0x3f00,0x0,0x3f00,0x3f00,0x0,0x0,0x0⟩,⟨0x210040,0x333,0x0,0x333,0x333,0x0,0x0,0x0⟩,⟨0x840100,0xc0c,0x2aaa,0x404,0x26a6,0x0,0x0,0x0⟩,⟨0x1080200,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded130 : SubRefute 28115776 3 :=
  verifiedTable 0x1ad0340 0x1a90140 0x40200 0x3fff 0x0 0x0 3 [] inputs130 (by decide +kernel) ball_nil

def inputs131 : List W := [⟨0x1a,0xf,0x33333333,0xc,0x3333333c,0x40040001000000000,0x0,0x40040001000000000⟩,⟨0x340,0xff0,0x44444444,0xbb0,0x44444bb4,0x1040040001000,0x0,0x1040040001000⟩,⟨0xd0000,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨0x1a00000,0xfff00000,0x0,0xfff00000,0xfff00000,0x1041040001,0x0,0x1041040001⟩,⟨0x210042,0xf0f0f0,0x11111111,0xe0e0e0,0x11e1e1e1,0x41000001000040,0x0,0x41000001000040⟩,⟨0x840108,0xf000f0f,0x88888888,0x7000707,0x87888787,0x0,0x0,0x0⟩,⟨0x1080210,0xf00f0000,0x66666666,0x90090000,0x96696666,0x1000040000040000,0x0,0x1000040000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded131 : SubRefute 28115802 6 :=
  verifiedTable 0x1ad035a 0x1a90148 0x40212 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(852826,6),(25953048,5),(28114970,5),(328010,4),(787224,4),(851994,4),(852800,4),(10813450,4),(25952280,4),(25953024,4),(10813770,4),(28115776,4)] inputs131 (by decide +kernel) (ball_cons excluded86 (ball_cons excluded119 (ball_cons excluded127 (ball_cons excluded91 (ball_cons excluded94 (ball_cons excluded97 (ball_cons excluded98 (ball_cons excluded128 (ball_cons excluded122 (ball_cons excluded123 (ball_cons excluded129 (ball_cons excluded130 ball_nil))))))))))))

def inputs132 : List W := [⟨0xb,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0x160,0xfc0,0x2492492,0xb40,0x2492b52,0x0,0x0,0x0⟩,⟨0x58000,0x3f000,0x4924924,0x1b000,0x491b924,0x0,0x0,0x0⟩,⟨0xb00000,0x7fc0000,0x0,0x7fc0000,0x7fc0000,0x0,0x0,0x0⟩,⟨0x108021,0x1c7007,0x2492492,0x145005,0x2555495,0x0,0x0,0x0⟩,⟨0x210042,0xe381c0,0x1249249,0xc30180,0x1c71389,0x0,0x0,0x0⟩,⟨0x840108,0x7000e38,0x4924924,0x3000618,0x392471c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded132 : SubRefute 11895147 5 :=
  verifiedTable 0xb5816b 0xb18149 0x40022 0x7ffffff 0x0 0x0 5 [] inputs132 (by decide +kernel) ball_nil

def inputs133 : List W := [⟨0x1b,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨0x360,0xff00,0xcccccccc,0x3300,0xcccc33cc,0x0,0x0,0x0⟩,⟨0x1b00000,0xffff0000,0x0,0xffff0000,0xffff0000,0x0,0x0,0x0⟩,⟨0x100021,0xf000f,0x44444444,0xb000b,0x444b444b,0x0,0x0,0x0⟩,⟨0x200042,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨0x800108,0xf00f0f0,0x0,0xf00f0f0,0xf00f0f0,0x0,0x0,0x0⟩,⟨0x1000210,0xf0000000,0xaaaaaaaa,0x50000000,0x5aaaaaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded133 : SubRefute 28312443 4 :=
  verifiedTable 0x1b0037b 0x1b00149 0x232 0xffffffff 0x0 0x0 4 [] inputs133 (by decide +kernel) ball_nil

def inputs134 : List W := [⟨0x1b,0x3f,0x36db6db,0x24,0x36db6e4,0x0,0x0,0x0⟩,⟨0xd8000,0x7fc0,0x4924924,0x36c0,0x49236e4,0x0,0x0,0x0⟩,⟨0x1b00000,0x7ff8000,0x0,0x7ff8000,0x7ff8000,0x0,0x0,0x0⟩,⟨0x108001,0x381c7,0x0,0x381c7,0x381c7,0x0,0x0,0x0⟩,⟨0x210002,0x1c0e00,0x1249249,0x180c00,0x1389c49,0x0,0x0,0x0⟩,⟨0x840008,0xe00038,0x4924924,0x600018,0x472491c,0x0,0x0,0x0⟩,⟨0x1080010,0x7007000,0x2492492,0x5005000,0x5495492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded134 : SubRefute 29196315 4 :=
  verifiedTable 0x1bd801b 0x1b98009 0x40012 0x7ffffff 0x0 0x0 4 [] inputs134 (by decide +kernel) ball_nil

def inputs135 : List W := [⟨0x360,0x3f,0x36db6db,0x24,0x36db6e4,0x0,0x0,0x0⟩,⟨0xd8000,0x7fc0,0x4924924,0x36c0,0x49236e4,0x0,0x0,0x0⟩,⟨0x1b00000,0x7ff8000,0x0,0x7ff8000,0x7ff8000,0x0,0x0,0x0⟩,⟨0x108020,0x381c0,0x1249249,0x30180,0x1271389,0x0,0x0,0x0⟩,⟨0x210040,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x840100,0xe00038,0x4924924,0x600018,0x472491c,0x0,0x0,0x0⟩,⟨0x1080200,0x7007000,0x2492492,0x5005000,0x5495492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded135 : SubRefute 29197152 4 :=
  verifiedTable 0x1bd8360 0x1b98140 0x40220 0x7ffffff 0x0 0x0 4 [] inputs135 (by decide +kernel) ball_nil

def inputs136 : List W := [⟨0x1b,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x40000001001000000000000,0x0,0x40000001001000000000000⟩,⟨0x360,0xffc00,0x318c6318c6318c,0x9cc00,0x318c6318c9cd8c,0x1000040000040000000000,0x0,0x1000040000040000000000⟩,⟨0xd8000,0x7fff00000,0x42108421084210,0x3def00000,0x421083def84210,0x40000000000000000000,0x0,0x40000000000000000000⟩,⟨0x1b00000,0x7ffff800000000,0x0,0x7ffff800000000,0x7ffff800000000,0x1040041040001,0x0,0x1040041040001⟩,⟨0x108021,0xf801f0001f,0x10842108421084,0xd801b0001b,0x1084d909b2109b,0x40040000040001000,0x0,0x40040000040001000⟩,⟨0x210042,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x1040000001000040,0x0,0x1040000001000040⟩,⟨0x840108,0x3e000000f83e0,0x42108421084210,0x1e000000781e0,0x41f0842107c1f0,0x1000000000000000000,0x0,0x1000000000000000000⟩,⟨0x1080210,0x7c0007c0000000,0x294a5294a5294a,0x54000540000000,0x554a5554a5294a,0x1000040000,0x0,0x1000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded136 : SubRefute 29197179 7 :=
  verifiedTable 0x1bd837b 0x1b98149 0x40232 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a1861860820 7 [(885627,7),(27034425,7),(28115802,7),(360811,6),(820025,6),(852826,6),(11895147,6),(884763,5),(885600,5),(25953048,5),(27034400,5),(28114970,5),(20546163,5),(28312443,5),(29196315,5),(29197152,5)] inputs136 (by decide +kernel) (ball_cons excluded99 (ball_cons excluded126 (ball_cons excluded131 (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded86 (ball_cons excluded132 (ball_cons excluded87 (ball_cons excluded88 (ball_cons excluded119 (ball_cons excluded120 (ball_cons excluded127 (ball_cons excluded52 (ball_cons excluded133 (ball_cons excluded134 (ball_cons excluded135 ball_nil))))))))))))))))

def inputs137 : List W := [⟨0x300,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x6000,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x4924,0xc0,0x48e4,0x0,0x0,0x0⟩,⟨0x1800000,0x7e00,0x0,0x7e00,0x7e00,0x0,0x0,0x0⟩,⟨0x842100,0xe3f,0x4924,0x61b,0x471b,0x0,0x0,0x0⟩,⟨0x1084200,0x71c0,0x36db,0x4100,0x471b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded137 : SubRefute 25977600 4 :=
  verifiedTable 0x18c6300 0x1882100 0x44200 0x7fff 0x0 0x0 4 [] inputs137 (by decide +kernel) ball_nil

def inputs138 : List W := [⟨0x6000,0x3,0x55,0x2,0x56,0x0,0x0,0x0⟩,⟨0xc0000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x1800000,0xf0,0x0,0xf0,0xf0,0x0,0x0,0x0⟩,⟨0x842000,0x33,0xaa,0x11,0x99,0x0,0x0,0x0⟩,⟨0x1084000,0xcc,0x55,0x88,0x99,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded138 : SubRefute 25976832 3 :=
  verifiedTable 0x18c6000 0x1882000 0x44000 0xff 0x0 0x0 3 [] inputs138 (by decide +kernel) ball_nil

def inputs139 : List W := [⟨0x120,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x2400,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x48000,0xc0,0xaaa,0x40,0xa6a,0x0,0x0,0x0⟩,⟨0x900000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x108420,0x3cc,0x555,0x288,0x699,0x0,0x0,0x0⟩,⟨0x842100,0xc33,0xaaa,0x411,0x699,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded139 : SubRefute 9741600 3 :=
  verifiedTable 0x94a520 0x90a500 0x40020 0xfff 0x0 0x0 3 [] inputs139 (by decide +kernel) ball_nil

def inputs140 : List W := [⟨0x6400,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xc8000,0xf0,0x2aaa,0x50,0x2a5a,0x0,0x0,0x0⟩,⟨0x1900000,0x3f00,0x0,0x3f00,0x3f00,0x0,0x0,0x0⟩,⟨0x108400,0x333,0x0,0x333,0x333,0x0,0x0,0x0⟩,⟨0x842000,0xc0c,0x2aaa,0x404,0x26a6,0x0,0x0,0x0⟩,⟨0x1084000,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded140 : SubRefute 27059200 3 :=
  verifiedTable 0x19ce400 0x198a400 0x44000 0x3fff 0x0 0x0 3 [] inputs140 (by decide +kernel) ball_nil

def inputs141 : List W := [⟨0x320,0xf,0x33333333,0xc,0x3333333c,0x40040001000000000,0x0,0x40040001000000000⟩,⟨0x6400,0xff0,0x44444444,0xbb0,0x44444bb4,0x1040040001000,0x0,0x1040040001000⟩,⟨0xc8000,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨0x1900000,0xfff00000,0x0,0xfff00000,0xfff00000,0x1041040001,0x0,0x1041040001⟩,⟨0x108420,0xf0f0f0,0x11111111,0xe0e0e0,0x11e1e1e1,0x41000001000040,0x0,0x41000001000040⟩,⟨0x842100,0xf000f0f,0x88888888,0x7000707,0x87888787,0x0,0x0,0x0⟩,⟨0x1084200,0xf00f0000,0x66666666,0x90090000,0x96696666,0x1000040000040000,0x0,0x1000040000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded141 : SubRefute 27060000 6 :=
  verifiedTable 0x19ce720 0x198a500 0x44220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(845600,6),(25977600,5),(27034400,5),(304416,4),(811776,4),(820000,4),(844800,4),(9732384,4),(25953024,4),(25976832,4),(9741600,4),(27059200,4)] inputs141 (by decide +kernel) (ball_cons excluded109 (ball_cons excluded137 (ball_cons excluded120 (ball_cons excluded111 (ball_cons excluded112 (ball_cons excluded96 (ball_cons excluded104 (ball_cons excluded121 (ball_cons excluded123 (ball_cons excluded138 (ball_cons excluded139 (ball_cons excluded140 ball_nil))))))))))))

def inputs142 : List W := [⟨0x18,0x7,0x1249,0x6,0x124e,0x0,0x0,0x0⟩,⟨0x6000,0x38,0x2492,0x28,0x24aa,0x0,0x0,0x0⟩,⟨0xc0000,0x1c0,0x4924,0xc0,0x48e4,0x0,0x0,0x0⟩,⟨0x1800000,0x7e00,0x0,0x7e00,0x7e00,0x0,0x0,0x0⟩,⟨0x842008,0xe3f,0x4924,0x61b,0x471b,0x0,0x0,0x0⟩,⟨0x1084010,0x71c0,0x36db,0x4100,0x471b,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded142 : SubRefute 25976856 4 :=
  verifiedTable 0x18c6018 0x1882008 0x44010 0x7fff 0x0 0x0 4 [] inputs142 (by decide +kernel) ball_nil

def inputs143 : List W := [⟨0xa,0x3,0x555,0x2,0x556,0x0,0x0,0x0⟩,⟨0x2800,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x50000,0xc0,0xaaa,0x40,0xa6a,0x0,0x0,0x0⟩,⟨0xa00000,0xf00,0x0,0xf00,0xf00,0x0,0x0,0x0⟩,⟨0x210802,0x3cc,0x555,0x288,0x699,0x0,0x0,0x0⟩,⟨0x842008,0xc33,0xaaa,0x411,0x699,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded143 : SubRefute 10823690 3 :=
  verifiedTable 0xa5280a 0xa12808 0x40002 0xfff 0x0 0x0 3 [] inputs143 (by decide +kernel) ball_nil

def inputs144 : List W := [⟨0x6800,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0xd0000,0xf0,0x2aaa,0x50,0x2a5a,0x0,0x0,0x0⟩,⟨0x1a00000,0x3f00,0x0,0x3f00,0x3f00,0x0,0x0,0x0⟩,⟨0x210800,0x333,0x0,0x333,0x333,0x0,0x0,0x0⟩,⟨0x842000,0xc0c,0x2aaa,0x404,0x26a6,0x0,0x0,0x0⟩,⟨0x1084000,0x30c0,0x1555,0x2080,0x2595,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded144 : SubRefute 28141568 3 :=
  verifiedTable 0x1ad6800 0x1a92800 0x44000 0x3fff 0x0 0x0 3 [] inputs144 (by decide +kernel) ball_nil

def inputs145 : List W := [⟨0x1a,0xf,0x33333333,0xc,0x3333333c,0x40040001000000000,0x0,0x40040001000000000⟩,⟨0x6800,0xff0,0x44444444,0xbb0,0x44444bb4,0x1040040001000,0x0,0x1040040001000⟩,⟨0xd0000,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨0x1a00000,0xfff00000,0x0,0xfff00000,0xfff00000,0x1041040001,0x0,0x1041040001⟩,⟨0x210802,0xf0f0f0,0x11111111,0xe0e0e0,0x11e1e1e1,0x41000001000040,0x0,0x41000001000040⟩,⟨0x842008,0xf000f0f,0x88888888,0x7000707,0x87888787,0x0,0x0,0x0⟩,⟨0x1084010,0xf00f0000,0x66666666,0x90090000,0x96696666,0x1000040000040000,0x0,0x1000040000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded145 : SubRefute 28141594 6 :=
  verifiedTable 0x1ad681a 0x1a92808 0x44012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(878618,6),(25976856,5),(28114970,5),(337930,4),(811032,4),(851994,4),(878592,4),(10813450,4),(25952280,4),(25976832,4),(10823690,4),(28141568,4)] inputs145 (by decide +kernel) (ball_cons excluded100 (ball_cons excluded142 (ball_cons excluded127 (ball_cons excluded102 (ball_cons excluded103 (ball_cons excluded97 (ball_cons excluded105 (ball_cons excluded128 (ball_cons excluded122 (ball_cons excluded138 (ball_cons excluded143 (ball_cons excluded144 ball_nil))))))))))))

def inputs146 : List W := [⟨0x19,0x3ff,0x210842108421,0x3de,0x2108421087de,0x1000040041000000040040,0x0,0x1000040041000000040040⟩,⟨0x320,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,0x40040000000040040000000,0x0,0x40040000000040040000000⟩,⟨0x6400,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,0x40001001040001000001001,0x0,0x40001001040001000001001⟩,⟨0xc8000,0x7fe000000,0x2108421084210,0x3de000000,0x21083df084210,0x0,0x0,0x0⟩,⟨0x1900000,0x3fff800000000,0x0,0x3fff800000000,0x3fff800000000,0x41041041000000041041000,0x0,0x41041041000000041041000⟩,⟨0x108421,0xf83e0f801f,0x421084210842,0xe83a0e801d,0x42e8ba2e885d,0x1041000001041000000000,0x0,0x1041000001041000000000⟩,⟨0x842108,0x1f0001f07fe0,0x2108421084210,0xf0000f03de0,0x20f8420f83df0,0x0,0x0,0x0⟩,⟨0x1084210,0x3e007c0000000,0x1ad6b5ad6b5ad,0x2400480000000,0x24d6c9ad6b5ad,0x41000000000000000,0x0,0x41000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded146 : SubRefute 27060025 6 :=
  verifiedTable 0x19ce739 0x198a509 0x44230 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(27034425,7),(27060000,7),(820025,6),(845600,6),(845625,6),(844825,5),(25953048,5),(25976856,5),(25977600,5),(27034400,5),(295209,4),(304416,4),(787224,4),(811032,4),(811776,4),(819225,4)] inputs146 (by decide +kernel) (ball_cons excluded126 (ball_cons excluded141 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded116 (ball_cons excluded101 (ball_cons excluded119 (ball_cons excluded142 (ball_cons excluded137 (ball_cons excluded120 (ball_cons excluded90 (ball_cons excluded111 (ball_cons excluded94 (ball_cons excluded103 (ball_cons excluded112 (ball_cons excluded95 ball_nil))))))))))))))))

def inputs147 : List W := [⟨0x1a,0x1f,0x6318c6318c63,0x1c,0x6318c6318c7c,0x1000000001000040000000,0x0,0x1000000001000040000000⟩,⟨0x340,0x7fe0,0x842108421084,0x6f60,0x842108426f64,0x40040040040040000040040,0x0,0x40040040040040000040040⟩,⟨0x6800,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,0x40001001040001000001001,0x0,0x40001001040001000001001⟩,⟨0xd0000,0x7fe000000,0x2108421084210,0x3de000000,0x21083df084210,0x0,0x0,0x0⟩,⟨0x1a00000,0x3fff800000000,0x0,0x3fff800000000,0x3fff800000000,0x41041041000000041041000,0x0,0x41041041000000041041000⟩,⟨0x210842,0xf83e0f83e0,0x210842108421,0xf03c0f03c0,0x21f07c1f07c1,0x1041000001041000000000,0x0,0x1041000001041000000000⟩,⟨0x842108,0x1f0001f07c1f,0x2108421084210,0xf0000f03c0f,0x20f8420f83e0f,0x0,0x0,0x0⟩,⟨0x1084210,0x3e007c0000000,0x1ce739ce739ce,0x2200440000000,0x22e745ce739ce,0x41000000000000000,0x0,0x41000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded147 : SubRefute 28142426 6 :=
  verifiedTable 0x1ad6b5a 0x1a92948 0x44212 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(28115802,7),(28141594,7),(852826,6),(878618,6),(879450,6),(879424,5),(25953048,5),(25976856,5),(25977600,5),(28114970,5),(328010,4),(337930,4),(787224,4),(811032,4),(811776,4),(851994,4)] inputs147 (by decide +kernel) (ball_cons excluded131 (ball_cons excluded145 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded117 (ball_cons excluded110 (ball_cons excluded119 (ball_cons excluded142 (ball_cons excluded137 (ball_cons excluded127 (ball_cons excluded91 (ball_cons excluded102 (ball_cons excluded94 (ball_cons excluded103 (ball_cons excluded112 (ball_cons excluded97 ball_nil))))))))))))))))

def inputs148 : List W := [⟨0x1b,0xff,0x333333333333,0xcc,0x3333333333cc,0x40040000000000000000,0x0,0x40040000000000000000⟩,⟨0x6c00,0xfff00,0x444444444444,0xbbb00,0x4444444bbb44,0x41001001001001001000000,0x0,0x41001001001001001000000⟩,⟨0xd8000,0xfff00000,0x888888888888,0x77700000,0x888877788888,0x0,0x0,0x0⟩,⟨0x1b00000,0xffff00000000,0x0,0xffff00000000,0xffff00000000,0x41041041040001041001,0x0,0x41041041040001041001⟩,⟨0x108401,0xf00f00f0f,0x0,0xf00f00f0f,0xf00f00f0f,0x41041000040041040001040,0x0,0x41041000040041040001040⟩,⟨0x210802,0xf00f00f000,0x111111111111,0xe00e00e000,0x11e11e11e111,0x40000041040000040040000,0x0,0x40000041040000040040000⟩,⟨0x842008,0xf00000f00f0,0x888888888888,0x70000070070,0x878888878878,0x0,0x0,0x0⟩,⟨0x1084010,0xf000f0000000,0x666666666666,0x900090000000,0x966696666666,0x1000000001040000000000,0x0,0x1000000001040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded148 : SubRefute 29223963 6 :=
  verifiedTable 0x1bdec1b 0x1b9ac09 0x44012 0xffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(912411,7),(28141594,7),(878618,6),(844825,5),(884763,5),(25976856,5),(28114970,5),(337930,4),(360459,4),(811032,4),(819225,4),(844800,4),(851994,4),(878592,4),(10813450,4),(25952280,4)] inputs148 (by decide +kernel) (ball_cons excluded108 (ball_cons excluded145 (ball_cons excluded100 (ball_cons excluded101 (ball_cons excluded87 (ball_cons excluded142 (ball_cons excluded127 (ball_cons excluded102 (ball_cons excluded92 (ball_cons excluded103 (ball_cons excluded95 (ball_cons excluded104 (ball_cons excluded97 (ball_cons excluded105 (ball_cons excluded128 (ball_cons excluded122 ball_nil))))))))))))))))

def inputs149 : List W := [⟨0x360,0xff,0x333333333333,0xcc,0x3333333333cc,0x40040000000000000000,0x0,0x40040000000000000000⟩,⟨0x6c00,0xfff00,0x444444444444,0xbbb00,0x4444444bbb44,0x41001001001001001000000,0x0,0x41001001001001001000000⟩,⟨0xd8000,0xfff00000,0x888888888888,0x77700000,0x888877788888,0x0,0x0,0x0⟩,⟨0x1b00000,0xffff00000000,0x0,0xffff00000000,0xffff00000000,0x41041041040001041001,0x0,0x41041041040001041001⟩,⟨0x108420,0xf00f00f00,0x111111111111,0xe00e00e00,0x111e11e11e11,0x40041000040000040040000,0x0,0x40041000040000040040000⟩,⟨0x210840,0xf00f00f00f,0x0,0xf00f00f00f,0xf00f00f00f,0x41000041040041040001040,0x0,0x41000041040041040001040⟩,⟨0x842100,0xf00000f00f0,0x888888888888,0x70000070070,0x878888878878,0x0,0x0,0x0⟩,⟨0x1084200,0xf000f0000000,0x666666666666,0x900090000000,0x966696666666,0x1000000001040000000000,0x0,0x1000000001040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded149 : SubRefute 29224800 6 :=
  verifiedTable 0x1bdef60 0x1b9ad40 0x44220 0xffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(913248,7),(27060000,7),(845600,6),(879424,5),(885600,5),(25977600,5),(27034400,5),(304416,4),(360800,4),(811776,4),(820000,4),(844800,4),(852800,4),(878592,4),(9732384,4),(25953024,4)] inputs149 (by decide +kernel) (ball_cons excluded114 (ball_cons excluded141 (ball_cons excluded109 (ball_cons excluded110 (ball_cons excluded88 (ball_cons excluded137 (ball_cons excluded120 (ball_cons excluded111 (ball_cons excluded93 (ball_cons excluded112 (ball_cons excluded96 (ball_cons excluded104 (ball_cons excluded98 (ball_cons excluded105 (ball_cons excluded121 (ball_cons excluded123 ball_nil))))))))))))))))

def inputs150 : List W := [⟨0x1b,0xfff,0xc30c30c30c30c30c30c3,0xf3c,0xc30c30c30c30c30c3f3c,0x40000000001001000000,0x0,0x40000000001001000000⟩,⟨0x360,0xfff000,0x30c30c30c30c30c30c30c,0xcf3000,0x30c30c30c30c30ccf330c,0x1000001000000040000,0x0,0x1000001000000040000⟩,⟨0x6c00,0x3ffff000000,0x410410410410410410410,0x2fbef000000,0x41041041042fbef410410,0x40040001040,0x0,0x40040001040⟩,⟨0xd8000,0xffffc0000000000,0x820820820820820820820,0x7df7c0000000000,0x8208207df7e0820820820,0x0,0x0,0x0⟩,⟨0x1b00000,0xffffff000000000000000,0x0,0xffffff000000000000000,0xffffff000000000000000,0x1041001,0x0,0x1041001⟩,⟨0x108421,0x3f000fc003f00003f,0x104104104104104104104,0x3b000ec003b00003b,0x10413b104ec413b10413b,0x40001040000000000,0x0,0x40001040000000000⟩,⟨0x210842,0xfc003f000fc003f000,0x41041041041041041041,0xf8003e000f8003e000,0x41f8107e041f8107e041,0x1000001040000000,0x0,0x1000001040000000⟩,⟨0x842108,0x3f00000003f000fc0fc0,0x820820820820820820820,0x1f00000001f0007c07c0,0x81f82082081f8207e07e0,0x40000000000000,0x0,0x40000000000000⟩,⟨0x1084210,0xfc0000fc0000000000000,0x69a69a69a69a69a69a69a,0x940000940000000000000,0x95a69a95a69a69a69a69a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded150 : SubRefute 29224827 9 :=
  verifiedTable 0x1bdef7b 0x1b9ad49 0x44232 0xfffffffffffffffffffff 0x820820820820820820820 0x8a28a28a28a28a28a2860 9 [(913275,9),(29197179,8),(885627,7),(912411,7),(913248,7),(27034425,7),(27060000,7),(28115802,7),(28141594,7),(20565619,7),(27060025,7),(28142426,7),(29223963,7),(29224800,7)] inputs150 (by decide +kernel) (ball_cons excluded118 (ball_cons excluded136 (ball_cons excluded99 (ball_cons excluded108 (ball_cons excluded114 (ball_cons excluded126 (ball_cons excluded141 (ball_cons excluded131 (ball_cons excluded145 (ball_cons excluded78 (ball_cons excluded146 (ball_cons excluded147 (ball_cons excluded148 (ball_cons excluded149 ball_nil))))))))))))))

def inputs151 : List W := [⟨0x1c,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x380,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xe0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x20084,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x40108,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x80210,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded151 : SubRefute 918428 4 :=
  verifiedTable 0xe039c 0xa018c 0x40210 0x3ffff 0x0 0x0 4 [] inputs151 (by decide +kernel) ball_nil

def inputs152 : List W := [⟨0x3a0,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0xe8000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x8020,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x20080,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x40100,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x80200,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded152 : SubRefute 951200 4 :=
  verifiedTable 0xe83a0 0xa8180 0x40220 0x7fff 0x0 0x0 4 [] inputs152 (by decide +kernel) ball_nil

def inputs153 : List W := [⟨0x1a0,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x68000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x8020,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x20080,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x40100,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded153 : SubRefute 426400 3 :=
  verifiedTable 0x681a0 0x28180 0x40020 0xff 0x0 0x0 3 [] inputs153 (by decide +kernel) ball_nil

def inputs154 : List W := [⟨0x1c,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xe0000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x20004,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x40008,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x80010,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded154 : SubRefute 917532 3 :=
  verifiedTable 0xe001c 0xa000c 0x40010 0xff 0x0 0x0 3 [] inputs154 (by decide +kernel) ball_nil

def inputs155 : List W := [⟨0x380,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xe0000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x20080,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x40100,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x80200,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded155 : SubRefute 918400 3 :=
  verifiedTable 0xe0380 0xa0180 0x40200 0xff 0x0 0x0 3 [] inputs155 (by decide +kernel) ball_nil

def inputs156 : List W := [⟨0xd,0x3f,0x0,0x3f,0x3f,0x0,0x0,0x0⟩,⟨0x1a0,0x3c0,0x1555,0x280,0x1695,0x0,0x0,0x0⟩,⟨0x68000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x8021,0xc03,0x1555,0x802,0x1956,0x0,0x0,0x0⟩,⟨0x20084,0x30cc,0x0,0x30cc,0x30cc,0x0,0x0,0x0⟩,⟨0x40108,0x330,0x2aaa,0x110,0x299a,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded156 : SubRefute 426413 3 :=
  verifiedTable 0x681ad 0x2818d 0x40020 0x3fff 0x0 0x0 3 [] inputs156 (by decide +kernel) ball_nil

def inputs157 : List W := [⟨0x1d,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0xe8000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x8001,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x20004,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x40008,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x80010,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded157 : SubRefute 950301 3 :=
  verifiedTable 0xe801d 0xa800d 0x40010 0xfff 0x0 0x0 3 [] inputs157 (by decide +kernel) ball_nil

def inputs158 : List W := [⟨0x1d,0xfff,0x11111111,0xeee,0x11111eee,0x40040001001000,0x0,0x40040001001000⟩,⟨0x3a0,0xff000,0x66666666,0x99000,0x66699666,0x40001001000000000,0x0,0x40001001000000000⟩,⟨0xe8000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x8021,0xf0000f,0x22222222,0xd0000d,0x22d2222d,0x41000040000040,0x0,0x41000040000040⟩,⟨0x20084,0xf00f0f0,0x0,0xf00f0f0,0xf00f0f0,0x41040040001,0x0,0x41040040001⟩,⟨0x40108,0xf0f00,0x88888888,0x70700,0x88878788,0x0,0x0,0x0⟩,⟨0x80210,0xf0000000,0x55555555,0xa0000000,0xa5555555,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded158 : SubRefute 951229 6 :=
  verifiedTable 0xe83bd 0xa818d 0x40230 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(820025,6),(918428,5),(951200,5),(295209,4),(426400,4),(787224,4),(819225,4),(820000,4),(917532,4),(918400,4),(426413,4),(950301,4)] inputs158 (by decide +kernel) (ball_cons excluded85 (ball_cons excluded151 (ball_cons excluded152 (ball_cons excluded90 (ball_cons excluded153 (ball_cons excluded94 (ball_cons excluded95 (ball_cons excluded96 (ball_cons excluded154 (ball_cons excluded155 (ball_cons excluded156 (ball_cons excluded157 ball_nil))))))))))))

def inputs159 : List W := [⟨0x1e,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0xf0000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x10002,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x20004,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x40008,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x80010,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded159 : SubRefute 983070 4 :=
  verifiedTable 0xf001e 0xb000c 0x40012 0x7fff 0x0 0x0 4 [] inputs159 (by decide +kernel) ball_nil

def inputs160 : List W := [⟨0xe,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x70000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x10002,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x20004,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x40008,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded160 : SubRefute 458766 3 :=
  verifiedTable 0x7000e 0x3000c 0x40002 0xff 0x0 0x0 3 [] inputs160 (by decide +kernel) ball_nil

def inputs161 : List W := [⟨0xe,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x1c0,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x70000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x10042,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x20084,0x30c3,0x0,0x30c3,0x30c3,0x0,0x0,0x0⟩,⟨0x40108,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded161 : SubRefute 459214 3 :=
  verifiedTable 0x701ce 0x301cc 0x40002 0x3fff 0x0 0x0 3 [] inputs161 (by decide +kernel) ball_nil

def inputs162 : List W := [⟨0x3c0,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0xf0000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x10040,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x20080,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x40100,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x80200,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded162 : SubRefute 984000 3 :=
  verifiedTable 0xf03c0 0xb01c0 0x40200 0xfff 0x0 0x0 3 [] inputs162 (by decide +kernel) ball_nil

def inputs163 : List W := [⟨0x1e,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x3c0,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0xf0000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x10042,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x20084,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x41040040001,0x0,0x41040040001⟩,⟨0x40108,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x80210,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded163 : SubRefute 984030 6 :=
  verifiedTable 0xf03de 0xb01cc 0x40212 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(852826,6),(918428,5),(983070,5),(328010,4),(458766,4),(787224,4),(851994,4),(852800,4),(917532,4),(918400,4),(459214,4),(984000,4)] inputs163 (by decide +kernel) (ball_cons excluded86 (ball_cons excluded151 (ball_cons excluded159 (ball_cons excluded91 (ball_cons excluded160 (ball_cons excluded94 (ball_cons excluded97 (ball_cons excluded98 (ball_cons excluded154 (ball_cons excluded155 (ball_cons excluded161 (ball_cons excluded162 ball_nil))))))))))))

def inputs164 : List W := [⟨0xf,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0x1e0,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0x78000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x8021,0x1c0007,0x2492492,0x140005,0x2552495,0x0,0x0,0x0⟩,⟨0x10042,0xe00e00,0x1249249,0xc00c00,0x1c49c49,0x0,0x0,0x0⟩,⟨0x20084,0x7007038,0x0,0x7007038,0x7007038,0x0,0x0,0x0⟩,⟨0x40108,0x381c0,0x4924924,0x180c0,0x491c8e4,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded164 : SubRefute 492015 5 :=
  verifiedTable 0x781ef 0x381cd 0x40022 0x7ffffff 0x0 0x0 5 [] inputs164 (by decide +kernel) ball_nil

def inputs165 : List W := [⟨0x1f,0xfff,0x333333,0xccc,0x333ccc,0x0,0x0,0x0⟩,⟨0x3e0,0xfff000,0xcccccc,0x333000,0x333ccc,0x0,0x0,0x0⟩,⟨0x21,0xf,0x444444,0xb,0x44444b,0x0,0x0,0x0⟩,⟨0x42,0xf000,0x111111,0xe000,0x11e111,0x0,0x0,0x0⟩,⟨0x84,0xf00f0,0x0,0xf00f0,0xf00f0,0x0,0x0,0x0⟩,⟨0x108,0xf00f00,0x0,0xf00f00,0xf00f00,0x0,0x0,0x0⟩,⟨0x210,0x0,0xaaaaaa,0x0,0xaaaaaa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded165 : SubRefute 1023 4 :=
  verifiedTable 0x3ff 0x1cd 0x232 0xffffff 0x0 0x0 4 [] inputs165 (by decide +kernel) ball_nil

def inputs166 : List W := [⟨0x1f,0x1ff,0xdb6db,0x124,0xdb724,0x0,0x0,0x0⟩,⟨0xf8000,0x1ffe00,0x124924,0xdb600,0xdb724,0x0,0x0,0x0⟩,⟨0x8001,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x10002,0x7000,0x49249,0x6000,0x4e249,0x0,0x0,0x0⟩,⟨0x20004,0x38038,0x0,0x38038,0x38038,0x0,0x0,0x0⟩,⟨0x40008,0x1c0,0x124924,0xc0,0x1248e4,0x0,0x0,0x0⟩,⟨0x80010,0x1c0000,0x92492,0x140000,0x152492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded166 : SubRefute 1015839 4 :=
  verifiedTable 0xf801f 0xb800d 0x40012 0x1fffff 0x0 0x0 4 [] inputs166 (by decide +kernel) ball_nil

def inputs167 : List W := [⟨0x3e0,0x1ff,0xdb6db,0x124,0xdb724,0x0,0x0,0x0⟩,⟨0xf8000,0x1ffe00,0x124924,0xdb600,0xdb724,0x0,0x0,0x0⟩,⟨0x8020,0xe00,0x49249,0xc00,0x49c49,0x0,0x0,0x0⟩,⟨0x10040,0x7007,0x0,0x7007,0x7007,0x0,0x0,0x0⟩,⟨0x20080,0x38038,0x0,0x38038,0x38038,0x0,0x0,0x0⟩,⟨0x40100,0x1c0,0x124924,0xc0,0x1248e4,0x0,0x0,0x0⟩,⟨0x80200,0x1c0000,0x92492,0x140000,0x152492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded167 : SubRefute 1016800 4 :=
  verifiedTable 0xf83e0 0xb81c0 0x40220 0x1fffff 0x0 0x0 4 [] inputs167 (by decide +kernel) ball_nil

def inputs168 : List W := [⟨0x1f,0x7fff,0x6318c6318c63,0x739c,0x6318c631f39c,0x40000001001000000000000,0x0,0x40000001001000000000000⟩,⟨0x3e0,0x3fff8000,0x18c6318c6318c,0x27398000,0x18c632739b18c,0x1000040000040000000000,0x0,0x1000040000040000000000⟩,⟨0xf8000,0x3ffffc0000000,0x2108421084210,0x1ef7bc0000000,0x1ef7be1084210,0x1000000000000000000,0x0,0x1000000000000000000⟩,⟨0x8021,0x7c000001f,0x842108421084,0x6c000001b,0x8426c842109b,0x40040000040001000,0x0,0x40040000040001000⟩,⟨0x10042,0xf8000f8000,0x210842108421,0xf0000f0000,0x21f0421f0421,0x1040000001000040,0x0,0x1040000001000040⟩,⟨0x20084,0x1f0001f003e0,0x0,0x1f0001f003e0,0x1f0001f003e0,0x1040041040001,0x0,0x1040041040001⟩,⟨0x40108,0x3e007c00,0x2108421084210,0x1e003c00,0x210841f083e10,0x40000000000000000000,0x0,0x40000000000000000000⟩,⟨0x80210,0x3e00000000000,0x14a5294a5294a,0x2a00000000000,0x2aa5294a5294a,0x1000040000,0x0,0x1000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded168 : SubRefute 1016831 7 :=
  verifiedTable 0xf83ff 0xb81cd 0x40232 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a1861860820 7 [(885627,7),(951229,7),(984030,7),(360811,6),(820025,6),(852826,6),(492015,6),(884763,5),(885600,5),(918428,5),(951200,5),(983070,5),(1023,5),(754423,5),(1015839,5),(1016800,5)] inputs168 (by decide +kernel) (ball_cons excluded99 (ball_cons excluded158 (ball_cons excluded163 (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded86 (ball_cons excluded164 (ball_cons excluded87 (ball_cons excluded88 (ball_cons excluded151 (ball_cons excluded152 (ball_cons excluded159 (ball_cons excluded165 (ball_cons excluded51 (ball_cons excluded166 (ball_cons excluded167 ball_nil))))))))))))))))

def inputs169 : List W := [⟨0x1a0,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x68000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xd00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x108020,0x71c0,0x9249,0x6180,0xe389,0x0,0x0,0x0⟩,⟨0x420080,0xe07,0x24924,0x603,0x24723,0x0,0x0,0x0⟩,⟨0x840100,0x38038,0x12492,0x28028,0x2a4aa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded169 : SubRefute 14057888 5 :=
  verifiedTable 0xd681a0 0x928180 0x440020 0x3ffff 0x0 0x0 5 [] inputs169 (by decide +kernel) ball_nil

def inputs170 : List W := [⟨0xe,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x70000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xe00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x210002,0x71c0,0x9249,0x6180,0xe389,0x0,0x0,0x0⟩,⟨0x420004,0xe07,0x24924,0x603,0x24723,0x0,0x0,0x0⟩,⟨0x840008,0x38038,0x12492,0x28028,0x2a4aa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded170 : SubRefute 15138830 5 :=
  verifiedTable 0xe7000e 0xa3000c 0x440002 0x3ffff 0x0 0x0 5 [] inputs170 (by decide +kernel) ball_nil

def inputs171 : List W := [⟨0xd,0x1ff,0x0,0x1ff,0x1ff,0x0,0x0,0x0⟩,⟨0x1a0,0x7e00,0x1249249,0x6c00,0x124ec49,0x0,0x0,0x0⟩,⟨0x68000,0x1f8000,0x2492492,0x168000,0x256a492,0x0,0x0,0x0⟩,⟨0xd00000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x108021,0xe38007,0x1249249,0xc30006,0x1c7124e,0x0,0x0,0x0⟩,⟨0x420084,0x1c0e38,0x4924924,0xc0618,0x48e471c,0x0,0x0,0x0⟩,⟨0x840108,0x70071c0,0x2492492,0x5005140,0x5495552,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded171 : SubRefute 14057901 5 :=
  verifiedTable 0xd681ad 0x92818d 0x440020 0x7ffffff 0x0 0x0 5 [] inputs171 (by decide +kernel) ball_nil

def inputs172 : List W := [⟨0xe,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0x1c0,0x7fc0,0x0,0x7fc0,0x7fc0,0x0,0x0,0x0⟩,⟨0x70000,0x1f8000,0x2492492,0x168000,0x256a492,0x0,0x0,0x0⟩,⟨0xe00000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x210042,0xe381c0,0x1249249,0xc30180,0x1c71389,0x0,0x0,0x0⟩,⟨0x420084,0x1c0e07,0x4924924,0xc0603,0x48e4723,0x0,0x0,0x0⟩,⟨0x840108,0x7007038,0x2492492,0x5005028,0x54954aa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded172 : SubRefute 15139278 5 :=
  verifiedTable 0xe701ce 0xa301cc 0x440002 0x7ffffff 0x0 0x0 5 [] inputs172 (by decide +kernel) ball_nil

def inputs173 : List W := [⟨0xf,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0x1e0,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0xf00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x100021,0x1c0007,0x2492492,0x140005,0x2552495,0x0,0x0,0x0⟩,⟨0x200042,0xe00e00,0x1249249,0xc00c00,0x1c49c49,0x0,0x0,0x0⟩,⟨0x400084,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x800108,0x70381c0,0x0,0x70381c0,0x70381c0,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded173 : SubRefute 15729135 5 :=
  verifiedTable 0xf001ef 0xb001cd 0x400022 0x7ffffff 0x0 0x0 5 [] inputs173 (by decide +kernel) ball_nil

def inputs174 : List W := [⟨0xf,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0x78000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0xf00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108001,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x210002,0xe07000,0x1249249,0xc06000,0x1c4e249,0x0,0x0,0x0⟩,⟨0x420004,0x38038,0x4924924,0x18018,0x491c91c,0x0,0x0,0x0⟩,⟨0x840008,0x70001c0,0x2492492,0x5000140,0x5492552,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded174 : SubRefute 16220175 5 :=
  verifiedTable 0xf7800f 0xb3800d 0x440002 0x7ffffff 0x0 0x0 5 [] inputs174 (by decide +kernel) ball_nil

def inputs175 : List W := [⟨0x1e0,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0x78000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0xf00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108020,0x1c0e00,0x1249249,0x180c00,0x1389c49,0x0,0x0,0x0⟩,⟨0x210040,0xe07007,0x0,0xe07007,0xe07007,0x0,0x0,0x0⟩,⟨0x420080,0x38038,0x4924924,0x18018,0x491c91c,0x0,0x0,0x0⟩,⟨0x840100,0x70001c0,0x2492492,0x5000140,0x5492552,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded175 : SubRefute 16220640 5 :=
  verifiedTable 0xf781e0 0xb381c0 0x440020 0x7ffffff 0x0 0x0 5 [] inputs175 (by decide +kernel) ball_nil

def inputs176 : List W := [⟨0xf,0xfff,0x111111111111,0xeee,0x111111111eee,0x40000000000001000,0x0,0x40000000000001000⟩,⟨0x1e0,0xfff000,0x222222222222,0xddd000,0x222222ddd222,0x1000000000040000,0x0,0x1000000000040000⟩,⟨0x78000,0xfff000000,0x444444444444,0xbbb000000,0x444bbb444444,0x40000000000040,0x0,0x40000000000040⟩,⟨0xf00000,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,0x1000001,0x0,0x1000001⟩,⟨0x108021,0xf00f00000f,0x222222222222,0xd00d00000d,0x22d22d22222d,0x1000000040000,0x0,0x1000000040000⟩,⟨0x210042,0xf00f000f000,0x111111111111,0xe00e000e000,0x1e11e111e111,0x40000001000,0x0,0x40000001000⟩,⟨0x420084,0xf000f00f0,0x888888888888,0x700070070,0x888788878878,0x1000000001,0x0,0x1000000001⟩,⟨0x840108,0xf00000f00f00,0x444444444444,0xb00000b00b00,0xb44444b44b44,0x40000040,0x0,0x40000040⟩]

set_option maxHeartbeats 0 in
theorem excluded176 : SubRefute 16220655 7 :=
  verifiedTable 0xf781ef 0xb381cd 0x440022 0xffffffffffff 0x820820820820820820 0x861861861861861861 7 [(360811,6),(7340263,6),(14057888,6),(15138830,6),(492015,6),(7569639,6),(11895147,6),(14057901,6),(15139278,6),(15729135,6),(16220175,6),(16220640,6)] inputs176 (by decide +kernel) (ball_cons excluded84 (ball_cons excluded0 (ball_cons excluded169 (ball_cons excluded170 (ball_cons excluded164 (ball_cons excluded50 (ball_cons excluded132 (ball_cons excluded171 (ball_cons excluded172 (ball_cons excluded173 (ball_cons excluded174 (ball_cons excluded175 ball_nil))))))))))))

def inputs177 : List W := [⟨0x1c,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x380,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x400084,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x800108,0x7e38,0x0,0x7e38,0x7e38,0x0,0x0,0x0⟩,⟨0x1000210,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded177 : SubRefute 29361052 4 :=
  verifiedTable 0x1c0039c 0x180018c 0x400210 0x3ffff 0x0 0x0 4 [] inputs177 (by decide +kernel) ball_nil

def inputs178 : List W := [⟨0x3a0,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0x1d00000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x100020,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x400080,0x7,0x4924,0x3,0x4923,0x0,0x0,0x0⟩,⟨0x800100,0xe38,0x0,0xe38,0xe38,0x0,0x0,0x0⟩,⟨0x1000200,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded178 : SubRefute 30409632 4 :=
  verifiedTable 0x1d003a0 0x1900180 0x400220 0x7fff 0x0 0x0 4 [] inputs178 (by decide +kernel) ball_nil

def inputs179 : List W := [⟨0x1a0,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xd00000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x100020,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x400080,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x800100,0xcc,0x0,0xcc,0xcc,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded179 : SubRefute 13631904 3 :=
  verifiedTable 0xd001a0 0x900180 0x400020 0xff 0x0 0x0 3 [] inputs179 (by decide +kernel) ball_nil

def inputs180 : List W := [⟨0x1c,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1c00000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x400004,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x800008,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1000010,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded180 : SubRefute 29360156 3 :=
  verifiedTable 0x1c0001c 0x180000c 0x400010 0xff 0x0 0x0 3 [] inputs180 (by decide +kernel) ball_nil

def inputs181 : List W := [⟨0x380,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1c00000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x400080,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x800100,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1000200,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded181 : SubRefute 29361024 3 :=
  verifiedTable 0x1c00380 0x1800180 0x400200 0xff 0x0 0x0 3 [] inputs181 (by decide +kernel) ball_nil

def inputs182 : List W := [⟨0xd,0x3f,0x0,0x3f,0x3f,0x0,0x0,0x0⟩,⟨0x1a0,0x3c0,0x1555,0x280,0x1695,0x0,0x0,0x0⟩,⟨0xd00000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x100021,0xc03,0x1555,0x802,0x1956,0x0,0x0,0x0⟩,⟨0x400084,0xcc,0x2aaa,0x44,0x2a66,0x0,0x0,0x0⟩,⟨0x800108,0x3330,0x0,0x3330,0x3330,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded182 : SubRefute 13631917 3 :=
  verifiedTable 0xd001ad 0x90018d 0x400020 0x3fff 0x0 0x0 3 [] inputs182 (by decide +kernel) ball_nil

def inputs183 : List W := [⟨0x1d,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0x1d00000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x100001,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x400004,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0x800008,0x330,0x0,0x330,0x330,0x0,0x0,0x0⟩,⟨0x1000010,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded183 : SubRefute 30408733 3 :=
  verifiedTable 0x1d0001d 0x190000d 0x400010 0xfff 0x0 0x0 3 [] inputs183 (by decide +kernel) ball_nil

def inputs184 : List W := [⟨0x1d,0xfff,0x11111111,0xeee,0x11111eee,0x40040001001000,0x0,0x40040001001000⟩,⟨0x3a0,0xff000,0x66666666,0x99000,0x66699666,0x40001001000000000,0x0,0x40001001000000000⟩,⟨0x1d00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x100021,0xf0000f,0x22222222,0xd0000d,0x22d2222d,0x41000040000040,0x0,0x41000040000040⟩,⟨0x400084,0xf0f0,0x88888888,0x7070,0x88887878,0x0,0x0,0x0⟩,⟨0x800108,0xf0f0f00,0x0,0xf0f0f00,0xf0f0f00,0x41040040001,0x0,0x41040040001⟩,⟨0x1000210,0xf0000000,0x55555555,0xa0000000,0xa5555555,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded184 : SubRefute 30409661 6 :=
  verifiedTable 0x1d003bd 0x190018d 0x400230 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(22020789,6),(29361052,5),(30409632,5),(5243045,4),(13631904,4),(20972180,4),(22020117,4),(22020768,4),(29360156,4),(29361024,4),(13631917,4),(30408733,4)] inputs184 (by decide +kernel) (ball_cons excluded1 (ball_cons excluded177 (ball_cons excluded178 (ball_cons excluded7 (ball_cons excluded179 (ball_cons excluded11 (ball_cons excluded12 (ball_cons excluded13 (ball_cons excluded180 (ball_cons excluded181 (ball_cons excluded182 (ball_cons excluded183 ball_nil))))))))))))

def inputs185 : List W := [⟨0x1c,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0xe0000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x420004,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x840008,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨0x1080010,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded185 : SubRefute 30277660 5 :=
  verifiedTable 0x1ce001c 0x18a000c 0x440010 0x3ffff 0x0 0x0 5 [] inputs185 (by decide +kernel) ball_nil

def inputs186 : List W := [⟨0x380,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0xe0000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x420080,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x840100,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨0x1080200,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded186 : SubRefute 30278528 5 :=
  verifiedTable 0x1ce0380 0x18a0180 0x440200 0x3ffff 0x0 0x0 5 [] inputs186 (by decide +kernel) ball_nil

def inputs187 : List W := [⟨0x1c,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨0x380,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨0xe0000,0xff0000,0x44444444,0xbb0000,0x44bb4444,0x0,0x0,0x0⟩,⟨0x1c00000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x420084,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x840108,0xf00f0f0,0x44444444,0xb00b0b0,0x4b44b4b4,0x0,0x0,0x0⟩,⟨0x1080210,0xf0f00000,0x33333333,0xc0c00000,0xc3c33333,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded187 : SubRefute 30278556 5 :=
  verifiedTable 0x1ce039c 0x18a018c 0x440210 0xffffffff 0x0 0x0 5 [] inputs187 (by decide +kernel) ball_nil

def inputs188 : List W := [⟨0x1d,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0xe8000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0x1d00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108001,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x420004,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x840008,0xe001c0,0x2492492,0xa00140,0x2a92552,0x0,0x0,0x0⟩,⟨0x1080010,0x7038000,0x1249249,0x6030000,0x6271249,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded188 : SubRefute 31359005 5 :=
  verifiedTable 0x1de801d 0x19a800d 0x440010 0x7ffffff 0x0 0x0 5 [] inputs188 (by decide +kernel) ball_nil

def inputs189 : List W := [⟨0x3a0,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨0xe8000,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨0x1d00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x108020,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨0x420080,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨0x840100,0xf0000f0,0x44444444,0xb0000b0,0x4b4444b4,0x0,0x0,0x0⟩,⟨0x1080200,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded189 : SubRefute 31359904 5 :=
  verifiedTable 0x1de83a0 0x19a8180 0x440220 0xffffffff 0x0 0x0 5 [] inputs189 (by decide +kernel) ball_nil

def inputs190 : List W := [⟨0x1d,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0x1001000001000040000000,0x0,0x1001000001000040000000⟩,⟨0x3a0,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0x40000040000000000,0x0,0x40000040000000000⟩,⟨0xe8000,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x1000040000,0x0,0x1000040000⟩,⟨0x1d00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1040000000000001000001,0x0,0x1040000000000001000001⟩,⟨0x108021,0x1f003e00001f,0x8421084210842,0x1d003a00001d,0x85d10ba21085d,0x40040001001040000000000,0x0,0x40040001001040000000000⟩,⟨0x420084,0x7c00f83e0,0x42108421084210,0x3c00781e0,0x421083e107c1f0,0x1001000,0x0,0x1001000⟩,⟨0x840108,0x3e00001f07c00,0x21084210842108,0x2e00001705c00,0x22e84211745d08,0x40000000000001000000040,0x0,0x40000000000001000000040⟩,⟨0x1080210,0x7c00f800000000,0x14a5294a5294a5,0x6800d000000000,0x68a5d14a5294a5,0x40000040000000,0x0,0x40000040000000⟩]

set_option maxHeartbeats 0 in
theorem excluded190 : SubRefute 31359933 7 :=
  verifiedTable 0x1de83bd 0x19a818d 0x440230 0x7fffffffffffff 0x820820820820820820820820 0x8a28a1861861861861820820 7 [(951229,7),(22708917,7),(27034425,7),(30409661,7),(820025,6),(14057888,6),(22020789,6),(30277660,6),(30278528,6),(14057901,6),(30278556,6),(31359005,6),(31359904,6),(918428,5),(951200,5),(21627540,5)] inputs190 (by decide +kernel) (ball_cons excluded158 (ball_cons excluded44 (ball_cons excluded126 (ball_cons excluded184 (ball_cons excluded85 (ball_cons excluded169 (ball_cons excluded1 (ball_cons excluded185 (ball_cons excluded186 (ball_cons excluded171 (ball_cons excluded187 (ball_cons excluded188 (ball_cons excluded189 (ball_cons excluded151 (ball_cons excluded152 (ball_cons excluded37 ball_nil))))))))))))))))

def inputs191 : List W := [⟨0x1e,0x3f,0x36db,0x24,0x36e4,0x0,0x0,0x0⟩,⟨0x1e00000,0x7fc0,0x4924,0x36c0,0x36e4,0x0,0x0,0x0⟩,⟨0x200002,0x1c0,0x1249,0x180,0x1389,0x0,0x0,0x0⟩,⟨0x400004,0x7,0x4924,0x3,0x4923,0x0,0x0,0x0⟩,⟨0x800008,0xe38,0x0,0xe38,0xe38,0x0,0x0,0x0⟩,⟨0x1000010,0x7000,0x2492,0x5000,0x5492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded191 : SubRefute 31457310 4 :=
  verifiedTable 0x1e0001e 0x1a0000c 0x400012 0x7fff 0x0 0x0 4 [] inputs191 (by decide +kernel) ball_nil

def inputs192 : List W := [⟨0xe,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xe00000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x200002,0x30,0x55,0x20,0x65,0x0,0x0,0x0⟩,⟨0x400004,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x800008,0xcc,0x0,0xcc,0xcc,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded192 : SubRefute 14680078 3 :=
  verifiedTable 0xe0000e 0xa0000c 0x400002 0xff 0x0 0x0 3 [] inputs192 (by decide +kernel) ball_nil

def inputs193 : List W := [⟨0xe,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x1c0,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0xe00000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x200042,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x400084,0xc3,0x2aaa,0x41,0x2a69,0x0,0x0,0x0⟩,⟨0x800108,0x330c,0x0,0x330c,0x330c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded193 : SubRefute 14680526 3 :=
  verifiedTable 0xe001ce 0xa001cc 0x400002 0x3fff 0x0 0x0 3 [] inputs193 (by decide +kernel) ball_nil

def inputs194 : List W := [⟨0x3c0,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0x1e00000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x200040,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x400080,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0x800100,0x330,0x0,0x330,0x330,0x0,0x0,0x0⟩,⟨0x1000200,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded194 : SubRefute 31458240 3 :=
  verifiedTable 0x1e003c0 0x1a001c0 0x400200 0xfff 0x0 0x0 3 [] inputs194 (by decide +kernel) ball_nil

def inputs195 : List W := [⟨0x1e,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x3c0,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0x1e00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x200042,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x400084,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨0x800108,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,0x41040040001,0x0,0x41040040001⟩,⟨0x1000210,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded195 : SubRefute 31458270 6 :=
  verifiedTable 0x1e003de 0x1a001cc 0x400212 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(23069398,6),(29361052,5),(31457310,5),(6291654,4),(14680078,4),(20972180,4),(23068694,4),(23069376,4),(29360156,4),(29361024,4),(14680526,4),(31458240,4)] inputs195 (by decide +kernel) (ball_cons excluded2 (ball_cons excluded177 (ball_cons excluded191 (ball_cons excluded8 (ball_cons excluded192 (ball_cons excluded11 (ball_cons excluded14 (ball_cons excluded15 (ball_cons excluded180 (ball_cons excluded181 (ball_cons excluded193 (ball_cons excluded194 ball_nil))))))))))))

def inputs196 : List W := [⟨0x1e,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨0xf0000,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨0x1e00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x210002,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨0x420004,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨0x840008,0xf0000f0,0x44444444,0xb0000b0,0x4b4444b4,0x0,0x0,0x0⟩,⟨0x1080010,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded196 : SubRefute 32440350 5 :=
  verifiedTable 0x1ef001e 0x1ab000c 0x440012 0xffffffff 0x0 0x0 5 [] inputs196 (by decide +kernel) ball_nil

def inputs197 : List W := [⟨0x3c0,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0xf0000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0x1e00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x210040,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x420080,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x840100,0xe001c0,0x2492492,0xa00140,0x2a92552,0x0,0x0,0x0⟩,⟨0x1080200,0x7038000,0x1249249,0x6030000,0x6271249,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded197 : SubRefute 32441280 5 :=
  verifiedTable 0x1ef03c0 0x1ab01c0 0x440200 0x7ffffff 0x0 0x0 5 [] inputs197 (by decide +kernel) ball_nil

def inputs198 : List W := [⟨0x1e,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x1000001000000000000,0x0,0x1000001000000000000⟩,⟨0x3c0,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1000040000040040000000,0x0,0x1000040000040040000000⟩,⟨0xf0000,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x1000040000,0x0,0x1000040000⟩,⟨0x1e00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1040000000000001000001,0x0,0x1040000000000001000001⟩,⟨0x210042,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x40040001001040000000000,0x0,0x40040001001040000000000⟩,⟨0x420084,0x7c00f801f,0x42108421084210,0x3c007800f,0x421083e107c20f,0x1001000,0x0,0x1001000⟩,⟨0x840108,0x3e00001f003e0,0x21084210842108,0x2e000017002e0,0x22e842117422e8,0x40000000000001000000040,0x0,0x40000000000001000000040⟩,⟨0x1080210,0x7c00f800000000,0x18c6318c6318c6,0x6400c800000000,0x64c6c98c6318c6,0x40000040000000,0x0,0x40000040000000⟩]

set_option maxHeartbeats 0 in
theorem excluded198 : SubRefute 32441310 7 :=
  verifiedTable 0x1ef03de 0x1ab01cc 0x440212 0x7fffffffffffff 0x820820820820820820820820 0x8a28a1861861861861820820 7 [(984030,7),(23790294,7),(28115802,7),(31458270,7),(852826,6),(15138830,6),(23069398,6),(30277660,6),(30278528,6),(15139278,6),(30278556,6),(32440350,6),(32441280,6),(918428,5),(983070,5),(21627540,5)] inputs198 (by decide +kernel) (ball_cons excluded163 (ball_cons excluded49 (ball_cons excluded131 (ball_cons excluded195 (ball_cons excluded86 (ball_cons excluded170 (ball_cons excluded2 (ball_cons excluded185 (ball_cons excluded186 (ball_cons excluded172 (ball_cons excluded187 (ball_cons excluded196 (ball_cons excluded197 (ball_cons excluded151 (ball_cons excluded159 (ball_cons excluded37 ball_nil))))))))))))))))

def inputs199 : List W := [⟨0x1f,0x1ff,0xdb6db,0x124,0xdb724,0x0,0x0,0x0⟩,⟨0x1f00000,0x1ffe00,0x124924,0xdb600,0xdb724,0x0,0x0,0x0⟩,⟨0x100001,0xe07,0x0,0xe07,0xe07,0x0,0x0,0x0⟩,⟨0x200002,0x7000,0x49249,0x6000,0x4e249,0x0,0x0,0x0⟩,⟨0x400004,0x38,0x124924,0x18,0x12491c,0x0,0x0,0x0⟩,⟨0x800008,0x381c0,0x0,0x381c0,0x381c0,0x0,0x0,0x0⟩,⟨0x1000010,0x1c0000,0x92492,0x140000,0x152492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded199 : SubRefute 32505887 4 :=
  verifiedTable 0x1f0001f 0x1b0000d 0x400012 0x1fffff 0x0 0x0 4 [] inputs199 (by decide +kernel) ball_nil

def inputs200 : List W := [⟨0x3e0,0x1ff,0xdb6db,0x124,0xdb724,0x0,0x0,0x0⟩,⟨0x1f00000,0x1ffe00,0x124924,0xdb600,0xdb724,0x0,0x0,0x0⟩,⟨0x100020,0xe00,0x49249,0xc00,0x49c49,0x0,0x0,0x0⟩,⟨0x200040,0x7007,0x0,0x7007,0x7007,0x0,0x0,0x0⟩,⟨0x400080,0x38,0x124924,0x18,0x12491c,0x0,0x0,0x0⟩,⟨0x800100,0x381c0,0x0,0x381c0,0x381c0,0x0,0x0,0x0⟩,⟨0x1000200,0x1c0000,0x92492,0x140000,0x152492,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded200 : SubRefute 32506848 4 :=
  verifiedTable 0x1f003e0 0x1b001c0 0x400220 0x1fffff 0x0 0x0 4 [] inputs200 (by decide +kernel) ball_nil

def inputs201 : List W := [⟨0x1f,0x7fff,0x6318c6318c63,0x739c,0x6318c631f39c,0x40000001001000000000000,0x0,0x40000001001000000000000⟩,⟨0x3e0,0x3fff8000,0x18c6318c6318c,0x27398000,0x18c632739b18c,0x1000040000040000000000,0x0,0x1000040000040000000000⟩,⟨0x1f00000,0x3ffffc0000000,0x2108421084210,0x1ef7bc0000000,0x1ef7be1084210,0x1000000000000000000,0x0,0x1000000000000000000⟩,⟨0x100021,0x7c000001f,0x842108421084,0x6c000001b,0x8426c842109b,0x40040000040001000,0x0,0x40040000040001000⟩,⟨0x200042,0xf8000f8000,0x210842108421,0xf0000f0000,0x21f0421f0421,0x1040000001000040,0x0,0x1040000001000040⟩,⟨0x400084,0x1f003e0,0x2108421084210,0xf001e0,0x2108420f841f0,0x40000000000000000000,0x0,0x40000000000000000000⟩,⟨0x800108,0x1f003e007c00,0x0,0x1f003e007c00,0x1f003e007c00,0x1040041040001,0x0,0x1040041040001⟩,⟨0x1000210,0x3e00000000000,0x14a5294a5294a,0x2a00000000000,0x2aa5294a5294a,0x1000040000,0x0,0x1000040000⟩]

set_option maxHeartbeats 0 in
theorem excluded201 : SubRefute 32506879 7 :=
  verifiedTable 0x1f003ff 0x1b001cd 0x400232 0x3ffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a1861860820 7 [(24118007,7),(30409661,7),(31458270,7),(7340263,6),(22020789,6),(23069398,6),(15729135,6),(24117271,5),(24117984,5),(29361052,5),(30409632,5),(31457310,5),(1023,5),(28312443,5),(32505887,5),(32506848,5)] inputs201 (by decide +kernel) (ball_cons excluded16 (ball_cons excluded184 (ball_cons excluded195 (ball_cons excluded0 (ball_cons excluded1 (ball_cons excluded2 (ball_cons excluded173 (ball_cons excluded3 (ball_cons excluded4 (ball_cons excluded177 (ball_cons excluded178 (ball_cons excluded191 (ball_cons excluded165 (ball_cons excluded133 (ball_cons excluded199 (ball_cons excluded200 ball_nil))))))))))))))))

def inputs202 : List W := [⟨0x1f,0x3ffff,0xc30c30c30c30c30c30c3,0x3cf3c,0xc30c30c30c30c30fcf3c,0x0,0x0,0x0⟩,⟨0x3e0,0xffffc0000,0x30c30c30c30c30c30c30c,0xcf3cc0000,0x30c30c30c30ccf3ccc30c,0x0,0x0,0x0⟩,⟨0xf8000,0xffffff000000000,0x410410410410410410410,0xbefbef000000000,0x410410befbef410410410,0x40001000000001000000000,0x0,0x40001000000001000000000⟩,⟨0x1f00000,0xffffff000000000000000,0x820820820820820820820,0x7df7df000000000000000,0x7df7df820820820820820,0x41040000000001,0x0,0x41040000000001⟩,⟨0x108021,0x3f00003f00000003f,0x104104104104104104104,0x3b00003b00000003b,0x10413b10413b10410413b,0x1000040040000040000000,0x0,0x1000040040000040000000⟩,⟨0x210042,0xfc0000fc0000fc0000,0x41041041041041041041,0xf80000f80000f80000,0x41f81041f81041f81041,0x40040001001000001000000,0x0,0x40040001001000001000000⟩,⟨0x420084,0x3f00003f000fc0,0x820820820820820820820,0x1f00001f0007c0,0x82082081f82081f8207e0,0x1040000000040000040000,0x0,0x1040000000040000040000⟩,⟨0x840108,0x3f000000000fc003f000,0x410410410410410410410,0x2f000000000bc002f000,0x42f410410410bd042f410,0x1041000000000001000,0x0,0x1041000000000001000⟩,⟨0x1080210,0xfc0000fc0000000000000,0x28a28a28a28a28a28a28a,0xd40000d40000000000000,0xd4a28ad4a28a28a28a28a,0x40,0x0,0x40⟩]

set_option maxHeartbeats 0 in
theorem excluded202 : SubRefute 33522687 9 :=
  verifiedTable 0x1ff83ff 0x1bb81cd 0x440232 0xfffffffffffffffffffff 0x820820820820820820820820 0x8a28a28a28a28a1861861861 9 [(1016831,8),(16220655,8),(24871671,8),(29197179,8),(31359933,8),(32441310,8),(32506879,8),(885627,7),(951229,7),(984030,7),(22708917,7),(23790294,7),(24118007,7),(27034425,7),(28115802,7),(30409661,7)] inputs202 (by decide +kernel) (ball_cons excluded168 (ball_cons excluded176 (ball_cons excluded55 (ball_cons excluded136 (ball_cons excluded190 (ball_cons excluded198 (ball_cons excluded201 (ball_cons excluded99 (ball_cons excluded158 (ball_cons excluded163 (ball_cons excluded44 (ball_cons excluded49 (ball_cons excluded16 (ball_cons excluded126 (ball_cons excluded131 (ball_cons excluded184 ball_nil))))))))))))))))

def inputs203 : List W := [⟨0x380,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x7000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xe0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x21080,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x42100,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x84200,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded203 : SubRefute 947072 4 :=
  verifiedTable 0xe7380 0xa3180 0x44200 0x3ffff 0x0 0x0 4 [] inputs203 (by decide +kernel) ball_nil

def inputs204 : List W := [⟨0x7000,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0xe0000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x21000,0x33,0x0,0x33,0x33,0x0,0x0,0x0⟩,⟨0x42000,0xc,0xaa,0x4,0xa6,0x0,0x0,0x0⟩,⟨0x84000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded204 : SubRefute 946176 3 :=
  verifiedTable 0xe7000 0xa3000 0x44000 0xff 0x0 0x0 3 [] inputs204 (by decide +kernel) ball_nil

def inputs205 : List W := [⟨0x1a0,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x3400,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x68000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x8420,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x21080,0x30c3,0x0,0x30c3,0x30c3,0x0,0x0,0x0⟩,⟨0x42100,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded205 : SubRefute 439712 3 :=
  verifiedTable 0x6b5a0 0x2b580 0x40020 0x3fff 0x0 0x0 3 [] inputs205 (by decide +kernel) ball_nil

def inputs206 : List W := [⟨0x7400,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0xe8000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x8400,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x21000,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x42000,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x84000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded206 : SubRefute 979968 3 :=
  verifiedTable 0xef400 0xab400 0x44000 0xfff 0x0 0x0 3 [] inputs206 (by decide +kernel) ball_nil

def inputs207 : List W := [⟨0x3a0,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x7400,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0xe8000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x8420,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x21080,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x41040040001,0x0,0x41040040001⟩,⟨0x42100,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x84200,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded207 : SubRefute 980896 6 :=
  verifiedTable 0xef7a0 0xab580 0x44220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(845600,6),(947072,5),(951200,5),(304416,4),(426400,4),(811776,4),(820000,4),(844800,4),(918400,4),(946176,4),(439712,4),(979968,4)] inputs207 (by decide +kernel) (ball_cons excluded109 (ball_cons excluded203 (ball_cons excluded152 (ball_cons excluded111 (ball_cons excluded153 (ball_cons excluded112 (ball_cons excluded96 (ball_cons excluded104 (ball_cons excluded155 (ball_cons excluded204 (ball_cons excluded205 (ball_cons excluded206 ball_nil))))))))))))

def inputs208 : List W := [⟨0x1c,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x7000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0xe0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x21004,0x71c7,0x0,0x71c7,0x71c7,0x0,0x0,0x0⟩,⟨0x42008,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩,⟨0x84010,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded208 : SubRefute 946204 4 :=
  verifiedTable 0xe701c 0xa300c 0x44010 0x3ffff 0x0 0x0 4 [] inputs208 (by decide +kernel) ball_nil

def inputs209 : List W := [⟨0xe,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x3800,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0x70000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x10802,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x21004,0x30c3,0x0,0x30c3,0x30c3,0x0,0x0,0x0⟩,⟨0x42008,0x30c,0x2aaa,0x104,0x29a6,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded209 : SubRefute 473102 3 :=
  verifiedTable 0x7380e 0x3380c 0x40002 0x3fff 0x0 0x0 3 [] inputs209 (by decide +kernel) ball_nil

def inputs210 : List W := [⟨0x7800,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0xf0000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x10800,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x21000,0x30c,0x0,0x30c,0x30c,0x0,0x0,0x0⟩,⟨0x42000,0x30,0xaaa,0x10,0xa9a,0x0,0x0,0x0⟩,⟨0x84000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded210 : SubRefute 1013760 3 :=
  verifiedTable 0xf7800 0xb3800 0x44000 0xfff 0x0 0x0 3 [] inputs210 (by decide +kernel) ball_nil

def inputs211 : List W := [⟨0x1e,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x7800,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0xf0000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x10802,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x21004,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x41040040001,0x0,0x41040040001⟩,⟨0x42008,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨0x84010,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded211 : SubRefute 1013790 6 :=
  verifiedTable 0xf781e 0xb380c 0x44012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(878618,6),(946204,5),(983070,5),(337930,4),(458766,4),(811032,4),(851994,4),(878592,4),(917532,4),(946176,4),(473102,4),(1013760,4)] inputs211 (by decide +kernel) (ball_cons excluded100 (ball_cons excluded208 (ball_cons excluded159 (ball_cons excluded102 (ball_cons excluded160 (ball_cons excluded103 (ball_cons excluded97 (ball_cons excluded105 (ball_cons excluded154 (ball_cons excluded204 (ball_cons excluded209 (ball_cons excluded210 ball_nil))))))))))))

def inputs212 : List W := [⟨0x1d,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0x40001040041000000040040,0x0,0x40001040041000000040040⟩,⟨0x3a0,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0x1000000000040040000000,0x0,0x1000000000040040000000⟩,⟨0x7400,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x41001040001000001001,0x0,0x41001040001000001001⟩,⟨0xe8000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x0,0x0,0x0⟩,⟨0x8421,0x1f003e00001f,0x8421084210842,0x1d003a00001d,0x85d10ba21085d,0x41040000001041000000000,0x0,0x41040000001041000000000⟩,⟨0x21084,0x3e007c00f83e0,0x0,0x3e007c00f83e0,0x3e007c00f83e0,0x41040041000000041041000,0x0,0x41040041000000041041000⟩,⟨0x42108,0xf801f07c00,0x42108421084210,0x7800f03c00,0x42107c20f83e10,0x0,0x0,0x0⟩,⟨0x84210,0x7c000000000000,0x35ad6b5ad6b5ad,0x48000000000000,0x49ad6b5ad6b5ad,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded212 : SubRefute 980925 6 :=
  verifiedTable 0xef7bd 0xab58d 0x44230 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(951229,7),(980896,7),(820025,6),(845600,6),(845625,6),(844825,5),(918428,5),(946204,5),(947072,5),(951200,5),(295209,4),(304416,4),(426400,4),(787224,4),(811032,4),(811776,4)] inputs212 (by decide +kernel) (ball_cons excluded158 (ball_cons excluded207 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded116 (ball_cons excluded101 (ball_cons excluded151 (ball_cons excluded208 (ball_cons excluded203 (ball_cons excluded152 (ball_cons excluded90 (ball_cons excluded111 (ball_cons excluded153 (ball_cons excluded94 (ball_cons excluded103 (ball_cons excluded112 ball_nil))))))))))))))))

def inputs213 : List W := [⟨0x1e,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x40000000001000040000000,0x0,0x40000000001000040000000⟩,⟨0x3c0,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1001040040040000040040,0x0,0x1001040040040000040040⟩,⟨0x7800,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x41001040001000001001,0x0,0x41001040001000001001⟩,⟨0xf0000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x0,0x0,0x0⟩,⟨0x10842,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x41040000001041000000000,0x0,0x41040000001041000000000⟩,⟨0x21084,0x3e007c00f801f,0x0,0x3e007c00f801f,0x3e007c00f801f,0x41040041000000041041000,0x0,0x41040041000000041041000⟩,⟨0x42108,0xf801f003e0,0x42108421084210,0x7800f001e0,0x42107c20f841f0,0x0,0x0,0x0⟩,⟨0x84210,0x7c000000000000,0x39ce739ce739ce,0x44000000000000,0x45ce739ce739ce,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded213 : SubRefute 1014750 6 :=
  verifiedTable 0xf7bde 0xb39cc 0x44212 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(984030,7),(1013790,7),(852826,6),(878618,6),(879450,6),(879424,5),(918428,5),(946204,5),(947072,5),(983070,5),(328010,4),(337930,4),(458766,4),(787224,4),(811032,4),(811776,4)] inputs213 (by decide +kernel) (ball_cons excluded163 (ball_cons excluded211 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded117 (ball_cons excluded110 (ball_cons excluded151 (ball_cons excluded208 (ball_cons excluded203 (ball_cons excluded159 (ball_cons excluded91 (ball_cons excluded102 (ball_cons excluded160 (ball_cons excluded94 (ball_cons excluded103 (ball_cons excluded112 ball_nil))))))))))))))))

def inputs214 : List W := [⟨0x1f,0x3ffff,0xc30c30c30c30c30c30c3,0x3cf3c,0xc30c30c30c30c30fcf3c,0x40000001001000000,0x0,0x40000001001000000⟩,⟨0x3e0,0xffffc0000,0x30c30c30c30c30c30c30c,0xcf3cc0000,0x30c30c30c30ccf3ccc30c,0x40000001000000040000,0x0,0x40000001000000040000⟩,⟨0x7c00,0xffffff000000000,0x410410410410410410410,0xbefbef000000000,0x410410befbef410410410,0x1001040040040001040,0x0,0x1001040040040001040⟩,⟨0xf8000,0xffffff000000000000000,0x820820820820820820820,0x7df7df000000000000000,0x7df7df820820820820820,0x0,0x0,0x0⟩,⟨0x8421,0x3f00003f00000003f,0x104104104104104104104,0x3b00003b00000003b,0x10413b10413b10410413b,0x40041000001040000000000,0x0,0x40041000001040000000000⟩,⟨0x10842,0xfc0000fc0000fc0000,0x41041041041041041041,0xf80000f80000f80000,0x41f81041f81041f81041,0x1000041000001040000000,0x0,0x1000041000001040000000⟩,⟨0x21084,0x3f00003f00003f000fc0,0x0,0x3f00003f00003f000fc0,0x3f00003f00003f000fc0,0x41041040000001041001,0x0,0x41041040000001041001⟩,⟨0x42108,0xfc0000fc003f000,0x820820820820820820820,0x7c00007c001f000,0x8208207e08207e081f820,0x0,0x0,0x0⟩,⟨0x84210,0xfc0000000000000000000,0x69a69a69a69a69a69a69a,0x940000000000000000000,0x95a69a69a69a69a69a69a,0x40000000000000,0x0,0x40000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded214 : SubRefute 1048575 8 :=
  verifiedTable 0xfffff 0xbbdcd 0x44232 0xfffffffffffffffffffff 0x820820820820820820820820 0x8618a28a28a186186186181f 8 [(913275,9),(1016831,8),(885627,7),(912411,7),(913248,7),(951229,7),(980896,7),(984030,7),(1013790,7),(360811,6),(820025,6),(845600,6),(852826,6),(878618,6),(980925,7),(1014750,7)] inputs214 (by decide +kernel) (ball_cons excluded118 (ball_cons excluded168 (ball_cons excluded99 (ball_cons excluded108 (ball_cons excluded114 (ball_cons excluded158 (ball_cons excluded207 (ball_cons excluded163 (ball_cons excluded211 (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded212 (ball_cons excluded213 ball_nil))))))))))))))))

def inputs215 : List W := [⟨0x380,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x7000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x401080,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x802100,0x7e38,0x0,0x7e38,0x7e38,0x0,0x0,0x0⟩,⟨0x1004200,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded215 : SubRefute 29389696 4 :=
  verifiedTable 0x1c07380 0x1803180 0x404200 0x3ffff 0x0 0x0 4 [] inputs215 (by decide +kernel) ball_nil

def inputs216 : List W := [⟨0x7000,0xf,0x55,0xa,0x5a,0x0,0x0,0x0⟩,⟨0x1c00000,0xf0,0xaa,0x50,0x5a,0x0,0x0,0x0⟩,⟨0x401000,0x3,0xaa,0x1,0xa9,0x0,0x0,0x0⟩,⟨0x802000,0x3c,0x0,0x3c,0x3c,0x0,0x0,0x0⟩,⟨0x1004000,0xc0,0x55,0x80,0x95,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded216 : SubRefute 29388800 3 :=
  verifiedTable 0x1c07000 0x1803000 0x404000 0xff 0x0 0x0 3 [] inputs216 (by decide +kernel) ball_nil

def inputs217 : List W := [⟨0x1a0,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x3400,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0xd00000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x100420,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x401080,0xc3,0x2aaa,0x41,0x2a69,0x0,0x0,0x0⟩,⟨0x802100,0x330c,0x0,0x330c,0x330c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded217 : SubRefute 13645216 3 :=
  verifiedTable 0xd035a0 0x903580 0x400020 0x3fff 0x0 0x0 3 [] inputs217 (by decide +kernel) ball_nil

def inputs218 : List W := [⟨0x7400,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0x1d00000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x100400,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x401000,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0x802000,0x330,0x0,0x330,0x330,0x0,0x0,0x0⟩,⟨0x1004000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded218 : SubRefute 30438400 3 :=
  verifiedTable 0x1d07400 0x1903400 0x404000 0xfff 0x0 0x0 3 [] inputs218 (by decide +kernel) ball_nil

def inputs219 : List W := [⟨0x3a0,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x7400,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0x1d00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x100420,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x401080,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨0x802100,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,0x41040040001,0x0,0x41040040001⟩,⟨0x1004200,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded219 : SubRefute 30439328 6 :=
  verifiedTable 0x1d077a0 0x1903580 0x404220 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(22042272,6),(29389696,5),(30409632,5),(5248160,4),(13631904,4),(20992640,4),(22020768,4),(22041600,4),(29361024,4),(29388800,4),(13645216,4),(30438400,4)] inputs219 (by decide +kernel) (ball_cons excluded26 (ball_cons excluded215 (ball_cons excluded178 (ball_cons excluded28 (ball_cons excluded179 (ball_cons excluded29 (ball_cons excluded13 (ball_cons excluded21 (ball_cons excluded181 (ball_cons excluded216 (ball_cons excluded217 (ball_cons excluded218 ball_nil))))))))))))

def inputs220 : List W := [⟨0x7000,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0xe0000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x421000,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x842000,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨0x1084000,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded220 : SubRefute 30306304 5 :=
  verifiedTable 0x1ce7000 0x18a3000 0x444000 0x3ffff 0x0 0x0 5 [] inputs220 (by decide +kernel) ball_nil

def inputs221 : List W := [⟨0x1a0,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0x3400,0x7fc0,0x0,0x7fc0,0x7fc0,0x0,0x0,0x0⟩,⟨0x68000,0x1f8000,0x2492492,0x168000,0x256a492,0x0,0x0,0x0⟩,⟨0xd00000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x108420,0xe381c0,0x1249249,0xc30180,0x1c71389,0x0,0x0,0x0⟩,⟨0x421080,0x1c0e07,0x4924924,0xc0603,0x48e4723,0x0,0x0,0x0⟩,⟨0x842100,0x7007038,0x2492492,0x5005028,0x54954aa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded221 : SubRefute 14071200 5 :=
  verifiedTable 0xd6b5a0 0x92b580 0x440020 0x7ffffff 0x0 0x0 5 [] inputs221 (by decide +kernel) ball_nil

def inputs222 : List W := [⟨0x380,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨0x7000,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨0xe0000,0xff0000,0x44444444,0xbb0000,0x44bb4444,0x0,0x0,0x0⟩,⟨0x1c00000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x421080,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x842100,0xf00f0f0,0x44444444,0xb00b0b0,0x4b44b4b4,0x0,0x0,0x0⟩,⟨0x1084200,0xf0f00000,0x33333333,0xc0c00000,0xc3c33333,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded222 : SubRefute 30307200 5 :=
  verifiedTable 0x1ce7380 0x18a3180 0x444200 0xffffffff 0x0 0x0 5 [] inputs222 (by decide +kernel) ball_nil

def inputs223 : List W := [⟨0x7400,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0xe8000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0x1d00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x108400,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x421000,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x842000,0xe001c0,0x2492492,0xa00140,0x2a92552,0x0,0x0,0x0⟩,⟨0x1084000,0x7038000,0x1249249,0x6030000,0x6271249,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded223 : SubRefute 31388672 5 :=
  verifiedTable 0x1def400 0x19ab400 0x444000 0x7ffffff 0x0 0x0 5 [] inputs223 (by decide +kernel) ball_nil

def inputs224 : List W := [⟨0x3a0,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x1000001000000000000,0x0,0x1000001000000000000⟩,⟨0x7400,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1000040000040040000000,0x0,0x1000040000040040000000⟩,⟨0xe8000,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x1000040000,0x0,0x1000040000⟩,⟨0x1d00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1040000000000001000001,0x0,0x1040000000000001000001⟩,⟨0x108420,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x40040001001040000000000,0x0,0x40040001001040000000000⟩,⟨0x421080,0x7c00f801f,0x42108421084210,0x3c007800f,0x421083e107c20f,0x1001000,0x0,0x1001000⟩,⟨0x842100,0x3e00001f003e0,0x21084210842108,0x2e000017002e0,0x22e842117422e8,0x40000000000001000000040,0x0,0x40000000000001000000040⟩,⟨0x1084200,0x7c00f800000000,0x18c6318c6318c6,0x6400c800000000,0x64c6c98c6318c6,0x40000040000000,0x0,0x40000040000000⟩]

set_option maxHeartbeats 0 in
theorem excluded224 : SubRefute 31389600 7 :=
  verifiedTable 0x1def7a0 0x19ab580 0x444220 0x7fffffffffffff 0x820820820820820820820820 0x8a28a1861861861861820820 7 [(980896,7),(22730400,7),(27060000,7),(30439328,7),(845600,6),(14057888,6),(22042272,6),(30278528,6),(30306304,6),(14071200,6),(30307200,6),(31359904,6),(31388672,6),(947072,5),(951200,5),(21648000,5)] inputs224 (by decide +kernel) (ball_cons excluded207 (ball_cons excluded60 (ball_cons excluded141 (ball_cons excluded219 (ball_cons excluded109 (ball_cons excluded169 (ball_cons excluded26 (ball_cons excluded186 (ball_cons excluded220 (ball_cons excluded221 (ball_cons excluded222 (ball_cons excluded189 (ball_cons excluded223 (ball_cons excluded203 (ball_cons excluded152 (ball_cons excluded56 ball_nil))))))))))))))))

def inputs225 : List W := [⟨0x1d,0x3ffff,0x41041041041041041041,0x3efbe,0x4104104104104107efbe,0x1001040040040040040040,0x0,0x1001040040040040040040⟩,⟨0x3a0,0x3ffc0000,0x186186186186186186186,0x39e40000,0x1861861861861b9e46186,0x40000000000000000000000,0x0,0x40000000000000000000000⟩,⟨0x7400,0xffffc0000000,0x208208208208208208208,0xdf7dc0000000,0x208208208df7dc8208208,0x40041001001001001001001,0x0,0x40041001001001001001001⟩,⟨0xe8000,0x3ffff000000000000,0x410410410410410410410,0x2fbef000000000000,0x41042fbef410410410410,0x1040000041000000000000,0x0,0x1040000041000000000000⟩,⟨0x1d00000,0xffffc0000000000000000,0x820820820820820820820,0x7df7c0000000000000000,0x7df7e0820820820820820,0x41000000000041000,0x0,0x41000000000041000⟩,⟨0x108421,0xfc003f000fc000003f,0x82082082082082082082,0xf4003d000f4000003d,0x82f420bd082f420820bd,0x40000000000000000000000,0x0,0x40000000000000000000000⟩,⟨0x421084,0xfc003f000fc0fc0,0x820820820820820820820,0x7c001f0007c07c0,0x8208207e081f8207e07e0,0x41000041000000000,0x0,0x41000041000000000⟩,⟨0x842108,0x3f000000fc003f03f000,0x410410410410410410410,0x2f000000bc002f02f000,0x42f410410bd042f42f410,0x1040000000000041000000,0x0,0x1040000000000041000000⟩,⟨0x1084210,0xfc003f000000000000000,0x34d34d34d34d34d34d34d,0xc80032000000000000000,0xc8d37234d34d34d34d34d,0x1000000000000000000,0x0,0x1000000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded225 : SubRefute 31389629 8 :=
  verifiedTable 0x1def7bd 0x19ab58d 0x444230 0xfffffffffffffffffffff 0x820820820820820820820820 0x8a28a28a2861861861861820 8 [(31359933,8),(31389600,8),(951229,7),(980896,7),(22708917,7),(22730400,7),(27034425,7),(27060000,7),(30409661,7),(30439328,7),(820025,6),(845600,6),(14057888,6),(22020789,6),(22042272,6),(30277660,6)] inputs225 (by decide +kernel) (ball_cons excluded190 (ball_cons excluded224 (ball_cons excluded158 (ball_cons excluded207 (ball_cons excluded44 (ball_cons excluded60 (ball_cons excluded126 (ball_cons excluded141 (ball_cons excluded184 (ball_cons excluded219 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded169 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded185 ball_nil))))))))))))))))

def inputs226 : List W := [⟨0x1c,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x7000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x1c00000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x401004,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨0x802008,0x7e38,0x0,0x7e38,0x7e38,0x0,0x0,0x0⟩,⟨0x1004010,0x38000,0x1b6db,0x20000,0x236db,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded226 : SubRefute 29388828 4 :=
  verifiedTable 0x1c0701c 0x180300c 0x404010 0x3ffff 0x0 0x0 4 [] inputs226 (by decide +kernel) ball_nil

def inputs227 : List W := [⟨0xe,0xf,0x1555,0xa,0x155a,0x0,0x0,0x0⟩,⟨0x3800,0x3f0,0x0,0x3f0,0x3f0,0x0,0x0,0x0⟩,⟨0xe00000,0x3c00,0x2aaa,0x1400,0x16aa,0x0,0x0,0x0⟩,⟨0x200802,0xc30,0x1555,0x820,0x1965,0x0,0x0,0x0⟩,⟨0x401004,0xc3,0x2aaa,0x41,0x2a69,0x0,0x0,0x0⟩,⟨0x802008,0x330c,0x0,0x330c,0x330c,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded227 : SubRefute 14694414 3 :=
  verifiedTable 0xe0380e 0xa0380c 0x400002 0x3fff 0x0 0x0 3 [] inputs227 (by decide +kernel) ball_nil

def inputs228 : List W := [⟨0x7800,0x3f,0x555,0x2a,0x56a,0x0,0x0,0x0⟩,⟨0x1e00000,0xfc0,0xaaa,0x540,0x56a,0x0,0x0,0x0⟩,⟨0x200800,0xc3,0x0,0xc3,0xc3,0x0,0x0,0x0⟩,⟨0x401000,0xc,0xaaa,0x4,0xaa6,0x0,0x0,0x0⟩,⟨0x802000,0x330,0x0,0x330,0x330,0x0,0x0,0x0⟩,⟨0x1004000,0xc00,0x555,0x800,0x955,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded228 : SubRefute 31488000 3 :=
  verifiedTable 0x1e07800 0x1a03800 0x404000 0xfff 0x0 0x0 3 [] inputs228 (by decide +kernel) ball_nil

def inputs229 : List W := [⟨0x1e,0xff,0x33333333,0xcc,0x333333cc,0x40040040000000000,0x0,0x40040040000000000⟩,⟨0x7800,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x1001001001000,0x0,0x1001001001000⟩,⟨0x1e00000,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨0x200802,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x41000040000040,0x0,0x41000040000040⟩,⟨0x401004,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨0x802008,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,0x41040040001,0x0,0x41040040001⟩,⟨0x1004010,0xf0000000,0x66666666,0x90000000,0x96666666,0x1000000001040000,0x0,0x1000000001040000⟩]

set_option maxHeartbeats 0 in
theorem excluded229 : SubRefute 31488030 6 :=
  verifiedTable 0x1e0781e 0x1a0380c 0x404012 0xffffffff 0x820820820820820820 0x8a28a28a28a28a1860 6 [(23091222,6),(29388828,5),(31457310,5),(6297606,4),(14680078,4),(20992020,4),(23068694,4),(23091200,4),(29360156,4),(29388800,4),(14694414,4),(31488000,4)] inputs229 (by decide +kernel) (ball_cons excluded17 (ball_cons excluded226 (ball_cons excluded191 (ball_cons excluded19 (ball_cons excluded192 (ball_cons excluded20 (ball_cons excluded14 (ball_cons excluded22 (ball_cons excluded180 (ball_cons excluded216 (ball_cons excluded227 (ball_cons excluded228 ball_nil))))))))))))

def inputs230 : List W := [⟨0xe,0x3f,0x1249249,0x36,0x1249276,0x0,0x0,0x0⟩,⟨0x3800,0x7fc0,0x0,0x7fc0,0x7fc0,0x0,0x0,0x0⟩,⟨0x70000,0x1f8000,0x2492492,0x168000,0x256a492,0x0,0x0,0x0⟩,⟨0xe00000,0x7e00000,0x4924924,0x3600000,0x3724924,0x0,0x0,0x0⟩,⟨0x210802,0xe381c0,0x1249249,0xc30180,0x1c71389,0x0,0x0,0x0⟩,⟨0x421004,0x1c0e07,0x4924924,0xc0603,0x48e4723,0x0,0x0,0x0⟩,⟨0x842008,0x7007038,0x2492492,0x5005028,0x54954aa,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded230 : SubRefute 15153166 5 :=
  verifiedTable 0xe7380e 0xa3380c 0x440002 0x7ffffff 0x0 0x0 5 [] inputs230 (by decide +kernel) ball_nil

def inputs231 : List W := [⟨0x1c,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨0x7000,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨0xe0000,0xff0000,0x44444444,0xbb0000,0x44bb4444,0x0,0x0,0x0⟩,⟨0x1c00000,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨0x421004,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨0x842008,0xf00f0f0,0x44444444,0xb00b0b0,0x4b44b4b4,0x0,0x0,0x0⟩,⟨0x1084010,0xf0f00000,0x33333333,0xc0c00000,0xc3c33333,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded231 : SubRefute 30306332 5 :=
  verifiedTable 0x1ce701c 0x18a300c 0x444010 0xffffffff 0x0 0x0 5 [] inputs231 (by decide +kernel) ball_nil

def inputs232 : List W := [⟨0x7800,0x1ff,0x1249249,0x1b6,0x12493b6,0x0,0x0,0x0⟩,⟨0xf0000,0x3fe00,0x2492492,0x2da00,0x24ada92,0x0,0x0,0x0⟩,⟨0x1e00000,0x7fc0000,0x4924924,0x36c0000,0x36e4924,0x0,0x0,0x0⟩,⟨0x210800,0x1c0e07,0x0,0x1c0e07,0x1c0e07,0x0,0x0,0x0⟩,⟨0x421000,0x7038,0x4924924,0x3018,0x492391c,0x0,0x0,0x0⟩,⟨0x842000,0xe001c0,0x2492492,0xa00140,0x2a92552,0x0,0x0,0x0⟩,⟨0x1084000,0x7038000,0x1249249,0x6030000,0x6271249,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded232 : SubRefute 32471040 5 :=
  verifiedTable 0x1ef7800 0x1ab3800 0x444000 0x7ffffff 0x0 0x0 5 [] inputs232 (by decide +kernel) ball_nil

def inputs233 : List W := [⟨0x1e,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x1000001000000000000,0x0,0x1000001000000000000⟩,⟨0x7800,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1000040000040040000000,0x0,0x1000040000040040000000⟩,⟨0xf0000,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x1000040000,0x0,0x1000040000⟩,⟨0x1e00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1040000000000001000001,0x0,0x1040000000000001000001⟩,⟨0x210802,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x40040001001040000000000,0x0,0x40040001001040000000000⟩,⟨0x421004,0x7c00f801f,0x42108421084210,0x3c007800f,0x421083e107c20f,0x1001000,0x0,0x1001000⟩,⟨0x842008,0x3e00001f003e0,0x21084210842108,0x2e000017002e0,0x22e842117422e8,0x40000000000001000000040,0x0,0x40000000000001000000040⟩,⟨0x1084010,0x7c00f800000000,0x18c6318c6318c6,0x6400c800000000,0x64c6c98c6318c6,0x40000040000000,0x0,0x40000040000000⟩]

set_option maxHeartbeats 0 in
theorem excluded233 : SubRefute 32471070 7 :=
  verifiedTable 0x1ef781e 0x1ab380c 0x444012 0x7fffffffffffff 0x820820820820820820820820 0x8a28a1861861861861820820 7 [(1013790,7),(23812118,7),(28141594,7),(31488030,7),(878618,6),(15138830,6),(23091222,6),(30277660,6),(30306304,6),(15153166,6),(30306332,6),(32440350,6),(32471040,6),(946204,5),(983070,5),(21647380,5)] inputs233 (by decide +kernel) (ball_cons excluded211 (ball_cons excluded64 (ball_cons excluded145 (ball_cons excluded229 (ball_cons excluded100 (ball_cons excluded170 (ball_cons excluded17 (ball_cons excluded185 (ball_cons excluded220 (ball_cons excluded230 (ball_cons excluded231 (ball_cons excluded196 (ball_cons excluded232 (ball_cons excluded208 (ball_cons excluded159 (ball_cons excluded61 ball_nil))))))))))))))))

def inputs234 : List W := [⟨0x1e,0xfff,0xc30c30c30c30c30c30c3,0xf3c,0xc30c30c30c30c30c3f3c,0x0,0x0,0x0⟩,⟨0x3c0,0x3ffff000,0x104104104104104104104,0x3befb000,0x10410410410413befb104,0x41001040040040040040040,0x0,0x41001040040040040040040⟩,⟨0x7800,0xffffc0000000,0x208208208208208208208,0xdf7dc0000000,0x208208208df7dc8208208,0x40041001001001001001001,0x0,0x40041001001001001001001⟩,⟨0xf0000,0x3ffff000000000000,0x410410410410410410410,0x2fbef000000000000,0x41042fbef410410410410,0x1040000041000000000000,0x0,0x1040000041000000000000⟩,⟨0x1e00000,0xffffc0000000000000000,0x820820820820820820820,0x7df7c0000000000000000,0x7df7e0820820820820820,0x41000000000041000,0x0,0x41000000000041000⟩,⟨0x210842,0xfc003f000fc003f000,0x41041041041041041041,0xf8003e000f8003e000,0x41f8107e041f8107e041,0x40000000000000000000000,0x0,0x40000000000000000000000⟩,⟨0x421084,0xfc003f000fc003f,0x820820820820820820820,0x7c001f0007c001f,0x8208207e081f8207e081f,0x41000041000000000,0x0,0x41000041000000000⟩,⟨0x842108,0x3f000000fc003f000fc0,0x410410410410410410410,0x2f000000bc002f000bc0,0x42f410410bd042f410bd0,0x1040000000000041000000,0x0,0x1040000000000041000000⟩,⟨0x1084210,0xfc003f000000000000000,0x38e38e38e38e38e38e38e,0xc40031000000000000000,0xc4e3b138e38e38e38e38e,0x1000000000000000000,0x0,0x1000000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded234 : SubRefute 32472030 8 :=
  verifiedTable 0x1ef7bde 0x1ab39cc 0x444212 0xfffffffffffffffffffff 0x820820820820820820820820 0x8a28a28a2861861861861820 8 [(32441310,8),(32471070,8),(984030,7),(1013790,7),(23790294,7),(23812118,7),(28115802,7),(28141594,7),(31458270,7),(31488030,7),(852826,6),(878618,6),(15138830,6),(23069398,6),(23091222,6),(30277660,6)] inputs234 (by decide +kernel) (ball_cons excluded198 (ball_cons excluded233 (ball_cons excluded163 (ball_cons excluded211 (ball_cons excluded49 (ball_cons excluded64 (ball_cons excluded131 (ball_cons excluded145 (ball_cons excluded195 (ball_cons excluded229 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded170 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded185 ball_nil))))))))))))))))

def inputs235 : List W := [⟨0x1d,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0x40001040041000000040040,0x0,0x40001040041000000040040⟩,⟨0x3a0,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0x1000000000040040000000,0x0,0x1000000000040040000000⟩,⟨0x7400,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x41001040001000001001,0x0,0x41001040001000001001⟩,⟨0x1d00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x0,0x0,0x0⟩,⟨0x100421,0x1f003e00001f,0x8421084210842,0x1d003a00001d,0x85d10ba21085d,0x41040000001041000000000,0x0,0x41040000001041000000000⟩,⟨0x401084,0x7c00f83e0,0x42108421084210,0x3c00781e0,0x421083e107c1f0,0x0,0x0,0x0⟩,⟨0x802108,0x3e0f801f07c00,0x0,0x3e0f801f07c00,0x3e0f801f07c00,0x41040041000000041041000,0x0,0x41040041000000041041000⟩,⟨0x1004210,0x7c000000000000,0x35ad6b5ad6b5ad,0x48000000000000,0x49ad6b5ad6b5ad,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded235 : SubRefute 30439357 6 :=
  verifiedTable 0x1d077bd 0x190358d 0x404230 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(30409661,7),(30439328,7),(22020789,6),(22042272,6),(22042293,6),(22041621,5),(29361052,5),(29388828,5),(29389696,5),(30409632,5),(5243045,4),(5248160,4),(13631904,4),(20972180,4),(20992020,4),(20992640,4)] inputs235 (by decide +kernel) (ball_cons excluded184 (ball_cons excluded219 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded34 (ball_cons excluded18 (ball_cons excluded177 (ball_cons excluded226 (ball_cons excluded215 (ball_cons excluded178 (ball_cons excluded7 (ball_cons excluded28 (ball_cons excluded179 (ball_cons excluded11 (ball_cons excluded20 (ball_cons excluded29 ball_nil))))))))))))))))

def inputs236 : List W := [⟨0x1e,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x40000000001000040000000,0x0,0x40000000001000040000000⟩,⟨0x3c0,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1001040040040000040040,0x0,0x1001040040040000040040⟩,⟨0x7800,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x41001040001000001001,0x0,0x41001040001000001001⟩,⟨0x1e00000,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x0,0x0,0x0⟩,⟨0x200842,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x41040000001041000000000,0x0,0x41040000001041000000000⟩,⟨0x401084,0x7c00f801f,0x42108421084210,0x3c007800f,0x421083e107c20f,0x0,0x0,0x0⟩,⟨0x802108,0x3e0f801f003e0,0x0,0x3e0f801f003e0,0x3e0f801f003e0,0x41040041000000041041000,0x0,0x41040041000000041041000⟩,⟨0x1004210,0x7c000000000000,0x39ce739ce739ce,0x44000000000000,0x45ce739ce739ce,0x1041000000000000000,0x0,0x1041000000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded236 : SubRefute 31488990 6 :=
  verifiedTable 0x1e07bde 0x1a039cc 0x404212 0x7fffffffffffff 0x820820820820820820820820 0x8a28a28a28618618608207df 6 [(31458270,7),(31488030,7),(23069398,6),(23091222,6),(23091926,6),(23091904,5),(29361052,5),(29388828,5),(29389696,5),(31457310,5),(6291654,4),(6297606,4),(14680078,4),(20972180,4),(20992020,4),(20992640,4)] inputs236 (by decide +kernel) (ball_cons excluded195 (ball_cons excluded229 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded35 (ball_cons excluded27 (ball_cons excluded177 (ball_cons excluded226 (ball_cons excluded215 (ball_cons excluded191 (ball_cons excluded8 (ball_cons excluded19 (ball_cons excluded192 (ball_cons excluded11 (ball_cons excluded20 (ball_cons excluded29 ball_nil))))))))))))))))

def inputs237 : List W := [⟨0x1f,0x3ffff,0xc30c30c30c30c30c30c3,0x3cf3c,0xc30c30c30c30c30fcf3c,0x40000001001000000,0x0,0x40000001001000000⟩,⟨0x3e0,0xffffc0000,0x30c30c30c30c30c30c30c,0xcf3cc0000,0x30c30c30c30ccf3ccc30c,0x40000001000000040000,0x0,0x40000001000000040000⟩,⟨0x7c00,0xffffff000000000,0x410410410410410410410,0xbefbef000000000,0x410410befbef410410410,0x1001040040040001040,0x0,0x1001040040040001040⟩,⟨0x1f00000,0xffffff000000000000000,0x820820820820820820820,0x7df7df000000000000000,0x7df7df820820820820820,0x0,0x0,0x0⟩,⟨0x100421,0x3f00003f00000003f,0x104104104104104104104,0x3b00003b00000003b,0x10413b10413b10410413b,0x40041000001040000000000,0x0,0x40041000001040000000000⟩,⟨0x200842,0xfc0000fc0000fc0000,0x41041041041041041041,0xf80000f80000f80000,0x41f81041f81041f81041,0x1000041000001040000000,0x0,0x1000041000001040000000⟩,⟨0x401084,0x3f00003f000fc0,0x820820820820820820820,0x1f00001f0007c0,0x82082081f82081f8207e0,0x0,0x0,0x0⟩,⟨0x802108,0x3f000fc0000fc003f000,0x0,0x3f000fc0000fc003f000,0x3f000fc0000fc003f000,0x41041040000001041001,0x0,0x41041040000001041001⟩,⟨0x1004210,0xfc0000000000000000000,0x69a69a69a69a69a69a69a,0x940000000000000000000,0x95a69a69a69a69a69a69a,0x40000000000000,0x0,0x40000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded237 : SubRefute 32538623 8 :=
  verifiedTable 0x1f07fff 0x1b03dcd 0x404232 0xfffffffffffffffffffff 0x820820820820820820820820 0x8618a28a28a186186186181f 8 [(24141559,9),(32506879,8),(24118007,7),(24140823,7),(24141536,7),(30409661,7),(30439328,7),(31458270,7),(31488030,7),(7340263,6),(22020789,6),(22042272,6),(23069398,6),(23091222,6),(30439357,7),(31488990,7)] inputs237 (by decide +kernel) (ball_cons excluded36 (ball_cons excluded201 (ball_cons excluded16 (ball_cons excluded25 (ball_cons excluded31 (ball_cons excluded184 (ball_cons excluded219 (ball_cons excluded195 (ball_cons excluded229 (ball_cons excluded0 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded235 (ball_cons excluded236 ball_nil))))))))))))))))

def inputs238 : List W := [⟨0x1f,0xfff,0x33333333333,0xccc,0x33333333ccc,0x1001000000000000000000,0x0,0x1001000000000000000000⟩,⟨0x7c00,0xffff000,0x44444444444,0xbbbb000,0x4444bbbb444,0x40040040041001001000000,0x0,0x40040040041001001000000⟩,⟨0xf8000,0xffff0000000,0x88888888888,0x77770000000,0x77778888888,0x0,0x0,0x0⟩,⟨0x8401,0xf000f00f,0x0,0xf000f00f,0xf000f00f,0x41040001040041040001040,0x0,0x41040001040041040001040⟩,⟨0x10802,0xf000f0000,0x11111111111,0xe000e0000,0x11e111e1111,0x40001041000000040040000,0x0,0x40001041000000040040000⟩,⟨0x21004,0xf000f000f0,0x0,0xf000f000f0,0xf000f000f0,0x1041041001040001041001,0x0,0x1041041001040001041001⟩,⟨0x42008,0xf000f00,0x88888888888,0x7000700,0x88887888788,0x0,0x0,0x0⟩,⟨0x84010,0xf0000000000,0x66666666666,0x90000000000,0x96666666666,0x41040000000000,0x0,0x41040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded238 : SubRefute 1047583 6 :=
  verifiedTable 0xffc1f 0xbbc0d 0x44012 0xfffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(912411,7),(1013790,7),(878618,6),(844825,5),(884763,5),(946204,5),(983070,5),(337930,4),(360459,4),(458766,4),(811032,4),(819225,4),(844800,4),(851994,4),(878592,4),(917532,4)] inputs238 (by decide +kernel) (ball_cons excluded108 (ball_cons excluded211 (ball_cons excluded100 (ball_cons excluded101 (ball_cons excluded87 (ball_cons excluded208 (ball_cons excluded159 (ball_cons excluded102 (ball_cons excluded92 (ball_cons excluded160 (ball_cons excluded103 (ball_cons excluded95 (ball_cons excluded104 (ball_cons excluded97 (ball_cons excluded105 (ball_cons excluded154 ball_nil))))))))))))))))

def inputs239 : List W := [⟨0x1d,0xfff,0x111111111111,0xeee,0x111111111eee,0x40040000000000001000040,0x0,0x40040000000000001000040⟩,⟨0x7400,0xfff000,0x222222222222,0xddd000,0x222222ddd222,0x1001000000000000040001,0x0,0x1001000000000000040001⟩,⟨0xe8000,0xfff000000,0x444444444444,0xbbb000000,0x444bbb444444,0x1001000000000000,0x0,0x1001000000000000⟩,⟨0x1d00000,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,0x41041040000001040000000,0x0,0x41041040000001040000000⟩,⟨0x108401,0xf00f00f00f,0x0,0xf00f00f00f,0xf00f00f00f,0x41000041040041000001041,0x0,0x41000041040041000001041⟩,⟨0x421004,0xf00f00f0,0x888888888888,0x70070070,0x888878878878,0x41040040000040000000,0x0,0x41040040000040000000⟩,⟨0x842008,0xf0000f00f00,0x444444444444,0xb0000b00b00,0x4b4444b44b44,0x1040000000000,0x0,0x1040000000000⟩,⟨0x1084010,0xf00f00000000,0x333333333333,0xc00c00000000,0xc33c33333333,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded239 : SubRefute 31388701 6 :=
  verifiedTable 0x1def41d 0x19ab40d 0x444010 0xffffffffffff 0x820820820820820820820820 0x8a28a28a1861861860820820 6 [(30277660,6),(30306304,6),(30306332,6),(31359005,6),(31388672,6),(844825,5),(946204,5),(21647380,5),(22041621,5),(25976856,5),(29388828,5),(811032,4),(819225,4),(844800,4),(917532,4),(946176,4)] inputs239 (by decide +kernel) (ball_cons excluded185 (ball_cons excluded220 (ball_cons excluded231 (ball_cons excluded188 (ball_cons excluded223 (ball_cons excluded101 (ball_cons excluded208 (ball_cons excluded61 (ball_cons excluded18 (ball_cons excluded142 (ball_cons excluded226 (ball_cons excluded103 (ball_cons excluded95 (ball_cons excluded104 (ball_cons excluded154 (ball_cons excluded204 ball_nil))))))))))))))))

def inputs240 : List W := [⟨0x1f,0x7fff,0xc6318c6318c6318c63,0x739c,0xc6318c6318c631f39c,0x40000000000000000,0x0,0x40000000000000000⟩,⟨0x7c00,0x7ffff8000,0x1084210842108421084,0x6f7bd8000,0x10842108426f7bd9084,0x1001000000000000,0x0,0x1001000000000000⟩,⟨0xf8000,0x7ffff800000000,0x2108421084210842108,0x5ef7b800000000,0x210845ef7ba10842108,0x40001001000000,0x0,0x40001001000000⟩,⟨0x1f00000,0x7ffff80000000000000,0x4210842108421084210,0x3def780000000000000,0x3def7c2108421084210,0x1000000040000001040,0x0,0x1000000040000001040⟩,⟨0x108401,0xf8000f8000f801f,0x0,0xf8000f8000f801f,0xf8000f8000f801f,0x41041041040041001,0x0,0x41041041040041001⟩,⟨0x210802,0x1f0001f0001f00000,0x421084210842108421,0x1e0001e0001e00000,0x43e0843e0843e08421,0x40000041000000000000000,0x0,0x40000041000000000000000⟩,⟨0x421004,0x3e0003e0003e0,0x4210842108421084210,0x1e0001e0001e0,0x4210841f0841f0841f0,0x1000000000040040000040,0x0,0x1000000000040040000040⟩,⟨0x842008,0x3e00000007c0007c00,0x2108421084210842108,0x2e00000005c0005c00,0x22e84210845d0845d08,0x40000040000001040000,0x0,0x40000040000001040000⟩,⟨0x1084010,0x7c0007c000000000000,0x18c6318c6318c6318c6,0x6400064000000000000,0x64c6364c6318c6318c6,0x1000000000000,0x0,0x1000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded240 : SubRefute 33553439 8 :=
  verifiedTable 0x1fffc1f 0x1bbbc0d 0x444012 0x7ffffffffffffffffff 0x820820820820820820820820 0x8618618a28a28a1861861860 8 [(32471070,8),(912411,7),(1013790,7),(23812118,7),(24140823,7),(28141594,7),(31488030,7),(878618,6),(15138830,6),(23091222,6),(30277660,6),(30306304,6),(1047583,7),(24894487,7),(29223963,7),(31388701,7)] inputs240 (by decide +kernel) (ball_cons excluded233 (ball_cons excluded108 (ball_cons excluded211 (ball_cons excluded64 (ball_cons excluded25 (ball_cons excluded145 (ball_cons excluded229 (ball_cons excluded100 (ball_cons excluded170 (ball_cons excluded17 (ball_cons excluded185 (ball_cons excluded220 (ball_cons excluded238 (ball_cons excluded81 (ball_cons excluded148 (ball_cons excluded239 ball_nil))))))))))))))))

def inputs241 : List W := [⟨0x3e0,0xfff,0x33333333333,0xccc,0x33333333ccc,0x1001000000000000000000,0x0,0x1001000000000000000000⟩,⟨0x7c00,0xffff000,0x44444444444,0xbbbb000,0x4444bbbb444,0x40040040041001001000000,0x0,0x40040040041001001000000⟩,⟨0xf8000,0xffff0000000,0x88888888888,0x77770000000,0x77778888888,0x0,0x0,0x0⟩,⟨0x8420,0xf000f000,0x11111111111,0xe000e000,0x111e111e111,0x41040001000000040040000,0x0,0x41040001000000040040000⟩,⟨0x10840,0xf000f000f,0x0,0xf000f000f,0xf000f000f,0x40001041040041040001040,0x0,0x40001041040041040001040⟩,⟨0x21080,0xf000f000f0,0x0,0xf000f000f0,0xf000f000f0,0x1041041001040001041001,0x0,0x1041041001040001041001⟩,⟨0x42100,0xf000f00,0x88888888888,0x7000700,0x88887888788,0x0,0x0,0x0⟩,⟨0x84200,0xf0000000000,0x66666666666,0x90000000000,0x96666666666,0x41040000000000,0x0,0x41040000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded241 : SubRefute 1048544 6 :=
  verifiedTable 0xfffe0 0xbbdc0 0x44220 0xfffffffffff 0x820820820820820820820820 0x8a28a28a28a28a18618607df 6 [(913248,7),(980896,7),(845600,6),(879424,5),(885600,5),(947072,5),(951200,5),(304416,4),(360800,4),(426400,4),(811776,4),(820000,4),(844800,4),(852800,4),(878592,4),(918400,4)] inputs241 (by decide +kernel) (ball_cons excluded114 (ball_cons excluded207 (ball_cons excluded109 (ball_cons excluded110 (ball_cons excluded88 (ball_cons excluded203 (ball_cons excluded152 (ball_cons excluded111 (ball_cons excluded93 (ball_cons excluded153 (ball_cons excluded112 (ball_cons excluded96 (ball_cons excluded104 (ball_cons excluded98 (ball_cons excluded105 (ball_cons excluded155 ball_nil))))))))))))))))

def inputs242 : List W := [⟨0x3c0,0xfff,0x111111111111,0xeee,0x111111111eee,0x40040000000000001000040,0x0,0x40040000000000001000040⟩,⟨0x7800,0xfff000,0x222222222222,0xddd000,0x222222ddd222,0x1001000000000000040001,0x0,0x1001000000000000040001⟩,⟨0xf0000,0xfff000000,0x444444444444,0xbbb000000,0x444bbb444444,0x1001000000000000,0x0,0x1001000000000000⟩,⟨0x1e00000,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,0x41041040000001040000000,0x0,0x41041040000001040000000⟩,⟨0x210840,0xf00f00f00f,0x0,0xf00f00f00f,0xf00f00f00f,0x41000041040041000001041,0x0,0x41000041040041000001041⟩,⟨0x421080,0xf00f00f0,0x888888888888,0x70070070,0x888878878878,0x41040040000040000000,0x0,0x41040040000040000000⟩,⟨0x842100,0xf0000f00f00,0x444444444444,0xb0000b00b00,0x4b4444b44b44,0x1040000000000,0x0,0x1040000000000⟩,⟨0x1084200,0xf00f00000000,0x333333333333,0xc00c00000000,0xc33c33333333,0x0,0x0,0x0⟩]

set_option maxHeartbeats 0 in
theorem excluded242 : SubRefute 32472000 6 :=
  verifiedTable 0x1ef7bc0 0x1ab39c0 0x444200 0xffffffffffff 0x820820820820820820820820 0x8a28a28a1861861860820820 6 [(30278528,6),(30306304,6),(30307200,6),(32441280,6),(32471040,6),(879424,5),(947072,5),(21648000,5),(23091904,5),(25977600,5),(29389696,5),(811776,4),(852800,4),(878592,4),(918400,4),(946176,4)] inputs242 (by decide +kernel) (ball_cons excluded186 (ball_cons excluded220 (ball_cons excluded222 (ball_cons excluded197 (ball_cons excluded232 (ball_cons excluded110 (ball_cons excluded203 (ball_cons excluded56 (ball_cons excluded27 (ball_cons excluded137 (ball_cons excluded215 (ball_cons excluded112 (ball_cons excluded98 (ball_cons excluded105 (ball_cons excluded155 (ball_cons excluded204 ball_nil))))))))))))))))

def inputs243 : List W := [⟨0x3e0,0x7fff,0xc6318c6318c6318c63,0x739c,0xc6318c6318c631f39c,0x40000000000000000,0x0,0x40000000000000000⟩,⟨0x7c00,0x7ffff8000,0x1084210842108421084,0x6f7bd8000,0x10842108426f7bd9084,0x1001000000000000,0x0,0x1001000000000000⟩,⟨0xf8000,0x7ffff800000000,0x2108421084210842108,0x5ef7b800000000,0x210845ef7ba10842108,0x40001001000000,0x0,0x40001001000000⟩,⟨0x1f00000,0x7ffff80000000000000,0x4210842108421084210,0x3def780000000000000,0x3def7c2108421084210,0x1000000040000001040,0x0,0x1000000040000001040⟩,⟨0x108420,0xf8000f8000f8000,0x421084210842108421,0xf0000f0000f0000,0x421f0421f0421f0421,0x40000041000000000000000,0x0,0x40000041000000000000000⟩,⟨0x210840,0x1f0001f0001f0001f,0x0,0x1f0001f0001f0001f,0x1f0001f0001f0001f,0x41041041040041001,0x0,0x41041041040041001⟩,⟨0x421080,0x3e0003e0003e0,0x4210842108421084210,0x1e0001e0001e0,0x4210841f0841f0841f0,0x1000000000040040000040,0x0,0x1000000000040040000040⟩,⟨0x842100,0x3e00000007c0007c00,0x2108421084210842108,0x2e00000005c0005c00,0x22e84210845d0845d08,0x40000040000001040000,0x0,0x40000040000001040000⟩,⟨0x1084200,0x7c0007c000000000000,0x18c6318c6318c6318c6,0x6400064000000000000,0x64c6364c6318c6318c6,0x1000000000000,0x0,0x1000000000000⟩]

set_option maxHeartbeats 0 in
theorem excluded243 : SubRefute 33554400 8 :=
  verifiedTable 0x1ffffe0 0x1bbbdc0 0x444220 0x7ffffffffffffffffff 0x820820820820820820820820 0x8618618a28a28a1861861860 8 [(31389600,8),(913248,7),(980896,7),(22730400,7),(24141536,7),(27060000,7),(30439328,7),(845600,6),(14057888,6),(22042272,6),(30278528,6),(30306304,6),(1048544,7),(24895200,7),(29224800,7),(32472000,7)] inputs243 (by decide +kernel) (ball_cons excluded224 (ball_cons excluded114 (ball_cons excluded207 (ball_cons excluded60 (ball_cons excluded31 (ball_cons excluded141 (ball_cons excluded219 (ball_cons excluded109 (ball_cons excluded169 (ball_cons excluded26 (ball_cons excluded186 (ball_cons excluded220 (ball_cons excluded241 (ball_cons excluded82 (ball_cons excluded149 (ball_cons excluded242 ball_nil))))))))))))))))

def inputs244 : List W := [⟨0xf,0xfff,0x1111111111111111,0xeee,0x1111111111111eee,0x40000000000040000,0x0,0x40000000000040000⟩,⟨0x1e0,0xfff000,0x2222222222222222,0xddd000,0x2222222222ddd222,0x40040000000000001000000,0x0,0x40040000000000001000000⟩,⟨0x3c00,0xffff000000,0x0,0xffff000000,0xffff000000,0x41001001041001001041041,0x0,0x41001001041001001041041⟩,⟨0x78000,0xfff0000000000,0x4444444444444444,0xbbb0000000000,0x444bbb4444444444,0x1000000000040000001000,0x0,0x1000000000040000001000⟩,⟨0xf00000,0xfff0000000000000,0x8888888888888888,0x7770000000000000,0x7778888888888888,0x1040000040,0x0,0x1040000040⟩,⟨0x108421,0xf00f000f00000f,0x2222222222222222,0xd00d000d00000d,0x22d22d222d22222d,0x41000000000001000000,0x0,0x41000000000001000000⟩,⟨0x210842,0xf00f000f000f000,0x1111111111111111,0xe00e000e000e000,0x1e11e111e111e111,0x41000000000040000,0x0,0x41000000000040000⟩,⟨0x421084,0xf000f000f00f0,0x8888888888888888,0x7000700070070,0x8887888788878878,0x40000040000040,0x0,0x40000040000040⟩,⟨0x842108,0xf00000f000f00f00,0x4444444444444444,0xb00000b000b00b00,0xb44444b444b44b44,0x1040000001000,0x0,0x1040000001000⟩]

set_option maxHeartbeats 0 in
theorem excluded244 : SubRefute 16236015 7 :=
  verifiedTable 0xf7bdef 0xb3bdcd 0x440022 0xffffffffffffffff 0x820820820820820820820820 0x86186186186186186186185f 7 [(16220655,8),(360811,6),(7340263,6),(14057888,6),(15138830,6),(372075,6),(492015,6),(7347431,6),(7569639,6),(11895147,6),(14057901,6),(14071200,6),(15139278,6),(15153166,6),(15729135,6),(16220175,6)] inputs244 (by decide +kernel) (ball_cons excluded176 (ball_cons excluded84 (ball_cons excluded0 (ball_cons excluded169 (ball_cons excluded170 (ball_cons excluded115 (ball_cons excluded164 (ball_cons excluded32 (ball_cons excluded50 (ball_cons excluded132 (ball_cons excluded171 (ball_cons excluded221 (ball_cons excluded172 (ball_cons excluded230 (ball_cons excluded173 (ball_cons excluded174 ball_nil))))))))))))))))
def n33554431w : List W := [⟨0x1f,0x1fffff,0x183060c183060c183060c183060c183,0x1f3e7c,0x183060c183060c183060c18307f3e7c,0x40000001040000040001000001000000040000040040000001000001001000000001000000001000000000000000,0x0,0x40000001040000040001000001000000040000040040000001000001001000000001000000001000000000000000⟩,⟨0x3e0,0x3ffffe00000,0x60c183060c183060c183060c183060c,0x39f3e600000,0x60c183060c183060c18339f3e63060c,0x1000001001040000040001000000040000040000001001000001000000040001000000000000040000000000000,0x0,0x1000001001040000040001000000040000040000001001000001000000040001000000000000040000000000000⟩,⟨0x7c00,0x3ffffffc0000000000,0x8102040810204081020408102040810,0x37efdfbc0000000000,0x810204081020437efdfbc8102040810,0x41001001041040040041001001001001000040040040040040001040040041041040000000000001000,0x0,0x41001001041040040041001001001001000040040040040040001040040041041040000000000001000⟩,⟨0xf8000,0x3ffffffc00000000000000000,0x10204081020408102040810204081020,0x2fdfbf7c00000000000000000,0x10204082fdfbf7d02040810204081020,0x41041000040000000041041000000041040000000000000000040000000000000001000001000000,0x0,0x41041000040000000041041000000041040000000000000000040000000000000001000001000000⟩,⟨0x1f00000,0x3ffffffc000000000000000000000000,0x20408102040810204081020408102040,0x1fbf7efc000000000000000000000000,0x1fbf7efe040810204081020408102040,0x41041000000000000000001041041000000000000000000000001041041041000000000000040000000040040000,0x0,0x41041000000000000000001041041000000000000000000000001041041041000000000000040000000040040000⟩,⟨0x108421,0x1fc00001fc00001fc000000007f,0x2040810204081020408102040810204,0x1ec00001ec00001ec000000007b,0x20409ec20409ec20409ec204081027b,0x40001041041000040001040000041000041000000001040001040000000001040000000000000040000000000,0x0,0x40001041041000040001040000041000041000000001040001040000000001040000000000000040000000000⟩,⟨0x210842,0xfe00000fe00000fe00000fe00000,0x810204081020408102040810204081,0xfc00000fc00000fc00000fc00000,0x81fc04081fc04081fc04081fc04081,0x40000001001041000041001000001040000041000041000000001040001040000000001040000000000001000000000,0x0,0x40000001001041000041001000001040000041000041000000001040001040000000001040000000000001000000000⟩,⟨0x421084,0x7f000007f000007f0003f80,0x20408102040810204081020408102040,0x3f000003f000003f0001f80,0x2040810203f810203f810203f8101fc0,0x1000000000000000000000001041041000000041041000000000000000001041000000001000000000000000040040,0x0,0x1000000000000000000000001041041000000041041000000000000000001041000000001000000000000000040040⟩,⟨0x842108,0x7f00000000003f800003f8001fc000,0x10204081020408102040810204081020,0x5f00000000002f800002f80017c000,0x105f40810204082fa04082fa0417d020,0x41000000000000041041000040000000000000000000041041041040000000000000000000040000000000001000001,0x0,0x41000000000000041041000040000000000000000000041041041040000000000000000000040000000000001000001⟩,⟨0x1084210,0x3f800003f80000000000000000000000,0xd1a3468d1a3468d1a3468d1a3468d1a,0x32800003280000000000000000000000,0x329a346b29a3468d1a3468d1a3468d1a,0x40000000000041040000001000000000000000000000000000000000000000000001000000000000000000,0x0,0x40000000000041040000001000000000000000000000000000000000000000000001000000000000000000⟩]
abbrev n33554431f (k : Nat) (s : St) := !noptF 0x1ffffff 0x1bbbdcd 0x444232 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev n33554431r := (n33554431w.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9249249248e59659659659659659659659249249249249249249249249249249248e38e38e38e38e28a28a28a28a1861 11)).map (fun l => (⟨0, Nat.sub 0x9249249248e59659659659659659659659249249249249249249249249249249248e38e38e38e38e28a28a28a28a1861 (sumC l), l⟩ : St))
theorem n33554431chk : checkNode 0x1ffffff 0x1bbbdcd 0x444232 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9249249248e59659659659659659659659249249249249249249249249249249248e38e38e38e38e28a28a28a28a1861 11 [(24895223,10),(29224827,10),(33522687,10),(913275,9),(24141559,9),(1048575,9),(31389629,9),(32472030,9),(32538623,9),(33553439,9),(33554400,9),(1016831,8),(16220655,8),(24871671,8),(29197179,8),(31359933,8),(31389600,8),(32441310,8),(32471070,8),(32506879,8),(885627,7),(912411,7),(913248,7),(951229,7),(980896,7),(984030,7),(1013790,7),(22708917,7),(22730400,7),(23790294,7),(23812118,7),(24118007,7),(24140823,7),(24141536,7),(27034425,7),(27060000,7),(28115802,7),(28141594,7),(30409661,7),(30439328,7),(31458270,7),(31488030,7),(360811,6),(820025,6),(845600,6),(852826,6),(878618,6),(7340263,6),(14057888,6),(15138830,6),(22020789,6),(22042272,6),(23069398,6),(23091222,6),(30277660,6),(30278528,6),(30306304,6),(16236015,8),(980925,7),(1014750,7),(1047583,7),(1048544,7),(20565619,7),(22730421,7)] n33554431w = true := by decide +kernel

def switchIndex (a b i : Nat) := if i = a then b else if i = b then a else i

def switchWord (a b x : Nat) :=
  if x.testBit a = x.testBit b then x else (x ^^^ 2 ^ a) ^^^ 2 ^ b

theorem switch_bit (a b x i : Nat) :
    (switchWord a b x).testBit i = x.testBit (switchIndex a b i) := by
  by_cases hab : a = b
  · subst b
    by_cases hi : i = a <;> simp [switchWord, switchIndex, hi]
  by_cases hia : i = a
  · subst i
    cases ha : x.testBit a <;> cases hb : x.testBit b <;>
      simp [switchWord, switchIndex, ha, hb, hab, Ne.symm hab, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hib : i = b
  · subst i
    cases ha : x.testBit a <;> cases hb : x.testBit b <;>
      simp [switchWord, switchIndex, ha, hb, hab, Ne.symm hab, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : x.testBit a = x.testBit b <;>
    simp [switchWord, switchIndex, h, hia, hib, Ne.symm hia, Ne.symm hib, Nat.testBit_xor, Nat.testBit_two_pow]

theorem switch_twice (a b x : Nat) : switchWord a b (switchWord a b x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [switch_bit, switch_bit]
  by_cases ab : a = b
  · subst b
    by_cases h : i = a <;> simp [switchIndex, h]
  by_cases ha : i = a
  · subst i; simp [switchIndex, ab, Ne.symm ab]
  by_cases hb : i = b
  · subst i; simp [switchIndex, ab, Ne.symm ab]
  simp [switchIndex, ha, hb]

theorem switch_injective (a b : Nat) : Function.Injective (switchWord a b) := by
  intro x y h
  simpa only [switch_twice] using congrArg (switchWord a b) h

def wordPerm : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (a,b) :: tail, x => switchWord a b (wordPerm tail x)

theorem wordPerm_injective (p : List (Nat × Nat)) : Function.Injective (wordPerm p) := by
  induction p with
  | nil => exact fun _ _ h => h
  | cons h t ih => exact (switch_injective h.1 h.2).comp ih

theorem wordPerm_zero (p : List (Nat × Nat)) : wordPerm p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons h t ih => simp [wordPerm, ih, switchWord]

theorem wordPerm_and (p : List (Nat × Nat)) (x y : Nat) :
    wordPerm p (x &&& y) = wordPerm p x &&& wordPerm p y := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    simp only [wordPerm, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [switch_bit, Nat.testBit_land]

theorem wordPerm_or (p : List (Nat × Nat)) (x y : Nat) :
    wordPerm p (x ||| y) = wordPerm p x ||| wordPerm p y := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    simp only [wordPerm, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [switch_bit, Nat.testBit_lor]

theorem wordPerm_xor (p : List (Nat × Nat)) (x y : Nat) :
    wordPerm p (x ^^^ y) = wordPerm p x ^^^ wordPerm p y := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    simp only [wordPerm, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [switch_bit, Nat.testBit_xor]

theorem wordPerm_bop (p : List (Nat × Nat)) {M a b z : Nat} (hM : wordPerm p M = M)
    (hz : z ∈ bopM M a b) : wordPerm p z ∈ bopM M (wordPerm p a) (wordPerm p b) := by
  obtain ⟨hop, hn0, hnM⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hop ⊢
    rcases hop with rfl | rfl
    · exact Or.inl (wordPerm_and p _ _)
    · exact Or.inr (wordPerm_or p _ _)
  · exact fun h => hn0 (wordPerm_injective p (h.trans (wordPerm_zero p).symm))
  · exact fun h => hnM (wordPerm_injective p (h.trans hM.symm))

theorem wordPerm_uop (p : List (Nat × Nat)) {M a z : Nat} (hM : wordPerm p M = M)
    (hz : z ∈ uopM M a) : wordPerm p z ∈ uopM M (wordPerm p a) := by
  obtain ⟨hop, hn0, hnM⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · have he := Finset.mem_singleton.mp hop
    exact Finset.mem_singleton.mpr (by rw [he, wordPerm_xor, hM])
  · exact fun h => hn0 (wordPerm_injective p (h.trans (wordPerm_zero p).symm))
  · exact fun h => hnM (wordPerm_injective p (h.trans hM.symm))

theorem wordPerm_build (p : List (Nat × Nat)) {M target k : Nat} (hM : wordPerm p M = M)
    (ht : wordPerm p target = target) {s : Finset Nat} (h : build (bopM M) (uopM M) target k s) :
    build (bopM M) (uopM M) target k (s.image (wordPerm p)) := by
  induction k generalizing s with
  | zero =>
    change target ∈ s.image (wordPerm p)
    exact Finset.mem_image.mpr ⟨target, h, ht⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hn, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
        fun e => hn (wordPerm_injective p e), _, wordPerm_bop p hM hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ ha, _, wordPerm_uop p hM hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

def choiceScore (prefer : Finset Nat → Bool) (s : Finset Nat) := 2 * s.card + if prefer s then 0 else 1

theorem choiceScore_mono (prefer : Finset Nat → Bool) {s t : Finset Nat} (hs : s ⊆ t) :
    choiceScore prefer s ≤ choiceScore prefer t := by
  by_cases he : s = t
  · subst t; rfl
  have hst : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩
  have hcard := Finset.card_lt_card hst
  unfold choiceScore
  split <;> split <;> omega

def canonicalSource (score : Finset Nat → Nat) (syms : List (List (Nat × Nat))) (s : Finset Nat) :=
  syms.all (fun p => decide (score s ≤ score (s.image (wordPerm p))))

theorem canonical_por {M target k : Nat} {av : Finset Nat} (score : Finset Nat → Nat)
    (hmono : ∀ {s t : Finset Nat}, s ⊆ t → score s ≤ score t)
    (syms : List (List (Nat × Nat)))
    (preserve : ∀ p ∈ syms, wordPerm p M = M ∧ wordPerm p target = target ∧ av.image (wordPerm p) ⊆ av)
    (run : build (bopM M) (uopM M) target k av) :
    ∃ zs : List Nat, zs.length ≤ k ∧ ∃ s ⊆ av,
      livePor (bopM M) (uopM M) target 0 zs s ∧ canonicalSource score syms s = true := by
  classical
  let feasible (v : Nat) := ∃ s ⊆ av, build (bopM M) (uopM M) target k s ∧ score s = v
  have ex : ∃ v, feasible v := ⟨_, av, Finset.Subset.rfl, run, rfl⟩
  obtain ⟨a, hav, ha, hcost⟩ := Nat.find_spec ex
  obtain ⟨zs, hz, s, hs, hp⟩ := exists_min_por ha
  have hsa : s ⊆ av := hs.trans hav
  refine ⟨zs, hz, s, hsa, hp, List.all_eq_true.mpr ?_⟩
  intro p hmem
  obtain ⟨hM, ht, ha'⟩ := preserve p hmem
  have good := build_mono (liveTrace_to_build (livePor_to_trace hp)) hz
  have hg := wordPerm_build p hM ht good
  apply decide_eq_true
  calc
    score s ≤ score a := hmono hs
    _ = Nat.find ex := hcost
    _ ≤ score (s.image (wordPerm p)) :=
      Nat.find_min' ex ⟨s.image (wordPerm p), (Finset.image_subset_image hsa).trans ha', hg, rfl⟩


theorem proveCanonicalMatrix {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (canon : Finset Nat → Bool)
    (choose : build (bopM M) (uopM M) target K (avM M) →
      ∃ zs : List Nat, zs.length ≤ K ∧ ∃ s ⊆ avM M,
        livePor (bopM M) (uopM M) target 0 zs s ∧ canon s = true)
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !canon (s.ws.map W.tt).toFinset || !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  obtain ⟨zs, hzs_le, S, hS_sub, hpor, hcanon⟩ := choose hb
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
  change (!canon (l.map W.tt).toFinset || !noptF M target ngoal m60 guard K 0 (binit - sumC l) l) = true at h2
  rw [hl_fs, hcanon, Bool.not_true, Bool.false_or] at h2
  rw [h1] at h2; exact Bool.noConfusion h2


def tableSymmetries : List (List (Nat × Nat)) := [[(0, 6), (1, 5), (2, 7), (3, 8), (4, 9), (10, 11), (15, 16), (20, 21)], [(2, 3), (7, 8), (12, 13), (15, 20), (16, 21), (17, 23), (18, 22), (19, 24)], [(0, 6), (1, 5), (2, 7), (3, 8), (4, 9), (10, 11), (15, 16), (20, 21), (2, 3), (7, 8), (12, 13), (15, 20), (16, 21), (17, 23), (18, 22), (19, 24)]]
def preferredBanks : List Nat := [495, 507, 510, 511, 751, 759, 763, 765, 767, 943, 955, 957, 958, 991, 1007, 1019, 1021, 1023]
def bankBits (s : Finset Nat) :=
  ((List.range INP_ALL.length).filter (fun i => decide (INP_ALL.getD i 0 ∈ s))).foldl
    (fun v i => v ||| 2 ^ i) 0

def prioritise (s : Finset Nat) := preferredBanks.contains (bankBits s)
def rootCanonical := canonicalSource (choiceScore prioritise) tableSymmetries
def selectRoot (s : St) := !rootCanonical (s.ws.map W.tt).toFinset || n33554431f 11 s

theorem groupCorrect : ∀ p ∈ tableSymmetries,
    wordPerm p CELL_FULL = CELL_FULL ∧ wordPerm p TARGET_FULL = TARGET_FULL ∧
    (avM CELL_FULL).image (wordPerm p) ⊆ avM CELL_FULL := by
  have checked : tableSymmetries.all (fun p => decide (wordPerm p CELL_FULL = CELL_FULL ∧
      wordPerm p TARGET_FULL = TARGET_FULL ∧ (avM CELL_FULL).image (wordPerm p) ⊆ avM CELL_FULL)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp checked p hp)

theorem mainChoose (run : build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 11 (avM CELL_FULL)) :
    ∃ zs : List Nat, zs.length ≤ 11 ∧ ∃ s ⊆ avM CELL_FULL,
      livePor (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 0 zs s ∧ rootCanonical s = true :=
  canonical_por (choiceScore prioritise) (choiceScore_mono prioritise) tableSymmetries groupCorrect run

theorem selectedFrom {L : List St} (h : L.all (n33554431f 11) = true) :
    L.all selectRoot = true := by
  apply List.all_eq_true.mpr
  intro s hs
  simp only [selectRoot, List.all_eq_true.mp h s hs, Bool.or_true]


def rootSlice079 (i : Nat) := (n33554431r.drop i).take 1

def children079 (i : Nat) := (rootSlice079 i).flatMap (kidsL 0x1ffffff 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10)

theorem oneRoot079 (i : Nat) (hgoal : (rootSlice079 i).all (fun s => !isGoalW 0x1bbbdcd s.ws) = true)
    (h : (children079 i).all (n33554431f 10) = true) : (rootSlice079 i).all (n33554431f 11) = true :=
  expand_refute 0x1ffffff 0x1bbbdcd 0x444232 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 8 (rootSlice079 i) hgoal h

def quickRoot (pat : Nat) : St :=
  let ws := (n33554431w.zipIdx.filter fun p => pat.testBit p.2).map Prod.fst
  ⟨0, 0x9249249248e59659659659659659659659249249249249249249249249249249248e38e38e38e38e28a28a28a28a1861 - sumC ws, ws⟩

def allowedRoots : List Nat := [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allRootPatterns : n33554431r = allowedRoots.map quickRoot := by rfl

def quickChildren (pat : Nat) := kidsL 0x1ffffff 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 (quickRoot pat)

theorem gainOne (pat : Nat) (hg : isGoalW 0x1bbbdcd (quickRoot pat).ws = false)
    (h : (quickChildren pat).all (n33554431f 10) = true) : n33554431f 11 (quickRoot pat) = true := by
  have raised := expand_refute 0x1ffffff 0x1bbbdcd 0x444232 0x3fffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 8 [quickRoot pat]
  apply (by simpa [quickChildren] using raised : isGoalW 0x1bbbdcd (quickRoot pat).ws = false → (quickChildren pat).all (n33554431f 10) = true → n33554431f 11 (quickRoot pat) = true) hg h


def fastBand (pat j : Nat) := (((quickChildren pat).drop j).take 2).all (n33554431f 10)
def fastTail (pat j : Nat) := ((quickChildren pat).drop j).all (n33554431f 10)

theorem fastStep {pat j : Nat} (h : fastBand pat j = true) (t : fastTail pat (j + 2) = true) :
    fastTail pat j = true := all_next (quickChildren pat) _ j 2 h t

theorem rootAt {i pat : Nat} (atPat : rootSlice079 i = [quickRoot pat]) (h : n33554431f 11 (quickRoot pat) = true) :
    (rootSlice079 i).all (n33554431f 11) = true := by
  rw [atPat]
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using h

theorem pos0 : rootSlice079 0 = [quickRoot 495] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem rootCase0 : (rootSlice079 0).all (n33554431f 11) = true := rootAt pos0 (by decide +kernel)

theorem pos2 : rootSlice079 2 = [quickRoot 507] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b2_0 : fastBand 507 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_2 : fastBand 507 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_4 : fastBand 507 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_6 : fastBand 507 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_8 : fastBand 507 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_10 : fastBand 507 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_12 : fastBand 507 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_14 : fastBand 507 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_16 : fastBand 507 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_18 : fastBand 507 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_20 : fastBand 507 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_22 : fastBand 507 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_24 : fastBand 507 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_26 : fastBand 507 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b2_28 : fastBand 507 28 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase2 : fastTail 507 0 = true := (fastStep (pat := 507) (j := 0) b2_0 (fastStep (pat := 507) (j := 2) b2_2 (fastStep (pat := 507) (j := 4) b2_4 (fastStep (pat := 507) (j := 6) b2_6 (fastStep (pat := 507) (j := 8) b2_8 (fastStep (pat := 507) (j := 10) b2_10 (fastStep (pat := 507) (j := 12) b2_12 (fastStep (pat := 507) (j := 14) b2_14 (fastStep (pat := 507) (j := 16) b2_16 (fastStep (pat := 507) (j := 18) b2_18 (fastStep (pat := 507) (j := 20) b2_20 (fastStep (pat := 507) (j := 22) b2_22 (fastStep (pat := 507) (j := 24) b2_24 (fastStep (pat := 507) (j := 26) b2_26 (fastStep (pat := 507) (j := 28) b2_28 (by decide +kernel))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase2 : (rootSlice079 2).all (n33554431f 11) = true := rootAt pos2 (gainOne 507 (by decide +kernel) bandCase2)

theorem pos4 : rootSlice079 4 = [quickRoot 510] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem rootCase4 : (rootSlice079 4).all (n33554431f 11) = true := rootAt pos4 (by decide +kernel)

theorem pos5 : rootSlice079 5 = [quickRoot 511] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem rootCase5 : (rootSlice079 5).all (n33554431f 11) = true := rootAt pos5 (by decide +kernel)

theorem pos6 : rootSlice079 6 = [quickRoot 751] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem rootCase6 : (rootSlice079 6).all (n33554431f 11) = true := rootAt pos6 (by decide +kernel)

theorem pos7 : rootSlice079 7 = [quickRoot 759] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b7_0 : fastBand 759 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_2 : fastBand 759 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_4 : fastBand 759 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_6 : fastBand 759 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_8 : fastBand 759 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_10 : fastBand 759 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_12 : fastBand 759 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_14 : fastBand 759 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_16 : fastBand 759 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_18 : fastBand 759 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_20 : fastBand 759 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_22 : fastBand 759 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_24 : fastBand 759 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_26 : fastBand 759 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_28 : fastBand 759 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_30 : fastBand 759 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_32 : fastBand 759 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_34 : fastBand 759 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_36 : fastBand 759 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_38 : fastBand 759 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7_40 : fastBand 759 40 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase7 : fastTail 759 0 = true := (fastStep (pat := 759) (j := 0) b7_0 (fastStep (pat := 759) (j := 2) b7_2 (fastStep (pat := 759) (j := 4) b7_4 (fastStep (pat := 759) (j := 6) b7_6 (fastStep (pat := 759) (j := 8) b7_8 (fastStep (pat := 759) (j := 10) b7_10 (fastStep (pat := 759) (j := 12) b7_12 (fastStep (pat := 759) (j := 14) b7_14 (fastStep (pat := 759) (j := 16) b7_16 (fastStep (pat := 759) (j := 18) b7_18 (fastStep (pat := 759) (j := 20) b7_20 (fastStep (pat := 759) (j := 22) b7_22 (fastStep (pat := 759) (j := 24) b7_24 (fastStep (pat := 759) (j := 26) b7_26 (fastStep (pat := 759) (j := 28) b7_28 (fastStep (pat := 759) (j := 30) b7_30 (fastStep (pat := 759) (j := 32) b7_32 (fastStep (pat := 759) (j := 34) b7_34 (fastStep (pat := 759) (j := 36) b7_36 (fastStep (pat := 759) (j := 38) b7_38 (fastStep (pat := 759) (j := 40) b7_40 (by decide +kernel))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase7 : (rootSlice079 7).all (n33554431f 11) = true := rootAt pos7 (gainOne 759 (by decide +kernel) bandCase7)

theorem pos8 : rootSlice079 8 = [quickRoot 763] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b8_0 : fastBand 763 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_2 : fastBand 763 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_4 : fastBand 763 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_6 : fastBand 763 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_8 : fastBand 763 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_10 : fastBand 763 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_12 : fastBand 763 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_14 : fastBand 763 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_16 : fastBand 763 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_18 : fastBand 763 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_20 : fastBand 763 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_22 : fastBand 763 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_24 : fastBand 763 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_26 : fastBand 763 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_28 : fastBand 763 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_30 : fastBand 763 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_32 : fastBand 763 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_34 : fastBand 763 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_36 : fastBand 763 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_38 : fastBand 763 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_40 : fastBand 763 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_42 : fastBand 763 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_44 : fastBand 763 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b8_46 : fastBand 763 46 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase8 : fastTail 763 0 = true := (fastStep (pat := 763) (j := 0) b8_0 (fastStep (pat := 763) (j := 2) b8_2 (fastStep (pat := 763) (j := 4) b8_4 (fastStep (pat := 763) (j := 6) b8_6 (fastStep (pat := 763) (j := 8) b8_8 (fastStep (pat := 763) (j := 10) b8_10 (fastStep (pat := 763) (j := 12) b8_12 (fastStep (pat := 763) (j := 14) b8_14 (fastStep (pat := 763) (j := 16) b8_16 (fastStep (pat := 763) (j := 18) b8_18 (fastStep (pat := 763) (j := 20) b8_20 (fastStep (pat := 763) (j := 22) b8_22 (fastStep (pat := 763) (j := 24) b8_24 (fastStep (pat := 763) (j := 26) b8_26 (fastStep (pat := 763) (j := 28) b8_28 (fastStep (pat := 763) (j := 30) b8_30 (fastStep (pat := 763) (j := 32) b8_32 (fastStep (pat := 763) (j := 34) b8_34 (fastStep (pat := 763) (j := 36) b8_36 (fastStep (pat := 763) (j := 38) b8_38 (fastStep (pat := 763) (j := 40) b8_40 (fastStep (pat := 763) (j := 42) b8_42 (fastStep (pat := 763) (j := 44) b8_44 (fastStep (pat := 763) (j := 46) b8_46 (by decide +kernel)))))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase8 : (rootSlice079 8).all (n33554431f 11) = true := rootAt pos8 (gainOne 763 (by decide +kernel) bandCase8)

theorem pos9 : rootSlice079 9 = [quickRoot 765] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem rootCase9 : (rootSlice079 9).all (n33554431f 11) = true := rootAt pos9 (by decide +kernel)

theorem pos11 : rootSlice079 11 = [quickRoot 767] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b11_0 : fastBand 767 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_2 : fastBand 767 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_4 : fastBand 767 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_6 : fastBand 767 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_8 : fastBand 767 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_10 : fastBand 767 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_12 : fastBand 767 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_14 : fastBand 767 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_16 : fastBand 767 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_18 : fastBand 767 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_20 : fastBand 767 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_22 : fastBand 767 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_24 : fastBand 767 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_26 : fastBand 767 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_28 : fastBand 767 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_30 : fastBand 767 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_32 : fastBand 767 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_34 : fastBand 767 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_36 : fastBand 767 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_38 : fastBand 767 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_40 : fastBand 767 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_42 : fastBand 767 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_44 : fastBand 767 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_46 : fastBand 767 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_48 : fastBand 767 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_50 : fastBand 767 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_52 : fastBand 767 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b11_54 : fastBand 767 54 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase11 : fastTail 767 0 = true := (fastStep (pat := 767) (j := 0) b11_0 (fastStep (pat := 767) (j := 2) b11_2 (fastStep (pat := 767) (j := 4) b11_4 (fastStep (pat := 767) (j := 6) b11_6 (fastStep (pat := 767) (j := 8) b11_8 (fastStep (pat := 767) (j := 10) b11_10 (fastStep (pat := 767) (j := 12) b11_12 (fastStep (pat := 767) (j := 14) b11_14 (fastStep (pat := 767) (j := 16) b11_16 (fastStep (pat := 767) (j := 18) b11_18 (fastStep (pat := 767) (j := 20) b11_20 (fastStep (pat := 767) (j := 22) b11_22 (fastStep (pat := 767) (j := 24) b11_24 (fastStep (pat := 767) (j := 26) b11_26 (fastStep (pat := 767) (j := 28) b11_28 (fastStep (pat := 767) (j := 30) b11_30 (fastStep (pat := 767) (j := 32) b11_32 (fastStep (pat := 767) (j := 34) b11_34 (fastStep (pat := 767) (j := 36) b11_36 (fastStep (pat := 767) (j := 38) b11_38 (fastStep (pat := 767) (j := 40) b11_40 (fastStep (pat := 767) (j := 42) b11_42 (fastStep (pat := 767) (j := 44) b11_44 (fastStep (pat := 767) (j := 46) b11_46 (fastStep (pat := 767) (j := 48) b11_48 (fastStep (pat := 767) (j := 50) b11_50 (fastStep (pat := 767) (j := 52) b11_52 (fastStep (pat := 767) (j := 54) b11_54 (by decide +kernel)))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase11 : (rootSlice079 11).all (n33554431f 11) = true := rootAt pos11 (gainOne 767 (by decide +kernel) bandCase11)

theorem pos18 : rootSlice079 18 = [quickRoot 943] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b18_0 : fastBand 943 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_2 : fastBand 943 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_4 : fastBand 943 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_6 : fastBand 943 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_8 : fastBand 943 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_10 : fastBand 943 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_12 : fastBand 943 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_14 : fastBand 943 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_16 : fastBand 943 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_18 : fastBand 943 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_20 : fastBand 943 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_22 : fastBand 943 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_24 : fastBand 943 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_26 : fastBand 943 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_28 : fastBand 943 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b18_30 : fastBand 943 30 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase18 : fastTail 943 0 = true := (fastStep (pat := 943) (j := 0) b18_0 (fastStep (pat := 943) (j := 2) b18_2 (fastStep (pat := 943) (j := 4) b18_4 (fastStep (pat := 943) (j := 6) b18_6 (fastStep (pat := 943) (j := 8) b18_8 (fastStep (pat := 943) (j := 10) b18_10 (fastStep (pat := 943) (j := 12) b18_12 (fastStep (pat := 943) (j := 14) b18_14 (fastStep (pat := 943) (j := 16) b18_16 (fastStep (pat := 943) (j := 18) b18_18 (fastStep (pat := 943) (j := 20) b18_20 (fastStep (pat := 943) (j := 22) b18_22 (fastStep (pat := 943) (j := 24) b18_24 (fastStep (pat := 943) (j := 26) b18_26 (fastStep (pat := 943) (j := 28) b18_28 (fastStep (pat := 943) (j := 30) b18_30 (by decide +kernel)))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase18 : (rootSlice079 18).all (n33554431f 11) = true := rootAt pos18 (gainOne 943 (by decide +kernel) bandCase18)

theorem pos20 : rootSlice079 20 = [quickRoot 955] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b20_0 : fastBand 955 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_2 : fastBand 955 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_4 : fastBand 955 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_6 : fastBand 955 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_8 : fastBand 955 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_10 : fastBand 955 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_12 : fastBand 955 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_14 : fastBand 955 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_16 : fastBand 955 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_18 : fastBand 955 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_20 : fastBand 955 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_22 : fastBand 955 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_24 : fastBand 955 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_26 : fastBand 955 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_28 : fastBand 955 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_30 : fastBand 955 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_32 : fastBand 955 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_34 : fastBand 955 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b20_36 : fastBand 955 36 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase20 : fastTail 955 0 = true := (fastStep (pat := 955) (j := 0) b20_0 (fastStep (pat := 955) (j := 2) b20_2 (fastStep (pat := 955) (j := 4) b20_4 (fastStep (pat := 955) (j := 6) b20_6 (fastStep (pat := 955) (j := 8) b20_8 (fastStep (pat := 955) (j := 10) b20_10 (fastStep (pat := 955) (j := 12) b20_12 (fastStep (pat := 955) (j := 14) b20_14 (fastStep (pat := 955) (j := 16) b20_16 (fastStep (pat := 955) (j := 18) b20_18 (fastStep (pat := 955) (j := 20) b20_20 (fastStep (pat := 955) (j := 22) b20_22 (fastStep (pat := 955) (j := 24) b20_24 (fastStep (pat := 955) (j := 26) b20_26 (fastStep (pat := 955) (j := 28) b20_28 (fastStep (pat := 955) (j := 30) b20_30 (fastStep (pat := 955) (j := 32) b20_32 (fastStep (pat := 955) (j := 34) b20_34 (fastStep (pat := 955) (j := 36) b20_36 (by decide +kernel))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase20 : (rootSlice079 20).all (n33554431f 11) = true := rootAt pos20 (gainOne 955 (by decide +kernel) bandCase20)

theorem pos21 : rootSlice079 21 = [quickRoot 957] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b21_0 : fastBand 957 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_2 : fastBand 957 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_4 : fastBand 957 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_6 : fastBand 957 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_8 : fastBand 957 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_10 : fastBand 957 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_12 : fastBand 957 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_14 : fastBand 957 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_16 : fastBand 957 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_18 : fastBand 957 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_20 : fastBand 957 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b21_22 : fastBand 957 22 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase21 : fastTail 957 0 = true := (fastStep (pat := 957) (j := 0) b21_0 (fastStep (pat := 957) (j := 2) b21_2 (fastStep (pat := 957) (j := 4) b21_4 (fastStep (pat := 957) (j := 6) b21_6 (fastStep (pat := 957) (j := 8) b21_8 (fastStep (pat := 957) (j := 10) b21_10 (fastStep (pat := 957) (j := 12) b21_12 (fastStep (pat := 957) (j := 14) b21_14 (fastStep (pat := 957) (j := 16) b21_16 (fastStep (pat := 957) (j := 18) b21_18 (fastStep (pat := 957) (j := 20) b21_20 (fastStep (pat := 957) (j := 22) b21_22 (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase21 : (rootSlice079 21).all (n33554431f 11) = true := rootAt pos21 (gainOne 957 (by decide +kernel) bandCase21)

theorem pos22 : rootSlice079 22 = [quickRoot 958] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b22_0 : fastBand 958 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_2 : fastBand 958 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_4 : fastBand 958 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_6 : fastBand 958 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_8 : fastBand 958 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_10 : fastBand 958 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_12 : fastBand 958 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_14 : fastBand 958 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_16 : fastBand 958 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_18 : fastBand 958 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_20 : fastBand 958 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_22 : fastBand 958 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_24 : fastBand 958 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b22_26 : fastBand 958 26 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase22 : fastTail 958 0 = true := (fastStep (pat := 958) (j := 0) b22_0 (fastStep (pat := 958) (j := 2) b22_2 (fastStep (pat := 958) (j := 4) b22_4 (fastStep (pat := 958) (j := 6) b22_6 (fastStep (pat := 958) (j := 8) b22_8 (fastStep (pat := 958) (j := 10) b22_10 (fastStep (pat := 958) (j := 12) b22_12 (fastStep (pat := 958) (j := 14) b22_14 (fastStep (pat := 958) (j := 16) b22_16 (fastStep (pat := 958) (j := 18) b22_18 (fastStep (pat := 958) (j := 20) b22_20 (fastStep (pat := 958) (j := 22) b22_22 (fastStep (pat := 958) (j := 24) b22_24 (fastStep (pat := 958) (j := 26) b22_26 (by decide +kernel)))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase22 : (rootSlice079 22).all (n33554431f 11) = true := rootAt pos22 (gainOne 958 (by decide +kernel) bandCase22)

theorem pos29 : rootSlice079 29 = [quickRoot 991] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b29_0 : fastBand 991 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_2 : fastBand 991 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_4 : fastBand 991 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_6 : fastBand 991 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_8 : fastBand 991 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_10 : fastBand 991 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_12 : fastBand 991 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_14 : fastBand 991 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_16 : fastBand 991 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_18 : fastBand 991 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_20 : fastBand 991 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_22 : fastBand 991 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_24 : fastBand 991 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_26 : fastBand 991 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_28 : fastBand 991 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_30 : fastBand 991 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_32 : fastBand 991 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_34 : fastBand 991 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_36 : fastBand 991 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_38 : fastBand 991 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_40 : fastBand 991 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b29_42 : fastBand 991 42 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase29 : fastTail 991 0 = true := (fastStep (pat := 991) (j := 0) b29_0 (fastStep (pat := 991) (j := 2) b29_2 (fastStep (pat := 991) (j := 4) b29_4 (fastStep (pat := 991) (j := 6) b29_6 (fastStep (pat := 991) (j := 8) b29_8 (fastStep (pat := 991) (j := 10) b29_10 (fastStep (pat := 991) (j := 12) b29_12 (fastStep (pat := 991) (j := 14) b29_14 (fastStep (pat := 991) (j := 16) b29_16 (fastStep (pat := 991) (j := 18) b29_18 (fastStep (pat := 991) (j := 20) b29_20 (fastStep (pat := 991) (j := 22) b29_22 (fastStep (pat := 991) (j := 24) b29_24 (fastStep (pat := 991) (j := 26) b29_26 (fastStep (pat := 991) (j := 28) b29_28 (fastStep (pat := 991) (j := 30) b29_30 (fastStep (pat := 991) (j := 32) b29_32 (fastStep (pat := 991) (j := 34) b29_34 (fastStep (pat := 991) (j := 36) b29_36 (fastStep (pat := 991) (j := 38) b29_38 (fastStep (pat := 991) (j := 40) b29_40 (fastStep (pat := 991) (j := 42) b29_42 (by decide +kernel)))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase29 : (rootSlice079 29).all (n33554431f 11) = true := rootAt pos29 (gainOne 991 (by decide +kernel) bandCase29)

theorem pos30 : rootSlice079 30 = [quickRoot 1007] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b30_0 : fastBand 1007 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_2 : fastBand 1007 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_4 : fastBand 1007 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_6 : fastBand 1007 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_8 : fastBand 1007 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_10 : fastBand 1007 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_12 : fastBand 1007 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_14 : fastBand 1007 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_16 : fastBand 1007 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_18 : fastBand 1007 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_20 : fastBand 1007 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_22 : fastBand 1007 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_24 : fastBand 1007 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_26 : fastBand 1007 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_28 : fastBand 1007 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_30 : fastBand 1007 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_32 : fastBand 1007 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_34 : fastBand 1007 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_36 : fastBand 1007 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_38 : fastBand 1007 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_40 : fastBand 1007 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_42 : fastBand 1007 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_44 : fastBand 1007 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_46 : fastBand 1007 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b30_48 : fastBand 1007 48 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase30 : fastTail 1007 0 = true := (fastStep (pat := 1007) (j := 0) b30_0 (fastStep (pat := 1007) (j := 2) b30_2 (fastStep (pat := 1007) (j := 4) b30_4 (fastStep (pat := 1007) (j := 6) b30_6 (fastStep (pat := 1007) (j := 8) b30_8 (fastStep (pat := 1007) (j := 10) b30_10 (fastStep (pat := 1007) (j := 12) b30_12 (fastStep (pat := 1007) (j := 14) b30_14 (fastStep (pat := 1007) (j := 16) b30_16 (fastStep (pat := 1007) (j := 18) b30_18 (fastStep (pat := 1007) (j := 20) b30_20 (fastStep (pat := 1007) (j := 22) b30_22 (fastStep (pat := 1007) (j := 24) b30_24 (fastStep (pat := 1007) (j := 26) b30_26 (fastStep (pat := 1007) (j := 28) b30_28 (fastStep (pat := 1007) (j := 30) b30_30 (fastStep (pat := 1007) (j := 32) b30_32 (fastStep (pat := 1007) (j := 34) b30_34 (fastStep (pat := 1007) (j := 36) b30_36 (fastStep (pat := 1007) (j := 38) b30_38 (fastStep (pat := 1007) (j := 40) b30_40 (fastStep (pat := 1007) (j := 42) b30_42 (fastStep (pat := 1007) (j := 44) b30_44 (fastStep (pat := 1007) (j := 46) b30_46 (fastStep (pat := 1007) (j := 48) b30_48 (by decide +kernel))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase30 : (rootSlice079 30).all (n33554431f 11) = true := rootAt pos30 (gainOne 1007 (by decide +kernel) bandCase30)

theorem pos32 : rootSlice079 32 = [quickRoot 1019] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b32_0 : fastBand 1019 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_2 : fastBand 1019 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_4 : fastBand 1019 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_6 : fastBand 1019 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_8 : fastBand 1019 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_10 : fastBand 1019 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_12 : fastBand 1019 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_14 : fastBand 1019 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_16 : fastBand 1019 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_18 : fastBand 1019 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_20 : fastBand 1019 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_22 : fastBand 1019 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_24 : fastBand 1019 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_26 : fastBand 1019 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_28 : fastBand 1019 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_30 : fastBand 1019 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_32 : fastBand 1019 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_34 : fastBand 1019 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_36 : fastBand 1019 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_38 : fastBand 1019 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_40 : fastBand 1019 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_42 : fastBand 1019 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_44 : fastBand 1019 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_46 : fastBand 1019 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_48 : fastBand 1019 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_50 : fastBand 1019 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_52 : fastBand 1019 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_54 : fastBand 1019 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32_56 : fastBand 1019 56 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase32 : fastTail 1019 0 = true := (fastStep (pat := 1019) (j := 0) b32_0 (fastStep (pat := 1019) (j := 2) b32_2 (fastStep (pat := 1019) (j := 4) b32_4 (fastStep (pat := 1019) (j := 6) b32_6 (fastStep (pat := 1019) (j := 8) b32_8 (fastStep (pat := 1019) (j := 10) b32_10 (fastStep (pat := 1019) (j := 12) b32_12 (fastStep (pat := 1019) (j := 14) b32_14 (fastStep (pat := 1019) (j := 16) b32_16 (fastStep (pat := 1019) (j := 18) b32_18 (fastStep (pat := 1019) (j := 20) b32_20 (fastStep (pat := 1019) (j := 22) b32_22 (fastStep (pat := 1019) (j := 24) b32_24 (fastStep (pat := 1019) (j := 26) b32_26 (fastStep (pat := 1019) (j := 28) b32_28 (fastStep (pat := 1019) (j := 30) b32_30 (fastStep (pat := 1019) (j := 32) b32_32 (fastStep (pat := 1019) (j := 34) b32_34 (fastStep (pat := 1019) (j := 36) b32_36 (fastStep (pat := 1019) (j := 38) b32_38 (fastStep (pat := 1019) (j := 40) b32_40 (fastStep (pat := 1019) (j := 42) b32_42 (fastStep (pat := 1019) (j := 44) b32_44 (fastStep (pat := 1019) (j := 46) b32_46 (fastStep (pat := 1019) (j := 48) b32_48 (fastStep (pat := 1019) (j := 50) b32_50 (fastStep (pat := 1019) (j := 52) b32_52 (fastStep (pat := 1019) (j := 54) b32_54 (fastStep (pat := 1019) (j := 56) b32_56 (by decide +kernel))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase32 : (rootSlice079 32).all (n33554431f 11) = true := rootAt pos32 (gainOne 1019 (by decide +kernel) bandCase32)

theorem pos33 : rootSlice079 33 = [quickRoot 1021] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b33_0 : fastBand 1021 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_2 : fastBand 1021 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_4 : fastBand 1021 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_6 : fastBand 1021 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_8 : fastBand 1021 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_10 : fastBand 1021 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_12 : fastBand 1021 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_14 : fastBand 1021 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_16 : fastBand 1021 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_18 : fastBand 1021 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_20 : fastBand 1021 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_22 : fastBand 1021 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_24 : fastBand 1021 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_26 : fastBand 1021 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_28 : fastBand 1021 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_30 : fastBand 1021 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_32 : fastBand 1021 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_34 : fastBand 1021 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_36 : fastBand 1021 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b33_38 : fastBand 1021 38 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase33 : fastTail 1021 0 = true := (fastStep (pat := 1021) (j := 0) b33_0 (fastStep (pat := 1021) (j := 2) b33_2 (fastStep (pat := 1021) (j := 4) b33_4 (fastStep (pat := 1021) (j := 6) b33_6 (fastStep (pat := 1021) (j := 8) b33_8 (fastStep (pat := 1021) (j := 10) b33_10 (fastStep (pat := 1021) (j := 12) b33_12 (fastStep (pat := 1021) (j := 14) b33_14 (fastStep (pat := 1021) (j := 16) b33_16 (fastStep (pat := 1021) (j := 18) b33_18 (fastStep (pat := 1021) (j := 20) b33_20 (fastStep (pat := 1021) (j := 22) b33_22 (fastStep (pat := 1021) (j := 24) b33_24 (fastStep (pat := 1021) (j := 26) b33_26 (fastStep (pat := 1021) (j := 28) b33_28 (fastStep (pat := 1021) (j := 30) b33_30 (fastStep (pat := 1021) (j := 32) b33_32 (fastStep (pat := 1021) (j := 34) b33_34 (fastStep (pat := 1021) (j := 36) b33_36 (fastStep (pat := 1021) (j := 38) b33_38 (by decide +kernel)))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase33 : (rootSlice079 33).all (n33554431f 11) = true := rootAt pos33 (gainOne 1021 (by decide +kernel) bandCase33)

theorem pos35 : rootSlice079 35 = [quickRoot 1023] := by rw [rootSlice079, allRootPatterns]; rfl
set_option maxHeartbeats 0 in
theorem b35_0 : fastBand 1023 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_2 : fastBand 1023 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_4 : fastBand 1023 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_6 : fastBand 1023 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_8 : fastBand 1023 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_10 : fastBand 1023 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_12 : fastBand 1023 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_14 : fastBand 1023 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_16 : fastBand 1023 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_18 : fastBand 1023 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_20 : fastBand 1023 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_22 : fastBand 1023 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_24 : fastBand 1023 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_26 : fastBand 1023 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_28 : fastBand 1023 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_30 : fastBand 1023 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_32 : fastBand 1023 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_34 : fastBand 1023 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_36 : fastBand 1023 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_38 : fastBand 1023 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_40 : fastBand 1023 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_42 : fastBand 1023 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_44 : fastBand 1023 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_46 : fastBand 1023 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_48 : fastBand 1023 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_50 : fastBand 1023 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_52 : fastBand 1023 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_54 : fastBand 1023 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_56 : fastBand 1023 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_58 : fastBand 1023 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_60 : fastBand 1023 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_62 : fastBand 1023 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_64 : fastBand 1023 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem b35_66 : fastBand 1023 66 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bandCase35 : fastTail 1023 0 = true := (fastStep (pat := 1023) (j := 0) b35_0 (fastStep (pat := 1023) (j := 2) b35_2 (fastStep (pat := 1023) (j := 4) b35_4 (fastStep (pat := 1023) (j := 6) b35_6 (fastStep (pat := 1023) (j := 8) b35_8 (fastStep (pat := 1023) (j := 10) b35_10 (fastStep (pat := 1023) (j := 12) b35_12 (fastStep (pat := 1023) (j := 14) b35_14 (fastStep (pat := 1023) (j := 16) b35_16 (fastStep (pat := 1023) (j := 18) b35_18 (fastStep (pat := 1023) (j := 20) b35_20 (fastStep (pat := 1023) (j := 22) b35_22 (fastStep (pat := 1023) (j := 24) b35_24 (fastStep (pat := 1023) (j := 26) b35_26 (fastStep (pat := 1023) (j := 28) b35_28 (fastStep (pat := 1023) (j := 30) b35_30 (fastStep (pat := 1023) (j := 32) b35_32 (fastStep (pat := 1023) (j := 34) b35_34 (fastStep (pat := 1023) (j := 36) b35_36 (fastStep (pat := 1023) (j := 38) b35_38 (fastStep (pat := 1023) (j := 40) b35_40 (fastStep (pat := 1023) (j := 42) b35_42 (fastStep (pat := 1023) (j := 44) b35_44 (fastStep (pat := 1023) (j := 46) b35_46 (fastStep (pat := 1023) (j := 48) b35_48 (fastStep (pat := 1023) (j := 50) b35_50 (fastStep (pat := 1023) (j := 52) b35_52 (fastStep (pat := 1023) (j := 54) b35_54 (fastStep (pat := 1023) (j := 56) b35_56 (fastStep (pat := 1023) (j := 58) b35_58 (fastStep (pat := 1023) (j := 60) b35_60 (fastStep (pat := 1023) (j := 62) b35_62 (fastStep (pat := 1023) (j := 64) b35_64 (fastStep (pat := 1023) (j := 66) b35_66 (by decide +kernel)))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem rootCase35 : (rootSlice079 35).all (n33554431f 11) = true := rootAt pos35 (gainOne 1023 (by decide +kernel) bandCase35)

set_option maxHeartbeats 0 in
theorem allCanonicalRoots : n33554431r.all selectRoot = true := by
  apply all_first n33554431r selectRoot 1 (by simpa [rootSlice079] using (selectedFrom rootCase0))
  apply all_next n33554431r selectRoot 1 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 2 1 (selectedFrom rootCase2)
  apply all_next n33554431r selectRoot 3 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 4 1 (selectedFrom rootCase4)
  apply all_next n33554431r selectRoot 5 1 (selectedFrom rootCase5)
  apply all_next n33554431r selectRoot 6 1 (selectedFrom rootCase6)
  apply all_next n33554431r selectRoot 7 1 (selectedFrom rootCase7)
  apply all_next n33554431r selectRoot 8 1 (selectedFrom rootCase8)
  apply all_next n33554431r selectRoot 9 1 (selectedFrom rootCase9)
  apply all_next n33554431r selectRoot 10 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 11 1 (selectedFrom rootCase11)
  apply all_next n33554431r selectRoot 12 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 13 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 14 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 15 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 16 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 17 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 18 1 (selectedFrom rootCase18)
  apply all_next n33554431r selectRoot 19 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 20 1 (selectedFrom rootCase20)
  apply all_next n33554431r selectRoot 21 1 (selectedFrom rootCase21)
  apply all_next n33554431r selectRoot 22 1 (selectedFrom rootCase22)
  apply all_next n33554431r selectRoot 23 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 24 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 25 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 26 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 27 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 28 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 29 1 (selectedFrom rootCase29)
  apply all_next n33554431r selectRoot 30 1 (selectedFrom rootCase30)
  apply all_next n33554431r selectRoot 31 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 32 1 (selectedFrom rootCase32)
  apply all_next n33554431r selectRoot 33 1 (selectedFrom rootCase33)
  apply all_next n33554431r selectRoot 34 1 (by decide +kernel)
  apply all_next n33554431r selectRoot 35 1 (selectedFrom rootCase35)
  decide +kernel

theorem fullRefutation : SubRefute CELL_FULL 11 :=
  proveCanonicalMatrix rootCanonical mainChoose n33554431chk (ball_cons excluded83 (ball_cons excluded150 (ball_cons excluded202 (ball_cons excluded118 (ball_cons excluded36 (ball_cons excluded214 (ball_cons excluded225 (ball_cons excluded234 (ball_cons excluded237 (ball_cons excluded240 (ball_cons excluded243 (ball_cons excluded168 (ball_cons excluded176 (ball_cons excluded55 (ball_cons excluded136 (ball_cons excluded190 (ball_cons excluded224 (ball_cons excluded198 (ball_cons excluded233 (ball_cons excluded201 (ball_cons excluded99 (ball_cons excluded108 (ball_cons excluded114 (ball_cons excluded158 (ball_cons excluded207 (ball_cons excluded163 (ball_cons excluded211 (ball_cons excluded44 (ball_cons excluded60 (ball_cons excluded49 (ball_cons excluded64 (ball_cons excluded16 (ball_cons excluded25 (ball_cons excluded31 (ball_cons excluded126 (ball_cons excluded141 (ball_cons excluded131 (ball_cons excluded145 (ball_cons excluded184 (ball_cons excluded219 (ball_cons excluded195 (ball_cons excluded229 (ball_cons excluded84 (ball_cons excluded85 (ball_cons excluded109 (ball_cons excluded86 (ball_cons excluded100 (ball_cons excluded0 (ball_cons excluded169 (ball_cons excluded170 (ball_cons excluded1 (ball_cons excluded26 (ball_cons excluded2 (ball_cons excluded17 (ball_cons excluded185 (ball_cons excluded186 (ball_cons excluded220 (ball_cons excluded244 (ball_cons excluded212 (ball_cons excluded213 (ball_cons excluded238 (ball_cons excluded241 (ball_cons excluded78 (ball_cons excluded79 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) allCanonicalRoots
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (29081037 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact fullRefutation hb


end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0,1]⟩, ⟨.or, [10,2]⟩, ⟨.and, [9,11]⟩, ⟨.and, [0,6]⟩, ⟨.and, [1,5]⟩, ⟨.and, [3,8]⟩, ⟨.and, [4,7]⟩, ⟨.or, [12,13]⟩, ⟨.or, [14,15]⟩, ⟨.or, [16,17]⟩, ⟨.or, [18,19]⟩, ⟨.not, [20]⟩], 21⟩

def good (g : Gate) : Bool :=
  (match g.op with
    | .and | .or | .not => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem arity : FanInTwo witness := by
  have checked : witness.gates.all good = true := by decide +kernel
  intro g hg
  have h := List.all_eq_true.mp checked g hg
  obtain ⟨op, ins⟩ := g
  cases op <;> simp_all [good, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem earlier : NestedCover.ReadsBack 10 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 10 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end Upper

open Upper in
theorem witnessExists : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124079__k12

theorem PEqualNP.Outside.V_meta_124079__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨PEqualNP.Outside.V_meta_124079__k12.witnessExists, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124079__k12.Lower.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
