import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124693__k14_aux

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
def TARGET_FULL : ℕ := 2016188240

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
lemma hGOAL_eq : enc (allCells.map (fun p => (2016188240 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

abbrev allMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
abbrev allRootW := mkInpwA 68719476735 2016188240 [] INP_ALL
abbrev validRoots := allRootW.sublists.filter
  (fun l => reqIn 68719476735 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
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
    ¬livePor (bopM 68719476735) (uopM 68719476735) 2016188240 0 zs (inpA m).toFinset := by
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
  have chk : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp

abbrev ln2015_0 : List (ℕ × ℕ) := []
abbrev ws2015_0 := mkInpwA 57797512565 1879049552 ln2015_0 (inpA 2015)
abbrev pj2015_0 (k : ℕ) (s : St) : Bool := !noptF 57797512565 1879049552 55918463013 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2015_0 : List St := (ws2015_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2015_0 : checkNodeS 57797512565 1879049552 55918463013 0x7fffffffffffffff 0 0 9 ln2015_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2015_0 : rs2015_0.all (pj2015_0 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2015_0 : SubRefuteFrom 57797512565 (inpA 2015) 9 := prove_submatAS nd2015_0 ball_nil chk2015_0
abbrev ln2015_Root : List (ℕ × ℕ) := [(57797512565,10)]
abbrev ws2015_Root := mkInpwA 68719476735 2016188240 ln2015_Root (inpA 2015)
abbrev pj2015_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2015_Root : List St := (ws2015_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2015) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 l)).map (fun l => ⟨0,Nat.sub 35 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2015_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 ln2015_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2015_Root : rs2015_Root.all (pj2015_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2015_Root : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := prove_rootFreeS nd2015_Root (bc ct2015_0 ball_nil) chk2015_Root

abbrev ln2031_0 : List (ℕ × ℕ) := []
abbrev ws2031_0 := mkInpwA 40349206848 1610613056 ln2031_0 (inpA 2031)
abbrev pj2031_0 (k : ℕ) (s : St) : Bool := !noptF 40349206848 1610613056 38738593792 1048575 0 k s.ls s.pz s.ws
abbrev rs2031_0 : List St := (ws2031_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2031_0 : checkNodeS 40349206848 1610613056 38738593792 1048575 0 0 7 ln2031_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2031_0 : rs2031_0.all (pj2031_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2031_0 : SubRefuteFrom 40349206848 (inpA 2031) 7 := prove_submatAS nd2031_0 ball_nil chk2031_0
abbrev ln2031_Root : List (ℕ × ℕ) := [(40349206848,8)]
abbrev ws2031_Root := mkInpwA 68719476735 2016188240 ln2031_Root (inpA 2031)
abbrev pj2031_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2031_Root : List St := (ws2031_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2031) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2031_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln2031_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2031_Root : rs2031_Root.all (pj2031_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2031_Root : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := prove_rootFreeS nd2031_Root (bc ct2031_0 ball_nil) chk2031_Root

abbrev ln2039_0 : List (ℕ × ℕ) := []
abbrev ws2039_0 := mkInpwA 647498112 537395456 ln2039_0 (inpA 2039)
abbrev pj2039_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs2039_0 : List St := (ws2039_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2039_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln2039_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2039_0 : rs2039_0.all (pj2039_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2039_0 : SubRefuteFrom 647498112 (inpA 2039) 7 := prove_submatAS nd2039_0 ball_nil chk2039_0
abbrev ln2039_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws2039_Root := mkInpwA 68719476735 2016188240 ln2039_Root (inpA 2039)
abbrev pj2039_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2039_Root : List St := (ws2039_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2039) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2039_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln2039_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2039_Root : rs2039_Root.all (pj2039_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2039_Root : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := prove_rootFreeS nd2039_Root (bc ct2039_0 ball_nil) chk2039_Root

abbrev ln2043_0 : List (ℕ × ℕ) := []
abbrev ws2043_0 := mkInpwA 889412981 805311824 ln2043_0 (inpA 2043)
abbrev pj2043_0 (k : ℕ) (s : St) : Bool := !noptF 889412981 805311824 84101157 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2043_0 : List St := (ws2043_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2043_0 : checkNodeS 889412981 805311824 84101157 0x7fffffffffffffff 0 0 9 ln2043_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2043_0 : rs2043_0.all (pj2043_0 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2043_0 : SubRefuteFrom 889412981 (inpA 2043) 9 := prove_submatAS nd2043_0 ball_nil chk2043_0
abbrev ln2043_Root : List (ℕ × ℕ) := [(889412981,10)]
abbrev ws2043_Root := mkInpwA 68719476735 2016188240 ln2043_Root (inpA 2043)
abbrev pj2043_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2043_Root : List St := (ws2043_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2043) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 l)).map (fun l => ⟨0,Nat.sub 35 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2043_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 ln2043_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2043_Root : rs2043_Root.all (pj2043_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2043_Root : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := prove_rootFreeS nd2043_Root (bc ct2043_0 ball_nil) chk2043_Root

abbrev ln2045_0 : List (ℕ × ℕ) := []
abbrev ws2045_0 := mkInpwA 647498112 537395456 ln2045_0 (inpA 2045)
abbrev pj2045_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs2045_0 : List St := (ws2045_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2045_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln2045_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2045_0 : rs2045_0.all (pj2045_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2045_0 : SubRefuteFrom 647498112 (inpA 2045) 7 := prove_submatAS nd2045_0 ball_nil chk2045_0
abbrev ln2045_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws2045_Root := mkInpwA 68719476735 2016188240 ln2045_Root (inpA 2045)
abbrev pj2045_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2045_Root : List St := (ws2045_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2045) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2045_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln2045_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2045_Root : rs2045_Root.all (pj2045_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2045_Root : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := prove_rootFreeS nd2045_Root (bc ct2045_0 ball_nil) chk2045_Root

abbrev ln2046_0 : List (ℕ × ℕ) := []
abbrev ws2046_0 := mkInpwA 664537575 537657664 ln2046_0 (inpA 2046)
abbrev pj2046_0 (k : ℕ) (s : St) : Bool := !noptF 664537575 537657664 126879911 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_0 : List St := (ws2046_0.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_0 : checkNodeS 664537575 537657664 126879911 0x7fffffffffffff 0 0 8 ln2046_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_0 : rs2046_0.all (pj2046_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_0 : SubRefuteFrom 664537575 (inpA 2046) 8 := prove_submatAS nd2046_0 ball_nil chk2046_0
abbrev ln2046_1 : List (ℕ × ℕ) := []
abbrev ws2046_1 := mkInpwA 1056444350 942147344 ln2046_1 (inpA 2046)
abbrev pj2046_1 (k : ℕ) (s : St) : Bool := !noptF 1056444350 942147344 114297006 0x7ffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_1 : List St := (ws2046_1.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_1 : checkNodeS 1056444350 942147344 114297006 0x7ffffffffffffffffffffffff 0 0 9 ln2046_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_1 : rs2046_1.all (pj2046_1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_1 : SubRefuteFrom 1056444350 (inpA 2046) 9 := prove_submatAS nd2046_1 ball_nil chk2046_1
abbrev ln2046_2 : List (ℕ × ℕ) := []
abbrev ws2046_2 := mkInpwA 766774125 673448768 ln2046_2 (inpA 2046)
abbrev pj2046_2 (k : ℕ) (s : St) : Bool := !noptF 766774125 673448768 93325357 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_2 : List St := (ws2046_2.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_2 : checkNodeS 766774125 673448768 93325357 0x7fffffffffffffff 0 0 8 ln2046_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_2 : rs2046_2.all (pj2046_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_2 : SubRefuteFrom 766774125 (inpA 2046) 8 := prove_submatAS nd2046_2 ball_nil chk2046_2
abbrev ln2046_3 : List (ℕ × ℕ) := []
abbrev ws2046_3 := mkInpwA 732868651 674009088 ln2046_3 (inpA 2046)
abbrev pj2046_3 (k : ℕ) (s : St) : Bool := !noptF 732868651 674009088 58859563 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_3 : List St := (ws2046_3.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_3 : checkNodeS 732868651 674009088 58859563 0x7fffffffffffffff 0 0 8 ln2046_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_3 : rs2046_3.all (pj2046_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_3 : SubRefuteFrom 732868651 (inpA 2046) 8 := prove_submatAS nd2046_3 ball_nil chk2046_3
abbrev ln2046_4 : List (ℕ × ℕ) := []
abbrev ws2046_4 := mkInpwA 61218229881 1076102736 ln2046_4 (inpA 2046)
abbrev pj2046_4 (k : ℕ) (s : St) : Bool := !noptF 61218229881 1076102736 60142127145 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_4 : List St := (ws2046_4.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_4 : checkNodeS 61218229881 1076102736 60142127145 0x7fffffffffffffff 0 0 8 ln2046_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_4 : rs2046_4.all (pj2046_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_4 : SubRefuteFrom 61218229881 (inpA 2046) 8 := prove_submatAS nd2046_4 ball_nil chk2046_4
abbrev ln2046_5 : List (ℕ × ℕ) := []
abbrev ws2046_5 := mkInpwA 62159818809 2013302800 ln2046_5 (inpA 2046)
abbrev pj2046_5 (k : ℕ) (s : St) : Bool := !noptF 62159818809 2013302800 60146516009 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs2046_5 : List St := (ws2046_5.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_5 : checkNodeS 62159818809 2013302800 60146516009 0x7fffffffffffffff 0 0 8 ln2046_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_5 : rs2046_5.all (pj2046_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_5 : SubRefuteFrom 62159818809 (inpA 2046) 8 := prove_submatAS nd2046_5 ball_nil chk2046_5
abbrev ln2046_Root : List (ℕ × ℕ) := [(664537575,9), (1056444350,10), (766774125,9), (732868651,9), (61218229881,9), (62159818809,9)]
abbrev ws2046_Root := mkInpwA 68719476735 2016188240 ln2046_Root (inpA 2046)
abbrev pj2046_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs2046_Root : List St := (ws2046_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2046) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272356 13 l)).map (fun l => ⟨0,Nat.sub 39268272356 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2046_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272356 13 ln2046_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2046_Root : rs2046_Root.all (pj2046_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2046_Root : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := prove_rootFreeS nd2046_Root (bc ct2046_0 (bc ct2046_1 (bc ct2046_2 (bc ct2046_3 (bc ct2046_4 (bc ct2046_5 ball_nil)))))) chk2046_Root

abbrev ln2047_0 : List (ℕ × ℕ) := []
abbrev ws2047_0 := mkInpwA 664537536 537657664 ln2047_0 (inpA 2047)
abbrev pj2047_0 (k : ℕ) (s : St) : Bool := !noptF 664537536 537657664 126879872 34359738367 0 k s.ls s.pz s.ws
abbrev rs2047_0 : List St := (ws2047_0.sublists.filter (okRoot 34359738367 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2047_0 : checkNodeS 664537536 537657664 126879872 34359738367 0 0 8 ln2047_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2047_0 : rs2047_0.all (pj2047_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2047_0 : SubRefuteFrom 664537536 (inpA 2047) 8 := prove_submatAS nd2047_0 ball_nil chk2047_0
abbrev ln2047_Root : List (ℕ × ℕ) := [(664537536,9)]
abbrev ws2047_Root := mkInpwA 68719476735 2016188240 ln2047_Root (inpA 2047)
abbrev pj2047_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs2047_Root : List St := (ws2047_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 2047) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd2047_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln2047_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk2047_Root : rs2047_Root.all (pj2047_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct2047_Root : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := prove_rootFreeS nd2047_Root (bc ct2047_0 ball_nil) chk2047_Root

abbrev ln3039_0 : List (ℕ × ℕ) := []
abbrev ws3039_0 := mkInpwA 53435436145 1879049296 ln3039_0 (inpA 3039)
abbrev pj3039_0 (k : ℕ) (s : St) : Bool := !noptF 53435436145 1879049296 51556386849 68719476735 0 k s.ls s.pz s.ws
abbrev rs3039_0 : List St := (ws3039_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3039_0 : checkNodeS 53435436145 1879049296 51556386849 68719476735 0 0 8 ln3039_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3039_0 : rs3039_0.all (pj3039_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3039_0 : SubRefuteFrom 53435436145 (inpA 3039) 8 := prove_submatAS nd3039_0 ball_nil chk3039_0
abbrev ln3039_Root : List (ℕ × ℕ) := [(53435436145,9)]
abbrev ws3039_Root := mkInpwA 68719476735 2016188240 ln3039_Root (inpA 3039)
abbrev pj3039_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3039_Root : List St := (ws3039_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3039) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3039_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3039_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3039_Root : rs3039_Root.all (pj3039_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3039_Root : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := prove_rootFreeS nd3039_Root (bc ct3039_0 ball_nil) chk3039_Root

abbrev ln3055_0 : List (ℕ × ℕ) := []
abbrev ws3055_0 := mkInpwA 20724842496 1342963712 ln3055_0 (inpA 3055)
abbrev pj3055_0 (k : ℕ) (s : St) : Bool := !noptF 20724842496 1342963712 19381878784 1048575 0 k s.ls s.pz s.ws
abbrev rs3055_0 : List St := (ws3055_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3055_0 : checkNodeS 20724842496 1342963712 19381878784 1048575 0 0 7 ln3055_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3055_0 : rs3055_0.all (pj3055_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3055_0 : SubRefuteFrom 20724842496 (inpA 3055) 7 := prove_submatAS nd3055_0 ball_nil chk3055_0
abbrev ln3055_Root : List (ℕ × ℕ) := [(20724842496,8)]
abbrev ws3055_Root := mkInpwA 68719476735 2016188240 ln3055_Root (inpA 3055)
abbrev pj3055_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3055_Root : List St := (ws3055_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3055) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3055_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3055_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3055_Root : rs3055_Root.all (pj3055_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3055_Root : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := prove_rootFreeS nd3055_Root (bc ct3055_0 ball_nil) chk3055_Root

abbrev ln3063_0 : List (ℕ × ℕ) := []
abbrev ws3063_0 := mkInpwA 443023386 405274640 ln3063_0 (inpA 3063)
abbrev pj3063_0 (k : ℕ) (s : St) : Bool := !noptF 443023386 405274640 37748746 1048575 0 k s.ls s.pz s.ws
abbrev rs3063_0 : List St := (ws3063_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3063_0 : checkNodeS 443023386 405274640 37748746 1048575 0 0 7 ln3063_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3063_0 : rs3063_0.all (pj3063_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3063_0 : SubRefuteFrom 443023386 (inpA 3063) 7 := prove_submatAS nd3063_0 ball_nil chk3063_0
abbrev ln3063_Root : List (ℕ × ℕ) := [(443023386,8)]
abbrev ws3063_Root := mkInpwA 68719476735 2016188240 ln3063_Root (inpA 3063)
abbrev pj3063_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3063_Root : List St := (ws3063_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3063) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3063_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3063_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3063_Root : rs3063_Root.all (pj3063_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3063_Root : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := prove_rootFreeS nd3063_Root (bc ct3063_0 ball_nil) chk3063_Root

abbrev ln3067_0 : List (ℕ × ℕ) := []
abbrev ws3067_0 := mkInpwA 419532825 402690064 ln3067_0 (inpA 3067)
abbrev pj3067_0 (k : ℕ) (s : St) : Bool := !noptF 419532825 402690064 16842761 1048575 0 k s.ls s.pz s.ws
abbrev rs3067_0 : List St := (ws3067_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3067_0 : checkNodeS 419532825 402690064 16842761 1048575 0 0 7 ln3067_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3067_0 : rs3067_0.all (pj3067_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3067_0 : SubRefuteFrom 419532825 (inpA 3067) 7 := prove_submatAS nd3067_0 ball_nil chk3067_0
abbrev ln3067_Root : List (ℕ × ℕ) := [(419532825,8)]
abbrev ws3067_Root := mkInpwA 68719476735 2016188240 ln3067_Root (inpA 3067)
abbrev pj3067_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3067_Root : List St := (ws3067_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3067) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3067_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3067_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3067_Root : rs3067_Root.all (pj3067_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3067_Root : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := prove_rootFreeS nd3067_Root (bc ct3067_0 ball_nil) chk3067_Root

abbrev ln3069_0 : List (ℕ × ℕ) := []
abbrev ws3069_0 := mkInpwA 869010624 806093888 ln3069_0 (inpA 3069)
abbrev pj3069_0 (k : ℕ) (s : St) : Bool := !noptF 869010624 806093888 62916736 68719476735 0 k s.ls s.pz s.ws
abbrev rs3069_0 : List St := (ws3069_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3069_0 : checkNodeS 869010624 806093888 62916736 68719476735 0 0 8 ln3069_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3069_0 : rs3069_0.all (pj3069_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3069_0 : SubRefuteFrom 869010624 (inpA 3069) 8 := prove_submatAS nd3069_0 ball_nil chk3069_0
abbrev ln3069_Root : List (ℕ × ℕ) := [(869010624,9)]
abbrev ws3069_Root := mkInpwA 68719476735 2016188240 ln3069_Root (inpA 3069)
abbrev pj3069_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3069_Root : List St := (ws3069_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3069) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3069_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3069_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3069_Root : rs3069_Root.all (pj3069_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3069_Root : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := prove_rootFreeS nd3069_Root (bc ct3069_0 ball_nil) chk3069_Root

abbrev ln3070_0 : List (ℕ × ℕ) := []
abbrev ws3070_0 := mkInpwA 6922266 2654224 ln3070_0 (inpA 3070)
abbrev pj3070_0 (k : ℕ) (s : St) : Bool := !noptF 6922266 2654224 4268042 1048575 0 k s.ls s.pz s.ws
abbrev rs3070_0 : List St := (ws3070_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3070_0 : checkNodeS 6922266 2654224 4268042 1048575 0 0 7 ln3070_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3070_0 : rs3070_0.all (pj3070_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3070_0 : SubRefuteFrom 6922266 (inpA 3070) 7 := prove_submatAS nd3070_0 ball_nil chk3070_0
abbrev ln3070_Root : List (ℕ × ℕ) := [(6922266,8)]
abbrev ws3070_Root := mkInpwA 68719476735 2016188240 ln3070_Root (inpA 3070)
abbrev pj3070_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3070_Root : List St := (ws3070_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3070) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3070_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3070_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3070_Root : rs3070_Root.all (pj3070_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3070_Root : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := prove_rootFreeS nd3070_Root (bc ct3070_0 ball_nil) chk3070_Root

abbrev ln3071_0 : List (ℕ × ℕ) := []
abbrev ws3071_0 := mkInpwA 323825664 269225984 ln3071_0 (inpA 3071)
abbrev pj3071_0 (k : ℕ) (s : St) : Bool := !noptF 323825664 269225984 54599680 1048575 0 k s.ls s.pz s.ws
abbrev rs3071_0 : List St := (ws3071_0.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_0 : checkNodeS 323825664 269225984 54599680 1048575 0 0 6 ln3071_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_0 : rs3071_0.all (pj3071_0 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_0 : SubRefuteFrom 323825664 (inpA 3071) 6 := prove_submatAS nd3071_0 ball_nil chk3071_0
abbrev ln3071_1 : List (ℕ × ℕ) := []
abbrev ws3071_1 := mkInpwA 425984025 405012496 ln3071_1 (inpA 3071)
abbrev pj3071_1 (k : ℕ) (s : St) : Bool := !noptF 425984025 405012496 20971529 1048575 0 k s.ls s.pz s.ws
abbrev rs3071_1 : List St := (ws3071_1.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_1 : checkNodeS 425984025 405012496 20971529 1048575 0 0 6 ln3071_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_1 : rs3071_1.all (pj3071_1 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_1 : SubRefuteFrom 425984025 (inpA 3071) 6 := prove_submatAS nd3071_1 ball_nil chk3071_1
abbrev ln3071_2 : List (ℕ × ℕ) := []
abbrev ws3071_2 := mkInpwA 20406075411 1074528272 ln3071_2 (inpA 3071)
abbrev pj3071_2 (k : ℕ) (s : St) : Bool := !noptF 20406075411 1074528272 19331547139 1048575 0 k s.ls s.pz s.ws
abbrev rs3071_2 : List St := (ws3071_2.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_2 : checkNodeS 20406075411 1074528272 19331547139 1048575 0 0 6 ln3071_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_2 : rs3071_2.all (pj3071_2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_2 : SubRefuteFrom 20406075411 (inpA 3071) 6 := prove_submatAS nd3071_2 ball_nil chk3071_2
abbrev ln3071_3 : List (ℕ × ℕ) := []
abbrev ws3071_3 := mkInpwA 6922266 2654224 ln3071_3 (inpA 3071)
abbrev pj3071_3 (k : ℕ) (s : St) : Bool := !noptF 6922266 2654224 4268042 1048575 0 k s.ls s.pz s.ws
abbrev rs3071_3 : List St := (ws3071_3.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_3 : checkNodeS 6922266 2654224 4268042 1048575 0 0 6 ln3071_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_3 : rs3071_3.all (pj3071_3 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_3 : SubRefuteFrom 6922266 (inpA 3071) 6 := prove_submatAS nd3071_3 ball_nil chk3071_3
abbrev ln3071_4 : List (ℕ × ℕ) := []
abbrev ws3071_4 := mkInpwA 26843648025 1073778704 ln3071_4 (inpA 3071)
abbrev pj3071_4 (k : ℕ) (s : St) : Bool := !noptF 26843648025 1073778704 25769869321 1048575 0 k s.ls s.pz s.ws
abbrev rs3071_4 : List St := (ws3071_4.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_4 : checkNodeS 26843648025 1073778704 25769869321 1048575 0 0 6 ln3071_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_4 : rs3071_4.all (pj3071_4 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_4 : SubRefuteFrom 26843648025 (inpA 3071) 6 := prove_submatAS nd3071_4 ball_nil chk3071_4
abbrev ln3071_Root : List (ℕ × ℕ) := [(323825664,7), (425984025,7), (20406075411,7), (6922266,7), (26843648025,7)]
abbrev ws3071_Root := mkInpwA 68719476735 2016188240 ln3071_Root (inpA 3071)
abbrev pj3071_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs3071_Root : List St := (ws3071_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3071) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647653798 13 l)).map (fun l => ⟨0,Nat.sub 647653798 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3071_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647653798 13 ln3071_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3071_Root : rs3071_Root.all (pj3071_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3071_Root : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := prove_rootFreeS nd3071_Root (bc ct3071_0 (bc ct3071_1 (bc ct3071_2 (bc ct3071_3 (bc ct3071_4 ball_nil))))) chk3071_Root

abbrev ln3551_0 : List (ℕ × ℕ) := []
abbrev ws3551_0 := mkInpwA 27269529625 1478754320 ln3551_0 (inpA 3551)
abbrev pj3551_0 (k : ℕ) (s : St) : Bool := !noptF 27269529625 1478754320 25790775305 68719476735 0 k s.ls s.pz s.ws
abbrev rs3551_0 : List St := (ws3551_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3551_0 : checkNodeS 27269529625 1478754320 25790775305 68719476735 0 0 8 ln3551_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3551_0 : rs3551_0.all (pj3551_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3551_0 : SubRefuteFrom 27269529625 (inpA 3551) 8 := prove_submatAS nd3551_0 ball_nil chk3551_0
abbrev ln3551_Root : List (ℕ × ℕ) := [(27269529625,9)]
abbrev ws3551_Root := mkInpwA 68719476735 2016188240 ln3551_Root (inpA 3551)
abbrev pj3551_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3551_Root : List St := (ws3551_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3551) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3551_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3551_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3551_Root : rs3551_Root.all (pj3551_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3551_Root : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := prove_rootFreeS nd3551_Root (bc ct3551_0 ball_nil) chk3551_Root

abbrev ln3567_0 : List (ℕ × ℕ) := []
abbrev ws3567_0 := mkInpwA 783813504 673710848 ln3567_0 (inpA 3567)
abbrev pj3567_0 (k : ℕ) (s : St) : Bool := !noptF 783813504 673710848 110102656 68719476735 0 k s.ls s.pz s.ws
abbrev rs3567_0 : List St := (ws3567_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3567_0 : checkNodeS 783813504 673710848 110102656 68719476735 0 0 8 ln3567_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3567_0 : rs3567_0.all (pj3567_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3567_0 : SubRefuteFrom 783813504 (inpA 3567) 8 := prove_submatAS nd3567_0 ball_nil chk3567_0
abbrev ln3567_Root : List (ℕ × ℕ) := [(783813504,9)]
abbrev ws3567_Root := mkInpwA 68719476735 2016188240 ln3567_Root (inpA 3567)
abbrev pj3567_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3567_Root : List St := (ws3567_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3567) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3567_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3567_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3567_Root : rs3567_Root.all (pj3567_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3567_Root : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := prove_rootFreeS nd3567_Root (bc ct3567_0 ball_nil) chk3567_Root

abbrev ln3575_0 : List (ℕ × ℕ) := []
abbrev ws3575_0 := mkInpwA 988286592 942147072 ln3575_0 (inpA 3575)
abbrev pj3575_0 (k : ℕ) (s : St) : Bool := !noptF 988286592 942147072 46139520 34359738367 0 k s.ls s.pz s.ws
abbrev rs3575_0 : List St := (ws3575_0.sublists.filter (okRoot 34359738367 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3575_0 : checkNodeS 988286592 942147072 46139520 34359738367 0 0 8 ln3575_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3575_0 : rs3575_0.all (pj3575_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3575_0 : SubRefuteFrom 988286592 (inpA 3575) 8 := prove_submatAS nd3575_0 ball_nil chk3575_0
abbrev ln3575_Root : List (ℕ × ℕ) := [(988286592,9)]
abbrev ws3575_Root := mkInpwA 68719476735 2016188240 ln3575_Root (inpA 3575)
abbrev pj3575_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3575_Root : List St := (ws3575_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3575) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3575_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3575_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3575_Root : rs3575_Root.all (pj3575_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3575_Root : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := prove_rootFreeS nd3575_Root (bc ct3575_0 ball_nil) chk3575_Root

abbrev ln3579_0 : List (ℕ × ℕ) := []
abbrev ws3579_0 := mkInpwA 956534841 939560976 ln3579_0 (inpA 3579)
abbrev pj3579_0 (k : ℕ) (s : St) : Bool := !noptF 956534841 939560976 16973865 68719476735 0 k s.ls s.pz s.ws
abbrev rs3579_0 : List St := (ws3579_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3579_0 : checkNodeS 956534841 939560976 16973865 68719476735 0 0 8 ln3579_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3579_0 : rs3579_0.all (pj3579_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3579_0 : SubRefuteFrom 956534841 (inpA 3579) 8 := prove_submatAS nd3579_0 ball_nil chk3579_0
abbrev ln3579_Root : List (ℕ × ℕ) := [(956534841,9)]
abbrev ws3579_Root := mkInpwA 68719476735 2016188240 ln3579_Root (inpA 3579)
abbrev pj3579_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3579_Root : List St := (ws3579_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3579) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3579_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3579_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3579_Root : rs3579_Root.all (pj3579_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3579_Root : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := prove_rootFreeS nd3579_Root (bc ct3579_0 ball_nil) chk3579_Root

abbrev ln3581_0 : List (ℕ × ℕ) := []
abbrev ws3581_0 := mkInpwA 783813504 673710848 ln3581_0 (inpA 3581)
abbrev pj3581_0 (k : ℕ) (s : St) : Bool := !noptF 783813504 673710848 110102656 68719476735 0 k s.ls s.pz s.ws
abbrev rs3581_0 : List St := (ws3581_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3581_0 : checkNodeS 783813504 673710848 110102656 68719476735 0 0 8 ln3581_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3581_0 : rs3581_0.all (pj3581_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3581_0 : SubRefuteFrom 783813504 (inpA 3581) 8 := prove_submatAS nd3581_0 ball_nil chk3581_0
abbrev ln3581_Root : List (ℕ × ℕ) := [(783813504,9)]
abbrev ws3581_Root := mkInpwA 68719476735 2016188240 ln3581_Root (inpA 3581)
abbrev pj3581_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3581_Root : List St := (ws3581_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3581) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3581_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3581_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3581_Root : rs3581_Root.all (pj3581_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3581_Root : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := prove_rootFreeS nd3581_Root (bc ct3581_0 ball_nil) chk3581_Root

abbrev ln3582_0 : List (ℕ × ℕ) := []
abbrev ws3582_0 := mkInpwA 443129882 405307408 ln3582_0 (inpA 3582)
abbrev pj3582_0 (k : ℕ) (s : St) : Bool := !noptF 443129882 405307408 37822474 68719476735 0 k s.ls s.pz s.ws
abbrev rs3582_0 : List St := (ws3582_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3582_0 : checkNodeS 443129882 405307408 37822474 68719476735 0 0 8 ln3582_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3582_0 : rs3582_0.all (pj3582_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3582_0 : SubRefuteFrom 443129882 (inpA 3582) 8 := prove_submatAS nd3582_0 ball_nil chk3582_0
abbrev ln3582_Root : List (ℕ × ℕ) := [(443129882,9)]
abbrev ws3582_Root := mkInpwA 68719476735 2016188240 ln3582_Root (inpA 3582)
abbrev pj3582_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3582_Root : List St := (ws3582_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3582) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3582_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3582_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3582_Root : rs3582_Root.all (pj3582_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3582_Root : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := prove_rootFreeS nd3582_Root (bc ct3582_0 ball_nil) chk3582_Root

abbrev ln3583_0 : List (ℕ × ℕ) := []
abbrev ws3583_0 := mkInpwA 1006882620 939558672 ln3583_0 (inpA 3583)
abbrev pj3583_0 (k : ℕ) (s : St) : Bool := !noptF 1006882620 939558672 67323948 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_0 : List St := (ws3583_0.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_0 : checkNodeS 1006882620 939558672 67323948 0xffffffffffffffff 0 0 8 ln3583_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_0 : rs3583_0.all (pj3583_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_0 : SubRefuteFrom 1006882620 (inpA 3583) 8 := prove_submatAS nd3583_0 ball_nil chk3583_0
abbrev ln3583_1 : List (ℕ × ℕ) := []
abbrev ws3583_1 := mkInpwA 28998108891 1076627024 ln3583_1 (inpA 3583)
abbrev pj3583_1 (k : ℕ) (s : St) : Bool := !noptF 28998108891 1076627024 27921481867 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_1 : List St := (ws3583_1.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_1 : checkNodeS 28998108891 1076627024 27921481867 0xffffffffffffffff 0 0 8 ln3583_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_1 : rs3583_1.all (pj3583_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_1 : SubRefuteFrom 28998108891 (inpA 3583) 8 := prove_submatAS nd3583_1 ball_nil chk3583_1
abbrev ln3583_2 : List (ℕ × ℕ) := []
abbrev ws3583_2 := mkInpwA 528347136 405573632 ln3583_2 (inpA 3583)
abbrev pj3583_2 (k : ℕ) (s : St) : Bool := !noptF 528347136 405573632 122773504 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_2 : List St := (ws3583_2.sublists.filter (okRoot 0xffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_2 : checkNodeS 528347136 405573632 122773504 0xffffffffffffff 0 0 8 ln3583_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_2 : rs3583_2.all (pj3583_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_2 : SubRefuteFrom 528347136 (inpA 3583) 8 := prove_submatAS nd3583_2 ball_nil chk3583_2
abbrev ln3583_3 : List (ℕ × ℕ) := []
abbrev ws3583_3 := mkInpwA 49085156160 1747190592 ln3583_3 (inpA 3583)
abbrev pj3583_3 (k : ℕ) (s : St) : Bool := !noptF 49085156160 1747190592 47337965568 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_3 : List St := (ws3583_3.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_3 : checkNodeS 49085156160 1747190592 47337965568 0xffffffffffffffff 0 0 8 ln3583_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_3 : rs3583_3.all (pj3583_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_3 : SubRefuteFrom 49085156160 (inpA 3583) 8 := prove_submatAS nd3583_3 ball_nil chk3583_3
abbrev ln3583_4 : List (ℕ × ℕ) := []
abbrev ws3583_4 := mkInpwA 988520506 942178320 ln3583_4 (inpA 3583)
abbrev pj3583_4 (k : ℕ) (s : St) : Bool := !noptF 988520506 942178320 46342186 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_4 : List St := (ws3583_4.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_4 : checkNodeS 988520506 942178320 46342186 0x7fffffffffffffff 0 0 8 ln3583_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_4 : rs3583_4.all (pj3583_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_4 : SubRefuteFrom 988520506 (inpA 3583) 8 := prove_submatAS nd3583_4 ball_nil chk3583_4
abbrev ln3583_5 : List (ℕ × ℕ) := []
abbrev ws3583_5 := mkInpwA 46903767040 1747750912 ln3583_5 (inpA 3583)
abbrev pj3583_5 (k : ℕ) (s : St) : Bool := !noptF 46903767040 1747750912 45156016128 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3583_5 : List St := (ws3583_5.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_5 : checkNodeS 46903767040 1747750912 45156016128 0xffffffffffffffff 0 0 8 ln3583_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_5 : rs3583_5.all (pj3583_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_5 : SubRefuteFrom 46903767040 (inpA 3583) 8 := prove_submatAS nd3583_5 ball_nil chk3583_5
abbrev ln3583_6 : List (ℕ × ℕ) := []
abbrev ws3583_6 := mkInpwA 783813504 673710848 ln3583_6 (inpA 3583)
abbrev pj3583_6 (k : ℕ) (s : St) : Bool := !noptF 783813504 673710848 110102656 68719476735 0 k s.ls s.pz s.ws
abbrev rs3583_6 : List St := (ws3583_6.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_6 : checkNodeS 783813504 673710848 110102656 68719476735 0 0 7 ln3583_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_6 : rs3583_6.all (pj3583_6 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_6 : SubRefuteFrom 783813504 (inpA 3583) 7 := prove_submatAS nd3583_6 ball_nil chk3583_6
abbrev ln3583_Root : List (ℕ × ℕ) := [(1006882620,9), (28998108891,9), (528347136,9), (49085156160,9), (988520506,9), (46903767040,9), (783813504,8)]
abbrev ws3583_Root := mkInpwA 68719476735 2016188240 ln3583_Root (inpA 3583)
abbrev pj3583_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs3583_Root : List St := (ws3583_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3583) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2581888911652 13 l)).map (fun l => ⟨0,Nat.sub 2581888911652 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3583_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2581888911652 13 ln3583_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3583_Root : rs3583_Root.all (pj3583_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3583_Root : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := prove_rootFreeS nd3583_Root (bc ct3583_0 (bc ct3583_1 (bc ct3583_2 (bc ct3583_3 (bc ct3583_4 (bc ct3583_5 (bc ct3583_6 ball_nil))))))) chk3583_Root

abbrev ln3807_0 : List (ℕ × ℕ) := []
abbrev ws3807_0 := mkInpwA 16361718720 1210843968 ln3807_0 (inpA 3807)
abbrev pj3807_0 (k : ℕ) (s : St) : Bool := !noptF 16361718720 1210843968 15150874752 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3807_0 : List St := (ws3807_0.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3807_0 : checkNodeS 16361718720 1210843968 15150874752 0xffffffffffffffff 0 0 8 ln3807_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3807_0 : rs3807_0.all (pj3807_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3807_0 : SubRefuteFrom 16361718720 (inpA 3807) 8 := prove_submatAS nd3807_0 ball_nil chk3807_0
abbrev ln3807_1 : List (ℕ × ℕ) := []
abbrev ws3807_1 := mkInpwA 50175937408 673710848 ln3807_1 (inpA 3807)
abbrev pj3807_1 (k : ℕ) (s : St) : Bool := !noptF 50175937408 673710848 49502226560 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3807_1 : List St := (ws3807_1.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3807_1 : checkNodeS 50175937408 673710848 49502226560 0xfffffffffffffff 0 0 8 ln3807_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3807_1 : rs3807_1.all (pj3807_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3807_1 : SubRefuteFrom 50175937408 (inpA 3807) 8 := prove_submatAS nd3807_1 ball_nil chk3807_1
abbrev ln3807_2 : List (ℕ × ℕ) := []
abbrev ws3807_2 := mkInpwA 49085156160 1747190592 ln3807_2 (inpA 3807)
abbrev pj3807_2 (k : ℕ) (s : St) : Bool := !noptF 49085156160 1747190592 47337965568 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3807_2 : List St := (ws3807_2.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3807_2 : checkNodeS 49085156160 1747190592 47337965568 0xffffffffffffffff 0 0 8 ln3807_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3807_2 : rs3807_2.all (pj3807_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3807_2 : SubRefuteFrom 49085156160 (inpA 3807) 8 := prove_submatAS nd3807_2 ball_nil chk3807_2
abbrev ln3807_3 : List (ℕ × ℕ) := [(16361718720,9), (50175937408,9), (49085156160,9)]
abbrev ws3807_3 := mkInpwA 51266718656 1747714880 ln3807_3 (inpA 3807)
abbrev pj3807_3 (k : ℕ) (s : St) : Bool := !noptF 51266718656 1747714880 49519003776 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev rs3807_3 : List St := (ws3807_3.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 133152 137313 10)).map (fun l => ⟨0,Nat.sub 137313 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3807_3 : checkNodeS 51266718656 1747714880 49519003776 0x7ffffffffffffffffffffffff 133152 137313 10 ln3807_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3807_3 : rs3807_3.all (pj3807_3 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3807_3 : SubRefuteFrom 51266718656 (inpA 3807) 10 := prove_submatAS nd3807_3 (bc ct3807_0 (bc ct3807_1 (bc ct3807_2 ball_nil))) chk3807_3
abbrev ln3807_Root : List (ℕ × ℕ) := [(51266718656,11)]
abbrev ws3807_Root := mkInpwA 68719476735 2016188240 ln3807_Root (inpA 3807)
abbrev pj3807_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3807_Root : List St := (ws3807_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3807) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 l)).map (fun l => ⟨0,Nat.sub 34 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3807_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 ln3807_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3807_Root : rs3807_Root.all (pj3807_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3807_Root : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := prove_rootFreeS nd3807_Root (bc ct3807_3 ball_nil) chk3807_Root

abbrev ln3823_0 : List (ℕ × ℕ) := []
abbrev ws3823_0 := mkInpwA 647498112 537395456 ln3823_0 (inpA 3823)
abbrev pj3823_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs3823_0 : List St := (ws3823_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3823_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln3823_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3823_0 : rs3823_0.all (pj3823_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3823_0 : SubRefuteFrom 647498112 (inpA 3823) 7 := prove_submatAS nd3823_0 ball_nil chk3823_0
abbrev ln3823_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws3823_Root := mkInpwA 68719476735 2016188240 ln3823_Root (inpA 3823)
abbrev pj3823_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3823_Root : List St := (ws3823_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3823) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3823_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3823_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3823_Root : rs3823_Root.all (pj3823_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3823_Root : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := prove_rootFreeS nd3823_Root (bc ct3823_0 ball_nil) chk3823_Root

abbrev ln3831_0 : List (ℕ × ℕ) := []
abbrev ws3831_0 := mkInpwA 647498112 537395456 ln3831_0 (inpA 3831)
abbrev pj3831_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs3831_0 : List St := (ws3831_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3831_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln3831_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3831_0 : rs3831_0.all (pj3831_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3831_0 : SubRefuteFrom 647498112 (inpA 3831) 7 := prove_submatAS nd3831_0 ball_nil chk3831_0
abbrev ln3831_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws3831_Root := mkInpwA 68719476735 2016188240 ln3831_Root (inpA 3831)
abbrev pj3831_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3831_Root : List St := (ws3831_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3831) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3831_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3831_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3831_Root : rs3831_Root.all (pj3831_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3831_Root : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := prove_rootFreeS nd3831_Root (bc ct3831_0 ball_nil) chk3831_Root

abbrev ln3835_0 : List (ℕ × ℕ) := []
abbrev ws3835_0 := mkInpwA 755161965 671126336 ln3835_0 (inpA 3835)
abbrev pj3835_0 (k : ℕ) (s : St) : Bool := !noptF 755161965 671126336 84035629 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3835_0 : List St := (ws3835_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_0 : checkNodeS 755161965 671126336 84035629 0x7fffffffffffffff 0 0 8 ln3835_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_0 : rs3835_0.all (pj3835_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_0 : SubRefuteFrom 755161965 (inpA 3835) 8 := prove_submatAS nd3835_0 ball_nil chk3835_0
abbrev ln3835_1 : List (ℕ × ℕ) := []
abbrev ws3835_1 := mkInpwA 486658077 402690064 ln3835_1 (inpA 3835)
abbrev pj3835_1 (k : ℕ) (s : St) : Bool := !noptF 486658077 402690064 83968013 34359738367 0 k s.ls s.pz s.ws
abbrev rs3835_1 : List St := (ws3835_1.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_1 : checkNodeS 486658077 402690064 83968013 34359738367 0 0 7 ln3835_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_1 : rs3835_1.all (pj3835_1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_1 : SubRefuteFrom 486658077 (inpA 3835) 7 := prove_submatAS nd3835_1 ball_nil chk3835_1
abbrev ln3835_2 : List (ℕ × ℕ) := []
abbrev ws3835_2 := mkInpwA 889412981 805311824 ln3835_2 (inpA 3835)
abbrev pj3835_2 (k : ℕ) (s : St) : Bool := !noptF 889412981 805311824 84101157 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3835_2 : List St := (ws3835_2.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_2 : checkNodeS 889412981 805311824 84101157 0x7fffffffffffffff 0 0 8 ln3835_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_2 : rs3835_2.all (pj3835_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_2 : SubRefuteFrom 889412981 (inpA 3835) 8 := prove_submatAS nd3835_2 ball_nil chk3835_2
abbrev ln3835_3 : List (ℕ × ℕ) := []
abbrev ws3835_3 := mkInpwA 1006882620 939558672 ln3835_3 (inpA 3835)
abbrev pj3835_3 (k : ℕ) (s : St) : Bool := !noptF 1006882620 939558672 67323948 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3835_3 : List St := (ws3835_3.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_3 : checkNodeS 1006882620 939558672 67323948 0xffffffffffffffff 0 0 8 ln3835_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_3 : rs3835_3.all (pj3835_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_3 : SubRefuteFrom 1006882620 (inpA 3835) 8 := prove_submatAS nd3835_3 ball_nil chk3835_3
abbrev ln3835_4 : List (ℕ × ℕ) := [(755161965,9), (486658077,8), (889412981,9), (1006882620,9)]
abbrev ws3835_4 := mkInpwA 1023663997 939562832 ln3835_4 (inpA 3835)
abbrev pj3835_4 (k : ℕ) (s : St) : Bool := !noptF 1023663997 939562832 84101165 0xfffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs3835_4 : List St := (ws3835_4.sublists.filter (okRoot 0xfffffffffffffffffffffffff 8521760 8788129 10)).map (fun l => ⟨0,Nat.sub 8788129 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_4 : checkNodeS 1023663997 939562832 84101165 0xfffffffffffffffffffffffff 8521760 8788129 10 ln3835_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_4 : rs3835_4.all (pj3835_4 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_4 : SubRefuteFrom 1023663997 (inpA 3835) 10 := prove_submatAS nd3835_4 (bc ct3835_0 (bc ct3835_1 (bc ct3835_2 (bc ct3835_3 ball_nil)))) chk3835_4
abbrev ln3835_Root : List (ℕ × ℕ) := [(1023663997,11)]
abbrev ws3835_Root := mkInpwA 68719476735 2016188240 ln3835_Root (inpA 3835)
abbrev pj3835_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3835_Root : List St := (ws3835_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3835) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 l)).map (fun l => ⟨0,Nat.sub 34 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3835_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 ln3835_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3835_Root : rs3835_Root.all (pj3835_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3835_Root : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := prove_rootFreeS nd3835_Root (bc ct3835_4 ball_nil) chk3835_Root

abbrev ln3837_0 : List (ℕ × ℕ) := []
abbrev ws3837_0 := mkInpwA 469878556 402687760 ln3837_0 (inpA 3837)
abbrev pj3837_0 (k : ℕ) (s : St) : Bool := !noptF 469878556 402687760 67190796 34359738367 0 k s.ls s.pz s.ws
abbrev rs3837_0 : List St := (ws3837_0.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_0 : checkNodeS 469878556 402687760 67190796 34359738367 0 0 7 ln3837_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_0 : rs3837_0.all (pj3837_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_0 : SubRefuteFrom 469878556 (inpA 3837) 7 := prove_submatAS nd3837_0 ball_nil chk3837_0
abbrev ln3837_1 : List (ℕ × ℕ) := []
abbrev ws3837_1 := mkInpwA 66521915200 2013304640 ln3837_1 (inpA 3837)
abbrev pj3837_1 (k : ℕ) (s : St) : Bool := !noptF 66521915200 2013304640 64508610560 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3837_1 : List St := (ws3837_1.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_1 : checkNodeS 66521915200 2013304640 64508610560 0xfffffffffffffffffffffffff 0 0 9 ln3837_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_1 : rs3837_1.all (pj3837_1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_1 : SubRefuteFrom 66521915200 (inpA 3837) 9 := prove_submatAS nd3837_1 ball_nil chk3837_1
abbrev ln3837_2 : List (ℕ × ℕ) := []
abbrev ws3837_2 := mkInpwA 15036113792 2654976 ln3837_2 (inpA 3837)
abbrev pj3837_2 (k : ℕ) (s : St) : Bool := !noptF 15036113792 2654976 15033458816 34359738367 0 k s.ls s.pz s.ws
abbrev rs3837_2 : List St := (ws3837_2.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_2 : checkNodeS 15036113792 2654976 15033458816 34359738367 0 0 7 ln3837_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_2 : rs3837_2.all (pj3837_2 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_2 : SubRefuteFrom 15036113792 (inpA 3837) 7 := prove_submatAS nd3837_2 ball_nil chk3837_2
abbrev ln3837_3 : List (ℕ × ℕ) := []
abbrev ws3837_3 := mkInpwA 749734700 673186560 ln3837_3 (inpA 3837)
abbrev pj3837_3 (k : ℕ) (s : St) : Bool := !noptF 749734700 673186560 76548140 34359738367 0 k s.ls s.pz s.ws
abbrev rs3837_3 : List St := (ws3837_3.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_3 : checkNodeS 749734700 673186560 76548140 34359738367 0 0 7 ln3837_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_3 : rs3837_3.all (pj3837_3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_3 : SubRefuteFrom 749734700 (inpA 3837) 7 := prove_submatAS nd3837_3 ball_nil chk3837_3
abbrev ln3837_4 : List (ℕ × ℕ) := []
abbrev ws3837_4 := mkInpwA 25087968704 1342965056 ln3837_4 (inpA 3837)
abbrev pj3837_4 (k : ℕ) (s : St) : Bool := !noptF 25087968704 1342965056 23745003648 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3837_4 : List St := (ws3837_4.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_4 : checkNodeS 25087968704 1342965056 23745003648 0x7fffffffffffffff 0 0 8 ln3837_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_4 : rs3837_4.all (pj3837_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_4 : SubRefuteFrom 25087968704 (inpA 3837) 8 := prove_submatAS nd3837_4 ball_nil chk3837_4
abbrev ln3837_Root : List (ℕ × ℕ) := [(469878556,8), (66521915200,10), (15036113792,8), (749734700,8), (25087968704,9)]
abbrev ws3837_Root := mkInpwA 68719476735 2016188240 ln3837_Root (inpA 3837)
abbrev pj3837_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs3837_Root : List St := (ws3837_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3837) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613832933 13 l)).map (fun l => ⟨0,Nat.sub 613832933 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3837_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613832933 13 ln3837_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3837_Root : rs3837_Root.all (pj3837_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3837_Root : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := prove_rootFreeS nd3837_Root (bc ct3837_0 (bc ct3837_1 (bc ct3837_2 (bc ct3837_3 (bc ct3837_4 ball_nil))))) chk3837_Root

abbrev ln3838_0 : List (ℕ × ℕ) := []
abbrev ws3838_0 := mkInpwA 7989150 2656016 ln3838_0 (inpA 3838)
abbrev pj3838_0 (k : ℕ) (s : St) : Bool := !noptF 7989150 2656016 5333134 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_0 : List St := (ws3838_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_0 : checkNodeS 7989150 2656016 5333134 0x7fffffffffffffff 0 0 8 ln3838_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_0 : rs3838_0.all (pj3838_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_0 : SubRefuteFrom 7989150 (inpA 3838) 8 := prove_submatAS nd3838_0 ball_nil chk3838_0
abbrev ln3838_1 : List (ℕ × ℕ) := []
abbrev ws3838_1 := mkInpwA 66537652285 2015625232 ln3838_1 (inpA 3838)
abbrev pj3838_1 (k : ℕ) (s : St) : Bool := !noptF 66537652285 2015625232 64522027053 0x7ffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_1 : List St := (ws3838_1.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_1 : checkNodeS 66537652285 2015625232 64522027053 0x7ffffffffffffffffffffff 0 0 9 ln3838_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_1 : rs3838_1.all (pj3838_1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_1 : SubRefuteFrom 66537652285 (inpA 3838) 9 := prove_submatAS nd3838_1 ball_nil chk3838_1
abbrev ln3838_2 : List (ℕ × ℕ) := []
abbrev ws3838_2 := mkInpwA 1006882620 939558672 ln3838_2 (inpA 3838)
abbrev pj3838_2 (k : ℕ) (s : St) : Bool := !noptF 1006882620 939558672 67323948 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_2 : List St := (ws3838_2.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_2 : checkNodeS 1006882620 939558672 67323948 0xffffffffffffffff 0 0 8 ln3838_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_2 : rs3838_2.all (pj3838_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_2 : SubRefuteFrom 1006882620 (inpA 3838) 8 := prove_submatAS nd3838_2 ball_nil chk3838_2
abbrev ln3838_3 : List (ℕ × ℕ) := []
abbrev ws3838_3 := mkInpwA 783813550 673710848 ln3838_3 (inpA 3838)
abbrev pj3838_3 (k : ℕ) (s : St) : Bool := !noptF 783813550 673710848 110102702 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_3 : List St := (ws3838_3.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_3 : checkNodeS 783813550 673710848 110102702 0xfffffffffffffff 0 0 8 ln3838_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_3 : rs3838_3.all (pj3838_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_3 : SubRefuteFrom 783813550 (inpA 3838) 8 := prove_submatAS nd3838_3 ball_nil chk3838_3
abbrev ln3838_4 : List (ℕ × ℕ) := []
abbrev ws3838_4 := mkInpwA 24702092759 1074529616 ln3838_4 (inpA 3838)
abbrev pj3838_4 (k : ℕ) (s : St) : Bool := !noptF 24702092759 1074529616 23627563143 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_4 : List St := (ws3838_4.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_4 : checkNodeS 24702092759 1074529616 23627563143 0x7fffffffffffffff 0 0 8 ln3838_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_4 : rs3838_4.all (pj3838_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_4 : SubRefuteFrom 24702092759 (inpA 3838) 8 := prove_submatAS nd3838_4 ball_nil chk3838_4
abbrev ln3838_5 : List (ℕ × ℕ) := []
abbrev ws3838_5 := mkInpwA 486658077 402690064 ln3838_5 (inpA 3838)
abbrev pj3838_5 (k : ℕ) (s : St) : Bool := !noptF 486658077 402690064 83968013 34359738367 0 k s.ls s.pz s.ws
abbrev rs3838_5 : List St := (ws3838_5.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_5 : checkNodeS 486658077 402690064 83968013 34359738367 0 0 6 ln3838_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_5 : rs3838_5.all (pj3838_5 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_5 : SubRefuteFrom 486658077 (inpA 3838) 6 := prove_submatAS nd3838_5 ball_nil chk3838_5
abbrev ln3838_6 : List (ℕ × ℕ) := []
abbrev ws3838_6 := mkInpwA 6123543 790544 ln3838_6 (inpA 3838)
abbrev pj3838_6 (k : ℕ) (s : St) : Bool := !noptF 6123543 790544 5332999 4294967295 0 k s.ls s.pz s.ws
abbrev rs3838_6 : List St := (ws3838_6.sublists.filter (okRoot 4294967295 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_6 : checkNodeS 6123543 790544 5332999 4294967295 0 0 6 ln3838_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_6 : rs3838_6.all (pj3838_6 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_6 : SubRefuteFrom 6123543 (inpA 3838) 6 := prove_submatAS nd3838_6 ball_nil chk3838_6
abbrev ln3838_7 : List (ℕ × ℕ) := []
abbrev ws3838_7 := mkInpwA 31146115101 1076101136 ln3838_7 (inpA 3838)
abbrev pj3838_7 (k : ℕ) (s : St) : Bool := !noptF 31146115101 1076101136 30070013965 4294967295 0 k s.ls s.pz s.ws
abbrev rs3838_7 : List St := (ws3838_7.sublists.filter (okRoot 4294967295 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_7 : checkNodeS 31146115101 1076101136 30070013965 4294967295 0 0 6 ln3838_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_7 : rs3838_7.all (pj3838_7 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_7 : SubRefuteFrom 31146115101 (inpA 3838) 6 := prove_submatAS nd3838_7 ball_nil chk3838_7
abbrev ln3838_8 : List (ℕ × ℕ) := []
abbrev ws3838_8 := mkInpwA 31138631709 1073778704 ln3838_8 (inpA 3838)
abbrev pj3838_8 (k : ℕ) (s : St) : Bool := !noptF 31138631709 1073778704 30064853005 4294967295 0 k s.ls s.pz s.ws
abbrev rs3838_8 : List St := (ws3838_8.sublists.filter (okRoot 4294967295 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_8 : checkNodeS 31138631709 1073778704 30064853005 4294967295 0 0 6 ln3838_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_8 : rs3838_8.all (pj3838_8 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_8 : SubRefuteFrom 31138631709 (inpA 3838) 6 := prove_submatAS nd3838_8 ball_nil chk3838_8
abbrev ln3838_9 : List (ℕ × ℕ) := []
abbrev ws3838_9 := mkInpwA 664537575 537657664 ln3838_9 (inpA 3838)
abbrev pj3838_9 (k : ℕ) (s : St) : Bool := !noptF 664537575 537657664 126879911 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3838_9 : List St := (ws3838_9.sublists.filter (okRoot 0x7fffffffffffff 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_9 : checkNodeS 664537575 537657664 126879911 0x7fffffffffffff 0 0 7 ln3838_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_9 : rs3838_9.all (pj3838_9 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_9 : SubRefuteFrom 664537575 (inpA 3838) 7 := prove_submatAS nd3838_9 ball_nil chk3838_9
abbrev ln3838_Root : List (ℕ × ℕ) := [(7989150,9), (66537652285,10), (1006882620,9), (783813550,9), (24702092759,9), (486658077,7), (6123543,7), (31146115101,7), (31138631709,7), (664537575,8)]
abbrev ws3838_Root := mkInpwA 68719476735 2016188240 ln3838_Root (inpA 3838)
abbrev pj3838_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs3838_Root : List St := (ws3838_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3838) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9669a69a49248e4 13 l)).map (fun l => ⟨0,Nat.sub 0x9669a69a49248e4 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3838_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9669a69a49248e4 13 ln3838_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3838_Root : rs3838_Root.all (pj3838_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3838_Root : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := prove_rootFreeS nd3838_Root (bc ct3838_0 (bc ct3838_1 (bc ct3838_2 (bc ct3838_3 (bc ct3838_4 (bc ct3838_5 (bc ct3838_6 (bc ct3838_7 (bc ct3838_8 (bc ct3838_9 ball_nil)))))))))) chk3838_Root

abbrev ln3839_9 : List (ℕ × ℕ) := []
abbrev ws3839_9 := mkInpwA 647498150 537395456 ln3839_9 (inpA 3839)
abbrev pj3839_9 (k : ℕ) (s : St) : Bool := !noptF 647498150 537395456 110102694 134217727 0 k s.ls s.pz s.ws
abbrev rs3839_9 : List St := (ws3839_9.sublists.filter (okRoot 134217727 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_9 : checkNodeS 647498150 537395456 110102694 134217727 0 0 6 ln3839_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_9 : rs3839_9.all (pj3839_9 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_9 : SubRefuteFrom 647498150 (inpA 3839) 6 := prove_submatAS nd3839_9 ball_nil chk3839_9
abbrev ln3839_10 : List (ℕ × ℕ) := []
abbrev ws3839_10 := mkInpwA 630458688 537133376 ln3839_10 (inpA 3839)
abbrev pj3839_10 (k : ℕ) (s : St) : Bool := !noptF 630458688 537133376 93325312 1048575 0 k s.ls s.pz s.ws
abbrev rs3839_10 : List St := (ws3839_10.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_10 : checkNodeS 630458688 537133376 93325312 1048575 0 0 5 ln3839_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_10 : rs3839_10.all (pj3839_10 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_10 : SubRefuteFrom 630458688 (inpA 3839) 5 := prove_submatAS nd3839_10 ball_nil chk3839_10
abbrev ln3839_11 : List (ℕ × ℕ) := []
abbrev ws3839_11 := mkInpwA 647653760 537395456 ln3839_11 (inpA 3839)
abbrev pj3839_11 (k : ℕ) (s : St) : Bool := !noptF 647653760 537395456 110258304 134217727 0 k s.ls s.pz s.ws
abbrev rs3839_11 : List St := (ws3839_11.sublists.filter (okRoot 134217727 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_11 : checkNodeS 647653760 537395456 110258304 134217727 0 0 6 ln3839_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_11 : rs3839_11.all (pj3839_11 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_11 : SubRefuteFrom 647653760 (inpA 3839) 6 := prove_submatAS nd3839_11 ball_nil chk3839_11
abbrev ln3839_12 : List (ℕ × ℕ) := []
abbrev ws3839_12 := mkInpwA 31632654336 1478754304 ln3839_12 (inpA 3839)
abbrev pj3839_12 (k : ℕ) (s : St) : Bool := !noptF 31632654336 1478754304 30153900032 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_12 : List St := (ws3839_12.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_12 : checkNodeS 31632654336 1478754304 30153900032 34359738367 0 0 6 ln3839_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_12 : rs3839_12.all (pj3839_12 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_12 : SubRefuteFrom 31632654336 (inpA 3839) 6 := prove_submatAS nd3839_12 ball_nil chk3839_12
abbrev ln3839_13 : List (ℕ × ℕ) := []
abbrev ws3839_13 := mkInpwA 494260253 405049360 ln3839_13 (inpA 3839)
abbrev pj3839_13 (k : ℕ) (s : St) : Bool := !noptF 494260253 405049360 89210893 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3839_13 : List St := (ws3839_13.sublists.filter (okRoot 0x7fffffffffffffff 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_13 : checkNodeS 494260253 405049360 89210893 0x7fffffffffffffff 0 0 7 ln3839_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_13 : rs3839_13.all (pj3839_13 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_13 : SubRefuteFrom 494260253 (inpA 3839) 7 := prove_submatAS nd3839_13 ball_nil chk3839_13
abbrev ln3839_14 : List (ℕ × ℕ) := []
abbrev ws3839_14 := mkInpwA 31625170944 1476431872 ln3839_14 (inpA 3839)
abbrev pj3839_14 (k : ℕ) (s : St) : Bool := !noptF 31625170944 1476431872 30148739072 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_14 : List St := (ws3839_14.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_14 : checkNodeS 31625170944 1476431872 30148739072 34359738367 0 0 6 ln3839_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_14 : rs3839_14.all (pj3839_14 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_14 : SubRefuteFrom 31625170944 (inpA 3839) 6 := prove_submatAS nd3839_14 ball_nil chk3839_14
abbrev ln3839_15 : List (ℕ × ℕ) := []
abbrev ws3839_15 := mkInpwA 16361717760 1210843136 ln3839_15 (inpA 3839)
abbrev pj3839_15 (k : ℕ) (s : St) : Bool := !noptF 16361717760 1210843136 15150874624 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_15 : List St := (ws3839_15.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_15 : checkNodeS 16361717760 1210843136 15150874624 34359738367 0 0 6 ln3839_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_15 : rs3839_15.all (pj3839_15 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_15 : SubRefuteFrom 16361717760 (inpA 3839) 6 := prove_submatAS nd3839_15 ball_nil chk3839_15
abbrev ln3839_16 : List (ℕ × ℕ) := []
abbrev ws3839_16 := mkInpwA 486658077 402690064 ln3839_16 (inpA 3839)
abbrev pj3839_16 (k : ℕ) (s : St) : Bool := !noptF 486658077 402690064 83968013 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_16 : List St := (ws3839_16.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_16 : checkNodeS 486658077 402690064 83968013 34359738367 0 0 6 ln3839_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_16 : rs3839_16.all (pj3839_16 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_16 : SubRefuteFrom 486658077 (inpA 3839) 6 := prove_submatAS nd3839_16 ball_nil chk3839_16
abbrev ln3839_17 : List (ℕ × ℕ) := []
abbrev ws3839_17 := mkInpwA 511180830 405274640 ln3839_17 (inpA 3839)
abbrev pj3839_17 (k : ℕ) (s : St) : Bool := !noptF 511180830 405274640 105906190 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_17 : List St := (ws3839_17.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_17 : checkNodeS 511180830 405274640 105906190 34359738367 0 0 6 ln3839_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_17 : rs3839_17.all (pj3839_17 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_17 : SubRefuteFrom 511180830 (inpA 3839) 6 := prove_submatAS nd3839_17 ball_nil chk3839_17
abbrev ln3839_18 : List (ℕ × ℕ) := []
abbrev ws3839_18 := mkInpwA 255652815 137139008 ln3839_18 (inpA 3839)
abbrev pj3839_18 (k : ℕ) (s : St) : Bool := !noptF 255652815 137139008 118513807 0x7ffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3839_18 : List St := (ws3839_18.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_18 : checkNodeS 255652815 137139008 118513807 0x7ffffffffffffffffffffffff 0 0 8 ln3839_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_18 : rs3839_18.all (pj3839_18 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_18 : SubRefuteFrom 255652815 (inpA 3839) 8 := prove_submatAS nd3839_18 ball_nil chk3839_18
abbrev ln3839_19 : List (ℕ × ℕ) := []
abbrev ws3839_19 := mkInpwA 486659933 402691920 ln3839_19 (inpA 3839)
abbrev pj3839_19 (k : ℕ) (s : St) : Bool := !noptF 486659933 402691920 83968013 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3839_19 : List St := (ws3839_19.sublists.filter (okRoot 0x7fffffffffffffff 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_19 : checkNodeS 486659933 402691920 83968013 0x7fffffffffffffff 0 0 7 ln3839_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_19 : rs3839_19.all (pj3839_19 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_19 : SubRefuteFrom 486659933 (inpA 3839) 7 := prove_submatAS nd3839_19 ball_nil chk3839_19
abbrev ln3839_20 : List (ℕ × ℕ) := []
abbrev ws3839_20 := mkInpwA 1573248 524544 ln3839_20 (inpA 3839)
abbrev pj3839_20 (k : ℕ) (s : St) : Bool := !noptF 1573248 524544 1048704 15 0 k s.ls s.pz s.ws
abbrev rs3839_20 : List St := (ws3839_20.sublists.filter (okRoot 15 0 0 3)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_20 : checkNodeS 1573248 524544 1048704 15 0 0 3 ln3839_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_20 : rs3839_20.all (pj3839_20 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_20 : SubRefuteFrom 1573248 (inpA 3839) 3 := prove_submatAS nd3839_20 ball_nil chk3839_20
abbrev ln3839_21 : List (ℕ × ℕ) := []
abbrev ws3839_21 := mkInpwA 494141469 405012496 ln3839_21 (inpA 3839)
abbrev pj3839_21 (k : ℕ) (s : St) : Bool := !noptF 494141469 405012496 89128973 34359738367 0 k s.ls s.pz s.ws
abbrev rs3839_21 : List St := (ws3839_21.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_21 : checkNodeS 494141469 405012496 89128973 34359738367 0 0 6 ln3839_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_21 : rs3839_21.all (pj3839_21 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_21 : SubRefuteFrom 494141469 (inpA 3839) 6 := prove_submatAS nd3839_21 ball_nil chk3839_21
abbrev ln3839_0 : List (ℕ × ℕ) := []
abbrev ws3839_0 := mkInpwA 16361718720 1210843968 ln3839_0 (inpA 3839)
abbrev pj3839_0 (k : ℕ) (s : St) : Bool := !noptF 16361718720 1210843968 15150874752 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3839_0 : List St := (ws3839_0.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_0 : checkNodeS 16361718720 1210843968 15150874752 0xffffffffffffffff 0 0 8 ln3839_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_0 : rs3839_0.all (pj3839_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_0 : SubRefuteFrom 16361718720 (inpA 3839) 8 := prove_submatAS nd3839_0 ball_nil chk3839_0
abbrev ln3839_1 : List (ℕ × ℕ) := []
abbrev ws3839_1 := mkInpwA 1006882620 939558672 ln3839_1 (inpA 3839)
abbrev pj3839_1 (k : ℕ) (s : St) : Bool := !noptF 1006882620 939558672 67323948 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3839_1 : List St := (ws3839_1.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_1 : checkNodeS 1006882620 939558672 67323948 0xffffffffffffffff 0 0 8 ln3839_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_1 : rs3839_1.all (pj3839_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_1 : SubRefuteFrom 1006882620 (inpA 3839) 8 := prove_submatAS nd3839_1 ball_nil chk3839_1
abbrev ln3839_2 : List (ℕ × ℕ) := []
abbrev ws3839_2 := mkInpwA 5768598 525584 ln3839_2 (inpA 3839)
abbrev pj3839_2 (k : ℕ) (s : St) : Bool := !noptF 5768598 525584 5243014 1048575 0 k s.ls s.pz s.ws
abbrev rs3839_2 : List St := (ws3839_2.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_2 : checkNodeS 5768598 525584 5243014 1048575 0 0 5 ln3839_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_2 : rs3839_2.all (pj3839_2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_2 : SubRefuteFrom 5768598 (inpA 3839) 5 := prove_submatAS nd3839_2 ball_nil chk3839_2
abbrev ln3839_3 : List (ℕ × ℕ) := []
abbrev ws3839_3 := mkInpwA 374867328 268961024 ln3839_3 (inpA 3839)
abbrev pj3839_3 (k : ℕ) (s : St) : Bool := !noptF 374867328 268961024 105906304 1048575 0 k s.ls s.pz s.ws
abbrev rs3839_3 : List St := (ws3839_3.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_3 : checkNodeS 374867328 268961024 105906304 1048575 0 0 5 ln3839_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_3 : rs3839_3.all (pj3839_3 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_3 : SubRefuteFrom 374867328 (inpA 3839) 5 := prove_submatAS nd3839_3 ball_nil chk3839_3
abbrev ln3839_4 : List (ℕ × ℕ) := []
abbrev ws3839_4 := mkInpwA 620910912 536875328 ln3839_4 (inpA 3839)
abbrev pj3839_4 (k : ℕ) (s : St) : Bool := !noptF 620910912 536875328 84035584 1048575 0 k s.ls s.pz s.ws
abbrev rs3839_4 : List St := (ws3839_4.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_4 : checkNodeS 620910912 536875328 84035584 1048575 0 0 5 ln3839_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_4 : rs3839_4.all (pj3839_4 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_4 : SubRefuteFrom 620910912 (inpA 3839) 5 := prove_submatAS nd3839_4 ball_nil chk3839_4
abbrev ln3839_5 : List (ℕ × ℕ) := []
abbrev ws3839_5 := mkInpwA 40349206848 1610613056 ln3839_5 (inpA 3839)
abbrev pj3839_5 (k : ℕ) (s : St) : Bool := !noptF 40349206848 1610613056 38738593792 1048575 0 k s.ls s.pz s.ws
abbrev rs3839_5 : List St := (ws3839_5.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_5 : checkNodeS 40349206848 1610613056 38738593792 1048575 0 0 5 ln3839_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_5 : rs3839_5.all (pj3839_5 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_5 : SubRefuteFrom 40349206848 (inpA 3839) 5 := prove_submatAS nd3839_5 ball_nil chk3839_5
abbrev ln3839_6 : List (ℕ × ℕ) := [(620910912,6), (374867328,6), (647498150,7), (630458688,6), (5768598,6), (647653760,7)]
abbrev ws3839_6 := mkInpwA 937393655 806098256 ln3839_6 (inpA 3839)
abbrev pj3839_6 (k : ℕ) (s : St) : Bool := !noptF 937393655 806098256 131295399 0xffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs3839_6 : List St := (ws3839_6.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 34905131040 38194526500 10)).map (fun l => ⟨0,Nat.sub 38194526500 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_6 : checkNodeS 937393655 806098256 131295399 0xffffffffffffffffffffffffffffffffffff 34905131040 38194526500 10 ln3839_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_6 : rs3839_6.all (pj3839_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_6 : SubRefuteFrom 937393655 (inpA 3839) 10 := prove_submatAS nd3839_6 (bc ct3839_4 (bc ct3839_3 (bc ct3839_9 (bc ct3839_10 (bc ct3839_2 (bc ct3839_11 ball_nil)))))) chk3839_6
abbrev ln3839_7 : List (ℕ × ℕ) := [(31632654336,7), (494260253,8), (31625170944,7), (16361717760,7), (486658077,7), (511180830,7)]
abbrev ws3839_7 := mkInpwA 33814343711 1479315472 ln3839_7 (inpA 3839)
abbrev pj3839_7 (k : ℕ) (s : St) : Bool := !noptF 33814343711 1479315472 32335028239 0xffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs3839_7 : List St := (ws3839_7.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 34905131040 38177487011 10)).map (fun l => ⟨0,Nat.sub 38177487011 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_7 : checkNodeS 33814343711 1479315472 32335028239 0xffffffffffffffffffffffffffffffffffff 34905131040 38177487011 10 ln3839_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_7 : rs3839_7.all (pj3839_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_7 : SubRefuteFrom 33814343711 (inpA 3839) 10 := prove_submatAS nd3839_7 (bc ct3839_12 (bc ct3839_13 (bc ct3839_14 (bc ct3839_15 (bc ct3839_16 (bc ct3839_17 ball_nil)))))) chk3839_7
abbrev ln3839_8 : List (ℕ × ℕ) := [(255652815,9), (511180830,7), (486659933,8), (1573248,4), (374867328,6), (494141469,7), (486658077,7), (5768598,6)]
abbrev ws3839_8 := mkInpwA 528349151 405575504 ln3839_8 (inpA 3839)
abbrev pj3839_8 (k : ℕ) (s : St) : Bool := !noptF 528349151 405575504 122773647 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev rs3839_8 : List St := (ws3839_8.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 160773051132129 10)).map (fun l => ⟨0,Nat.sub 160773051132129 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_8 : checkNodeS 528349151 405575504 122773647 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 160773051132129 10 ln3839_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_8 : rs3839_8.all (pj3839_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_8 : SubRefuteFrom 528349151 (inpA 3839) 10 := prove_submatAS nd3839_8 (bc ct3839_18 (bc ct3839_17 (bc ct3839_19 (bc ct3839_20 (bc ct3839_3 (bc ct3839_21 (bc ct3839_16 (bc ct3839_2 ball_nil)))))))) chk3839_8
abbrev ln3839_Root : List (ℕ × ℕ) := [(16361718720,9), (1006882620,9), (5768598,6), (374867328,6), (620910912,6), (40349206848,6), (937393655,11), (33814343711,11), (528349151,11)]
abbrev ws3839_Root := mkInpwA 68719476735 2016188240 ln3839_Root (inpA 3839)
abbrev pj3839_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs3839_Root : List St := (ws3839_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3839) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a29e79e7924 13 l)).map (fun l => ⟨0,Nat.sub 0x228a29e79e7924 (sumC l),l⟩)
abbrev raw3839_Root : List St := [⟨0,0x20820861861820,[⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,1090781185,0,1090781185⟩,⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,4398046511104,0,4398046511104⟩,⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,1074008065,0,1074008065⟩,⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,1090519104,0,1090519104⟩,⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,4096,0,4096⟩,⟨67645734912,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x1001001041040,0,0x1001001041040⟩,⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,266304,0,266304⟩,⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,1090519104,0,1090519104⟩,⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,69810262016,0,69810262016⟩,⟨17452565520,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,1090519041,0,1090519041⟩,⟨34905131040,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1040000041001,0,0x1040000041001⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma eq3839_Root : rs3839_Root = raw3839_Root := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3839_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a29e79e7924 13 ln3839_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3839_Root : rs3839_Root.all (pj3839_Root 13) = true := by
  rw [eq3839_Root]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3839_Root : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := prove_rootFreeS nd3839_Root (bc ct3839_0 (bc ct3839_1 (bc ct3839_2 (bc ct3839_3 (bc ct3839_4 (bc ct3839_5 (bc ct3839_6 (bc ct3839_7 (bc ct3839_8 ball_nil))))))))) chk3839_Root

abbrev ln3935_0 : List (ℕ × ℕ) := []
abbrev ws3935_0 := mkInpwA 32723437440 405276416 ln3935_0 (inpA 3935)
abbrev pj3935_0 (k : ℕ) (s : St) : Bool := !noptF 32723437440 405276416 32318161024 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_0 : List St := (ws3935_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_0 : checkNodeS 32723437440 405276416 32318161024 0x7fffffffffffffff 0 0 8 ln3935_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_0 : rs3935_0.all (pj3935_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_0 : SubRefuteFrom 32723437440 (inpA 3935) 8 := prove_submatAS nd3935_0 ball_nil chk3935_0
abbrev ln3935_1 : List (ℕ × ℕ) := []
abbrev ws3935_1 := mkInpwA 29451091995 1479278608 ln3935_1 (inpA 3935)
abbrev pj3935_1 (k : ℕ) (s : St) : Bool := !noptF 29451091995 1479278608 27971813387 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_1 : List St := (ws3935_1.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_1 : checkNodeS 29451091995 1479278608 27971813387 0x7fffffffffffffff 0 0 8 ln3935_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_1 : rs3935_1.all (pj3935_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_1 : SubRefuteFrom 29451091995 (inpA 3935) 8 := prove_submatAS nd3935_1 ball_nil chk3935_1
abbrev ln3935_2 : List (ℕ × ℕ) := []
abbrev ws3935_2 := mkInpwA 29444015835 1476396624 ln3935_2 (inpA 3935)
abbrev pj3935_2 (k : ℕ) (s : St) : Bool := !noptF 29444015835 1476396624 27967619211 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_2 : List St := (ws3935_2.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_2 : checkNodeS 29444015835 1476396624 27967619211 0x7fffffffffffffff 0 0 8 ln3935_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_2 : rs3935_2.all (pj3935_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_2 : SubRefuteFrom 29444015835 (inpA 3935) 8 := prove_submatAS nd3935_2 ball_nil chk3935_2
abbrev ln3935_3 : List (ℕ × ℕ) := []
abbrev ws3935_3 := mkInpwA 58902187392 805831936 ln3935_3 (inpA 3935)
abbrev pj3935_3 (k : ℕ) (s : St) : Bool := !noptF 58902187392 805831936 58096355456 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_3 : List St := (ws3935_3.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_3 : checkNodeS 58902187392 805831936 58096355456 0x7fffffffffffff 0 0 8 ln3935_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_3 : rs3935_3.all (pj3935_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_3 : SubRefuteFrom 58902187392 (inpA 3935) 8 := prove_submatAS nd3935_3 ball_nil chk3935_3
abbrev ln3935_4 : List (ℕ × ℕ) := []
abbrev ws3935_4 := mkInpwA 28998108891 1076627024 ln3935_4 (inpA 3935)
abbrev pj3935_4 (k : ℕ) (s : St) : Bool := !noptF 28998108891 1076627024 27921481867 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_4 : List St := (ws3935_4.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_4 : checkNodeS 28998108891 1076627024 27921481867 0xffffffffffffffff 0 0 8 ln3935_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_4 : rs3935_4.all (pj3935_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_4 : SubRefuteFrom 28998108891 (inpA 3935) 8 := prove_submatAS nd3935_4 ball_nil chk3935_4
abbrev ln3935_5 : List (ℕ × ℕ) := []
abbrev ws3935_5 := mkInpwA 46903593664 1747714624 ln3935_5 (inpA 3935)
abbrev pj3935_5 (k : ℕ) (s : St) : Bool := !noptF 46903593664 1747714624 45155879040 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3935_5 : List St := (ws3935_5.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_5 : checkNodeS 46903593664 1747714624 45155879040 0xffffffffffffffff 0 0 8 ln3935_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_5 : rs3935_5.all (pj3935_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_5 : SubRefuteFrom 46903593664 (inpA 3935) 8 := prove_submatAS nd3935_5 ball_nil chk3935_5
abbrev ln3935_Root : List (ℕ × ℕ) := [(32723437440,9), (29451091995,9), (29444015835,9), (58902187392,9), (28998108891,9), (46903593664,9)]
abbrev ws3935_Root := mkInpwA 68719476735 2016188240 ln3935_Root (inpA 3935)
abbrev pj3935_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs3935_Root : List St := (ws3935_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3935) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272420 13 l)).map (fun l => ⟨0,Nat.sub 39268272420 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3935_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272420 13 ln3935_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3935_Root : rs3935_Root.all (pj3935_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3935_Root : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := prove_rootFreeS nd3935_Root (bc ct3935_0 (bc ct3935_1 (bc ct3935_2 (bc ct3935_3 (bc ct3935_4 (bc ct3935_5 ball_nil)))))) chk3935_Root

abbrev ln3951_0 : List (ℕ × ℕ) := []
abbrev ws3951_0 := mkInpwA 647498112 537395456 ln3951_0 (inpA 3951)
abbrev pj3951_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs3951_0 : List St := (ws3951_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3951_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln3951_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3951_0 : rs3951_0.all (pj3951_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3951_0 : SubRefuteFrom 647498112 (inpA 3951) 7 := prove_submatAS nd3951_0 ball_nil chk3951_0
abbrev ln3951_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws3951_Root := mkInpwA 68719476735 2016188240 ln3951_Root (inpA 3951)
abbrev pj3951_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3951_Root : List St := (ws3951_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3951) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3951_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3951_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3951_Root : rs3951_Root.all (pj3951_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3951_Root : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := prove_rootFreeS nd3951_Root (bc ct3951_0 ball_nil) chk3951_Root

abbrev ln3959_0 : List (ℕ × ℕ) := []
abbrev ws3959_0 := mkInpwA 851971200 805831680 ln3959_0 (inpA 3959)
abbrev pj3959_0 (k : ℕ) (s : St) : Bool := !noptF 851971200 805831680 46139520 1048575 0 k s.ls s.pz s.ws
abbrev rs3959_0 : List St := (ws3959_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3959_0 : checkNodeS 851971200 805831680 46139520 1048575 0 0 7 ln3959_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3959_0 : rs3959_0.all (pj3959_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3959_0 : SubRefuteFrom 851971200 (inpA 3959) 7 := prove_submatAS nd3959_0 ball_nil chk3959_0
abbrev ln3959_Root : List (ℕ × ℕ) := [(851971200,8)]
abbrev ws3959_Root := mkInpwA 68719476735 2016188240 ln3959_Root (inpA 3959)
abbrev pj3959_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3959_Root : List St := (ws3959_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3959) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3959_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3959_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3959_Root : rs3959_Root.all (pj3959_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3959_Root : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := prove_rootFreeS nd3959_Root (bc ct3959_0 ball_nil) chk3959_Root

abbrev ln3963_0 : List (ℕ × ℕ) := []
abbrev ws3963_0 := mkInpwA 392000960 269227328 ln3963_0 (inpA 3963)
abbrev pj3963_0 (k : ℕ) (s : St) : Bool := !noptF 392000960 269227328 122773632 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3963_0 : List St := (ws3963_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_0 : checkNodeS 392000960 269227328 122773632 0x7fffffffffffffff 0 0 8 ln3963_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_0 : rs3963_0.all (pj3963_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_0 : SubRefuteFrom 392000960 (inpA 3963) 8 := prove_submatAS nd3963_0 ball_nil chk3963_0
abbrev ln3963_1 : List (ℕ × ℕ) := []
abbrev ws3963_1 := mkInpwA 28998217755 1076662288 ln3963_1 (inpA 3963)
abbrev pj3963_1 (k : ℕ) (s : St) : Bool := !noptF 28998217755 1076662288 27921555467 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3963_1 : List St := (ws3963_1.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_1 : checkNodeS 28998217755 1076662288 27921555467 0x7fffffffffffffff 0 0 8 ln3963_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_1 : rs3963_1.all (pj3963_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_1 : SubRefuteFrom 28998217755 (inpA 3963) 8 := prove_submatAS nd3963_1 ball_nil chk3963_1
abbrev ln3963_2 : List (ℕ × ℕ) := []
abbrev ws3963_2 := mkInpwA 869219520 806097984 ln3963_2 (inpA 3963)
abbrev pj3963_2 (k : ℕ) (s : St) : Bool := !noptF 869219520 806097984 63121536 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3963_2 : List St := (ws3963_2.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_2 : checkNodeS 869219520 806097984 63121536 0x7fffffffffffffff 0 0 8 ln3963_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_2 : rs3963_2.all (pj3963_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_2 : SubRefuteFrom 869219520 (inpA 3963) 8 := prove_submatAS nd3963_2 ball_nil chk3963_2
abbrev ln3963_3 : List (ℕ × ℕ) := []
abbrev ws3963_3 := mkInpwA 732868651 674009088 ln3963_3 (inpA 3963)
abbrev pj3963_3 (k : ℕ) (s : St) : Bool := !noptF 732868651 674009088 58859563 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3963_3 : List St := (ws3963_3.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_3 : checkNodeS 732868651 674009088 58859563 0x7fffffffffffffff 0 0 8 ln3963_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_3 : rs3963_3.all (pj3963_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_3 : SubRefuteFrom 732868651 (inpA 3963) 8 := prove_submatAS nd3963_3 ball_nil chk3963_3
abbrev ln3963_4 : List (ℕ × ℕ) := []
abbrev ws3963_4 := mkInpwA 920350080 805831936 ln3963_4 (inpA 3963)
abbrev pj3963_4 (k : ℕ) (s : St) : Bool := !noptF 920350080 805831936 114518144 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3963_4 : List St := (ws3963_4.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_4 : checkNodeS 920350080 805831936 114518144 0x7fffffffffffff 0 0 8 ln3963_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_4 : rs3963_4.all (pj3963_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_4 : SubRefuteFrom 920350080 (inpA 3963) 8 := prove_submatAS nd3963_4 ball_nil chk3963_4
abbrev ln3963_5 : List (ℕ × ℕ) := []
abbrev ws3963_5 := mkInpwA 453095451 402690064 ln3963_5 (inpA 3963)
abbrev pj3963_5 (k : ℕ) (s : St) : Bool := !noptF 453095451 402690064 50405387 34359738367 0 k s.ls s.pz s.ws
abbrev rs3963_5 : List St := (ws3963_5.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_5 : checkNodeS 453095451 402690064 50405387 34359738367 0 0 7 ln3963_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_5 : rs3963_5.all (pj3963_5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_5 : SubRefuteFrom 453095451 (inpA 3963) 7 := prove_submatAS nd3963_5 ball_nil chk3963_5
abbrev ln3963_Root : List (ℕ × ℕ) := [(392000960,9), (28998217755,9), (869219520,9), (732868651,9), (920350080,9), (453095451,8)]
abbrev ws3963_Root := mkInpwA 68719476735 2016188240 ln3963_Root (inpA 3963)
abbrev pj3963_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs3963_Root : List St := (ws3963_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3963) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40342014244 13 l)).map (fun l => ⟨0,Nat.sub 40342014244 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3963_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40342014244 13 ln3963_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3963_Root : rs3963_Root.all (pj3963_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3963_Root : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := prove_rootFreeS nd3963_Root (bc ct3963_0 (bc ct3963_1 (bc ct3963_2 (bc ct3963_3 (bc ct3963_4 (bc ct3963_5 ball_nil)))))) chk3963_Root

abbrev ln3965_0 : List (ℕ × ℕ) := []
abbrev ws3965_0 := mkInpwA 647498112 537395456 ln3965_0 (inpA 3965)
abbrev pj3965_0 (k : ℕ) (s : St) : Bool := !noptF 647498112 537395456 110102656 262143 0 k s.ls s.pz s.ws
abbrev rs3965_0 : List St := (ws3965_0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3965_0 : checkNodeS 647498112 537395456 110102656 262143 0 0 7 ln3965_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3965_0 : rs3965_0.all (pj3965_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3965_0 : SubRefuteFrom 647498112 (inpA 3965) 7 := prove_submatAS nd3965_0 ball_nil chk3965_0
abbrev ln3965_Root : List (ℕ × ℕ) := [(647498112,8)]
abbrev ws3965_Root := mkInpwA 68719476735 2016188240 ln3965_Root (inpA 3965)
abbrev pj3965_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3965_Root : List St := (ws3965_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3965) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3965_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3965_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3965_Root : rs3965_Root.all (pj3965_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3965_Root : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := prove_rootFreeS nd3965_Root (bc ct3965_0 ball_nil) chk3965_Root

abbrev ln3966_0 : List (ℕ × ℕ) := []
abbrev ws3966_0 := mkInpwA 7987230 2654224 ln3966_0 (inpA 3966)
abbrev pj3966_0 (k : ℕ) (s : St) : Bool := !noptF 7987230 2654224 5333006 4294967295 0 k s.ls s.pz s.ws
abbrev rs3966_0 : List St := (ws3966_0.sublists.filter (okRoot 4294967295 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_0 : checkNodeS 7987230 2654224 5333006 4294967295 0 0 7 ln3966_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_0 : rs3966_0.all (pj3966_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_0 : SubRefuteFrom 7987230 (inpA 3966) 7 := prove_submatAS nd3966_0 ball_nil chk3966_0
abbrev ln3966_1 : List (ℕ × ℕ) := []
abbrev ws3966_1 := mkInpwA 851968050 805830672 ln3966_1 (inpA 3966)
abbrev pj3966_1 (k : ℕ) (s : St) : Bool := !noptF 851968050 805830672 46137378 1048575 0 k s.ls s.pz s.ws
abbrev rs3966_1 : List St := (ws3966_1.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_1 : checkNodeS 851968050 805830672 46137378 1048575 0 0 6 ln3966_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_1 : rs3966_1.all (pj3966_1 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_1 : SubRefuteFrom 851968050 (inpA 3966) 6 := prove_submatAS nd3966_1 ball_nil chk3966_1
abbrev ln3966_2 : List (ℕ × ℕ) := []
abbrev ws3966_2 := mkInpwA 8128479 2885456 ln3966_2 (inpA 3966)
abbrev pj3966_2 (k : ℕ) (s : St) : Bool := !noptF 8128479 2885456 5243023 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3966_2 : List St := (ws3966_2.sublists.filter (okRoot 0xffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_2 : checkNodeS 8128479 2885456 5243023 0xffffffffffffff 0 0 8 ln3966_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_2 : rs3966_2.all (pj3966_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_2 : SubRefuteFrom 8128479 (inpA 3966) 8 := prove_submatAS nd3966_2 ball_nil chk3966_2
abbrev ln3966_3 : List (ℕ × ℕ) := []
abbrev ws3966_3 := mkInpwA 28991141595 1073780304 ln3966_3 (inpA 3966)
abbrev pj3966_3 (k : ℕ) (s : St) : Bool := !noptF 28991141595 1073780304 27917361291 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3966_3 : List St := (ws3966_3.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_3 : checkNodeS 28991141595 1073780304 27917361291 0x7fffffffffffffff 0 0 8 ln3966_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_3 : rs3966_3.all (pj3966_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_3 : SubRefuteFrom 28991141595 (inpA 3966) 8 := prove_submatAS nd3966_3 ball_nil chk3966_3
abbrev ln3966_4 : List (ℕ × ℕ) := []
abbrev ws3966_4 := mkInpwA 783813550 673710848 ln3966_4 (inpA 3966)
abbrev pj3966_4 (k : ℕ) (s : St) : Bool := !noptF 783813550 673710848 110102702 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs3966_4 : List St := (ws3966_4.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_4 : checkNodeS 783813550 673710848 110102702 0xfffffffffffffff 0 0 8 ln3966_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_4 : rs3966_4.all (pj3966_4 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_4 : SubRefuteFrom 783813550 (inpA 3966) 8 := prove_submatAS nd3966_4 ball_nil chk3966_4
abbrev ln3966_Root : List (ℕ × ℕ) := [(7987230,8), (851968050,7), (8128479,9), (28991141595,9), (783813550,9)]
abbrev ws3966_Root := mkInpwA 68719476735 2016188240 ln3966_Root (inpA 3966)
abbrev pj3966_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs3966_Root : List St := (ws3966_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3966) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566885 13 l)).map (fun l => ⟨0,Nat.sub 613566885 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3966_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566885 13 ln3966_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3966_Root : rs3966_Root.all (pj3966_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3966_Root : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := prove_rootFreeS nd3966_Root (bc ct3966_0 (bc ct3966_1 (bc ct3966_2 (bc ct3966_3 (bc ct3966_4 ball_nil))))) chk3966_Root

abbrev ln3967_0 : List (ℕ × ℕ) := []
abbrev ws3967_0 := mkInpwA 920128896 805831936 ln3967_0 (inpA 3967)
abbrev pj3967_0 (k : ℕ) (s : St) : Bool := !noptF 920128896 805831936 114296960 34359738367 0 k s.ls s.pz s.ws
abbrev rs3967_0 : List St := (ws3967_0.sublists.filter (okRoot 34359738367 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3967_0 : checkNodeS 920128896 805831936 114296960 34359738367 0 0 8 ln3967_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3967_0 : rs3967_0.all (pj3967_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3967_0 : SubRefuteFrom 920128896 (inpA 3967) 8 := prove_submatAS nd3967_0 ball_nil chk3967_0
abbrev ln3967_Root : List (ℕ × ℕ) := [(920128896,9)]
abbrev ws3967_Root := mkInpwA 68719476735 2016188240 ln3967_Root (inpA 3967)
abbrev pj3967_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3967_Root : List St := (ws3967_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3967) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3967_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln3967_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3967_Root : rs3967_Root.all (pj3967_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3967_Root : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := prove_rootFreeS nd3967_Root (bc ct3967_0 ball_nil) chk3967_Root

abbrev ln3999_0 : List (ℕ × ℕ) := []
abbrev ws3999_0 := mkInpwA 53435433009 1879048208 ln3999_0 (inpA 3999)
abbrev pj3999_0 (k : ℕ) (s : St) : Bool := !noptF 53435433009 1879048208 51556384801 1048575 0 k s.ls s.pz s.ws
abbrev rs3999_0 : List St := (ws3999_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3999_0 : checkNodeS 53435433009 1879048208 51556384801 1048575 0 0 7 ln3999_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3999_0 : rs3999_0.all (pj3999_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3999_0 : SubRefuteFrom 53435433009 (inpA 3999) 7 := prove_submatAS nd3999_0 ball_nil chk3999_0
abbrev ln3999_Root : List (ℕ × ℕ) := [(53435433009,8)]
abbrev ws3999_Root := mkInpwA 68719476735 2016188240 ln3999_Root (inpA 3999)
abbrev pj3999_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs3999_Root : List St := (ws3999_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 3999) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd3999_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln3999_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk3999_Root : rs3999_Root.all (pj3999_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct3999_Root : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := prove_rootFreeS nd3999_Root (bc ct3999_0 ball_nil) chk3999_Root

abbrev ln4015_0 : List (ℕ × ℕ) := []
abbrev ws4015_0 := mkInpwA 53435436096 1879049280 ln4015_0 (inpA 4015)
abbrev pj4015_0 (k : ℕ) (s : St) : Bool := !noptF 53435436096 1879049280 51556386816 1048575 0 k s.ls s.pz s.ws
abbrev rs4015_0 : List St := (ws4015_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4015_0 : checkNodeS 53435436096 1879049280 51556386816 1048575 0 0 7 ln4015_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4015_0 : rs4015_0.all (pj4015_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4015_0 : SubRefuteFrom 53435436096 (inpA 4015) 7 := prove_submatAS nd4015_0 ball_nil chk4015_0
abbrev ln4015_Root : List (ℕ × ℕ) := [(53435436096,8)]
abbrev ws4015_Root := mkInpwA 68719476735 2016188240 ln4015_Root (inpA 4015)
abbrev pj4015_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4015_Root : List St := (ws4015_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4015) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4015_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln4015_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4015_Root : rs4015_Root.all (pj4015_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4015_Root : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := prove_rootFreeS nd4015_Root (bc ct4015_0 ball_nil) chk4015_Root

abbrev ln4023_0 : List (ℕ × ℕ) := []
abbrev ws4023_0 := mkInpwA 834928689 805568528 ln4023_0 (inpA 4023)
abbrev pj4023_0 (k : ℕ) (s : St) : Bool := !noptF 834928689 805568528 29360161 1048575 0 k s.ls s.pz s.ws
abbrev rs4023_0 : List St := (ws4023_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4023_0 : checkNodeS 834928689 805568528 29360161 1048575 0 0 7 ln4023_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4023_0 : rs4023_0.all (pj4023_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4023_0 : SubRefuteFrom 834928689 (inpA 4023) 7 := prove_submatAS nd4023_0 ball_nil chk4023_0
abbrev ln4023_Root : List (ℕ × ℕ) := [(834928689,8)]
abbrev ws4023_Root := mkInpwA 68719476735 2016188240 ln4023_Root (inpA 4023)
abbrev pj4023_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4023_Root : List St := (ws4023_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4023) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4023_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln4023_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4023_Root : rs4023_Root.all (pj4023_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4023_Root : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := prove_rootFreeS nd4023_Root (bc ct4023_0 ball_nil) chk4023_Root

abbrev ln4027_0 : List (ℕ × ℕ) := []
abbrev ws4027_0 := mkInpwA 822284337 805310480 ln4027_0 (inpA 4027)
abbrev pj4027_0 (k : ℕ) (s : St) : Bool := !noptF 822284337 805310480 16973857 1048575 0 k s.ls s.pz s.ws
abbrev rs4027_0 : List St := (ws4027_0.sublists.filter (okRoot 1048575 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4027_0 : checkNodeS 822284337 805310480 16973857 1048575 0 0 7 ln4027_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4027_0 : rs4027_0.all (pj4027_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4027_0 : SubRefuteFrom 822284337 (inpA 4027) 7 := prove_submatAS nd4027_0 ball_nil chk4027_0
abbrev ln4027_Root : List (ℕ × ℕ) := [(822284337,8)]
abbrev ws4027_Root := mkInpwA 68719476735 2016188240 ln4027_Root (inpA 4027)
abbrev pj4027_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4027_Root : List St := (ws4027_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4027) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 l)).map (fun l => ⟨0,Nat.sub 37 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4027_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 13 ln4027_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4027_Root : rs4027_Root.all (pj4027_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4027_Root : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := prove_rootFreeS nd4027_Root (bc ct4027_0 ball_nil) chk4027_Root

abbrev ln4029_0 : List (ℕ × ℕ) := []
abbrev ws4029_0 := mkInpwA 869010624 806093888 ln4029_0 (inpA 4029)
abbrev pj4029_0 (k : ℕ) (s : St) : Bool := !noptF 869010624 806093888 62916736 68719476735 0 k s.ls s.pz s.ws
abbrev rs4029_0 : List St := (ws4029_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4029_0 : checkNodeS 869010624 806093888 62916736 68719476735 0 0 8 ln4029_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4029_0 : rs4029_0.all (pj4029_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4029_0 : SubRefuteFrom 869010624 (inpA 4029) 8 := prove_submatAS nd4029_0 ball_nil chk4029_0
abbrev ln4029_Root : List (ℕ × ℕ) := [(869010624,9)]
abbrev ws4029_Root := mkInpwA 68719476735 2016188240 ln4029_Root (inpA 4029)
abbrev pj4029_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4029_Root : List St := (ws4029_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4029) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4029_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln4029_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4029_Root : rs4029_Root.all (pj4029_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4029_Root : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := prove_rootFreeS nd4029_Root (bc ct4029_0 ball_nil) chk4029_Root

abbrev ln4030_0 : List (ℕ × ℕ) := []
abbrev ws4030_0 := mkInpwA 20406076627 1074529360 ln4030_0 (inpA 4030)
abbrev pj4030_0 (k : ℕ) (s : St) : Bool := !noptF 20406076627 1074529360 19331547267 68719476735 0 k s.ls s.pz s.ws
abbrev rs4030_0 : List St := (ws4030_0.sublists.filter (okRoot 68719476735 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4030_0 : checkNodeS 20406076627 1074529360 19331547267 68719476735 0 0 8 ln4030_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4030_0 : rs4030_0.all (pj4030_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4030_0 : SubRefuteFrom 20406076627 (inpA 4030) 8 := prove_submatAS nd4030_0 ball_nil chk4030_0
abbrev ln4030_Root : List (ℕ × ℕ) := [(20406076627,9)]
abbrev ws4030_Root := mkInpwA 68719476735 2016188240 ln4030_Root (inpA 4030)
abbrev pj4030_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4030_Root : List St := (ws4030_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4030) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4030_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln4030_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4030_Root : rs4030_Root.all (pj4030_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4030_Root : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := prove_rootFreeS nd4030_Root (bc ct4030_0 ball_nil) chk4030_Root

abbrev ln4031_0 : List (ℕ × ℕ) := []
abbrev ws4031_0 := mkInpwA 53435433009 1879048208 ln4031_0 (inpA 4031)
abbrev pj4031_0 (k : ℕ) (s : St) : Bool := !noptF 53435433009 1879048208 51556384801 1048575 0 k s.ls s.pz s.ws
abbrev rs4031_0 : List St := (ws4031_0.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_0 : checkNodeS 53435433009 1879048208 51556384801 1048575 0 0 6 ln4031_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_0 : rs4031_0.all (pj4031_0 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_0 : SubRefuteFrom 53435433009 (inpA 4031) 6 := prove_submatAS nd4031_0 ball_nil chk4031_0
abbrev ln4031_1 : List (ℕ × ℕ) := []
abbrev ws4031_1 := mkInpwA 956534841 939560976 ln4031_1 (inpA 4031)
abbrev pj4031_1 (k : ℕ) (s : St) : Bool := !noptF 956534841 939560976 16973865 68719476735 0 k s.ls s.pz s.ws
abbrev rs4031_1 : List St := (ws4031_1.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_1 : checkNodeS 956534841 939560976 16973865 68719476735 0 0 7 ln4031_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_1 : rs4031_1.all (pj4031_1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_1 : SubRefuteFrom 956534841 (inpA 4031) 7 := prove_submatAS nd4031_1 ball_nil chk4031_1
abbrev ln4031_2 : List (ℕ × ℕ) := []
abbrev ws4031_2 := mkInpwA 53435436096 1879049280 ln4031_2 (inpA 4031)
abbrev pj4031_2 (k : ℕ) (s : St) : Bool := !noptF 53435436096 1879049280 51556386816 1048575 0 k s.ls s.pz s.ws
abbrev rs4031_2 : List St := (ws4031_2.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_2 : checkNodeS 53435436096 1879049280 51556386816 1048575 0 0 6 ln4031_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_2 : rs4031_2.all (pj4031_2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_2 : SubRefuteFrom 53435436096 (inpA 4031) 6 := prove_submatAS nd4031_2 ball_nil chk4031_2
abbrev ln4031_3 : List (ℕ × ℕ) := []
abbrev ws4031_3 := mkInpwA 46903590912 1747714048 ln4031_3 (inpA 4031)
abbrev pj4031_3 (k : ℕ) (s : St) : Bool := !noptF 46903590912 1747714048 45155876864 68719476735 0 k s.ls s.pz s.ws
abbrev rs4031_3 : List St := (ws4031_3.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_3 : checkNodeS 46903590912 1747714048 45155876864 68719476735 0 0 7 ln4031_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_3 : rs4031_3.all (pj4031_3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_3 : SubRefuteFrom 46903590912 (inpA 4031) 7 := prove_submatAS nd4031_3 ball_nil chk4031_3
abbrev ln4031_4 : List (ℕ × ℕ) := []
abbrev ws4031_4 := mkInpwA 27269529600 1478754304 ln4031_4 (inpA 4031)
abbrev pj4031_4 (k : ℕ) (s : St) : Bool := !noptF 27269529600 1478754304 25790775296 1048575 0 k s.ls s.pz s.ws
abbrev rs4031_4 : List St := (ws4031_4.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_4 : checkNodeS 27269529600 1478754304 25790775296 1048575 0 0 6 ln4031_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_4 : rs4031_4.all (pj4031_4 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_4 : SubRefuteFrom 27269529600 (inpA 4031) 6 := prove_submatAS nd4031_4 ball_nil chk4031_4
abbrev ln4031_Root : List (ℕ × ℕ) := [(53435433009,7), (956534841,8), (53435436096,7), (46903590912,8), (27269529600,7)]
abbrev ws4031_Root := mkInpwA 68719476735 2016188240 ln4031_Root (inpA 4031)
abbrev pj4031_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs4031_Root : List St := (ws4031_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4031) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647391590 13 l)).map (fun l => ⟨0,Nat.sub 647391590 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4031_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647391590 13 ln4031_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4031_Root : rs4031_Root.all (pj4031_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4031_Root : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := prove_rootFreeS nd4031_Root (bc ct4031_0 (bc ct4031_1 (bc ct4031_2 (bc ct4031_3 (bc ct4031_4 ball_nil))))) chk4031_Root

abbrev ln4063_0 : List (ℕ × ℕ) := []
abbrev ws4063_0 := mkInpwA 27269529625 1478754320 ln4063_0 (inpA 4063)
abbrev pj4063_0 (k : ℕ) (s : St) : Bool := !noptF 27269529625 1478754320 25790775305 68719476735 0 k s.ls s.pz s.ws
abbrev rs4063_0 : List St := (ws4063_0.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_0 : checkNodeS 27269529625 1478754320 25790775305 68719476735 0 0 7 ln4063_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_0 : rs4063_0.all (pj4063_0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_0 : SubRefuteFrom 27269529625 (inpA 4063) 7 := prove_submatAS nd4063_0 ball_nil chk4063_0
abbrev ln4063_1 : List (ℕ × ℕ) := []
abbrev ws4063_1 := mkInpwA 28998219483 1076663888 ln4063_1 (inpA 4063)
abbrev pj4063_1 (k : ℕ) (s : St) : Bool := !noptF 28998219483 1076663888 27921555595 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4063_1 : List St := (ws4063_1.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_1 : checkNodeS 28998219483 1076663888 27921555595 0xfffffffffffffffffffffffff 0 0 9 ln4063_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_1 : rs4063_1.all (pj4063_1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_1 : SubRefuteFrom 28998219483 (inpA 4063) 9 := prove_submatAS nd4063_1 ball_nil chk4063_1
abbrev ln4063_2 : List (ℕ × ℕ) := []
abbrev ws4063_2 := mkInpwA 29451202560 1479315456 ln4063_2 (inpA 4063)
abbrev pj4063_2 (k : ℕ) (s : St) : Bool := !noptF 29451202560 1479315456 27971887104 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4063_2 : List St := (ws4063_2.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_2 : checkNodeS 29451202560 1479315456 27971887104 0xffffffffffffffff 0 0 8 ln4063_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_2 : rs4063_2.all (pj4063_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_2 : SubRefuteFrom 29451202560 (inpA 4063) 8 := prove_submatAS nd4063_2 ball_nil chk4063_2
abbrev ln4063_3 : List (ℕ × ℕ) := []
abbrev ws4063_3 := mkInpwA 27263078425 1476431888 ln4063_3 (inpA 4063)
abbrev pj4063_3 (k : ℕ) (s : St) : Bool := !noptF 27263078425 1476431888 25786646537 68719476735 0 k s.ls s.pz s.ws
abbrev rs4063_3 : List St := (ws4063_3.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_3 : checkNodeS 27263078425 1476431888 25786646537 68719476735 0 0 7 ln4063_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_3 : rs4063_3.all (pj4063_3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_3 : SubRefuteFrom 27263078425 (inpA 4063) 7 := prove_submatAS nd4063_3 ball_nil chk4063_3
abbrev ln4063_4 : List (ℕ × ℕ) := []
abbrev ws4063_4 := mkInpwA 26850099225 1076101136 ln4063_4 (inpA 4063)
abbrev pj4063_4 (k : ℕ) (s : St) : Bool := !noptF 26850099225 1076101136 25773998089 1048575 0 k s.ls s.pz s.ws
abbrev rs4063_4 : List St := (ws4063_4.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_4 : checkNodeS 26850099225 1076101136 25773998089 1048575 0 0 5 ln4063_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_4 : rs4063_4.all (pj4063_4 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_4 : SubRefuteFrom 26850099225 (inpA 4063) 5 := prove_submatAS nd4063_4 ball_nil chk4063_4
abbrev ln4063_5 : List (ℕ × ℕ) := []
abbrev ws4063_5 := mkInpwA 49073544000 1744868160 ln4063_5 (inpA 4063)
abbrev pj4063_5 (k : ℕ) (s : St) : Bool := !noptF 49073544000 1744868160 47328675840 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4063_5 : List St := (ws4063_5.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_5 : checkNodeS 49073544000 1744868160 47328675840 0xffffffffffffffff 0 0 8 ln4063_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_5 : rs4063_5.all (pj4063_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_5 : SubRefuteFrom 49073544000 (inpA 4063) 8 := prove_submatAS nd4063_5 ball_nil chk4063_5
abbrev ln4063_6 : List (ℕ × ℕ) := []
abbrev ws4063_6 := mkInpwA 46903593664 1747714624 ln4063_6 (inpA 4063)
abbrev pj4063_6 (k : ℕ) (s : St) : Bool := !noptF 46903593664 1747714624 45155879040 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4063_6 : List St := (ws4063_6.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_6 : checkNodeS 46903593664 1747714624 45155879040 0xffffffffffffffff 0 0 8 ln4063_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_6 : rs4063_6.all (pj4063_6 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_6 : SubRefuteFrom 46903593664 (inpA 4063) 8 := prove_submatAS nd4063_6 ball_nil chk4063_6
abbrev ln4063_7 : List (ℕ × ℕ) := []
abbrev ws4063_7 := mkInpwA 55629843648 1879835712 ln4063_7 (inpA 4063)
abbrev pj4063_7 (k : ℕ) (s : St) : Bool := !noptF 55629843648 1879835712 53750007936 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4063_7 : List St := (ws4063_7.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_7 : checkNodeS 55629843648 1879835712 53750007936 0x7fffffffffffffff 0 0 8 ln4063_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_7 : rs4063_7.all (pj4063_7 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_7 : SubRefuteFrom 55629843648 (inpA 4063) 8 := prove_submatAS nd4063_7 ball_nil chk4063_7
abbrev ln4063_Root : List (ℕ × ℕ) := [(27269529625,8), (28998219483,10), (29451202560,9), (27263078425,8), (26850099225,6), (49073544000,9), (46903593664,9), (55629843648,9)]
abbrev ws4063_Root := mkInpwA 68719476735 2016188240 ln4063_Root (inpA 4063)
abbrev pj4063_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev rs4063_Root : List St := (ws4063_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4063) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160842894428389 13 l)).map (fun l => ⟨0,Nat.sub 160842894428389 (sumC l),l⟩)
abbrev raw4063_Root : List St := [⟨0,0x820821820820,[⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,4467839733760,0,4467839733760⟩,⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,17043457,0,17043457⟩,⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,4466782765057,0,4466782765057⟩,⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,1074003968,0,1074003968⟩,⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,16777280,0,16777280⟩,⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0,0,0⟩,⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,1090781185,0,1090781185⟩,⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,4466783031361,0,4466783031361⟩,⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,4398046511104,0,4398046511104⟩,⟨17452565520,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,69793218560,0,69793218560⟩,⟨34905131040,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,17043521,0,17043521⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma eq4063_Root : rs4063_Root = raw4063_Root := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4063_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160842894428389 13 ln4063_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4063_Root : rs4063_Root.all (pj4063_Root 13) = true := by
  rw [eq4063_Root]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4063_Root : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := prove_rootFreeS nd4063_Root (bc ct4063_0 (bc ct4063_1 (bc ct4063_2 (bc ct4063_3 (bc ct4063_4 (bc ct4063_5 (bc ct4063_6 (bc ct4063_7 ball_nil)))))))) chk4063_Root

abbrev ln4079_0 : List (ℕ × ℕ) := []
abbrev ws4079_0 := mkInpwA 44711448576 1744867328 ln4079_0 (inpA 4079)
abbrev pj4079_0 (k : ℕ) (s : St) : Bool := !noptF 44711448576 1744867328 42966581248 1048575 0 k s.ls s.pz s.ws
abbrev rs4079_0 : List St := (ws4079_0.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_0 : checkNodeS 44711448576 1744867328 42966581248 1048575 0 0 6 ln4079_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_0 : rs4079_0.all (pj4079_0 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_0 : SubRefuteFrom 44711448576 (inpA 4079) 6 := prove_submatAS nd4079_0 ball_nil chk4079_0
abbrev ln4079_1 : List (ℕ × ℕ) := []
abbrev ws4079_1 := mkInpwA 834931776 805569600 ln4079_1 (inpA 4079)
abbrev pj4079_1 (k : ℕ) (s : St) : Bool := !noptF 834931776 805569600 29362176 1048575 0 k s.ls s.pz s.ws
abbrev rs4079_1 : List St := (ws4079_1.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_1 : checkNodeS 834931776 805569600 29362176 1048575 0 0 6 ln4079_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_1 : rs4079_1.all (pj4079_1 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_1 : SubRefuteFrom 834931776 (inpA 4079) 6 := prove_submatAS nd4079_1 ball_nil chk4079_1
abbrev ln4079_2 : List (ℕ × ℕ) := []
abbrev ws4079_2 := mkInpwA 38177341440 1611399168 ln4079_2 (inpA 4079)
abbrev pj4079_2 (k : ℕ) (s : St) : Bool := !noptF 38177341440 1611399168 36565942272 1048575 0 k s.ls s.pz s.ws
abbrev rs4079_2 : List St := (ws4079_2.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_2 : checkNodeS 38177341440 1611399168 36565942272 1048575 0 0 6 ln4079_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_2 : rs4079_2.all (pj4079_2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_2 : SubRefuteFrom 38177341440 (inpA 4079) 6 := prove_submatAS nd4079_2 ball_nil chk4079_2
abbrev ln4079_3 : List (ℕ × ℕ) := []
abbrev ws4079_3 := mkInpwA 27269632000 1478791168 ln4079_3 (inpA 4079)
abbrev pj4079_3 (k : ℕ) (s : St) : Bool := !noptF 27269632000 1478791168 25790840832 34359738367 0 k s.ls s.pz s.ws
abbrev rs4079_3 : List St := (ws4079_3.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_3 : checkNodeS 27269632000 1478791168 25790840832 34359738367 0 0 7 ln4079_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_3 : rs4079_3.all (pj4079_3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_3 : SubRefuteFrom 27269632000 (inpA 4079) 7 := prove_submatAS nd4079_3 ball_nil chk4079_3
abbrev ln4079_4 : List (ℕ × ℕ) := []
abbrev ws4079_4 := mkInpwA 620910912 536875328 ln4079_4 (inpA 4079)
abbrev pj4079_4 (k : ℕ) (s : St) : Bool := !noptF 620910912 536875328 84035584 1048575 0 k s.ls s.pz s.ws
abbrev rs4079_4 : List St := (ws4079_4.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_4 : checkNodeS 620910912 536875328 84035584 1048575 0 0 6 ln4079_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_4 : rs4079_4.all (pj4079_4 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_4 : SubRefuteFrom 620910912 (inpA 4079) 6 := prove_submatAS nd4079_4 ball_nil chk4079_4
abbrev ln4079_Root : List (ℕ × ℕ) := [(44711448576,7), (834931776,7), (38177341440,7), (27269632000,8), (620910912,7)]
abbrev ws4079_Root := mkInpwA 68719476735 2016188240 ln4079_Root (inpA 4079)
abbrev pj4079_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs4079_Root : List St := (ws4079_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4079) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647391654 13 l)).map (fun l => ⟨0,Nat.sub 647391654 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4079_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647391654 13 ln4079_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4079_Root : rs4079_Root.all (pj4079_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4079_Root : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := prove_rootFreeS nd4079_Root (bc ct4079_0 (bc ct4079_1 (bc ct4079_2 (bc ct4079_3 (bc ct4079_4 ball_nil))))) chk4079_Root

abbrev ln4087_0 : List (ℕ × ℕ) := []
abbrev ws4087_0 := mkInpwA 920128896 805831936 ln4087_0 (inpA 4087)
abbrev pj4087_0 (k : ℕ) (s : St) : Bool := !noptF 920128896 805831936 114296960 34359738367 0 k s.ls s.pz s.ws
abbrev rs4087_0 : List St := (ws4087_0.sublists.filter (okRoot 34359738367 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4087_0 : checkNodeS 920128896 805831936 114296960 34359738367 0 0 8 ln4087_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4087_0 : rs4087_0.all (pj4087_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4087_0 : SubRefuteFrom 920128896 (inpA 4087) 8 := prove_submatAS nd4087_0 ball_nil chk4087_0
abbrev ln4087_Root : List (ℕ × ℕ) := [(920128896,9)]
abbrev ws4087_Root := mkInpwA 68719476735 2016188240 ln4087_Root (inpA 4087)
abbrev pj4087_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs4087_Root : List St := (ws4087_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4087) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 l)).map (fun l => ⟨0,Nat.sub 36 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4087_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 ln4087_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4087_Root : rs4087_Root.all (pj4087_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4087_Root : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := prove_rootFreeS nd4087_Root (bc ct4087_0 ball_nil) chk4087_Root

abbrev ln4091_0 : List (ℕ × ℕ) := []
abbrev ws4091_0 := mkInpwA 29451202560 1479315456 ln4091_0 (inpA 4091)
abbrev pj4091_0 (k : ℕ) (s : St) : Bool := !noptF 29451202560 1479315456 27971887104 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4091_0 : List St := (ws4091_0.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_0 : checkNodeS 29451202560 1479315456 27971887104 0xffffffffffffffff 0 0 8 ln4091_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_0 : rs4091_0.all (pj4091_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_0 : SubRefuteFrom 29451202560 (inpA 4091) 8 := prove_submatAS nd4091_0 ball_nil chk4091_0
abbrev ln4091_1 : List (ℕ × ℕ) := []
abbrev ws4091_1 := mkInpwA 453095451 402690064 ln4091_1 (inpA 4091)
abbrev pj4091_1 (k : ℕ) (s : St) : Bool := !noptF 453095451 402690064 50405387 34359738367 0 k s.ls s.pz s.ws
abbrev rs4091_1 : List St := (ws4091_1.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_1 : checkNodeS 453095451 402690064 50405387 34359738367 0 0 7 ln4091_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_1 : rs4091_1.all (pj4091_1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_1 : SubRefuteFrom 453095451 (inpA 4091) 7 := prove_submatAS nd4091_1 ball_nil chk4091_1
abbrev ln4091_2 : List (ℕ × ℕ) := []
abbrev ws4091_2 := mkInpwA 1006882620 939558672 ln4091_2 (inpA 4091)
abbrev pj4091_2 (k : ℕ) (s : St) : Bool := !noptF 1006882620 939558672 67323948 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4091_2 : List St := (ws4091_2.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_2 : checkNodeS 1006882620 939558672 67323948 0xffffffffffffffff 0 0 8 ln4091_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_2 : rs4091_2.all (pj4091_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_2 : SubRefuteFrom 1006882620 (inpA 4091) 8 := prove_submatAS nd4091_2 ball_nil chk4091_2
abbrev ln4091_3 : List (ℕ × ℕ) := []
abbrev ws4091_3 := mkInpwA 49073544000 1744868160 ln4091_3 (inpA 4091)
abbrev pj4091_3 (k : ℕ) (s : St) : Bool := !noptF 49073544000 1744868160 47328675840 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4091_3 : List St := (ws4091_3.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_3 : checkNodeS 49073544000 1744868160 47328675840 0xffffffffffffffff 0 0 8 ln4091_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_3 : rs4091_3.all (pj4091_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_3 : SubRefuteFrom 49073544000 (inpA 4091) 8 := prove_submatAS nd4091_3 ball_nil chk4091_3
abbrev ln4091_4 : List (ℕ × ℕ) := []
abbrev ws4091_4 := mkInpwA 822284337 805310480 ln4091_4 (inpA 4091)
abbrev pj4091_4 (k : ℕ) (s : St) : Bool := !noptF 822284337 805310480 16973857 1048575 0 k s.ls s.pz s.ws
abbrev rs4091_4 : List St := (ws4091_4.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_4 : checkNodeS 822284337 805310480 16973857 1048575 0 0 6 ln4091_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_4 : rs4091_4.all (pj4091_4 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_4 : SubRefuteFrom 822284337 (inpA 4091) 6 := prove_submatAS nd4091_4 ball_nil chk4091_4
abbrev ln4091_5 : List (ℕ × ℕ) := []
abbrev ws4091_5 := mkInpwA 98328 32784 ln4091_5 (inpA 4091)
abbrev pj4091_5 (k : ℕ) (s : St) : Bool := !noptF 98328 32784 65544 15 0 k s.ls s.pz s.ws
abbrev rs4091_5 : List St := (ws4091_5.sublists.filter (okRoot 15 0 0 3)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_5 : checkNodeS 98328 32784 65544 15 0 0 3 ln4091_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_5 : rs4091_5.all (pj4091_5 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_5 : SubRefuteFrom 98328 (inpA 4091) 3 := prove_submatAS nd4091_5 ball_nil chk4091_5
abbrev ln4091_6 : List (ℕ × ℕ) := []
abbrev ws4091_6 := mkInpwA 553783296 536875008 ln4091_6 (inpA 4091)
abbrev pj4091_6 (k : ℕ) (s : St) : Bool := !noptF 553783296 536875008 16908288 15 0 k s.ls s.pz s.ws
abbrev rs4091_6 : List St := (ws4091_6.sublists.filter (okRoot 15 0 0 3)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_6 : checkNodeS 553783296 536875008 16908288 15 0 0 3 ln4091_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_6 : rs4091_6.all (pj4091_6 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_6 : SubRefuteFrom 553783296 (inpA 4091) 3 := prove_submatAS nd4091_6 ball_nil chk4091_6
abbrev ln4091_7 : List (ℕ × ℕ) := []
abbrev ws4091_7 := mkInpwA 5058579 790544 ln4091_7 (inpA 4091)
abbrev pj4091_7 (k : ℕ) (s : St) : Bool := !noptF 5058579 790544 4268035 1048575 0 k s.ls s.pz s.ws
abbrev rs4091_7 : List St := (ws4091_7.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_7 : checkNodeS 5058579 790544 4268035 1048575 0 0 5 ln4091_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_7 : rs4091_7.all (pj4091_7 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_7 : SubRefuteFrom 5058579 (inpA 4091) 5 := prove_submatAS nd4091_7 ball_nil chk4091_7
abbrev ln4091_8 : List (ℕ × ℕ) := []
abbrev ws4091_8 := mkInpwA 6922264 2654224 ln4091_8 (inpA 4091)
abbrev pj4091_8 (k : ℕ) (s : St) : Bool := !noptF 6922264 2654224 4268040 65535 0 k s.ls s.pz s.ws
abbrev rs4091_8 : List St := (ws4091_8.sublists.filter (okRoot 65535 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_8 : checkNodeS 6922264 2654224 4268040 65535 0 0 5 ln4091_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_8 : rs4091_8.all (pj4091_8 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_8 : SubRefuteFrom 6922264 (inpA 4091) 5 := prove_submatAS nd4091_8 ball_nil chk4091_8
abbrev ln4091_Root : List (ℕ × ℕ) := [(29451202560,9), (453095451,8), (1006882620,9), (49073544000,9), (822284337,7), (98328,4), (553783296,4), (5058579,6), (6922264,6)]
abbrev ws4091_Root := mkInpwA 68719476735 2016188240 ln4091_Root (inpA 4091)
abbrev pj4091_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs4091_Root : List St := (ws4091_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4091) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x279e9a66924964 13 l)).map (fun l => ⟨0,Nat.sub 0x279e9a66924964 (sumC l),l⟩)
abbrev raw4091_Root : List St := [⟨0,0x21861860820820,[⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,68719738881,0,68719738881⟩,⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1041041000041,0,0x1041041000041⟩,⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,69810262080,0,69810262080⟩,⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1040040000000,0,0x1040040000000⟩,⟨67645734912,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x1041041001040,0,0x1041041001040⟩,⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x1000040001000,0,0x1000040001000⟩,⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,69810262016,0,69810262016⟩,⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1041041000041,0,0x1041041000041⟩,⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,4466782765056,0,4466782765056⟩,⟨17452565520,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,68719738880,0,68719738880⟩,⟨34905131040,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1040040000041,0,0x1040040000041⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma eq4091_Root : rs4091_Root = raw4091_Root := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4091_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x279e9a66924964 13 ln4091_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4091_Root : rs4091_Root.all (pj4091_Root 13) = true := by
  rw [eq4091_Root]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4091_Root : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := prove_rootFreeS nd4091_Root (bc ct4091_0 (bc ct4091_1 (bc ct4091_2 (bc ct4091_3 (bc ct4091_4 (bc ct4091_5 (bc ct4091_6 (bc ct4091_7 (bc ct4091_8 ball_nil))))))))) chk4091_Root

abbrev ln4093_0 : List (ℕ × ℕ) := []
abbrev ws4093_0 := mkInpwA 889412981 805311824 ln4093_0 (inpA 4093)
abbrev pj4093_0 (k : ℕ) (s : St) : Bool := !noptF 889412981 805311824 84101157 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4093_0 : List St := (ws4093_0.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_0 : checkNodeS 889412981 805311824 84101157 0x7fffffffffffffff 0 0 8 ln4093_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_0 : rs4093_0.all (pj4093_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_0 : SubRefuteFrom 889412981 (inpA 4093) 8 := prove_submatAS nd4093_0 ball_nil chk4093_0
abbrev ln4093_1 : List (ℕ × ℕ) := []
abbrev ws4093_1 := mkInpwA 49085156160 1747190592 ln4093_1 (inpA 4093)
abbrev pj4093_1 (k : ℕ) (s : St) : Bool := !noptF 49085156160 1747190592 47337965568 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4093_1 : List St := (ws4093_1.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_1 : checkNodeS 49085156160 1747190592 47337965568 0xffffffffffffffff 0 0 8 ln4093_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_1 : rs4093_1.all (pj4093_1 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_1 : SubRefuteFrom 49085156160 (inpA 4093) 8 := prove_submatAS nd4093_1 ball_nil chk4093_1
abbrev ln4093_2 : List (ℕ × ℕ) := []
abbrev ws4093_2 := mkInpwA 869010624 806093888 ln4093_2 (inpA 4093)
abbrev pj4093_2 (k : ℕ) (s : St) : Bool := !noptF 869010624 806093888 62916736 68719476735 0 k s.ls s.pz s.ws
abbrev rs4093_2 : List St := (ws4093_2.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_2 : checkNodeS 869010624 806093888 62916736 68719476735 0 0 7 ln4093_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_2 : rs4093_2.all (pj4093_2 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_2 : SubRefuteFrom 869010624 (inpA 4093) 7 := prove_submatAS nd4093_2 ball_nil chk4093_2
abbrev ln4093_3 : List (ℕ × ℕ) := []
abbrev ws4093_3 := mkInpwA 31625172800 1476433728 ln4093_3 (inpA 4093)
abbrev pj4093_3 (k : ℕ) (s : St) : Bool := !noptF 31625172800 1476433728 30148739072 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4093_3 : List St := (ws4093_3.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_3 : checkNodeS 31625172800 1476433728 30148739072 0x7fffffffffffffff 0 0 8 ln4093_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_3 : rs4093_3.all (pj4093_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_3 : SubRefuteFrom 31625172800 (inpA 4093) 8 := prove_submatAS nd4093_3 ball_nil chk4093_3
abbrev ln4093_4 : List (ℕ × ℕ) := []
abbrev ws4093_4 := mkInpwA 32220243870 2656016 ln4093_4 (inpA 4093)
abbrev pj4093_4 (k : ℕ) (s : St) : Bool := !noptF 32220243870 2656016 32217587854 0x7ffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4093_4 : List St := (ws4093_4.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_4 : checkNodeS 32220243870 2656016 32217587854 0x7ffffffffffffffffffffff 0 0 9 ln4093_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_4 : rs4093_4.all (pj4093_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_4 : SubRefuteFrom 32220243870 (inpA 4093) 9 := prove_submatAS nd4093_4 ball_nil chk4093_4
abbrev ln4093_5 : List (ℕ × ℕ) := []
abbrev ws4093_5 := mkInpwA 528222175 405538640 ln4093_5 (inpA 4093)
abbrev pj4093_5 (k : ℕ) (s : St) : Bool := !noptF 528222175 405538640 122683535 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4093_5 : List St := (ws4093_5.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 9)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_5 : checkNodeS 528222175 405538640 122683535 0xfffffffffffffffffffffffff 0 0 9 ln4093_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_5 : rs4093_5.all (pj4093_5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_5 : SubRefuteFrom 528222175 (inpA 4093) 9 := prove_submatAS nd4093_5 ball_nil chk4093_5
abbrev ln4093_6 : List (ℕ × ℕ) := []
abbrev ws4093_6 := mkInpwA 1573254 524544 ln4093_6 (inpA 4093)
abbrev pj4093_6 (k : ℕ) (s : St) : Bool := !noptF 1573254 524544 1048710 255 0 k s.ls s.pz s.ws
abbrev rs4093_6 : List St := (ws4093_6.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_6 : checkNodeS 1573254 524544 1048710 255 0 0 4 ln4093_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_6 : rs4093_6.all (pj4093_6 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_6 : SubRefuteFrom 1573254 (inpA 4093) 4 := prove_submatAS nd4093_6 ball_nil chk4093_6
abbrev ln4093_7 : List (ℕ × ℕ) := []
abbrev ws4093_7 := mkInpwA 3728256 2654976 ln4093_7 (inpA 4093)
abbrev pj4093_7 (k : ℕ) (s : St) : Bool := !noptF 3728256 2654976 1073280 1048575 0 k s.ls s.pz s.ws
abbrev rs4093_7 : List St := (ws4093_7.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_7 : checkNodeS 3728256 2654976 1073280 1048575 0 0 5 ln4093_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_7 : rs4093_7.all (pj4093_7 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_7 : SubRefuteFrom 3728256 (inpA 4093) 5 := prove_submatAS nd4093_7 ball_nil chk4093_7
abbrev ln4093_8 : List (ℕ × ℕ) := []
abbrev ws4093_8 := mkInpwA 738200332 671089408 ln4093_8 (inpA 4093)
abbrev pj4093_8 (k : ℕ) (s : St) : Bool := !noptF 738200332 671089408 67110924 65535 0 k s.ls s.pz s.ws
abbrev rs4093_8 : List St := (ws4093_8.sublists.filter (okRoot 65535 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_8 : checkNodeS 738200332 671089408 67110924 65535 0 0 5 ln4093_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_8 : rs4093_8.all (pj4093_8 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_8 : SubRefuteFrom 738200332 (inpA 4093) 5 := prove_submatAS nd4093_8 ball_nil chk4093_8
abbrev ln4093_Root : List (ℕ × ℕ) := [(889412981,9), (49085156160,9), (869010624,8), (31625172800,9), (32220243870,10), (528222175,10), (1573254,5), (3728256,6), (738200332,6)]
abbrev ws4093_Root := mkInpwA 68719476735 2016188240 ln4093_Root (inpA 4093)
abbrev pj4093_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs4093_Root : List St := (ws4093_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4093) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x279e88e3925924 13 l)).map (fun l => ⟨0,Nat.sub 0x279e88e3925924 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4093_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x279e88e3925924 13 ln4093_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4093_Root : rs4093_Root.all (pj4093_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4093_Root : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := prove_rootFreeS nd4093_Root (bc ct4093_0 (bc ct4093_1 (bc ct4093_2 (bc ct4093_3 (bc ct4093_4 (bc ct4093_5 (bc ct4093_6 (bc ct4093_7 (bc ct4093_8 ball_nil))))))))) chk4093_Root

abbrev ln4094_0 : List (ℕ × ℕ) := []
abbrev ws4094_0 := mkInpwA 6922266 2654224 ln4094_0 (inpA 4094)
abbrev pj4094_0 (k : ℕ) (s : St) : Bool := !noptF 6922266 2654224 4268042 1048575 0 k s.ls s.pz s.ws
abbrev rs4094_0 : List St := (ws4094_0.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_0 : checkNodeS 6922266 2654224 4268042 1048575 0 0 6 ln4094_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_0 : rs4094_0.all (pj4094_0 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_0 : SubRefuteFrom 6922266 (inpA 4094) 6 := prove_submatAS nd4094_0 ball_nil chk4094_0
abbrev ln4094_1 : List (ℕ × ℕ) := []
abbrev ws4094_1 := mkInpwA 26850099225 1076101136 ln4094_1 (inpA 4094)
abbrev pj4094_1 (k : ℕ) (s : St) : Bool := !noptF 26850099225 1076101136 25773998089 1048575 0 k s.ls s.pz s.ws
abbrev rs4094_1 : List St := (ws4094_1.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_1 : checkNodeS 26850099225 1076101136 25773998089 1048575 0 0 6 ln4094_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_1 : rs4094_1.all (pj4094_1 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_1 : SubRefuteFrom 26850099225 (inpA 4094) 6 := prove_submatAS nd4094_1 ball_nil chk4094_1
abbrev ln4094_2 : List (ℕ × ℕ) := []
abbrev ws4094_2 := mkInpwA 5058579 790544 ln4094_2 (inpA 4094)
abbrev pj4094_2 (k : ℕ) (s : St) : Bool := !noptF 5058579 790544 4268035 1048575 0 k s.ls s.pz s.ws
abbrev rs4094_2 : List St := (ws4094_2.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_2 : checkNodeS 5058579 790544 4268035 1048575 0 0 6 ln4094_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_2 : rs4094_2.all (pj4094_2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_2 : SubRefuteFrom 5058579 (inpA 4094) 6 := prove_submatAS nd4094_2 ball_nil chk4094_2
abbrev ln4094_3 : List (ℕ × ℕ) := []
abbrev ws4094_3 := mkInpwA 26843648025 1073778704 ln4094_3 (inpA 4094)
abbrev pj4094_3 (k : ℕ) (s : St) : Bool := !noptF 26843648025 1073778704 25769869321 1048575 0 k s.ls s.pz s.ws
abbrev rs4094_3 : List St := (ws4094_3.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_3 : checkNodeS 26843648025 1073778704 25769869321 1048575 0 0 6 ln4094_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_3 : rs4094_3.all (pj4094_3 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_3 : SubRefuteFrom 26843648025 (inpA 4094) 6 := prove_submatAS nd4094_3 ball_nil chk4094_3
abbrev ln4094_4 : List (ℕ × ℕ) := []
abbrev ws4094_4 := mkInpwA 834928689 805568528 ln4094_4 (inpA 4094)
abbrev pj4094_4 (k : ℕ) (s : St) : Bool := !noptF 834928689 805568528 29360161 1048575 0 k s.ls s.pz s.ws
abbrev rs4094_4 : List St := (ws4094_4.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_4 : checkNodeS 834928689 805568528 29360161 1048575 0 0 5 ln4094_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_4 : rs4094_4.all (pj4094_4 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_4 : SubRefuteFrom 834928689 (inpA 4094) 5 := prove_submatAS nd4094_4 ball_nil chk4094_4
abbrev ln4094_Root : List (ℕ × ℕ) := [(6922266,7), (26850099225,7), (5058579,7), (26843648025,7), (834928689,6)]
abbrev ws4094_Root := mkInpwA 68719476735 2016188240 ln4094_Root (inpA 4094)
abbrev pj4094_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev rs4094_Root : List St := (ws4094_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4094) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 664431014 13 l)).map (fun l => ⟨0,Nat.sub 664431014 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4094_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 664431014 13 ln4094_Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4094_Root : rs4094_Root.all (pj4094_Root 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4094_Root : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := prove_rootFreeS nd4094_Root (bc ct4094_0 (bc ct4094_1 (bc ct4094_2 (bc ct4094_3 (bc ct4094_4 ball_nil))))) chk4094_Root

abbrev ln4095_0 : List (ℕ × ℕ) := []
abbrev ws4095_0 := mkInpwA 16361718720 1210843968 ln4095_0 (inpA 4095)
abbrev pj4095_0 (k : ℕ) (s : St) : Bool := !noptF 16361718720 1210843968 15150874752 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4095_0 : List St := (ws4095_0.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_0 : checkNodeS 16361718720 1210843968 15150874752 0xffffffffffffffff 0 0 8 ln4095_0 = true := by decide +kernel
abbrev fixedW4095 : List W := [⟨960,16777215,0x101010101010101,16711422,0x101010101fefefe,0,0,0⟩,⟨3932160,0xffffff000000,0x202020202020202,0xfdfdfd000000,0x202fdfdfd020202,0,0,0⟩,⟨251658240,0xff000000000000,0x1c1c1c1c1c1c1c1c,0xe3000000000000,0x1ce31c1c1c1c1c1c,0,0,0⟩,⟨16106127360,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1090781248,0xff000000ff0000ff,0x404040404040404,0xfb000000fb0000fb,0xfb040404fb0404fb,0,0,0⟩,⟨2181562496,0xff00000000,0x2929292929292929,0xd600000000,0x292929d629292929,0,0,0⟩,⟨4363124992,65280,0x5252525252525252,44288,0x525252525252ad52,0,0,0⟩,⟨8726249984,0xffff0000ff0000,0x8080808080808080,0x7f7f00007f0000,0x807f7f80807f8080,0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma seedW4095 : ws4095_0 = fixedW4095 := by decide +kernel
abbrev fixedS4095 : List St := (fixedW4095.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma seedS4095 : rs4095_0 = fixedS4095 := by unfold rs4095_0 fixedS4095; rw [seedW4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_0 : (fixedS4095.take 3).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_3 : ((fixedS4095.drop 3).take 2).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_5 : ((fixedS4095.drop 5).take 1).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_6 : ((fixedS4095.drop 6).take 1).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_7 : ((fixedS4095.drop 7).take 3).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_10 : ((fixedS4095.drop 10).take 1).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_11 : ((fixedS4095.drop 11).take 1).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_12 : ((fixedS4095.drop 12).take 4).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_16 : ((fixedS4095.drop 16).take 3).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_19 : ((fixedS4095.drop 19).take 5).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segLeaf4095_24 : ((fixedS4095.drop 24).take 1).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endLeaf4095 : (fixedS4095.drop 25).all (pj4095_0 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeLeaf4095 : fixedS4095.all (pj4095_0 8) = true := (all_first fixedS4095 (pj4095_0 8) 3 segLeaf4095_0 (all_next fixedS4095 (pj4095_0 8) 3 2 segLeaf4095_3 (all_next fixedS4095 (pj4095_0 8) 5 1 segLeaf4095_5 (all_next fixedS4095 (pj4095_0 8) 6 1 segLeaf4095_6 (all_next fixedS4095 (pj4095_0 8) 7 3 segLeaf4095_7 (all_next fixedS4095 (pj4095_0 8) 10 1 segLeaf4095_10 (all_next fixedS4095 (pj4095_0 8) 11 1 segLeaf4095_11 (all_next fixedS4095 (pj4095_0 8) 12 4 segLeaf4095_12 (all_next fixedS4095 (pj4095_0 8) 16 3 segLeaf4095_16 (all_next fixedS4095 (pj4095_0 8) 19 5 segLeaf4095_19 (all_next fixedS4095 (pj4095_0 8) 24 1 segLeaf4095_24 endLeaf4095)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_0 : rs4095_0.all (pj4095_0 8) = true := by rw [seedS4095]; exact wholeLeaf4095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_0 : SubRefuteFrom 16361718720 (inpA 4095) 8 := prove_submatAS nd4095_0 ball_nil chk4095_0
abbrev ln4095_1 : List (ℕ × ℕ) := []
abbrev ws4095_1 := mkInpwA 27263078425 1476431888 ln4095_1 (inpA 4095)
abbrev pj4095_1 (k : ℕ) (s : St) : Bool := !noptF 27263078425 1476431888 25786646537 68719476735 0 k s.ls s.pz s.ws
abbrev rs4095_1 : List St := (ws4095_1.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_1 : checkNodeS 27263078425 1476431888 25786646537 68719476735 0 0 7 ln4095_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_1 : rs4095_1.all (pj4095_1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_1 : SubRefuteFrom 27263078425 (inpA 4095) 7 := prove_submatAS nd4095_1 ball_nil chk4095_1
abbrev ln4095_2 : List (ℕ × ℕ) := []
abbrev ws4095_2 := mkInpwA 869010624 806093888 ln4095_2 (inpA 4095)
abbrev pj4095_2 (k : ℕ) (s : St) : Bool := !noptF 869010624 806093888 62916736 68719476735 0 k s.ls s.pz s.ws
abbrev rs4095_2 : List St := (ws4095_2.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_2 : checkNodeS 869010624 806093888 62916736 68719476735 0 0 7 ln4095_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_2 : rs4095_2.all (pj4095_2 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_2 : SubRefuteFrom 869010624 (inpA 4095) 7 := prove_submatAS nd4095_2 ball_nil chk4095_2
abbrev ln4095_3 : List (ℕ × ℕ) := []
abbrev ws4095_3 := mkInpwA 460173339 405573648 ln4095_3 (inpA 4095)
abbrev pj4095_3 (k : ℕ) (s : St) : Bool := !noptF 460173339 405573648 54599691 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs4095_3 : List St := (ws4095_3.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_3 : checkNodeS 460173339 405573648 54599691 0xffffffffffffffff 0 0 8 ln4095_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_3 : rs4095_3.all (pj4095_3 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_3 : SubRefuteFrom 460173339 (inpA 4095) 8 := prove_submatAS nd4095_3 ball_nil chk4095_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_4 : SubRefuteFrom 1022365500 (inpA 4095) 8 := transportA (M' := 16361718720) (A' := inpA 4095) [(28,21),(4,18),(2,20),(29,19),(10,9),(9,6),(11,7),(22,33),(21,30),(20,32),(23,31),(4,27),(3,24),(2,26),(5,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ct4095_0
abbrev ln4095_5 : List (ℕ × ℕ) := []
abbrev ws4095_5 := mkInpwA 7866270 2623248 ln4095_5 (inpA 4095)
abbrev pj4095_5 (k : ℕ) (s : St) : Bool := !noptF 7866270 2623248 5243022 68719476735 0 k s.ls s.pz s.ws
abbrev rs4095_5 : List St := (ws4095_5.sublists.filter (okRoot 68719476735 0 0 6)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_5 : checkNodeS 7866270 2623248 5243022 68719476735 0 0 6 ln4095_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_5 : rs4095_5.all (pj4095_5 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_5 : SubRefuteFrom 7866270 (inpA 4095) 6 := prove_submatAS nd4095_5 ball_nil chk4095_5
abbrev ln4095_6 : List (ℕ × ℕ) := []
abbrev ws4095_6 := mkInpwA 620910912 536875328 ln4095_6 (inpA 4095)
abbrev pj4095_6 (k : ℕ) (s : St) : Bool := !noptF 620910912 536875328 84035584 1048575 0 k s.ls s.pz s.ws
abbrev rs4095_6 : List St := (ws4095_6.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_6 : checkNodeS 620910912 536875328 84035584 1048575 0 0 5 ln4095_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_6 : rs4095_6.all (pj4095_6 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_6 : SubRefuteFrom 620910912 (inpA 4095) 5 := prove_submatAS nd4095_6 ball_nil chk4095_6
abbrev ln4095_7 : List (ℕ × ℕ) := []
abbrev ws4095_7 := mkInpwA 44711448576 1744867328 ln4095_7 (inpA 4095)
abbrev pj4095_7 (k : ℕ) (s : St) : Bool := !noptF 44711448576 1744867328 42966581248 1048575 0 k s.ls s.pz s.ws
abbrev rs4095_7 : List St := (ws4095_7.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_7 : checkNodeS 44711448576 1744867328 42966581248 1048575 0 0 5 ln4095_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_7 : rs4095_7.all (pj4095_7 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_7 : SubRefuteFrom 44711448576 (inpA 4095) 5 := prove_submatAS nd4095_7 ball_nil chk4095_7
abbrev ln4095_8 : List (ℕ × ℕ) := []
abbrev ws4095_8 := mkInpwA 44711283264 1744831040 ln4095_8 (inpA 4095)
abbrev pj4095_8 (k : ℕ) (s : St) : Bool := !noptF 44711283264 1744831040 42966452224 1048575 0 k s.ls s.pz s.ws
abbrev rs4095_8 : List St := (ws4095_8.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_8 : checkNodeS 44711283264 1744831040 42966452224 1048575 0 0 5 ln4095_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_8 : rs4095_8.all (pj4095_8 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_8 : SubRefuteFrom 44711283264 (inpA 4095) 5 := prove_submatAS nd4095_8 ball_nil chk4095_8
abbrev ln4095_9 : List (ℕ × ℕ) := []
abbrev ws4095_9 := mkInpwA 851971200 805831680 ln4095_9 (inpA 4095)
abbrev pj4095_9 (k : ℕ) (s : St) : Bool := !noptF 851971200 805831680 46139520 1048575 0 k s.ls s.pz s.ws
abbrev rs4095_9 : List St := (ws4095_9.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_9 : checkNodeS 851971200 805831680 46139520 1048575 0 0 5 ln4095_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_9 : rs4095_9.all (pj4095_9 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_9 : SubRefuteFrom 851971200 (inpA 4095) 5 := prove_submatAS nd4095_9 ball_nil chk4095_9
abbrev ln4095_10 : List (ℕ × ℕ) := []
abbrev ws4095_10 := mkInpwA 26843648025 1073778704 ln4095_10 (inpA 4095)
abbrev pj4095_10 (k : ℕ) (s : St) : Bool := !noptF 26843648025 1073778704 25769869321 1048575 0 k s.ls s.pz s.ws
abbrev rs4095_10 : List St := (ws4095_10.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0,Nat.sub 0 (sumC l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_10 : checkNodeS 26843648025 1073778704 25769869321 1048575 0 0 5 ln4095_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_10 : rs4095_10.all (pj4095_10 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_10 : SubRefuteFrom 26843648025 (inpA 4095) 5 := prove_submatAS nd4095_10 ball_nil chk4095_10
abbrev ln4095_Root : List (ℕ × ℕ) := [(16361718720,9), (27263078425,8), (869010624,8), (460173339,9), (1022365500,9), (7866270,7), (620910912,6), (44711448576,6), (44711283264,6), (851971200,6), (26843648025,6)]
abbrev ws4095_Root := mkInpwA 68719476735 2016188240 ln4095_Root (inpA 4095)
abbrev pj4095_Root (k : ℕ) (s : St) : Bool := !noptF 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs4095_Root : List St := (ws4095_Root.sublists.filter (fun l => reqIn 68719476735 (inpA 4095) l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x279e79e79a4925964 13 l)).map (fun l => ⟨0,Nat.sub 0x279e79e79a4925964 (sumC l),l⟩)
abbrev raw4095_Root : List St := [⟨0,0x21861861860820820,[⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x41041000001001,0,0x41041000001001⟩,⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1000040000040040,0,0x1000040000040040⟩,⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x41000041001001,0,0x41000041001001⟩,⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x1001041000000040,0,0x1001041000000040⟩,⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1000000040000000,0,0x1000000040000000⟩,⟨67645734912,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x40001041041000,0,0x40001041041000⟩,⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x40000041000000,0,0x40000041000000⟩,⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x1001041001000040,0,0x1001041001000040⟩,⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1041040000041040,0,0x1041040000041040⟩,⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x40001000001000,0,0x40001000001000⟩,⟨17452565520,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x1041000000001,0,0x1041000000001⟩,⟨34905131040,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1000000040040041,0,0x1000000040040041⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma eq4095_Root : rs4095_Root = raw4095_Root := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd4095_Root : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x279e79e79a4925964 13 ln4095_Root = true := by decide +kernel
abbrev firstW4095 : List W := [⟨1056964671,0x3ffffffffffffffff00000000000000000000000000000000000000000000000003fffff,0x7007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f,0x3e3fe0f8ff83e3fe000000000000000000000000000000000000000000000000003e3fe0,0x7007fe3fe0f8ff83e3fe007007c1c01f07007c1c01f07007c1c01f07007c1c01f07007fe3fe0,0,0,0⟩,⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1000000040000000,0,0x1000000040000000⟩,⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1000040000040040,0,0x1000040000040040⟩,⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x41000041001001,0,0x41000041001001⟩,⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x1001041000000040,0,0x1001041000000040⟩,⟨67645734912,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x40001041041000,0,0x40001041041000⟩,⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x40000041000000,0,0x40000041000000⟩,⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x1001041001000040,0,0x1001041001000040⟩,⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1041040000041040,0,0x1041040000041040⟩,⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x40001000001000,0,0x40001000001000⟩,⟨17452565520,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x1041000000001,0,0x1041000000001⟩,⟨34905131040,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1000000040040041,0,0x1000000040040041⟩,⟨1090785407,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffffffff,0x1007c0401f01007c0401f01007c0401f01007c0401f01007c0401f01007c0401f01007c0401f,0xfeff80000000000000000000000000000feff8000000feff800000000000000000feff83fbfe0,0xfeff800401f01007c0401f01007c0401ffeff800401ffeff800401f01007c0401ffeff83fbfe0,0x40000000000000,0,0x40000000000000⟩,⟨2181570751,0x3fffff000000000000000000000000000000000000003fffff,0xa02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf,0x3d7f40000000000000000000000000000000000000003d7f40,0xa02fc280bf0a02fc280bf0a02ffd7f400a02fc280bf0a02fc280bf0a02fc280bf0a02ffd7f40,0x1041000000000,0,0x1041000000000⟩,⟨4363141439,0x3fffff000003fffff,0x14247c5091f14247c5091f14247c5091f14247c5091f14247c5091f14247c5091f14247c5091f,0x3af6e0000003af6e0,0x14247c5091f14247c5091f14247c5091f14247c5091f14247c5091f14247faf6e014247faf6e0,0x41040000001000,0,0x41040000001000⟩,⟨8726282815,0x3ffffffffffc00000000003fffff00000000000fffffc00000000003fffff,0x20007c8001f20007c8001f20007c8001f20007c8001f20007c8001f20007c8001f20007c8001f,0x37ffe0dfff80000000000037ffe000000000000dfff80000000000037ffe0,0x20007c8001f20007f7ffe0dfff808001f20007f7ffe020007c8001fdfff808001f20007f7ffe0,0x40001000001000,0,0x40001000001000⟩,⟨17452565567,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40487d0121f40487d0121f40487d0121f40487d0121f40487d0121f40487d0121f40487d0121f,0xbfb780000000000000000000000000000000002fede000000000000000002fede0,0x40487d0121fbfb7810121f40487d0121f40487d0121f40487efede040487d0121f40487efede0,0x1041000000001,0,0x1041000000001⟩,⟨34905131071,0x3fffff0000000000000000000000000000000000000000000000000000000000003fffff,0x80917e0245f80917e0245f80917e0245f80917e0245f80917e0245f80917e0245f80917e0245f,0x1fdba00000000000000000000000000000000000000000000000000000000000001fdba0,0x80917dfdba080917e0245f80917e0245f80917e0245f80917e0245f80917e0245f80917dfdba0,1,0,1⟩,⟨1090789313,0xfffffc000000000000000000000000000fffffc00000fffffffffffffffffffffffffffc00000,0x1018404061010184040610101840406101018404061010184040610101840406101018404061,0xfefe78000000000000000000000000000fefe7800000fefe7bfbf9efefe7bfbf9efefe7800000,0xfefe78040610101840406101018404061fefe7804061fefe7bfbf9efefe7bfbf9efefe7804061,0,0,0⟩,⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x41041000001001,0,0x41041000001001⟩,⟨2181574594,0x3fffff00000000000000003fffffffffffffffffffffc00000,0xa0388280e20a0388280e20a0388280e20a0388280e20a0388280e20a0388280e20a0388280e2,0x3d7f1d00000000000000003d7f1df5fc77d7f1df5fc7400000,0xa0388280e20a0388280e20a038bd7f1d0a0388280e20a038bd7f1df5fc77d7f1df5fc74280e2,0x1000040000000040,0,0x1000040000000040⟩,⟨4363145156,0x3fffffffffffffffffffffc00000,0x14259050964142590509641425905096414259050964142590509641425905096414259050964,0x3af69bebda6faf69bebda6c00000,0x14259050964142590509641425905096414259050964142593af69bebda6faf69bebda6c50964,0x1000040000040040,0,0x1000040000040040⟩,⟨8726286280,0x3ffffffffffc00000000003fffff000003fffffffffffffffffffffc00000,0x2001a0800682001a0800682001a0800682001a0800682001a0800682001a0800682001a080068,0x37ff97dffe5c000000000037ff970000037ff97dffe5f7ff97dffe5c00000,0x2001a0800682001a37ff97dffe5c800682001a37ff972001a37ff97dffe5f7ff97dffe5c80068,0,0,0⟩,⟨17452568528,0xfffffc000000000000000000000000000000003fffffffffffffffffffffffffff,0x40498101260404981012604049810126040498101260404981012604049810126040498101260,0xbfb67c000000000000000000000000000000002fed9fbfb67efed9fbfb67efed9f,0x40498101260bfb67d012604049810126040498101260404982fed9fbfb67efed9fbfb67efed9f,0x40000000000,0,0x40000000000⟩,⟨34905133024,0x3fffff000000000000000000000000000000000000003fffffffffffffffffffffc00000,0x8091c2024708091c2024708091c2024708091c2024708091c2024708091c2024708091c202470,0x1fdb8f000000000000000000000000000000000000001fdb8f7f6e3dfdb8f7f6e3c00000,0x8091c1fdb8f8091c2024708091c2024708091c2024708091c1fdb8f7f6e3dfdb8f7f6e3e02470,0x1000000000040040,0,0x1000000000040040⟩,⟨1091039297,0xfffffc000000000000000000000000000ffffffffffffffffc0000000000000000fffffc00000,0x11e0404781011e0404781011e0404781011e0404781011e0404781011e0404781011e0404781,0xfee1f8000000000000000000000000000fee1fbfb87efee1f80000000000000000fee1f800000,0xfee1f804781011e0404781011e0404781fee1fbfb87efee1f804781011e0404781fee1f804781,0x40000041000000,0,0x40000041000000⟩,⟨2181820546,0x3fffff000003ffffffffffc000000000000000000000000000,0xa1e88287a20a1e88287a20a1e88287a20a1e88287a20a1e88287a20a1e88287a20a1e88287a2,0x3d785d000003d785df5e174000000000000000000000000000,0xa1e88287a20a1e88287a20a1e8bd785d0a1e8bd785df5e174287a20a1e88287a20a1e88287a2,0x1000001000000,0,0x1000001000000⟩,⟨4363383044,0x3ffffffffffc00000000003fffff00000000000,0x143e1050f84143e1050f84143e1050f84143e1050f84143e1050f84143e1050f84143e1050f84,0x3af07bebc1ec00000000003af07b00000000000,0x143e1050f84143e1050f84143e1050f84143e13af07bebc1ec50f84143e13af07b143e1050f84,0x41000000001000,0,0x41000000001000⟩,⟨8726508040,0x3ffffffffffc00000000003ffffffffffc00000fffffc0000000000000000,0x201e2080788201e2080788201e2080788201e2080788201e2080788201e2080788201e2080788,0x37f877dfe1dc000000000037f877dfe1dc00000dfe1dc0000000000000000,0x201e2080788201e237f877dfe1dc80788201e237f877dfe1dc80788dfe1dc80788201e2080788,0x40000000001000,0,0x40000000001000⟩,⟨17452758032,0xfffffc0000000000000000000003ffffffffffffffff00000000000000003fffff,0x405e0101780405e0101780405e0101780405e0101780405e0101780405e0101780405e0101780,0xbfa1fc0000000000000000000002fe87fbfa1fefe87f00000000000000002fe87f,0x405e0101780bfa1fd01780405e0101780405e02fe87fbfa1fefe87f405e0101780405e02fe87f,0x1000000000001,0,0x1000000000001⟩,⟨34905258016,0x3fffff0000000000000000000000000003ffffffffffc000000000000000000000000000,0x809f42027d0809f42027d0809f42027d0809f42027d0809f42027d0809f42027d0809f42027d0,0x1fd82f0000000000000000000000000001fd82f7f60bc000000000000000000000000000,0x809f41fd82f809f42027d0809f42027d0809f41fd82f7f60be027d0809f42027d0809f42027d0,1073741825,0,1073741825⟩,⟨1107038273,0xfffffc0000000000000000ffffffffffffffffc00000fffffc0000000000000000fffffc00000,0x1e0040780101e0040780101e0040780101e0040780101e0040780101e0040780101e00407801,0xfe1ff80000000000000000fe1ffbf87fefe1ff800000fe1ff80000000000000000fe1ff800000,0xfe1ff80780101e00407801fe1ffbf87fefe1ff807801fe1ff80780101e00407801fe1ff807801,0,0,0⟩,⟨2197561474,0xffffffffffffffffc00000000000000000000000000000000000000,0xae2882b8a20ae2882b8a20ae2882b8a20ae2882b8a20ae2882b8a20ae2882b8a20ae2882b8a2,0xf51d77d475df51d7400000000000000000000000000000000000000,0xae2882b8a20ae2882b8a2f51d77d475df51d742b8a20ae2882b8a20ae2882b8a20ae2882b8a2,0x1001041000000040,0,0x1001041000000040⟩,⟨4378607876,0xffffffffffffffffc0000000000000000000003fffff00000000000,0x14e4105390414e4105390414e4105390414e4105390414e4105390414e4105390414e41053904,0xeb1befac6fbeb1bec0000000000000000000003ac6fb00000000000,0x14e4105390414e41053904eb1befac6fbeb1bec5390414e4105390414e413ac6fb14e41053904,0x1001040000000040,0,0x1001040000000040⟩,⟨8740700680,0x3fffffffffffffffffffffffffff00000000000fffffc0000000000000000,0x20e0208380820e0208380820e0208380820e0208380820e0208380820e0208380820e02083808,0x37c7f7df1fdf7c7f7df1fdf7c7f700000000000df1fdc0000000000000000,0x20e0208380820e0237c7f7df1fdf7c7f7df1fdf7c7f720e02083808df1fdc8380820e02083808,68719476736,0,68719476736⟩,⟨17464886288,0xfffffc00000ffffffffffffffffc00000000003fffff00000000000000003fffff,0x40e80103a0040e80103a0040e80103a0040e80103a0040e80103a0040e80103a0040e80103a00,0xbf17fc00000bf17fefc5ffbf17fc00000000002fc5ff00000000000000002fc5ff,0x40e80103a00bf17fd03a00bf17fefc5ffbf17fd03a0040e802fc5ff40e80103a0040e802fc5ff,0x1041000000000,0,0x1041000000000⟩,⟨34913257504,0x3fffff00000000000ffffffffffffffffc00000000000000000000000000000000000000,0x80f14203c5080f14203c5080f14203c5080f14203c5080f14203c5080f14203c5080f14203c50,0x1fc3af000000000007f0ebdfc3af7f0ebc00000000000000000000000000000000000000,0x80f141fc3af80f14203c507f0ebdfc3af7f0ebe03c5080f14203c5080f14203c5080f14203c50,0x1000000000000040,0,0x1000000000000040⟩,⟨2130972737,0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000fffffc00000,0x700041c0010700041c0010700041c0010700041c0010700041c0010700041c0010700041c001,0xf8fffbe3ffef8fffbe3ffe00000000000f8fff800000f8fff80000000000000000f8fff800000,0xf8fffbe3ffef8fffbe3ffe0700041c001f8fff81c001f8fff81c0010700041c001f8fff81c001,1073741824,0,1073741824⟩,⟨3204980866,0x3ffffffffffffffff000003fffff00000000000000000000000000000000000000000000,0xf02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x3c3f5df0fd77c3f5d000003c3f5d00000000000000000000000000000000000000000000,0xf028bc3f5df0fd77c3f5d0f028bc3f5d0f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x1000000000000000,0,0x1000000000000000⟩,⟨5352997124,0x3ffffffffffffffff000000000000000000000000000000000000003fffff00000000000,0x1724105c9041724105c9041724105c9041724105c9041724105c9041724105c9041724105c904,0x3a36fbe8dbefa36fb000000000000000000000000000000000000003a36fb00000000000,0x172413a36fbe8dbefa36fb1724105c9041724105c9041724105c904172413a36fb1724105c904,0x1000000000000000,0,0x1000000000000000⟩,⟨9649029640,0x3fffffffffffffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x2700209c0082700209c0082700209c0082700209c0082700209c0082700209c0082700209c008,0x363ff7d8ffdf63ff7d8ffdc0000000000363ff700000000000d8ffdc0000000000000000,0x27002363ff7d8ffdf63ff7d8ffdc9c00827002363ff72700209c008d8ffdc9c0082700209c008,0,0,0⟩,⟨18241094672,0x3ffffffffffffffff0000000000000000000000000003fffff00000000000000003fffff,0x4748011d2004748011d2004748011d2004748011d2004748011d2004748011d2004748011d200,0x2e2dffb8b7fee2dff0000000000000000000000000002e2dff00000000000000002e2dff,0x474802e2dffb8b7fee2dff4748011d2004748011d200474802e2dff4748011d200474802e2dff,0,0,0⟩,⟨35425224736,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x8791421e4508791421e4508791421e4508791421e4508791421e4508791421e4508791421e450,0x1e1baf786ebde1baf0000000000000000000000000000000000000000000000000000000,0x879141e1baf786ebde1baf8791421e4508791421e4508791421e4508791421e4508791421e450,0x1000000040000000,0,0x1000000040000000⟩,⟨67662778433,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0xf90007e4001f90007e4001f90007e4001f90007e4001f90007e4001f90007e4001f90007e4001,0x6fff800000000000000000000000000006fff80000006fff8000000000000000006fff800000,0x6fffbe4001f90007e4001f90007e400106fffbe400106fffbe4001f90007e400106fffbe4001,0x40000041000000,0,0x40000041000000⟩,⟨67679821954,0xfffffc0000000000000000000003fffff00000000000000000000000000000000000000000000,0xfa028be80a2fa028be80a2fa028be80a2fa028be80a2fa028be80a2fa028be80a2fa028be80a2,0x5fd74000000000000000000000017f5d00000000000000000000000000000000000000000000,0x5fd77e80a2fa028be80a2fa028817f5dfa028be80a2fa028be80a2fa028be80a2fa028be80a2,68736253952,0,68736253952⟩,⟨67713908996,0xfffffc0000000000000000000000000000000000000000000000000000003fffff00000000000,0xfc2413f0904fc2413f0904fc2413f0904fc2413f0904fc2413f0904fc2413f0904fc2413f0904,0x3dbec00000000000000000000000000000000000000000000000000000000f6fb00000000000,0x3dbeff0904fc2413f0904fc2413f0904fc2413f0904fc2413f0904fc24100f6fbfc2413f0904,0x40000000041000,0,0x40000000041000⟩,⟨67782083080,0xfffffc00000000003ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0xf80023e0008f80023e0008f80023e0008f80023e0008f80023e0008f80023e0008f80023e0008,0x7ffdc000000000001fff707ffdc000000000001fff70000000000007ffdc0000000000000000,0x7ffdfe0008f800201fff707ffdfe0008f800201fff7f80023e000807ffdfe0008f80023e0008,0x40001000001000,0,0x40001000001000⟩,⟨67918431248,0xfffffc00000fffffc000000000000000000000000000000003fffff00000000000000003fffff,0xf84803e1200f84803e1200f84803e1200f84803e1200f84803e1200f84803e1200f84803e1200,0x7b7fc0000007b7fc0000000000000000000000000000000001edff000000000000000001edff,0x7b7ffe120007b7ffe1200f84803e1200f84803e1200f848001edfff84803e1200f848001edff,68719476736,0,68719476736⟩,⟨68191127584,0xfffffffffff000000000000000000000000000000000000000000000000000000000000000000,0xf89143e2450f89143e2450f89143e2450f89143e2450f89143e2450f89143e2450f89143e2450,0x76ebc1dbaf000000000000000000000000000000000000000000000000000000000000000000,0x76ebc1dbaff89143e2450f89143e2450f89143e2450f89143e2450f89143e2450f89143e2450,1074003968,0,1074003968⟩,⟨67662512127,0xfffffc0000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xf8ffffe3ffff8ffffe3ffff8ffffe3ffff8ffffe3ffff8ffffe3ffff8ffffe3ffff8ffffe3fff,0x7000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0,0x1000000040000000,0x1000000040000000⟩]
abbrev firstS4095 (ls pz : ℕ) (ids : List ℕ) : St := ⟨ls,pz,ids.map (fun i => firstW4095.getD i default)⟩
abbrev fixedKids4095 : List St := [firstS4095 1056964671 0x20861861820820820 [0,1,2,3,4,5,6,7,8,9,10,11],firstS4095 1090785407 0x21861861860820820 [12,2,3,4,1,5,7,8,9,10,11],firstS4095 2181570751 0x21861861860820820 [13,2,3,4,1,5,6,8,9,10,11],firstS4095 4363141439 0x21861861860820820 [14,2,3,4,1,5,6,7,9,10,11],firstS4095 8726282815 0x21861861860820820 [15,2,3,4,1,5,6,7,8,10,11],firstS4095 17452565567 0x21861861860820820 [16,2,3,4,1,5,6,7,8,9,11],firstS4095 34905131071 0x21861861860820820 [17,2,3,4,1,5,6,7,8,9,10],firstS4095 1090789313 0x21861861860820820 [18,19,3,4,1,5,7,8,9,10,11],firstS4095 2181574594 0x21861861860820820 [20,19,3,4,1,5,6,8,9,10,11],firstS4095 4363145156 0x21861861860820820 [21,19,3,4,1,5,6,7,9,10,11],firstS4095 8726286280 0x21861861860820820 [22,19,3,4,1,5,6,7,8,10,11],firstS4095 17452568528 0x21861861860820820 [23,19,3,4,1,5,6,7,8,9,11],firstS4095 34905133024 0x21861861860820820 [24,19,3,4,1,5,6,7,8,9,10],firstS4095 1091039297 0x21861861860820820 [25,19,2,4,1,5,7,8,9,10,11],firstS4095 2181820546 0x21861861860820820 [26,19,2,4,1,5,6,8,9,10,11],firstS4095 4363383044 0x21861861860820820 [27,19,2,4,1,5,6,7,9,10,11],firstS4095 8726508040 0x21861861860820820 [28,19,2,4,1,5,6,7,8,10,11],firstS4095 17452758032 0x21861861860820820 [29,19,2,4,1,5,6,7,8,9,11],firstS4095 34905258016 0x21861861860820820 [30,19,2,4,1,5,6,7,8,9,10],firstS4095 1107038273 0x21861861860820820 [31,19,2,3,1,5,7,8,9,10,11],firstS4095 2197561474 0x21861861860820820 [32,19,2,3,1,5,6,8,9,10,11],firstS4095 4378607876 0x21861861860820820 [33,19,2,3,1,5,6,7,9,10,11],firstS4095 8740700680 0x21861861860820820 [34,19,2,3,1,5,6,7,8,10,11],firstS4095 17464886288 0x21861861860820820 [35,19,2,3,1,5,6,7,8,9,11],firstS4095 34913257504 0x21861861860820820 [36,19,2,3,1,5,6,7,8,9,10],firstS4095 2130972737 0x21861861860820820 [37,19,2,3,4,5,7,8,9,10,11],firstS4095 2130972737 0x20861861820820820 [37,1,19,2,3,4,5,7,8,9,10,11],firstS4095 3204980866 0x21861861860820820 [38,19,2,3,4,5,6,8,9,10,11],firstS4095 3204980866 0x20861861820820820 [38,1,19,2,3,4,5,6,8,9,10,11],firstS4095 5352997124 0x21861861860820820 [39,19,2,3,4,5,6,7,9,10,11],firstS4095 5352997124 0x20861861820820820 [39,1,19,2,3,4,5,6,7,9,10,11],firstS4095 9649029640 0x21861861860820820 [40,19,2,3,4,5,6,7,8,10,11],firstS4095 9649029640 0x20861861820820820 [40,1,19,2,3,4,5,6,7,8,10,11],firstS4095 18241094672 0x21861861860820820 [41,19,2,3,4,5,6,7,8,9,11],firstS4095 18241094672 0x20861861820820820 [41,1,19,2,3,4,5,6,7,8,9,11],firstS4095 35425224736 0x21861861860820820 [42,19,2,3,4,5,6,7,8,9,10],firstS4095 35425224736 0x20861861820820820 [42,1,19,2,3,4,5,6,7,8,9,10],firstS4095 67662778433 0x21861861860820820 [43,19,2,3,4,1,7,8,9,10,11],firstS4095 67679821954 0x21861861860820820 [44,19,2,3,4,1,6,8,9,10,11],firstS4095 67713908996 0x21861861860820820 [45,19,2,3,4,1,6,7,9,10,11],firstS4095 67782083080 0x21861861860820820 [46,19,2,3,4,1,6,7,8,10,11],firstS4095 67918431248 0x21861861860820820 [47,19,2,3,4,1,6,7,8,9,11],firstS4095 68191127584 0x21861861860820820 [48,19,2,3,4,1,6,7,8,9,10],firstS4095 67662512127 0x20861861820820820 [49,19,2,3,4,5,6,7,8,9,10,11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma firstEq4095 : raw4095_Root.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 12) = fixedKids4095 := by decide +kernel
abbrev part4095_0 := (fixedKids4095.take 1)
abbrev subs4095_0 := part4095_0.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notGoal4095_0 : part4095_0.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_0_0 : (subs4095_0.take 2).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_0_2 : ((subs4095_0.drop 2).take 5).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_0_7 : ((subs4095_0.drop 7).take 4).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_0_11 : ((subs4095_0.drop 11).take 21).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_0_32 : ((subs4095_0.drop 32).take 2).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endG4095_0 : (subs4095_0.drop 34).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeG4095_0 : subs4095_0.all (pj4095_Root 11) = true := (all_first subs4095_0 (pj4095_Root 11) 2 segG4095_0_0 (all_next subs4095_0 (pj4095_Root 11) 2 5 segG4095_0_2 (all_next subs4095_0 (pj4095_Root 11) 7 4 segG4095_0_7 (all_next subs4095_0 (pj4095_Root 11) 11 21 segG4095_0_11 (all_next subs4095_0 (pj4095_Root 11) 32 2 segG4095_0_32 endG4095_0)))))
abbrev part4095_2 := ((fixedKids4095.drop 2).take 1)
abbrev subs4095_2 := part4095_2.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notGoal4095_2 : part4095_2.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_2_0 : (subs4095_2.take 9).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_2_9 : ((subs4095_2.drop 9).take 3).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_2_12 : ((subs4095_2.drop 12).take 1).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_2_13 : ((subs4095_2.drop 13).take 10).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endG4095_2 : (subs4095_2.drop 23).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeG4095_2 : subs4095_2.all (pj4095_Root 11) = true := (all_first subs4095_2 (pj4095_Root 11) 9 segG4095_2_0 (all_next subs4095_2 (pj4095_Root 11) 9 3 segG4095_2_9 (all_next subs4095_2 (pj4095_Root 11) 12 1 segG4095_2_12 (all_next subs4095_2 (pj4095_Root 11) 13 10 segG4095_2_13 endG4095_2))))
abbrev part4095_25 := ((fixedKids4095.drop 25).take 1)
abbrev subs4095_25 := part4095_25.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notGoal4095_25 : part4095_25.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_25_0 : (subs4095_25.take 1).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_25_1 : ((subs4095_25.drop 1).take 1).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_25_2 : ((subs4095_25.drop 2).take 1).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_25_3 : ((subs4095_25.drop 3).take 1).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_25_4 : ((subs4095_25.drop 4).take 14).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endG4095_25 : (subs4095_25.drop 18).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeG4095_25 : subs4095_25.all (pj4095_Root 11) = true := (all_first subs4095_25 (pj4095_Root 11) 1 segG4095_25_0 (all_next subs4095_25 (pj4095_Root 11) 1 1 segG4095_25_1 (all_next subs4095_25 (pj4095_Root 11) 2 1 segG4095_25_2 (all_next subs4095_25 (pj4095_Root 11) 3 1 segG4095_25_3 (all_next subs4095_25 (pj4095_Root 11) 4 14 segG4095_25_4 endG4095_25)))))
abbrev part4095_26 := ((fixedKids4095.drop 26).take 1)
abbrev subs4095_26 := part4095_26.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notGoal4095_26 : part4095_26.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_26_0 : (subs4095_26.take 3).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_26_3 : ((subs4095_26.drop 3).take 11).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_26_14 : ((subs4095_26.drop 14).take 7).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endG4095_26 : (subs4095_26.drop 21).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeG4095_26 : subs4095_26.all (pj4095_Root 11) = true := (all_first subs4095_26 (pj4095_Root 11) 3 segG4095_26_0 (all_next subs4095_26 (pj4095_Root 11) 3 11 segG4095_26_3 (all_next subs4095_26 (pj4095_Root 11) 14 7 segG4095_26_14 endG4095_26)))
abbrev part4095_28 := ((fixedKids4095.drop 28).take 1)
abbrev subs4095_28 := part4095_28.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma notGoal4095_28 : part4095_28.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_28_0 : (subs4095_28.take 3).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segG4095_28_3 : ((subs4095_28.drop 3).take 13).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endG4095_28 : (subs4095_28.drop 16).all (pj4095_Root 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeG4095_28 : subs4095_28.all (pj4095_Root 11) = true := (all_first subs4095_28 (pj4095_Root 11) 3 segG4095_28_0 (all_next subs4095_28 (pj4095_Root 11) 3 13 segG4095_28_3 endG4095_28))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_0 : (fixedKids4095.take 1).all (pj4095_Root 12) = true := expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 part4095_0 notGoal4095_0 wholeG4095_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_1 : ((fixedKids4095.drop 1).take 1).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_2 : ((fixedKids4095.drop 2).take 1).all (pj4095_Root 12) = true := expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 part4095_2 notGoal4095_2 wholeG4095_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_3 : ((fixedKids4095.drop 3).take 10).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_13 : ((fixedKids4095.drop 13).take 7).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_20 : ((fixedKids4095.drop 20).take 5).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_25 : ((fixedKids4095.drop 25).take 1).all (pj4095_Root 12) = true := expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 part4095_25 notGoal4095_25 wholeG4095_25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_26 : ((fixedKids4095.drop 26).take 1).all (pj4095_Root 12) = true := expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 part4095_26 notGoal4095_26 wholeG4095_26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_27 : ((fixedKids4095.drop 27).take 1).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_28 : ((fixedKids4095.drop 28).take 1).all (pj4095_Root 12) = true := expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 part4095_28 notGoal4095_28 wholeG4095_28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segCh4095_29 : ((fixedKids4095.drop 29).take 15).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma endCh4095 : (fixedKids4095.drop 44).all (pj4095_Root 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholeCh4095 : fixedKids4095.all (pj4095_Root 12) = true := (all_first fixedKids4095 (pj4095_Root 12) 1 segCh4095_0 (all_next fixedKids4095 (pj4095_Root 12) 1 1 segCh4095_1 (all_next fixedKids4095 (pj4095_Root 12) 2 1 segCh4095_2 (all_next fixedKids4095 (pj4095_Root 12) 3 10 segCh4095_3 (all_next fixedKids4095 (pj4095_Root 12) 13 7 segCh4095_13 (all_next fixedKids4095 (pj4095_Root 12) 20 5 segCh4095_20 (all_next fixedKids4095 (pj4095_Root 12) 25 1 segCh4095_25 (all_next fixedKids4095 (pj4095_Root 12) 26 1 segCh4095_26 (all_next fixedKids4095 (pj4095_Root 12) 27 1 segCh4095_27 (all_next fixedKids4095 (pj4095_Root 12) 28 1 segCh4095_28 (all_next fixedKids4095 (pj4095_Root 12) 29 15 segCh4095_29 endCh4095)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noGoal4095_Root : raw4095_Root.all (fun s => !isGoalW 2016188240 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk4095_Root : rs4095_Root.all (pj4095_Root 13) = true := by
  rw [eq4095_Root]
  apply expand_refute 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 10 raw4095_Root noGoal4095_Root
  rw [firstEq4095]
  exact wholeCh4095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct4095_Root : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := prove_rootFreeS nd4095_Root (bc ct4095_0 (bc ct4095_1 (bc ct4095_2 (bc ct4095_3 (bc ct4095_4 (bc ct4095_5 (bc ct4095_6 (bc ct4095_7 (bc ct4095_8 (bc ct4095_9 (bc ct4095_10 ball_nil))))))))))) chk4095_Root

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma caseCons {a : ℕ} {l : List ℕ} (h : RootFree 68719476735 (inpA a) 13 (inpA a)) (t : ∀ m ∈ l, RootFree 68719476735 (inpA m) 13 (inpA m)) : ∀ m ∈ a :: l, RootFree 68719476735 (inpA m) 13 (inpA m) := bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) h t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := by
  apply fullRefute
  apply caseCons ct2015_Root
  apply caseCons ct2031_Root
  apply caseCons ct2039_Root
  apply caseCons ct2043_Root
  apply caseCons ct2045_Root
  apply caseCons ct2046_Root
  apply caseCons ct2047_Root
  apply caseCons ct3039_Root
  apply caseCons ct3055_Root
  apply caseCons ct3063_Root
  apply caseCons ct3067_Root
  apply caseCons ct3069_Root
  apply caseCons ct3070_Root
  apply caseCons ct3071_Root
  apply caseCons ct3551_Root
  apply caseCons ct3567_Root
  apply caseCons ct3575_Root
  apply caseCons ct3579_Root
  apply caseCons ct3581_Root
  apply caseCons ct3582_Root
  apply caseCons ct3583_Root
  apply caseCons ct3807_Root
  apply caseCons ct3823_Root
  apply caseCons ct3831_Root
  apply caseCons ct3835_Root
  apply caseCons ct3837_Root
  apply caseCons ct3838_Root
  apply caseCons ct3839_Root
  apply caseCons ct3935_Root
  apply caseCons ct3951_Root
  apply caseCons ct3959_Root
  apply caseCons ct3963_Root
  apply caseCons ct3965_Root
  apply caseCons ct3966_Root
  apply caseCons ct3967_Root
  apply caseCons ct3999_Root
  apply caseCons ct4015_Root
  apply caseCons ct4023_Root
  apply caseCons ct4027_Root
  apply caseCons ct4029_Root
  apply caseCons ct4030_Root
  apply caseCons ct4031_Root
  apply caseCons ct4063_Root
  apply caseCons ct4079_Root
  apply caseCons ct4087_Root
  apply caseCons ct4091_Root
  apply caseCons ct4093_Root
  apply caseCons ct4094_Root
  apply caseCons ct4095_Root
  exact ball_nil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2016188240 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (2016188240 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124693__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
    ⟨.or, [9, 1]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [19, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [17, 22]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6*i.val+j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩
  simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_124693__k14_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124693__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124693__k14_aux.upper, fun C hf hr _ hrep => PEqualNP.Outside.V_meta_124693__k14_aux.lower C hf hr hrep⟩
