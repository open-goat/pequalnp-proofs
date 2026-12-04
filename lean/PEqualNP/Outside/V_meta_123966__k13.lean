import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123966__k13_aux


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

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 22658443

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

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
lemma hGOAL_eq : enc (allCells.map (fun p => (22658443 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP
end PEqualNP.Outside.V_meta_123966__k13_aux

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
def av (rawStock : List Nat) (M : ℕ) : Finset ℕ := (rawStock.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def Lower (rawStock : List Nat) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (av rawStock M)


def words (rawStock : List Nat) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (rawStock.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def check (rawStock : List Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  rawStock.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (rawStock.map (fun x => Nat.land x M)).contains w.tt)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ofRoots (rawStock : List Nat) {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : check rawStock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, Lower rawStock p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Lower rawStock M K := by
  unfold check at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (av rawStock p.1) := by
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
      simp only [av, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hinv_l : LaneInv (av rawStock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, av rawStock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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


def run (rawStock : List Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := words rawStock M target lanes
  check rawStock M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ofRun (rawStock : List Nat) {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, Lower rawStock p.1 (p.2 - 1))
    (h : run rawStock M target ngoal m60 guard binit K lanes = true) : Lower rawStock M K := by
  unfold run at h
  simp only [Bool.and_eq_true] at h
  exact ofRoots rawStock h.1 hL h.2


def without (i : Nat) : List Nat := INP_ALL.erase (INP_ALL.getD i 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fromFull {M k} (i : Nat) (h : SubRefute M k) : Lower (without i) M k := by
  intro hs
  apply h
  apply build_subset hs
  intro a ha
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, List.mem_of_mem_erase hx, rfl⟩), hp⟩
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis

def input (i : Nat) : Nat := INP_ALL.getD i 0
def erased (i : Nat) : Nat := CELL_FULL ^^^ input i
def dependencies : List (Nat × Nat) :=
  [(0,2),(6,5),(2,0),(5,6),(2,6),(5,0),(0,9),(6,1),(2,8),(5,3),(2,4),(5,7)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem validErasures : ∀ e ∈ dependencies,
    erased e.1 &&& CELL_FULL = erased e.1 ∧ TARGET_FULL &&& erased e.1 ≠ 0 ∧
    TARGET_FULL &&& erased e.1 ≠ erased e.1 ∧ isFlatOn (erased e.1) (input e.1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fullStock : avM CELL_FULL = INP_ALL.toFinset := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem needsOther {s : Finset Nat} {zs : List Nat} (hs : s ⊆ INP_ALL.toFinset)
    (tr : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s) (sz : zs.length ≤ 12)
    {e : Nat × Nat} (he : e ∈ dependencies) (no : Lower (without e.2) (erased e.1) 11) :
    input e.1 ∈ s → input e.2 ∈ s := by
  intro reads
  by_contra absent
  obtain ⟨sub, t0, t1, flat⟩ := validErasures e he
  let m := erased e.1
  have available : ∀ w ∈ s, inAvailM m (av (without e.2) m) (w &&& m) := by
    intro w hw
    by_cases hz : w &&& m = 0
    · exact Or.inl hz
    by_cases hm : w &&& m = m
    · exact Or.inr (Or.inl hm)
    have hne : w ≠ input e.2 := by rintro rfl; exact absent hw
    have hmem : w ∈ without e.2 := (List.mem_erase_of_ne hne).mpr (List.mem_toFinset.mp (hs hw))
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hmem,rfl⟩), hz, hm⟩))
  obtain ⟨k, hk, built⟩ := liveTrace_proj_submat sub t0 t1 zs s _ tr available
  have hp : 0 < (s.filter (fun w => isFlatOn m w = true)).card :=
    Finset.card_pos.mpr ⟨input e.1, Finset.mem_filter.mpr ⟨reads,flat⟩⟩
  dsimp only [m] at hp
  exact no (build_mono built (by omega))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem someHot {s : Finset Nat} {zs : List Nat} (hs : s ⊆ INP_ALL.toFinset)
    (tr : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s) :
    input 0 ∈ s ∨ input 2 ∈ s := by
  have diff := liveTrace_separates (fun x : Nat => x.testBit 2 ≠ x.testBit 12)
    (show TARGET_FULL.testBit 2 ≠ TARGET_FULL.testBit 12 by decide +kernel)
    (bopM_sep CELL_FULL 2 12) (uopM_sep CELL_FULL 2 12 (by decide +kernel) (by decide +kernel)) tr
  obtain ⟨w, hw, hd⟩ := diff
  have finite : ∀ w ∈ INP_ALL, w.testBit 2 ≠ w.testBit 12 → w = input 0 ∨ w = input 2 := by decide +kernel
  rcases finite w (List.mem_toFinset.mp (hs hw)) hd with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis.Mirror
def idx : List Nat := [11,1,21,16,6,14,4,24,19,9,10,0,20,15,5,13,3,23,18,8,12,2,22,17,7]
def pos (i : Nat) : Nat := if i < 25 then idx.getD i 0 else i
def perm (x : Nat) := enc (idx.map x.testBit) ||| (x ^^^ (x % 2^25))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem inv (i : Nat) : pos (pos i) = i := by
  by_cases hi : i < 25
  · have all : ∀ j : Fin 25, pos (pos j.val) = j.val := by decide +kernel
    exact all ⟨i,hi⟩
  · simp [pos,hi]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bit (x i : Nat) : (perm x).testBit i = x.testBit (pos i) := by
  simp only [perm, Nat.testBit_or, testBit_enc, Nat.testBit_xor, Nat.testBit_mod_two_pow,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  have len : idx.length = 25 := rfl
  by_cases hi : i < 25
  · have hil : i < idx.length := len ▸ hi
    simp [pos,hi,hil,List.getD_eq_getElem?_getD]
  · have hil : ¬ i < idx.length := len ▸ hi
    simp [pos,hi,hil,List.getElem?_eq_none (Nat.le_of_not_gt hil)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem inj : Function.Injective perm := by
  intro x y he
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun z : Nat => z.testBit (pos i)) he
  simpa only [bit,inv] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zero : perm 0 = 0 := by apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem band (a b : Nat) : perm (a &&& b) = perm a &&& perm b := by
  apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bor (a b : Nat) : perm (a ||| b) = perm a ||| perm b := by
  apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bxor (a b : Nat) : perm (a ^^^ b) = perm a ^^^ perm b := by
  apply Nat.eq_of_testBit_eq; simp [bit]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem binary {m a b z : Nat} (hz : z ∈ bopM m a b) : perm z ∈ bopM (perm m) (perm a) (perm b) := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
  obtain ⟨hab,hz0,hzm⟩ := hz
  refine ⟨?_,fun h => hz0 (inj (h.trans zero.symm)),fun h => hzm (inj h)⟩
  rcases hab with rfl | rfl
  · exact Or.inl (band ..)
  · exact Or.inr (bor ..)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem unary {m a z : Nat} (hz : z ∈ uopM m a) : perm z ∈ uopM (perm m) (perm a) := by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
  obtain ⟨rfl,hz0,hzm⟩ := hz
  exact ⟨bxor ..,fun h => hz0 (inj (h.trans zero.symm)),fun h => hzm (inj h)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem mapBuild {m g k : Nat} {s : Finset Nat} (h : build (bopM m) (uopM m) g k s) :
    build (bopM (perm m)) (uopM (perm m)) (perm g) k (s.image perm) := by
  induction k generalizing s with
  | zero => exact Finset.mem_image_of_mem perm h
  | succ k ih =>
    rcases h with old | ⟨a,ha,b,hb,ab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih old)
    · exact Or.inr (Or.inl ⟨perm a,Finset.mem_image_of_mem _ ha,perm b,Finset.mem_image_of_mem _ hb,
        fun eq => ab (inj eq),perm z,binary hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨perm a,Finset.mem_image_of_mem _ ha,perm z,unary hz,
        by simpa only [Finset.image_insert] using ih tail⟩)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem transport {i j h t : Nat} (no : Lower (without i) (erased h) 11)
    (mm : perm (erased t) = erased h)
    (gg : perm (TARGET_FULL &&& erased t) = TARGET_FULL &&& erased h)
    (aa : (av (without j) (erased t)).image perm = av (without i) (erased h)) :
    Lower (without j) (erased t) 11 := by
  intro bad
  exact no (by simpa only [mm,gg,aa] using mapBuild bad)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m0_2 (h : Lower (without 2) (erased 0) 11) : Lower (without 5) (erased 6) 11 :=
  transport h (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis.Mirror

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem someColumn {s : Finset Nat} {zs : List Nat} (hs : s ⊆ INP_ALL.toFinset)
    (tr : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s) :
    input 6 ∈ s ∨ input 5 ∈ s := by
  have diff := liveTrace_separates (fun x : Nat => x.testBit 20 ≠ x.testBit 21)
    (show TARGET_FULL.testBit 20 ≠ TARGET_FULL.testBit 21 by decide +kernel)
    (bopM_sep CELL_FULL 20 21) (uopM_sep CELL_FULL 20 21 (by decide +kernel) (by decide +kernel)) tr
  obtain ⟨w, hw, hd⟩ := diff
  have finite : ∀ w ∈ INP_ALL, w.testBit 20 ≠ w.testBit 21 → w = input 6 ∨ w = input 5 := by decide +kernel
  rcases finite w (List.mem_toFinset.mp (hs hw)) hd with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cycleReduction (rowNeed : Lower (without 2) (erased 0) 11)
    (cycle : SubRefute 32441310 10) : SubRefute CELL_FULL 12 := by
  intro bad
  change build _ _ (TARGET_FULL &&& CELL_FULL) 12 _ at bad
  rw [hTARGET_proper.2.2, fullStock] at bad
  obtain ⟨zs, sz, s, hs, path⟩ := exists_min_por bad
  have tr := livePor_to_trace path
  have read2 : input 2 ∈ s := (someHot hs tr).elim
    (needsOther hs tr sz (e := (0,2)) (by decide +kernel) rowNeed) id
  have read5 : input 5 ∈ s := (someColumn hs tr).elim
    (needsOther hs tr sz (e := (6,5)) (by decide +kernel) (Mirror.m0_2 rowNeed)) id
  let m := 32441310
  let flat := s.filter (fun w => isFlatOn m w = true)
  have ne : input 2 ≠ input 5 := by decide +kernel
  have both : ({input 2,input 5} : Finset Nat) ⊆ flat := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨read2,by decide +kernel⟩
    · exact Finset.mem_filter.mpr ⟨read5,by decide +kernel⟩
  have two : 2 ≤ flat.card := by
    simpa [Finset.card_pair ne] using Finset.card_le_card both
  have avail : ∀ w ∈ s, inAvailM m (avM m) (w &&& m) := by
    intro w hw
    by_cases hz : w &&& m = 0
    · exact Or.inl hz
    by_cases hm : w &&& m = m
    · exact Or.inr (Or.inl hm)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨w,List.mem_toFinset.mp (hs hw),rfl⟩),hz,hm⟩))
  obtain ⟨k, hk, built⟩ := liveTrace_proj_submat (M' := m) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) zs s _ tr avail
  change k + flat.card ≤ zs.length at hk
  exact cycle (build_mono built (by omega))
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [8, 0]⟩,
  ⟨.or, [7, 10]⟩,
  ⟨.or, [2, 11]⟩,
  ⟨.or, [6, 10]⟩,
  ⟨.or, [9, 3]⟩,
  ⟨.and, [12, 14]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.and, [13, 16]⟩,
  ⟨.or, [1, 15]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.not, [19]⟩,
  ⟨.and, [11, 1]⟩,
  ⟨.or, [21, 20]⟩], 22⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem upper : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_123966__k13_aux.Witness

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem exact_of_two (row : Lower (without 2) 33554400 11) (cycle : Lower (without 2) 32441310 10) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun i j : Fin 5 => (22658443 : Nat).testBit (5*i.val+j.val)) C) ∧
    ∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 10 C →
      PEqualNP.Represents.Represents (fun i j : Fin 5 => (22658443 : Nat).testBit (5*i.val+j.val)) C →
      13 ≤ C.size := by
  have eq : avM 32441310 = av (without 2) 32441310 := by decide +kernel
  have no := cycleReduction row (fun bad => cycle (by
    change build _ _ _ _ (avM 32441310) at bad
    simpa only [eq] using bad))
  refine ⟨PEqualNP.Outside.V_meta_123966__k13_aux.Witness.upper,?_⟩
  intro C fan _ hrep
  by_contra! hsmall
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i
    by_cases h : i < 10
    · have hcov := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hcov
      by_cases hz : beh X_FULL i = 0
      · exact Or.inl hz
      by_cases hm : beh X_FULL i = CELL_FULL
      · exact Or.inr (Or.inl hm)
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (hcov.resolve_left (fun h => h.elim hz hm)),hz,hm⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have out : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1
    unfold X_FULL
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact hrep p.1 p.2
  apply no
  change build _ _ (TARGET_FULL &&& CELL_FULL) 12 _
  rw [hTARGET_proper.2.2]
  exact build_mono (to_buildM C.gates fan hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL
    (avM CELL_FULL) hX_wlen hX_len hinv C.output out) (show C.size ≤ 12 by omega)
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso
structure Rule where
  seq : List Nat
  len : seq.length = 25
  onto : ∀ i : Fin 25, ∃ j : Fin 25, seq.getD j.val 0 = i.val

variable (f : Rule)
def pos (i : Nat) : Nat := if i < 25 then f.seq.getD i 0 else i
def perm (x : Nat) := enc (f.seq.map x.testBit) ||| (x ^^^ (x % 2^25))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem surj (i : Nat) : ∃ j, pos f j = i := by
  by_cases hi : i < 25
  · obtain ⟨j,h⟩ := f.onto ⟨i,hi⟩
    exact ⟨j.val, by simpa [pos,j.isLt] using h⟩
  · exact ⟨i,by simp [pos,hi]⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bit (x i : Nat) : (perm f x).testBit i = x.testBit (pos f i) := by
  simp only [perm, Nat.testBit_or, testBit_enc, Nat.testBit_xor, Nat.testBit_mod_two_pow,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  have len := f.len
  by_cases hi : i < 25
  · have hil : i < f.seq.length := len ▸ hi
    simp [pos,hi,hil,List.getD_eq_getElem?_getD]
  · have hil : ¬ i < f.seq.length := len ▸ hi
    simp [pos,hi,hil]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem inj : Function.Injective (perm f) := by
  intro x y he
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨j,hj⟩ := surj f i
  have h := congrArg (fun z : Nat => z.testBit j) he
  simpa only [bit,hj] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zero : perm f 0 = 0 := by apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem band (a b : Nat) : perm f (a &&& b) = perm f a &&& perm f b := by
  apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bor (a b : Nat) : perm f (a ||| b) = perm f a ||| perm f b := by
  apply Nat.eq_of_testBit_eq; simp [bit]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bxor (a b : Nat) : perm f (a ^^^ b) = perm f a ^^^ perm f b := by
  apply Nat.eq_of_testBit_eq; simp [bit]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem binary {m a b z : Nat} (hz : z ∈ bopM m a b) : perm f z ∈ bopM (perm f m) (perm f a) (perm f b) := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
  obtain ⟨hab,hz0,hzm⟩ := hz
  refine ⟨?_,fun h => hz0 (inj f (h.trans (zero f).symm)),fun h => hzm (inj f h)⟩
  rcases hab with rfl | rfl
  · exact Or.inl (band ..)
  · exact Or.inr (bor ..)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem unary {m a z : Nat} (hz : z ∈ uopM m a) : perm f z ∈ uopM (perm f m) (perm f a) := by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
  obtain ⟨rfl,hz0,hzm⟩ := hz
  exact ⟨bxor ..,fun h => hz0 (inj f (h.trans (zero f).symm)),fun h => hzm (inj f h)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem mapBuild {m g k : Nat} {s : Finset Nat} (h : build (bopM m) (uopM m) g k s) :
    build (bopM (perm f m)) (uopM (perm f m)) (perm f g) k (s.image (perm f)) := by
  induction k generalizing s with
  | zero => exact Finset.mem_image_of_mem (perm f) h
  | succ k ih =>
    rcases h with old | ⟨a,ha,b,hb,ab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih old)
    · exact Or.inr (Or.inl ⟨perm f a,Finset.mem_image_of_mem _ ha,perm f b,Finset.mem_image_of_mem _ hb,
        fun eq => ab (inj f eq),perm f z,binary f hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨perm f a,Finset.mem_image_of_mem _ ha,perm f z,unary f hz,
        by simpa only [Finset.image_insert] using ih tail⟩)

end PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso
def raw : List Nat := [30, 960, 983040, 31457280, 2162754, 4325508, 8651016, 17302032]
def stock (n : Nat) : Finset Nat := (((List.range 8).filter (fun j => n.testBit j)).map (fun j => raw.getD j 0)).toFinset
def tests : List (Nat × Nat) := [(1, 6), (3, 18), (1, 21), (6, 16), (8, 23), (16, 21), (1, 2), (6, 8), (1, 4), (2, 3), (7, 9), (3, 4)]
def patterns : List Nat := [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]
def reps : List Nat := [119, 125, 127, 255]
def separates (s : Finset Nat) : Prop := ∀ p ∈ tests, ∃ w ∈ s, w.testBit p.1 ≠ w.testBit p.2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
instance (s : Finset Nat) : Decidable (separates s) := by unfold separates; infer_instance
abbrev d := 32441310
abbrev goal := 21561738
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem coverage : ∀ s ∈ (avM d).powerset, separates s → ∃ i ∈ patterns, s = stock i := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem subStock : ∀ i ∈ reps, stock i ⊆ avM d := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem correctTests : ∀ p ∈ tests, d.testBit p.1 = true ∧ d.testBit p.2 = true ∧ goal.testBit p.1 ≠ goal.testBit p.2 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem testTrace {s zs} (h : liveTrace (bopM d) (uopM d) goal zs s) : separates s := by
  intro p hp
  obtain ⟨h1,h2,hg⟩ := correctTests p hp
  exact liveTrace_separates (fun x : Nat => x.testBit p.1 ≠ x.testBit p.2) hg (bopM_sep d p.1 p.2)
    (uopM_sep d p.1 p.2 h1 h2) h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem relocate (f : Rule) {s r : Finset Nat} (hm : perm f d = d) (hg : perm f goal = goal)
    (ht : s.image (perm f) = r) (sol : build (bopM d) (uopM d) goal 10 s) : build (bopM d) (uopM d) goal 10 r := by
  simpa only [hm,hg,ht] using mapBuild f sol
def rule0 : Rule := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],rfl,by decide +kernel⟩
def rule1 : Rule := ⟨[0, 3, 4, 1, 2, 15, 18, 19, 16, 17, 10, 13, 14, 11, 12, 5, 8, 9, 6, 7, 20, 23, 24, 21, 22],rfl,by decide +kernel⟩
def rule2 : Rule := ⟨[5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24, 15, 17, 16, 18, 19],rfl,by decide +kernel⟩
def rule3 : Rule := ⟨[5, 8, 9, 7, 6, 20, 23, 24, 22, 21, 10, 13, 14, 12, 11, 0, 3, 4, 2, 1, 15, 18, 19, 17, 16],rfl,by decide +kernel⟩
def rule4 : Rule := ⟨[15, 19, 18, 16, 17, 0, 4, 3, 1, 2, 10, 14, 13, 11, 12, 20, 24, 23, 21, 22, 5, 9, 8, 6, 7],rfl,by decide +kernel⟩
def rule5 : Rule := ⟨[15, 16, 17, 19, 18, 20, 21, 22, 24, 23, 10, 11, 12, 14, 13, 0, 1, 2, 4, 3, 5, 6, 7, 9, 8],rfl,by decide +kernel⟩
def rule6 : Rule := ⟨[20, 24, 23, 22, 21, 5, 9, 8, 7, 6, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 0, 4, 3, 2, 1],rfl,by decide +kernel⟩
def rule7 : Rule := ⟨[20, 22, 21, 24, 23, 15, 17, 16, 19, 18, 10, 12, 11, 14, 13, 5, 7, 6, 9, 8, 0, 2, 1, 4, 3],rfl,by decide +kernel⟩
def rule8 : Rule := ⟨[11, 16, 6, 1, 21, 13, 18, 8, 3, 23, 10, 15, 5, 0, 20, 14, 19, 9, 4, 24, 12, 17, 7, 2, 22],rfl,by decide +kernel⟩
def rule9 : Rule := ⟨[11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7],rfl,by decide +kernel⟩
def rule10 : Rule := ⟨[12, 22, 2, 7, 17, 13, 23, 3, 8, 18, 10, 20, 0, 5, 15, 14, 24, 4, 9, 19, 11, 21, 1, 6, 16],rfl,by decide +kernel⟩
def rule11 : Rule := ⟨[12, 7, 17, 22, 2, 14, 9, 19, 24, 4, 10, 5, 15, 20, 0, 13, 8, 18, 23, 3, 11, 6, 16, 21, 1],rfl,by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem classify (i : Nat) (hi : i ∈ patterns) :
    ∃ r ∈ reps, (stock r).card = (stock i).card ∧
      (build (bopM d) (uopM d) goal 10 (stock i) → build (bopM d) (uopM d) goal 10 (stock r)) := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule0 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule0 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule0 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule7 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule7 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule4 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule4 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨125,by decide +kernel,by decide +kernel,relocate rule6 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨119,by decide +kernel,by decide +kernel,relocate rule6 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule8 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule10 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule9 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127,by decide +kernel,by decide +kernel,relocate rule11 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨255,by decide +kernel,by decide +kernel,relocate rule0 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem reduceCycle
    (none : ∀ i ∈ reps, ∀ zs : List Nat, zs.length ≤ 10 → ¬ livePor (bopM d) (uopM d) goal 0 zs (stock i)) :
    SubRefute d 10 := by
  classical
  intro bad
  let P (n : Nat) := ∃ s ⊆ avM d, s.card = n ∧ build (bopM d) (uopM d) goal 10 s
  have hex : ∃ n, P n := ⟨_,avM d,Finset.Subset.rfl,rfl,bad⟩
  obtain ⟨s,hs,hcard,built⟩ := Nat.find_spec hex
  obtain ⟨zs, hlen, a, ha, hp⟩ := exists_min_por built
  have hab := build_mono (liveTrace_to_build (livePor_to_trace hp)) hlen
  have minA := Nat.find_min' hex (show P a.card from ⟨a,ha.trans hs,rfl,hab⟩)
  have has : a = s := Finset.eq_of_subset_of_card_le ha (by omega)
  subst a
  obtain ⟨i,hi,hsi⟩ := coverage s (Finset.mem_powerset.mpr hs) (testTrace (livePor_to_trace hp))
  obtain ⟨r,hr,hc,move⟩ := classify i hi
  obtain ⟨zs',hl,u,hu,path⟩ := exists_min_por (move (hsi ▸ built))
  have ub := build_mono (liveTrace_to_build (livePor_to_trace path)) hl
  have minU := Nat.find_min' hex (show P u.card from ⟨u,hu.trans (subStock r hr),rfl,ub⟩)
  have rc : (stock r).card = Nat.find hex := hc.trans (hsi ▸ hcard)
  have heq : u = stock r := Finset.eq_of_subset_of_card_le hu (by omega)
  exact none r hr zs' hl (heq ▸ path)
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem excludeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (stock : Finset Nat) (hs : stock ⊆ avM M)
    (hRoots : (let init := inpw.filter (fun w => decide (w.tt ∈ stock))
      !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC init)) init) = true) :
    ∀ zs : List Nat, zs.length ≤ K → ¬livePor (bopM M) (uopM M) target 0 zs stock := by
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
  intro zs hzs_le hpor
  let S := stock
  have hS_sub : S ⊆ avM M := hs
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
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at hRoots
  rw [h1] at hRoots
  exact Bool.noConfusion hRoots
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_237 : Lower (without 2) 25166592 2 := by
  apply @ofRun (without 2) _ 16777472 8389120 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_245 : Lower (without 2) 787200 2 := by
  apply @ofRun (without 2) _ 524544 262656 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_373 : Lower (without 2) 656000 2 := by
  apply @ofRun (without 2) _ 524416 131584 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_693 : Lower (without 2) 328000 2 := by
  apply @ofRun (without 2) _ 65792 262208 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_807 : Lower (without 2) 6488064 2 := by
  apply @ofRun (without 2) _ 4259840 2228224 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_821 : Lower (without 2) 196800 2 := by
  apply @ofRun (without 2) _ 65664 131136 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_238 : Lower (without 2) 25165848 2 := by
  apply @ofRun (without 2) _ 16777224 8388624 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_622 : Lower (without 2) 12582924 2 := by
  apply @ofRun (without 2) _ 4194312 8388612 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_246 : Lower (without 2) 786456 2 := by
  apply @ofRun (without 2) _ 524296 262160 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_430 : Lower (without 2) 18874386 2 := by
  apply @ofRun (without 2) _ 16777218 2097168 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_814 : Lower (without 2) 6291462 2 := by
  apply @ofRun (without 2) _ 4194306 2097156 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_828 : Lower (without 2) 198 2 := by
  apply @ofRun (without 2) _ 130 68 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_109 : Lower (without 2) 29361024 3 := by
  apply @ofRun (without 2) _ 20971904 8389120 0xff 32 32 _ [(25166592, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_237
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_117 : Lower (without 2) 918400 3 := by
  apply @ofRun (without 2) _ 524672 393728 0x1ff 2080 2080 _ [(787200, 3), (656000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_245, b2_2_373⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_229 : Lower (without 2) 25953024 3 := by
  apply @ofRun (without 2) _ 17301760 8651264 0x1ff 2080 2080 _ [(25166592, 3), (787200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_237, b2_2_245⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_357 : Lower (without 2) 21627520 3 := by
  apply @ofRun (without 2) _ 21495936 131584 0xff 32 32 _ [(656000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_373
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_181 : Lower (without 2) 852800 3 := by
  apply @ofRun (without 2) _ 590080 262720 0x1ff 2080 2080 _ [(787200, 3), (328000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_245, b2_2_693⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_295 : Lower (without 2) 23789568 3 := by
  apply @ofRun (without 2) _ 21561344 2228224 0xff 32 32 _ [(6488064, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_807
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_309 : Lower (without 2) 721600 3 := by
  apply @ofRun (without 2) _ 589952 131648 0x1ff 2080 2080 _ [(656000, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_373, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_805 : Lower (without 2) 6488256 3 := by
  apply @ofRun (without 2) _ 4259968 2228288 0x1ff 2080 2080 _ [(6488064, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_807, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_565 : Lower (without 2) 459200 3 := by
  apply @ofRun (without 2) _ 65920 393280 0x1ff 2080 2080 _ [(328000, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_693, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_110 : Lower (without 2) 29360156 3 := by
  apply @ofRun (without 2) _ 20971528 8388628 0x1ff 2080 2080 _ [(25165848, 3), (12582924, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_238, b2_2_622⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_230 : Lower (without 2) 25952280 3 := by
  apply @ofRun (without 2) _ 17301512 8650768 0x1ff 2080 2080 _ [(25165848, 3), (786456, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_238, b2_2_246⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_174 : Lower (without 2) 27263002 3 := by
  apply @ofRun (without 2) _ 16777226 10485776 0x1ff 2080 2080 _ [(25165848, 3), (18874386, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_238, b2_2_430⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_182 : Lower (without 2) 851994 3 := by
  apply @ofRun (without 2) _ 589834 262160 0xff 32 32 _ [(786456, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_246
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_422 : Lower (without 2) 19464210 3 := by
  apply @ofRun (without 2) _ 17367042 2097168 0xff 32 32 _ [(18874386, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_430
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_302 : Lower (without 2) 23068694 3 := by
  apply @ofRun (without 2) _ 20971522 2097172 0x1ff 2080 2080 _ [(18874386, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_430, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_806 : Lower (without 2) 6488070 3 := by
  apply @ofRun (without 2) _ 4259842 2228228 0x1ff 2080 2080 _ [(6488064, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_807, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_558 : Lower (without 2) 14680078 3 := by
  apply @ofRun (without 2) _ 4194314 10485764 0x1ff 2080 2080 _ [(12582924, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_622, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_236 : Lower (without 2) 25166616 3 := by
  apply @ofRun (without 2) _ 16777480 8389136 0x1ff 2080 2080 _ [(25166592, 3), (25165848, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_237, b2_2_238⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_101 : Lower (without 2) 30278528 5 := by
  apply @ofRun (without 2) _ 21496192 8782336 0xfffff 2233928386592 2373548644449 _ [(29361024, 4), (918400, 4), (25953024, 4), (21627520, 4), (25166592, 3), (787200, 3), (656000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_109, b2_2_117, b2_2_229, b2_2_357, b2_2_237, b2_2_245, b2_2_373⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_165 : Lower (without 2) 28115776 5 := by
  apply @ofRun (without 2) _ 17367296 10748480 0xfffff 545392672 579479649 _ [(852800, 4), (25953024, 4), (25166592, 3), (787200, 3), (328000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_181, b2_2_229, b2_2_237, b2_2_245, b2_2_693⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_293 : Lower (without 2) 23790272 5 := by
  apply @ofRun (without 2) _ 21561472 2228800 0xfffff 2233928386592 2373548644449 _ [(23789568, 4), (721600, 4), (21627520, 4), (6488256, 4), (656000, 3), (6488064, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_295, b2_2_309, b2_2_357, b2_2_805, b2_2_373, b2_2_807, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_549 : Lower (without 2) 15139264 5 := by
  apply @ofRun (without 2) _ 4260224 10879040 0xfffff 545392672 579479649 _ [(459200, 4), (6488256, 4), (328000, 3), (6488064, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_565, b2_2_805, b2_2_693, b2_2_807, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_53 : Lower (without 2) 984000 4 := by
  apply @ofRun (without 2) _ 590208 393792 0xffff 142971416741920 147439273248800 _ [(918400, 4), (852800, 4), (721600, 4), (459200, 4), (787200, 3), (656000, 3), (328000, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_117, b2_2_181, b2_2_309, b2_2_565, b2_2_245, b2_2_373, b2_2_693, b2_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_102 : Lower (without 2) 30277660 5 := by
  apply @ofRun (without 2) _ 21495816 8781844 0xfffff 545392672 579479649 _ [(29360156, 4), (25952280, 4), (25165848, 3), (786456, 3), (12582924, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_110, b2_2_230, b2_2_238, b2_2_246, b2_2_622⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_166 : Lower (without 2) 28114970 5 := by
  apply @ofRun (without 2) _ 17367050 10747920 0xfffff 2233928386592 2373548644449 _ [(27263002, 4), (851994, 4), (25952280, 4), (19464210, 4), (25165848, 3), (786456, 3), (18874386, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_174, b2_2_182, b2_2_230, b2_2_422, b2_2_238, b2_2_246, b2_2_430⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_294 : Lower (without 2) 23789590 5 := by
  apply @ofRun (without 2) _ 21561346 2228244 0xfffff 2233928386592 2373548644449 _ [(23789568, 4), (23068694, 4), (19464210, 4), (6488070, 4), (18874386, 3), (6488064, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_295, b2_2_302, b2_2_422, b2_2_806, b2_2_430, b2_2_807, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_550 : Lower (without 2) 15138830 5 := by
  apply @ofRun (without 2) _ 4259850 10878980 0xfffff 545392672 579479649 _ [(14680078, 4), (6488070, 4), (12582924, 3), (6488064, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_558, b2_2_806, b2_2_622, b2_2_807, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_620 : Lower (without 2) 12583308 3 := by
  apply @ofRun (without 2) _ 4194696 8388612 0xff 32 32 _ [(12582924, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_622
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_812 : Lower (without 2) 6291654 3 := by
  apply @ofRun (without 2) _ 4194434 2097220 0x1ff 2080 2080 _ [(6291462, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_814, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_572 : Lower (without 2) 462 3 := by
  apply @ofRun (without 2) _ 394 68 0xff 32 32 _ [(198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_828
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_244 : Lower (without 2) 787224 3 := by
  apply @ofRun (without 2) _ 524552 262672 0x1ff 2080 2080 _ [(787200, 3), (786456, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_245, b2_2_246⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_692 : Lower (without 2) 328010 3 := by
  apply @ofRun (without 2) _ 65802 262208 0xff 32 32 _ [(328000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b2_2_693
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_820 : Lower (without 2) 196806 3 := by
  apply @ofRun (without 2) _ 65666 131140 0x1ff 2080 2080 _ [(196800, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_821, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_46 : Lower (without 2) 31457310 4 := by
  apply @ofRun (without 2) _ 20971530 10485780 0xffff 142971416741920 147439273248800 _ [(29360156, 4), (27263002, 4), (23068694, 4), (14680078, 4), (25165848, 3), (18874386, 3), (12582924, 3), (6291462, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_110, b2_2_174, b2_2_302, b2_2_558, b2_2_238, b2_2_430, b2_2_622, b2_2_814⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_108 : Lower (without 2) 29361052 5 := by
  apply @ofRun (without 2) _ 20971912 8389140 0xfffff 2233928386592 2373548644449 _ [(29361024, 4), (29360156, 4), (25166616, 4), (12583308, 4), (25166592, 3), (25165848, 3), (12582924, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_109, b2_2_110, b2_2_236, b2_2_620, b2_2_237, b2_2_238, b2_2_622⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_172 : Lower (without 2) 27263834 5 := by
  apply @ofRun (without 2) _ 16777482 10486352 0xfffff 545392672 579479649 _ [(27263002, 4), (25166616, 4), (25166592, 3), (25165848, 3), (18874386, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_174, b2_2_236, b2_2_237, b2_2_238, b2_2_430⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_300 : Lower (without 2) 23069398 5 := by
  apply @ofRun (without 2) _ 20971650 2097748 0xfffff 545392672 579479649 _ [(23068694, 4), (6291654, 4), (18874386, 3), (6291462, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_302, b2_2_812, b2_2_430, b2_2_814, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_556 : Lower (without 2) 14680526 5 := by
  apply @ofRun (without 2) _ 4194698 10485828 0xfffff 2233928386592 2373548644449 _ [(14680078, 4), (462, 4), (12583308, 4), (6291654, 4), (12582924, 3), (6291462, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_558, b2_2_572, b2_2_620, b2_2_812, b2_2_622, b2_2_814, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_116 : Lower (without 2) 918428 5 := by
  apply @ofRun (without 2) _ 524680 393748 0xfffff 545392672 579479649 _ [(918400, 4), (787224, 4), (787200, 3), (786456, 3), (656000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_117, b2_2_244, b2_2_245, b2_2_246, b2_2_373⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_180 : Lower (without 2) 852826 5 := by
  apply @ofRun (without 2) _ 590090 262736 0xfffff 2233928386592 2373548644449 _ [(852800, 4), (851994, 4), (787224, 4), (328010, 4), (787200, 3), (786456, 3), (328000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_181, b2_2_182, b2_2_244, b2_2_692, b2_2_245, b2_2_246, b2_2_693⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_308 : Lower (without 2) 721622 5 := by
  apply @ofRun (without 2) _ 589954 131668 0xfffff 545392672 579479649 _ [(721600, 4), (196806, 4), (656000, 3), (196800, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_309, b2_2_820, b2_2_373, b2_2_821, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_564 : Lower (without 2) 459214 5 := by
  apply @ofRun (without 2) _ 65930 393284 0xfffff 2233928386592 2373548644449 _ [(459200, 4), (462, 4), (328010, 4), (196806, 4), (328000, 3), (196800, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_565, b2_2_572, b2_2_692, b2_2_820, b2_2_693, b2_2_821, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_228 : Lower (without 2) 25953048 4 := by
  apply @ofRun (without 2) _ 17301768 8651280 0xffff 142971416741920 147439273248800 _ [(25953024, 4), (25952280, 4), (25166616, 4), (787224, 4), (25166592, 3), (25165848, 3), (787200, 3), (786456, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_229, b2_2_230, b2_2_236, b2_2_244, b2_2_237, b2_2_238, b2_2_245, b2_2_246⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_804 : Lower (without 2) 6488262 4 := by
  apply @ofRun (without 2) _ 4259970 2228292 0xffff 142971416741920 147439273248800 _ [(6488256, 4), (6488070, 4), (6291654, 4), (196806, 4), (6488064, 3), (6291462, 3), (196800, 3), (198, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_805, b2_2_806, b2_2_812, b2_2_820, b2_2_807, b2_2_814, b2_2_821, b2_2_828⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_37 : Lower (without 2) 32441280 7 := by
  apply @ofRun (without 2) _ 21561728 10879552 0xfffffffff 545392672 579213409 _ [(30278528, 6), (28115776, 6), (23790272, 6), (15139264, 6), (984000, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_101, b2_2_165, b2_2_293, b2_2_549, b2_2_53⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_38 : Lower (without 2) 32440350 7 := by
  apply @ofRun (without 2) _ 21561354 10878996 0xfffffffff 545392672 579213409 _ [(30277660, 6), (28114970, 6), (23789590, 6), (15138830, 6), (31457310, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_102, b2_2_166, b2_2_294, b2_2_550, b2_2_46⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_44 : Lower (without 2) 31458270 7 := by
  apply @ofRun (without 2) _ 20971914 10486356 0xfffffffff 545392672 579213409 _ [(29361052, 6), (27263834, 6), (23069398, 6), (14680526, 6), (31457310, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_108, b2_2_172, b2_2_300, b2_2_556, b2_2_46⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_52 : Lower (without 2) 984030 7 := by
  apply @ofRun (without 2) _ 590218 393812 0xfffffffff 545392672 579213409 _ [(918428, 6), (852826, 6), (721622, 6), (459214, 6), (984000, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_116, b2_2_180, b2_2_308, b2_2_564, b2_2_53⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_100 : Lower (without 2) 30278556 7 := by
  apply @ofRun (without 2) _ 21496200 8782356 0xfffffffff 545392672 579213409 _ [(30278528, 6), (30277660, 6), (29361052, 6), (918428, 6), (25953048, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_101, b2_2_102, b2_2_108, b2_2_116, b2_2_228⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_164 : Lower (without 2) 28115802 7 := by
  apply @ofRun (without 2) _ 17367306 10748496 0xfffffffff 545392672 579213409 _ [(28115776, 6), (28114970, 6), (27263834, 6), (852826, 6), (25953048, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_165, b2_2_166, b2_2_172, b2_2_180, b2_2_228⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_292 : Lower (without 2) 23790294 7 := by
  apply @ofRun (without 2) _ 21561474 2228820 0xfffffffff 545392672 579213409 _ [(23790272, 6), (23789590, 6), (23069398, 6), (721622, 6), (6488262, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_293, b2_2_294, b2_2_300, b2_2_308, b2_2_804⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2_2_548 : Lower (without 2) 15139278 7 := by
  apply @ofRun (without 2) _ 4260234 10879044 0xfffffffff 545392672 579213409 _ [(15139264, 6), (15138830, 6), (14680526, 6), (459214, 6), (6488262, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b2_2_549, b2_2_550, b2_2_556, b2_2_564, b2_2_804⟩
  · decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
def front (raw : List Nat) (m g cut guard budget k : Nat) (lanes : List (Nat × Nat)) : List St :=
  let ins := words raw m g lanes
  (ins.sublists.filter (okRoot cut guard budget k)).map (fun l => ⟨0, budget - sumC l,l⟩)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem joinAt {α : Type} (ls : List α) (f : α → Bool) (start width : Nat)
    (left : ((ls.drop start).take width).all f = true)
    (right : (ls.drop (start+width)).all f = true) : (ls.drop start).all f = true := by
  have eq := List.take_append_drop width (ls.drop start)
  have go : (((ls.drop start).take width) ++ ((ls.drop start).drop width)).all f = true := by
    rw [List.all_append, left, List.drop_drop]
    simpa [Nat.add_comm] using right
  simpa only [eq] using go
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
def cycle36Front := front (without 2) 32441310 21561738 18446744073709551615 142971416741920 151907130288290 10 [(32441280, 8), (32440350, 8), (31458270, 8), (984030, 8), (30278556, 8), (28115802, 8), (23790294, 8), (15139278, 8)]
def cycle36Test (v : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 10 v.ls v.pz v.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cycle36End : cycle36Front.drop 25 = [] := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso
def lanes : List (Nat × Nat) := [(32441280,8),(32440350,8),(31458270,8),(984030,8),(30278556,8),(28115802,8),(23790294,8),(15139278,8)]
def ws := mkInpw d goal lanes
def pruned (i : Nat) := ws.filter (fun v => decide (v.tt ∈ stock i))
def initial (i : Nat) : St := ⟨0,Nat.sub 151907130288290 (sumC (pruned i)),pruned i⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem completeLanes : ∀ q ∈ lanes, SubRefute q.1 (q.2-1) := by
  intro q hq
  simp only [lanes,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : avM 32441280 = av (without 2) 32441280 := by decide +kernel
    intro bad
    exact b2_2_37 (by change build _ _ _ _ (avM 32441280) at bad; simpa only [eq] using bad)
  · have eq : avM 32440350 = av (without 2) 32440350 := by decide +kernel
    intro bad
    exact b2_2_38 (by change build _ _ _ _ (avM 32440350) at bad; simpa only [eq] using bad)
  · have eq : avM 31458270 = av (without 2) 31458270 := by decide +kernel
    intro bad
    exact b2_2_44 (by change build _ _ _ _ (avM 31458270) at bad; simpa only [eq] using bad)
  · have eq : avM 984030 = av (without 2) 984030 := by decide +kernel
    intro bad
    exact b2_2_52 (by change build _ _ _ _ (avM 984030) at bad; simpa only [eq] using bad)
  · have eq : avM 30278556 = av (without 2) 30278556 := by decide +kernel
    intro bad
    exact b2_2_100 (by change build _ _ _ _ (avM 30278556) at bad; simpa only [eq] using bad)
  · have eq : avM 28115802 = av (without 2) 28115802 := by decide +kernel
    intro bad
    exact b2_2_164 (by change build _ _ _ _ (avM 28115802) at bad; simpa only [eq] using bad)
  · have eq : avM 23790294 = av (without 2) 23790294 := by decide +kernel
    intro bad
    exact b2_2_292 (by change build _ _ _ _ (avM 23790294) at bad; simpa only [eq] using bad)
  · have eq : avM 15139278 = av (without 2) 15139278 := by decide +kernel
    intro bad
    exact b2_2_548 (by change build _ _ _ _ (avM 15139278) at bad; simpa only [eq] using bad)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem oneRep {i j : Nat} (hi : i ∈ reps)
    (same : (cycle36Front.drop j).take 1 = [initial i])
    (done_ : ((cycle36Front.drop j).take 1).all cycle36Test = true) :
    ∀ zs : List Nat, zs.length ≤ 10 → ¬ livePor (bopM d) (uopM d) goal 0 zs (stock i) := by
  rw [same] at done_
  apply excludeExact (M := d) (target := goal) (ngoal := 10879572) (m60 := 18446744073709551615)
    (guard := 142971416741920) (binit := 151907130288290) (lanes := lanes) (inpw := ws)
    (by decide +kernel) completeLanes (stock i) (subStock i hi)
  simp only [List.all_cons,List.all_nil,Bool.and_true,cycle36Test,initial,pruned,d,goal] at done_
  convert done_ using 1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cycle_of_four (h0 : ((cycle36Front.drop 0).take 1).all cycle36Test = true)
    (h2 : ((cycle36Front.drop 2).take 1).all cycle36Test = true)
    (h4 : ((cycle36Front.drop 4).take 1).all cycle36Test = true)
    (h24 : ((cycle36Front.drop 24).take 1).all cycle36Test = true) : SubRefute d 10 := by
  apply reduceCycle
  intro i hi
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact oneRep (by decide +kernel) (by rfl) h0
  · exact oneRep (by decide +kernel) (by rfl) h2
  · exact oneRep (by decide +kernel) (by rfl) h4
  · exact oneRep (by decide +kernel) (by rfl) h24
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis.CycleIso

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
def rowFront := front (without 2) 33554400 22658432 (2 ^ 96 - 1 : Nat) 2233928386592 2373548644449 11 [(33553408, 10), (32472000, 10), (31389600, 10), (29224800, 10), (32471040, 9), (24895200, 9), (16236000, 9)]
def rowTest (v : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 11 v.ls v.pz v.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowEnd : rowFront.drop 6 = [] := by decide +kernel
def rowAt0Kids := ((rowFront.drop 0).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt0ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt0P0X := ((rowAt0Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt0P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC0 : ((rowAt0P0X.drop 0).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC8 : ((rowAt0P0X.drop 8).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC16 : ((rowAt0P0X.drop 16).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC24 : ((rowAt0P0X.drop 24).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC32 : ((rowAt0P0X.drop 32).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC40 : ((rowAt0P0X.drop 40).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC48 : ((rowAt0P0X.drop 48).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC56 : ((rowAt0P0X.drop 56).take 8).all rowAt0P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0XC64 : ((rowAt0P0X.drop 64).take 5).all rowAt0P0F = true := by decide +kernel
abbrev rowAt0P0XJoin := joinAt rowAt0P0X rowAt0P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P0 : ((rowAt0Kids.drop 0).take 3).all rowAt0ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt0Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt0P0XJoin 0 8 rowAt0P0XC0 (rowAt0P0XJoin 8 8 rowAt0P0XC8 (rowAt0P0XJoin 16 8 rowAt0P0XC16 (rowAt0P0XJoin 24 8 rowAt0P0XC24 (rowAt0P0XJoin 32 8 rowAt0P0XC32 (rowAt0P0XJoin 40 8 rowAt0P0XC40 (rowAt0P0XJoin 48 8 rowAt0P0XC48 (rowAt0P0XJoin 56 8 rowAt0P0XC56 (rowAt0P0XJoin 64 5 rowAt0P0XC64 (by change (rowAt0P0X.drop 69).all rowAt0P0F = true; decide +kernel))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P3 : ((rowAt0Kids.drop 3).take 3).all rowAt0ChildTest = true := by decide +kernel
def rowAt0P6X := ((rowAt0Kids.drop 6).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt0P6F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC0 : ((rowAt0P6X.drop 0).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC8 : ((rowAt0P6X.drop 8).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC16 : ((rowAt0P6X.drop 16).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC24 : ((rowAt0P6X.drop 24).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC32 : ((rowAt0P6X.drop 32).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC40 : ((rowAt0P6X.drop 40).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC48 : ((rowAt0P6X.drop 48).take 8).all rowAt0P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6XC56 : ((rowAt0P6X.drop 56).take 2).all rowAt0P6F = true := by decide +kernel
abbrev rowAt0P6XJoin := joinAt rowAt0P6X rowAt0P6F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P6 : ((rowAt0Kids.drop 6).take 3).all rowAt0ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt0Kids.drop 6).take 3)
  · decide +kernel
  · exact (rowAt0P6XJoin 0 8 rowAt0P6XC0 (rowAt0P6XJoin 8 8 rowAt0P6XC8 (rowAt0P6XJoin 16 8 rowAt0P6XC16 (rowAt0P6XJoin 24 8 rowAt0P6XC24 (rowAt0P6XJoin 32 8 rowAt0P6XC32 (rowAt0P6XJoin 40 8 rowAt0P6XC40 (rowAt0P6XJoin 48 8 rowAt0P6XC48 (rowAt0P6XJoin 56 2 rowAt0P6XC56 (by change (rowAt0P6X.drop 58).all rowAt0P6F = true; decide +kernel)))))))))
def rowAt0P9X := ((rowAt0Kids.drop 9).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt0P9F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC0 : ((rowAt0P9X.drop 0).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC8 : ((rowAt0P9X.drop 8).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC16 : ((rowAt0P9X.drop 16).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC24 : ((rowAt0P9X.drop 24).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC32 : ((rowAt0P9X.drop 32).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC40 : ((rowAt0P9X.drop 40).take 8).all rowAt0P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9XC48 : ((rowAt0P9X.drop 48).take 4).all rowAt0P9F = true := by decide +kernel
abbrev rowAt0P9XJoin := joinAt rowAt0P9X rowAt0P9F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P9 : ((rowAt0Kids.drop 9).take 3).all rowAt0ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt0Kids.drop 9).take 3)
  · decide +kernel
  · exact (rowAt0P9XJoin 0 8 rowAt0P9XC0 (rowAt0P9XJoin 8 8 rowAt0P9XC8 (rowAt0P9XJoin 16 8 rowAt0P9XC16 (rowAt0P9XJoin 24 8 rowAt0P9XC24 (rowAt0P9XJoin 32 8 rowAt0P9XC32 (rowAt0P9XJoin 40 8 rowAt0P9XC40 (rowAt0P9XJoin 48 4 rowAt0P9XC48 (by change (rowAt0P9X.drop 52).all rowAt0P9F = true; decide +kernel))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P12 : ((rowAt0Kids.drop 12).take 3).all rowAt0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P15 : ((rowAt0Kids.drop 15).take 3).all rowAt0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P18 : ((rowAt0Kids.drop 18).take 3).all rowAt0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0P21 : ((rowAt0Kids.drop 21).take 3).all rowAt0ChildTest = true := by decide +kernel
abbrev rowAt0KidsJoin := joinAt rowAt0Kids rowAt0ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt0 : ((rowFront.drop 0).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 0).take 1)
  · decide +kernel
  · exact (rowAt0KidsJoin 0 3 rowAt0P0 (rowAt0KidsJoin 3 3 rowAt0P3 (rowAt0KidsJoin 6 3 rowAt0P6 (rowAt0KidsJoin 9 3 rowAt0P9 (rowAt0KidsJoin 12 3 rowAt0P12 (rowAt0KidsJoin 15 3 rowAt0P15 (rowAt0KidsJoin 18 3 rowAt0P18 (rowAt0KidsJoin 21 3 rowAt0P21 (by change (rowAt0Kids.drop 24).all rowAt0ChildTest = true; decide +kernel)))))))))
def rowAt1Kids := ((rowFront.drop 1).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt1ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt1P0X := ((rowAt1Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt1P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC0 : ((rowAt1P0X.drop 0).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC8 : ((rowAt1P0X.drop 8).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC16 : ((rowAt1P0X.drop 16).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC24 : ((rowAt1P0X.drop 24).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC32 : ((rowAt1P0X.drop 32).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC40 : ((rowAt1P0X.drop 40).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC48 : ((rowAt1P0X.drop 48).take 8).all rowAt1P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0XC56 : ((rowAt1P0X.drop 56).take 6).all rowAt1P0F = true := by decide +kernel
abbrev rowAt1P0XJoin := joinAt rowAt1P0X rowAt1P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P0 : ((rowAt1Kids.drop 0).take 3).all rowAt1ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt1Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt1P0XJoin 0 8 rowAt1P0XC0 (rowAt1P0XJoin 8 8 rowAt1P0XC8 (rowAt1P0XJoin 16 8 rowAt1P0XC16 (rowAt1P0XJoin 24 8 rowAt1P0XC24 (rowAt1P0XJoin 32 8 rowAt1P0XC32 (rowAt1P0XJoin 40 8 rowAt1P0XC40 (rowAt1P0XJoin 48 8 rowAt1P0XC48 (rowAt1P0XJoin 56 6 rowAt1P0XC56 (by change (rowAt1P0X.drop 62).all rowAt1P0F = true; decide +kernel)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P3 : ((rowAt1Kids.drop 3).take 3).all rowAt1ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P6 : ((rowAt1Kids.drop 6).take 3).all rowAt1ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P9 : ((rowAt1Kids.drop 9).take 3).all rowAt1ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P12 : ((rowAt1Kids.drop 12).take 3).all rowAt1ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P15 : ((rowAt1Kids.drop 15).take 3).all rowAt1ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1P18 : ((rowAt1Kids.drop 18).take 1).all rowAt1ChildTest = true := by decide +kernel
abbrev rowAt1KidsJoin := joinAt rowAt1Kids rowAt1ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt1 : ((rowFront.drop 1).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 1).take 1)
  · decide +kernel
  · exact (rowAt1KidsJoin 0 3 rowAt1P0 (rowAt1KidsJoin 3 3 rowAt1P3 (rowAt1KidsJoin 6 3 rowAt1P6 (rowAt1KidsJoin 9 3 rowAt1P9 (rowAt1KidsJoin 12 3 rowAt1P12 (rowAt1KidsJoin 15 3 rowAt1P15 (rowAt1KidsJoin 18 1 rowAt1P18 (by change (rowAt1Kids.drop 19).all rowAt1ChildTest = true; decide +kernel))))))))
def rowAt2Kids := ((rowFront.drop 2).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt2ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt2P0X := ((rowAt2Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt2P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC0 : ((rowAt2P0X.drop 0).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC8 : ((rowAt2P0X.drop 8).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC16 : ((rowAt2P0X.drop 16).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC24 : ((rowAt2P0X.drop 24).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC32 : ((rowAt2P0X.drop 32).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC40 : ((rowAt2P0X.drop 40).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC48 : ((rowAt2P0X.drop 48).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC56 : ((rowAt2P0X.drop 56).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC64 : ((rowAt2P0X.drop 64).take 8).all rowAt2P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0XC72 : ((rowAt2P0X.drop 72).take 7).all rowAt2P0F = true := by decide +kernel
abbrev rowAt2P0XJoin := joinAt rowAt2P0X rowAt2P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P0 : ((rowAt2Kids.drop 0).take 3).all rowAt2ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt2Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt2P0XJoin 0 8 rowAt2P0XC0 (rowAt2P0XJoin 8 8 rowAt2P0XC8 (rowAt2P0XJoin 16 8 rowAt2P0XC16 (rowAt2P0XJoin 24 8 rowAt2P0XC24 (rowAt2P0XJoin 32 8 rowAt2P0XC32 (rowAt2P0XJoin 40 8 rowAt2P0XC40 (rowAt2P0XJoin 48 8 rowAt2P0XC48 (rowAt2P0XJoin 56 8 rowAt2P0XC56 (rowAt2P0XJoin 64 8 rowAt2P0XC64 (rowAt2P0XJoin 72 7 rowAt2P0XC72 (by change (rowAt2P0X.drop 79).all rowAt2P0F = true; decide +kernel)))))))))))
def rowAt2P3X := ((rowAt2Kids.drop 3).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt2P3F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC0 : ((rowAt2P3X.drop 0).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC8 : ((rowAt2P3X.drop 8).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC16 : ((rowAt2P3X.drop 16).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC24 : ((rowAt2P3X.drop 24).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC32 : ((rowAt2P3X.drop 32).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC40 : ((rowAt2P3X.drop 40).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC48 : ((rowAt2P3X.drop 48).take 8).all rowAt2P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3XC56 : ((rowAt2P3X.drop 56).take 2).all rowAt2P3F = true := by decide +kernel
abbrev rowAt2P3XJoin := joinAt rowAt2P3X rowAt2P3F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P3 : ((rowAt2Kids.drop 3).take 3).all rowAt2ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt2Kids.drop 3).take 3)
  · decide +kernel
  · exact (rowAt2P3XJoin 0 8 rowAt2P3XC0 (rowAt2P3XJoin 8 8 rowAt2P3XC8 (rowAt2P3XJoin 16 8 rowAt2P3XC16 (rowAt2P3XJoin 24 8 rowAt2P3XC24 (rowAt2P3XJoin 32 8 rowAt2P3XC32 (rowAt2P3XJoin 40 8 rowAt2P3XC40 (rowAt2P3XJoin 48 8 rowAt2P3XC48 (rowAt2P3XJoin 56 2 rowAt2P3XC56 (by change (rowAt2P3X.drop 58).all rowAt2P3F = true; decide +kernel)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P6 : ((rowAt2Kids.drop 6).take 3).all rowAt2ChildTest = true := by decide +kernel
def rowAt2P9X := ((rowAt2Kids.drop 9).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt2P9F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC0 : ((rowAt2P9X.drop 0).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC8 : ((rowAt2P9X.drop 8).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC16 : ((rowAt2P9X.drop 16).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC24 : ((rowAt2P9X.drop 24).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC32 : ((rowAt2P9X.drop 32).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC40 : ((rowAt2P9X.drop 40).take 8).all rowAt2P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9XC48 : ((rowAt2P9X.drop 48).take 2).all rowAt2P9F = true := by decide +kernel
abbrev rowAt2P9XJoin := joinAt rowAt2P9X rowAt2P9F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P9 : ((rowAt2Kids.drop 9).take 3).all rowAt2ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt2Kids.drop 9).take 3)
  · decide +kernel
  · exact (rowAt2P9XJoin 0 8 rowAt2P9XC0 (rowAt2P9XJoin 8 8 rowAt2P9XC8 (rowAt2P9XJoin 16 8 rowAt2P9XC16 (rowAt2P9XJoin 24 8 rowAt2P9XC24 (rowAt2P9XJoin 32 8 rowAt2P9XC32 (rowAt2P9XJoin 40 8 rowAt2P9XC40 (rowAt2P9XJoin 48 2 rowAt2P9XC48 (by change (rowAt2P9X.drop 50).all rowAt2P9F = true; decide +kernel))))))))
def rowAt2P12X := ((rowAt2Kids.drop 12).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt2P12F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC0 : ((rowAt2P12X.drop 0).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC8 : ((rowAt2P12X.drop 8).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC16 : ((rowAt2P12X.drop 16).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC24 : ((rowAt2P12X.drop 24).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC32 : ((rowAt2P12X.drop 32).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC40 : ((rowAt2P12X.drop 40).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC48 : ((rowAt2P12X.drop 48).take 8).all rowAt2P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12XC56 : ((rowAt2P12X.drop 56).take 1).all rowAt2P12F = true := by decide +kernel
abbrev rowAt2P12XJoin := joinAt rowAt2P12X rowAt2P12F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P12 : ((rowAt2Kids.drop 12).take 3).all rowAt2ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt2Kids.drop 12).take 3)
  · decide +kernel
  · exact (rowAt2P12XJoin 0 8 rowAt2P12XC0 (rowAt2P12XJoin 8 8 rowAt2P12XC8 (rowAt2P12XJoin 16 8 rowAt2P12XC16 (rowAt2P12XJoin 24 8 rowAt2P12XC24 (rowAt2P12XJoin 32 8 rowAt2P12XC32 (rowAt2P12XJoin 40 8 rowAt2P12XC40 (rowAt2P12XJoin 48 8 rowAt2P12XC48 (rowAt2P12XJoin 56 1 rowAt2P12XC56 (by change (rowAt2P12X.drop 57).all rowAt2P12F = true; decide +kernel)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P15 : ((rowAt2Kids.drop 15).take 3).all rowAt2ChildTest = true := by decide +kernel
def rowAt2P18X := ((rowAt2Kids.drop 18).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt2P18F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC0 : ((rowAt2P18X.drop 0).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC8 : ((rowAt2P18X.drop 8).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC16 : ((rowAt2P18X.drop 16).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC24 : ((rowAt2P18X.drop 24).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC32 : ((rowAt2P18X.drop 32).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC40 : ((rowAt2P18X.drop 40).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC48 : ((rowAt2P18X.drop 48).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC56 : ((rowAt2P18X.drop 56).take 8).all rowAt2P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18XC64 : ((rowAt2P18X.drop 64).take 8).all rowAt2P18F = true := by decide +kernel
abbrev rowAt2P18XJoin := joinAt rowAt2P18X rowAt2P18F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P18 : ((rowAt2Kids.drop 18).take 3).all rowAt2ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt2Kids.drop 18).take 3)
  · decide +kernel
  · exact (rowAt2P18XJoin 0 8 rowAt2P18XC0 (rowAt2P18XJoin 8 8 rowAt2P18XC8 (rowAt2P18XJoin 16 8 rowAt2P18XC16 (rowAt2P18XJoin 24 8 rowAt2P18XC24 (rowAt2P18XJoin 32 8 rowAt2P18XC32 (rowAt2P18XJoin 40 8 rowAt2P18XC40 (rowAt2P18XJoin 48 8 rowAt2P18XC48 (rowAt2P18XJoin 56 8 rowAt2P18XC56 (rowAt2P18XJoin 64 8 rowAt2P18XC64 (by change (rowAt2P18X.drop 72).all rowAt2P18F = true; decide +kernel))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P21 : ((rowAt2Kids.drop 21).take 3).all rowAt2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P24 : ((rowAt2Kids.drop 24).take 3).all rowAt2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2P27 : ((rowAt2Kids.drop 27).take 3).all rowAt2ChildTest = true := by decide +kernel
abbrev rowAt2KidsJoin := joinAt rowAt2Kids rowAt2ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt2 : ((rowFront.drop 2).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 2).take 1)
  · decide +kernel
  · exact (rowAt2KidsJoin 0 3 rowAt2P0 (rowAt2KidsJoin 3 3 rowAt2P3 (rowAt2KidsJoin 6 3 rowAt2P6 (rowAt2KidsJoin 9 3 rowAt2P9 (rowAt2KidsJoin 12 3 rowAt2P12 (rowAt2KidsJoin 15 3 rowAt2P15 (rowAt2KidsJoin 18 3 rowAt2P18 (rowAt2KidsJoin 21 3 rowAt2P21 (rowAt2KidsJoin 24 3 rowAt2P24 (rowAt2KidsJoin 27 3 rowAt2P27 (by change (rowAt2Kids.drop 30).all rowAt2ChildTest = true; decide +kernel)))))))))))
def rowAt3Kids := ((rowFront.drop 3).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt3ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt3P0X := ((rowAt3Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt3P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC0 : ((rowAt3P0X.drop 0).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC8 : ((rowAt3P0X.drop 8).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC16 : ((rowAt3P0X.drop 16).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC24 : ((rowAt3P0X.drop 24).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC32 : ((rowAt3P0X.drop 32).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC40 : ((rowAt3P0X.drop 40).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC48 : ((rowAt3P0X.drop 48).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC56 : ((rowAt3P0X.drop 56).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC64 : ((rowAt3P0X.drop 64).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC72 : ((rowAt3P0X.drop 72).take 8).all rowAt3P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0XC80 : ((rowAt3P0X.drop 80).take 3).all rowAt3P0F = true := by decide +kernel
abbrev rowAt3P0XJoin := joinAt rowAt3P0X rowAt3P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P0 : ((rowAt3Kids.drop 0).take 3).all rowAt3ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt3Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt3P0XJoin 0 8 rowAt3P0XC0 (rowAt3P0XJoin 8 8 rowAt3P0XC8 (rowAt3P0XJoin 16 8 rowAt3P0XC16 (rowAt3P0XJoin 24 8 rowAt3P0XC24 (rowAt3P0XJoin 32 8 rowAt3P0XC32 (rowAt3P0XJoin 40 8 rowAt3P0XC40 (rowAt3P0XJoin 48 8 rowAt3P0XC48 (rowAt3P0XJoin 56 8 rowAt3P0XC56 (rowAt3P0XJoin 64 8 rowAt3P0XC64 (rowAt3P0XJoin 72 8 rowAt3P0XC72 (rowAt3P0XJoin 80 3 rowAt3P0XC80 (by change (rowAt3P0X.drop 83).all rowAt3P0F = true; decide +kernel))))))))))))
def rowAt3P3X := ((rowAt3Kids.drop 3).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt3P3F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC0 : ((rowAt3P3X.drop 0).take 8).all rowAt3P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC8 : ((rowAt3P3X.drop 8).take 8).all rowAt3P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC16 : ((rowAt3P3X.drop 16).take 8).all rowAt3P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC24 : ((rowAt3P3X.drop 24).take 8).all rowAt3P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC32 : ((rowAt3P3X.drop 32).take 8).all rowAt3P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3XC40 : ((rowAt3P3X.drop 40).take 6).all rowAt3P3F = true := by decide +kernel
abbrev rowAt3P3XJoin := joinAt rowAt3P3X rowAt3P3F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P3 : ((rowAt3Kids.drop 3).take 3).all rowAt3ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt3Kids.drop 3).take 3)
  · decide +kernel
  · exact (rowAt3P3XJoin 0 8 rowAt3P3XC0 (rowAt3P3XJoin 8 8 rowAt3P3XC8 (rowAt3P3XJoin 16 8 rowAt3P3XC16 (rowAt3P3XJoin 24 8 rowAt3P3XC24 (rowAt3P3XJoin 32 8 rowAt3P3XC32 (rowAt3P3XJoin 40 6 rowAt3P3XC40 (by change (rowAt3P3X.drop 46).all rowAt3P3F = true; decide +kernel)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P6 : ((rowAt3Kids.drop 6).take 3).all rowAt3ChildTest = true := by decide +kernel
def rowAt3P9X := ((rowAt3Kids.drop 9).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt3P9F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC0 : ((rowAt3P9X.drop 0).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC8 : ((rowAt3P9X.drop 8).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC16 : ((rowAt3P9X.drop 16).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC24 : ((rowAt3P9X.drop 24).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC32 : ((rowAt3P9X.drop 32).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC40 : ((rowAt3P9X.drop 40).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC48 : ((rowAt3P9X.drop 48).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC56 : ((rowAt3P9X.drop 56).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC64 : ((rowAt3P9X.drop 64).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC72 : ((rowAt3P9X.drop 72).take 8).all rowAt3P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9XC80 : ((rowAt3P9X.drop 80).take 2).all rowAt3P9F = true := by decide +kernel
abbrev rowAt3P9XJoin := joinAt rowAt3P9X rowAt3P9F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P9 : ((rowAt3Kids.drop 9).take 3).all rowAt3ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt3Kids.drop 9).take 3)
  · decide +kernel
  · exact (rowAt3P9XJoin 0 8 rowAt3P9XC0 (rowAt3P9XJoin 8 8 rowAt3P9XC8 (rowAt3P9XJoin 16 8 rowAt3P9XC16 (rowAt3P9XJoin 24 8 rowAt3P9XC24 (rowAt3P9XJoin 32 8 rowAt3P9XC32 (rowAt3P9XJoin 40 8 rowAt3P9XC40 (rowAt3P9XJoin 48 8 rowAt3P9XC48 (rowAt3P9XJoin 56 8 rowAt3P9XC56 (rowAt3P9XJoin 64 8 rowAt3P9XC64 (rowAt3P9XJoin 72 8 rowAt3P9XC72 (rowAt3P9XJoin 80 2 rowAt3P9XC80 (by change (rowAt3P9X.drop 82).all rowAt3P9F = true; decide +kernel))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P12 : ((rowAt3Kids.drop 12).take 3).all rowAt3ChildTest = true := by decide +kernel
def rowAt3P15X := ((rowAt3Kids.drop 15).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt3P15F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC0 : ((rowAt3P15X.drop 0).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC8 : ((rowAt3P15X.drop 8).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC16 : ((rowAt3P15X.drop 16).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC24 : ((rowAt3P15X.drop 24).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC32 : ((rowAt3P15X.drop 32).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC40 : ((rowAt3P15X.drop 40).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC48 : ((rowAt3P15X.drop 48).take 8).all rowAt3P15F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15XC56 : ((rowAt3P15X.drop 56).take 8).all rowAt3P15F = true := by decide +kernel
abbrev rowAt3P15XJoin := joinAt rowAt3P15X rowAt3P15F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P15 : ((rowAt3Kids.drop 15).take 3).all rowAt3ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt3Kids.drop 15).take 3)
  · decide +kernel
  · exact (rowAt3P15XJoin 0 8 rowAt3P15XC0 (rowAt3P15XJoin 8 8 rowAt3P15XC8 (rowAt3P15XJoin 16 8 rowAt3P15XC16 (rowAt3P15XJoin 24 8 rowAt3P15XC24 (rowAt3P15XJoin 32 8 rowAt3P15XC32 (rowAt3P15XJoin 40 8 rowAt3P15XC40 (rowAt3P15XJoin 48 8 rowAt3P15XC48 (rowAt3P15XJoin 56 8 rowAt3P15XC56 (by change (rowAt3P15X.drop 64).all rowAt3P15F = true; decide +kernel)))))))))
def rowAt3P18X := ((rowAt3Kids.drop 18).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt3P18F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC0 : ((rowAt3P18X.drop 0).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC8 : ((rowAt3P18X.drop 8).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC16 : ((rowAt3P18X.drop 16).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC24 : ((rowAt3P18X.drop 24).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC32 : ((rowAt3P18X.drop 32).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC40 : ((rowAt3P18X.drop 40).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC48 : ((rowAt3P18X.drop 48).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC56 : ((rowAt3P18X.drop 56).take 8).all rowAt3P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18XC64 : ((rowAt3P18X.drop 64).take 2).all rowAt3P18F = true := by decide +kernel
abbrev rowAt3P18XJoin := joinAt rowAt3P18X rowAt3P18F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P18 : ((rowAt3Kids.drop 18).take 3).all rowAt3ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt3Kids.drop 18).take 3)
  · decide +kernel
  · exact (rowAt3P18XJoin 0 8 rowAt3P18XC0 (rowAt3P18XJoin 8 8 rowAt3P18XC8 (rowAt3P18XJoin 16 8 rowAt3P18XC16 (rowAt3P18XJoin 24 8 rowAt3P18XC24 (rowAt3P18XJoin 32 8 rowAt3P18XC32 (rowAt3P18XJoin 40 8 rowAt3P18XC40 (rowAt3P18XJoin 48 8 rowAt3P18XC48 (rowAt3P18XJoin 56 8 rowAt3P18XC56 (rowAt3P18XJoin 64 2 rowAt3P18XC64 (by change (rowAt3P18X.drop 66).all rowAt3P18F = true; decide +kernel))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P21 : ((rowAt3Kids.drop 21).take 3).all rowAt3ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P24 : ((rowAt3Kids.drop 24).take 3).all rowAt3ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3P27 : ((rowAt3Kids.drop 27).take 2).all rowAt3ChildTest = true := by decide +kernel
abbrev rowAt3KidsJoin := joinAt rowAt3Kids rowAt3ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt3 : ((rowFront.drop 3).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 3).take 1)
  · decide +kernel
  · exact (rowAt3KidsJoin 0 3 rowAt3P0 (rowAt3KidsJoin 3 3 rowAt3P3 (rowAt3KidsJoin 6 3 rowAt3P6 (rowAt3KidsJoin 9 3 rowAt3P9 (rowAt3KidsJoin 12 3 rowAt3P12 (rowAt3KidsJoin 15 3 rowAt3P15 (rowAt3KidsJoin 18 3 rowAt3P18 (rowAt3KidsJoin 21 3 rowAt3P21 (rowAt3KidsJoin 24 3 rowAt3P24 (rowAt3KidsJoin 27 2 rowAt3P27 (by change (rowAt3Kids.drop 29).all rowAt3ChildTest = true; decide +kernel)))))))))))
def rowAt4Kids := ((rowFront.drop 4).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt4ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt4P0X := ((rowAt4Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC0 : ((rowAt4P0X.drop 0).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC8 : ((rowAt4P0X.drop 8).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC16 : ((rowAt4P0X.drop 16).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC24 : ((rowAt4P0X.drop 24).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC32 : ((rowAt4P0X.drop 32).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC40 : ((rowAt4P0X.drop 40).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC48 : ((rowAt4P0X.drop 48).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC56 : ((rowAt4P0X.drop 56).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC64 : ((rowAt4P0X.drop 64).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC72 : ((rowAt4P0X.drop 72).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC80 : ((rowAt4P0X.drop 80).take 8).all rowAt4P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0XC88 : ((rowAt4P0X.drop 88).take 3).all rowAt4P0F = true := by decide +kernel
abbrev rowAt4P0XJoin := joinAt rowAt4P0X rowAt4P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P0 : ((rowAt4Kids.drop 0).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt4P0XJoin 0 8 rowAt4P0XC0 (rowAt4P0XJoin 8 8 rowAt4P0XC8 (rowAt4P0XJoin 16 8 rowAt4P0XC16 (rowAt4P0XJoin 24 8 rowAt4P0XC24 (rowAt4P0XJoin 32 8 rowAt4P0XC32 (rowAt4P0XJoin 40 8 rowAt4P0XC40 (rowAt4P0XJoin 48 8 rowAt4P0XC48 (rowAt4P0XJoin 56 8 rowAt4P0XC56 (rowAt4P0XJoin 64 8 rowAt4P0XC64 (rowAt4P0XJoin 72 8 rowAt4P0XC72 (rowAt4P0XJoin 80 8 rowAt4P0XC80 (rowAt4P0XJoin 88 3 rowAt4P0XC88 (by change (rowAt4P0X.drop 91).all rowAt4P0F = true; decide +kernel)))))))))))))
def rowAt4P3X := ((rowAt4Kids.drop 3).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P3F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC0 : ((rowAt4P3X.drop 0).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC8 : ((rowAt4P3X.drop 8).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC16 : ((rowAt4P3X.drop 16).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC24 : ((rowAt4P3X.drop 24).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC32 : ((rowAt4P3X.drop 32).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC40 : ((rowAt4P3X.drop 40).take 8).all rowAt4P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3XC48 : ((rowAt4P3X.drop 48).take 2).all rowAt4P3F = true := by decide +kernel
abbrev rowAt4P3XJoin := joinAt rowAt4P3X rowAt4P3F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P3 : ((rowAt4Kids.drop 3).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 3).take 3)
  · decide +kernel
  · exact (rowAt4P3XJoin 0 8 rowAt4P3XC0 (rowAt4P3XJoin 8 8 rowAt4P3XC8 (rowAt4P3XJoin 16 8 rowAt4P3XC16 (rowAt4P3XJoin 24 8 rowAt4P3XC24 (rowAt4P3XJoin 32 8 rowAt4P3XC32 (rowAt4P3XJoin 40 8 rowAt4P3XC40 (rowAt4P3XJoin 48 2 rowAt4P3XC48 (by change (rowAt4P3X.drop 50).all rowAt4P3F = true; decide +kernel))))))))
def rowAt4P6X := ((rowAt4Kids.drop 6).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P6F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6XC0 : ((rowAt4P6X.drop 0).take 8).all rowAt4P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6XC8 : ((rowAt4P6X.drop 8).take 8).all rowAt4P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6XC16 : ((rowAt4P6X.drop 16).take 8).all rowAt4P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6XC24 : ((rowAt4P6X.drop 24).take 8).all rowAt4P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6XC32 : ((rowAt4P6X.drop 32).take 3).all rowAt4P6F = true := by decide +kernel
abbrev rowAt4P6XJoin := joinAt rowAt4P6X rowAt4P6F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P6 : ((rowAt4Kids.drop 6).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 6).take 3)
  · decide +kernel
  · exact (rowAt4P6XJoin 0 8 rowAt4P6XC0 (rowAt4P6XJoin 8 8 rowAt4P6XC8 (rowAt4P6XJoin 16 8 rowAt4P6XC16 (rowAt4P6XJoin 24 8 rowAt4P6XC24 (rowAt4P6XJoin 32 3 rowAt4P6XC32 (by change (rowAt4P6X.drop 35).all rowAt4P6F = true; decide +kernel))))))
def rowAt4P9X := ((rowAt4Kids.drop 9).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P9F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC0 : ((rowAt4P9X.drop 0).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC8 : ((rowAt4P9X.drop 8).take 8).all rowAt4P9F = true := by decide +kernel
def rowAt4P9XC16X := ((rowAt4P9X.drop 16).take 8).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 8)
def rowAt4P9XC16F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC0 : ((rowAt4P9XC16X.drop 0).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC8 : ((rowAt4P9XC16X.drop 8).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC16 : ((rowAt4P9XC16X.drop 16).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC24 : ((rowAt4P9XC16X.drop 24).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC32 : ((rowAt4P9XC16X.drop 32).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC40 : ((rowAt4P9XC16X.drop 40).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC48 : ((rowAt4P9XC16X.drop 48).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC56 : ((rowAt4P9XC16X.drop 56).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC64 : ((rowAt4P9XC16X.drop 64).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC72 : ((rowAt4P9XC16X.drop 72).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC80 : ((rowAt4P9XC16X.drop 80).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC88 : ((rowAt4P9XC16X.drop 88).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC96 : ((rowAt4P9XC16X.drop 96).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC104 : ((rowAt4P9XC16X.drop 104).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC112 : ((rowAt4P9XC16X.drop 112).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC120 : ((rowAt4P9XC16X.drop 120).take 8).all rowAt4P9XC16F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16XC128 : ((rowAt4P9XC16X.drop 128).take 6).all rowAt4P9XC16F = true := by decide +kernel
abbrev rowAt4P9XC16XJoin := joinAt rowAt4P9XC16X rowAt4P9XC16F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC16 : ((rowAt4P9X.drop 16).take 8).all rowAt4P9F = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 6 ((rowAt4P9X.drop 16).take 8)
  · decide +kernel
  · exact (rowAt4P9XC16XJoin 0 8 rowAt4P9XC16XC0 (rowAt4P9XC16XJoin 8 8 rowAt4P9XC16XC8 (rowAt4P9XC16XJoin 16 8 rowAt4P9XC16XC16 (rowAt4P9XC16XJoin 24 8 rowAt4P9XC16XC24 (rowAt4P9XC16XJoin 32 8 rowAt4P9XC16XC32 (rowAt4P9XC16XJoin 40 8 rowAt4P9XC16XC40 (rowAt4P9XC16XJoin 48 8 rowAt4P9XC16XC48 (rowAt4P9XC16XJoin 56 8 rowAt4P9XC16XC56 (rowAt4P9XC16XJoin 64 8 rowAt4P9XC16XC64 (rowAt4P9XC16XJoin 72 8 rowAt4P9XC16XC72 (rowAt4P9XC16XJoin 80 8 rowAt4P9XC16XC80 (rowAt4P9XC16XJoin 88 8 rowAt4P9XC16XC88 (rowAt4P9XC16XJoin 96 8 rowAt4P9XC16XC96 (rowAt4P9XC16XJoin 104 8 rowAt4P9XC16XC104 (rowAt4P9XC16XJoin 112 8 rowAt4P9XC16XC112 (rowAt4P9XC16XJoin 120 8 rowAt4P9XC16XC120 (rowAt4P9XC16XJoin 128 6 rowAt4P9XC16XC128 (by change (rowAt4P9XC16X.drop 134).all rowAt4P9XC16F = true; decide +kernel))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC24 : ((rowAt4P9X.drop 24).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC32 : ((rowAt4P9X.drop 32).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC40 : ((rowAt4P9X.drop 40).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC48 : ((rowAt4P9X.drop 48).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC56 : ((rowAt4P9X.drop 56).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC64 : ((rowAt4P9X.drop 64).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC72 : ((rowAt4P9X.drop 72).take 8).all rowAt4P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9XC80 : ((rowAt4P9X.drop 80).take 7).all rowAt4P9F = true := by decide +kernel
abbrev rowAt4P9XJoin := joinAt rowAt4P9X rowAt4P9F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P9 : ((rowAt4Kids.drop 9).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 9).take 3)
  · decide +kernel
  · exact (rowAt4P9XJoin 0 8 rowAt4P9XC0 (rowAt4P9XJoin 8 8 rowAt4P9XC8 (rowAt4P9XJoin 16 8 rowAt4P9XC16 (rowAt4P9XJoin 24 8 rowAt4P9XC24 (rowAt4P9XJoin 32 8 rowAt4P9XC32 (rowAt4P9XJoin 40 8 rowAt4P9XC40 (rowAt4P9XJoin 48 8 rowAt4P9XC48 (rowAt4P9XJoin 56 8 rowAt4P9XC56 (rowAt4P9XJoin 64 8 rowAt4P9XC64 (rowAt4P9XJoin 72 8 rowAt4P9XC72 (rowAt4P9XJoin 80 7 rowAt4P9XC80 (by change (rowAt4P9X.drop 87).all rowAt4P9F = true; decide +kernel))))))))))))
def rowAt4P12X := ((rowAt4Kids.drop 12).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P12F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC0 : ((rowAt4P12X.drop 0).take 8).all rowAt4P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC8 : ((rowAt4P12X.drop 8).take 8).all rowAt4P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC16 : ((rowAt4P12X.drop 16).take 8).all rowAt4P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC24 : ((rowAt4P12X.drop 24).take 8).all rowAt4P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC32 : ((rowAt4P12X.drop 32).take 8).all rowAt4P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12XC40 : ((rowAt4P12X.drop 40).take 6).all rowAt4P12F = true := by decide +kernel
abbrev rowAt4P12XJoin := joinAt rowAt4P12X rowAt4P12F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P12 : ((rowAt4Kids.drop 12).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 12).take 3)
  · decide +kernel
  · exact (rowAt4P12XJoin 0 8 rowAt4P12XC0 (rowAt4P12XJoin 8 8 rowAt4P12XC8 (rowAt4P12XJoin 16 8 rowAt4P12XC16 (rowAt4P12XJoin 24 8 rowAt4P12XC24 (rowAt4P12XJoin 32 8 rowAt4P12XC32 (rowAt4P12XJoin 40 6 rowAt4P12XC40 (by change (rowAt4P12X.drop 46).all rowAt4P12F = true; decide +kernel)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P15 : ((rowAt4Kids.drop 15).take 3).all rowAt4ChildTest = true := by decide +kernel
def rowAt4P18X := ((rowAt4Kids.drop 18).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt4P18F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC0 : ((rowAt4P18X.drop 0).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC8 : ((rowAt4P18X.drop 8).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC16 : ((rowAt4P18X.drop 16).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC24 : ((rowAt4P18X.drop 24).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC32 : ((rowAt4P18X.drop 32).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC40 : ((rowAt4P18X.drop 40).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC48 : ((rowAt4P18X.drop 48).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC56 : ((rowAt4P18X.drop 56).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC64 : ((rowAt4P18X.drop 64).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC72 : ((rowAt4P18X.drop 72).take 8).all rowAt4P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18XC80 : ((rowAt4P18X.drop 80).take 5).all rowAt4P18F = true := by decide +kernel
abbrev rowAt4P18XJoin := joinAt rowAt4P18X rowAt4P18F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P18 : ((rowAt4Kids.drop 18).take 3).all rowAt4ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt4Kids.drop 18).take 3)
  · decide +kernel
  · exact (rowAt4P18XJoin 0 8 rowAt4P18XC0 (rowAt4P18XJoin 8 8 rowAt4P18XC8 (rowAt4P18XJoin 16 8 rowAt4P18XC16 (rowAt4P18XJoin 24 8 rowAt4P18XC24 (rowAt4P18XJoin 32 8 rowAt4P18XC32 (rowAt4P18XJoin 40 8 rowAt4P18XC40 (rowAt4P18XJoin 48 8 rowAt4P18XC48 (rowAt4P18XJoin 56 8 rowAt4P18XC56 (rowAt4P18XJoin 64 8 rowAt4P18XC64 (rowAt4P18XJoin 72 8 rowAt4P18XC72 (rowAt4P18XJoin 80 5 rowAt4P18XC80 (by change (rowAt4P18X.drop 85).all rowAt4P18F = true; decide +kernel))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P21 : ((rowAt4Kids.drop 21).take 3).all rowAt4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P24 : ((rowAt4Kids.drop 24).take 3).all rowAt4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P27 : ((rowAt4Kids.drop 27).take 3).all rowAt4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4P30 : ((rowAt4Kids.drop 30).take 1).all rowAt4ChildTest = true := by decide +kernel
abbrev rowAt4KidsJoin := joinAt rowAt4Kids rowAt4ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt4 : ((rowFront.drop 4).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 4).take 1)
  · decide +kernel
  · exact (rowAt4KidsJoin 0 3 rowAt4P0 (rowAt4KidsJoin 3 3 rowAt4P3 (rowAt4KidsJoin 6 3 rowAt4P6 (rowAt4KidsJoin 9 3 rowAt4P9 (rowAt4KidsJoin 12 3 rowAt4P12 (rowAt4KidsJoin 15 3 rowAt4P15 (rowAt4KidsJoin 18 3 rowAt4P18 (rowAt4KidsJoin 21 3 rowAt4P21 (rowAt4KidsJoin 24 3 rowAt4P24 (rowAt4KidsJoin 27 3 rowAt4P27 (rowAt4KidsJoin 30 1 rowAt4P30 (by change (rowAt4Kids.drop 31).all rowAt4ChildTest = true; decide +kernel))))))))))))
def rowAt5Kids := ((rowFront.drop 5).take 1).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 10)
def rowAt5ChildTest (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 10 s.ls s.pz s.ws
def rowAt5P0X := ((rowAt5Kids.drop 0).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt5P0F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC0 : ((rowAt5P0X.drop 0).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC8 : ((rowAt5P0X.drop 8).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC16 : ((rowAt5P0X.drop 16).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC24 : ((rowAt5P0X.drop 24).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC32 : ((rowAt5P0X.drop 32).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC40 : ((rowAt5P0X.drop 40).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC48 : ((rowAt5P0X.drop 48).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC56 : ((rowAt5P0X.drop 56).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC64 : ((rowAt5P0X.drop 64).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC72 : ((rowAt5P0X.drop 72).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC80 : ((rowAt5P0X.drop 80).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC88 : ((rowAt5P0X.drop 88).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC96 : ((rowAt5P0X.drop 96).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC104 : ((rowAt5P0X.drop 104).take 8).all rowAt5P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0XC112 : ((rowAt5P0X.drop 112).take 1).all rowAt5P0F = true := by decide +kernel
abbrev rowAt5P0XJoin := joinAt rowAt5P0X rowAt5P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P0 : ((rowAt5Kids.drop 0).take 3).all rowAt5ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt5Kids.drop 0).take 3)
  · decide +kernel
  · exact (rowAt5P0XJoin 0 8 rowAt5P0XC0 (rowAt5P0XJoin 8 8 rowAt5P0XC8 (rowAt5P0XJoin 16 8 rowAt5P0XC16 (rowAt5P0XJoin 24 8 rowAt5P0XC24 (rowAt5P0XJoin 32 8 rowAt5P0XC32 (rowAt5P0XJoin 40 8 rowAt5P0XC40 (rowAt5P0XJoin 48 8 rowAt5P0XC48 (rowAt5P0XJoin 56 8 rowAt5P0XC56 (rowAt5P0XJoin 64 8 rowAt5P0XC64 (rowAt5P0XJoin 72 8 rowAt5P0XC72 (rowAt5P0XJoin 80 8 rowAt5P0XC80 (rowAt5P0XJoin 88 8 rowAt5P0XC88 (rowAt5P0XJoin 96 8 rowAt5P0XC96 (rowAt5P0XJoin 104 8 rowAt5P0XC104 (rowAt5P0XJoin 112 1 rowAt5P0XC112 (by change (rowAt5P0X.drop 113).all rowAt5P0F = true; decide +kernel))))))))))))))))
def rowAt5P3X := ((rowAt5Kids.drop 3).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt5P3F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC0 : ((rowAt5P3X.drop 0).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC8 : ((rowAt5P3X.drop 8).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC16 : ((rowAt5P3X.drop 16).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC24 : ((rowAt5P3X.drop 24).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC32 : ((rowAt5P3X.drop 32).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC40 : ((rowAt5P3X.drop 40).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC48 : ((rowAt5P3X.drop 48).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC56 : ((rowAt5P3X.drop 56).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC64 : ((rowAt5P3X.drop 64).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC72 : ((rowAt5P3X.drop 72).take 8).all rowAt5P3F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3XC80 : ((rowAt5P3X.drop 80).take 5).all rowAt5P3F = true := by decide +kernel
abbrev rowAt5P3XJoin := joinAt rowAt5P3X rowAt5P3F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P3 : ((rowAt5Kids.drop 3).take 3).all rowAt5ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt5Kids.drop 3).take 3)
  · decide +kernel
  · exact (rowAt5P3XJoin 0 8 rowAt5P3XC0 (rowAt5P3XJoin 8 8 rowAt5P3XC8 (rowAt5P3XJoin 16 8 rowAt5P3XC16 (rowAt5P3XJoin 24 8 rowAt5P3XC24 (rowAt5P3XJoin 32 8 rowAt5P3XC32 (rowAt5P3XJoin 40 8 rowAt5P3XC40 (rowAt5P3XJoin 48 8 rowAt5P3XC48 (rowAt5P3XJoin 56 8 rowAt5P3XC56 (rowAt5P3XJoin 64 8 rowAt5P3XC64 (rowAt5P3XJoin 72 8 rowAt5P3XC72 (rowAt5P3XJoin 80 5 rowAt5P3XC80 (by change (rowAt5P3X.drop 85).all rowAt5P3F = true; decide +kernel))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P6 : ((rowAt5Kids.drop 6).take 3).all rowAt5ChildTest = true := by decide +kernel
def rowAt5P9X := ((rowAt5Kids.drop 9).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt5P9F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC0 : ((rowAt5P9X.drop 0).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC8 : ((rowAt5P9X.drop 8).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC16 : ((rowAt5P9X.drop 16).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC24 : ((rowAt5P9X.drop 24).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC32 : ((rowAt5P9X.drop 32).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC40 : ((rowAt5P9X.drop 40).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC48 : ((rowAt5P9X.drop 48).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC56 : ((rowAt5P9X.drop 56).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC64 : ((rowAt5P9X.drop 64).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC72 : ((rowAt5P9X.drop 72).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC80 : ((rowAt5P9X.drop 80).take 8).all rowAt5P9F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9XC88 : ((rowAt5P9X.drop 88).take 7).all rowAt5P9F = true := by decide +kernel
abbrev rowAt5P9XJoin := joinAt rowAt5P9X rowAt5P9F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P9 : ((rowAt5Kids.drop 9).take 3).all rowAt5ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt5Kids.drop 9).take 3)
  · decide +kernel
  · exact (rowAt5P9XJoin 0 8 rowAt5P9XC0 (rowAt5P9XJoin 8 8 rowAt5P9XC8 (rowAt5P9XJoin 16 8 rowAt5P9XC16 (rowAt5P9XJoin 24 8 rowAt5P9XC24 (rowAt5P9XJoin 32 8 rowAt5P9XC32 (rowAt5P9XJoin 40 8 rowAt5P9XC40 (rowAt5P9XJoin 48 8 rowAt5P9XC48 (rowAt5P9XJoin 56 8 rowAt5P9XC56 (rowAt5P9XJoin 64 8 rowAt5P9XC64 (rowAt5P9XJoin 72 8 rowAt5P9XC72 (rowAt5P9XJoin 80 8 rowAt5P9XC80 (rowAt5P9XJoin 88 7 rowAt5P9XC88 (by change (rowAt5P9X.drop 95).all rowAt5P9F = true; decide +kernel)))))))))))))
def rowAt5P12X := ((rowAt5Kids.drop 12).take 3).flatMap (kidsL 33554400 (2 ^ 96 - 1 : Nat) 2233928386592 9)
def rowAt5P12F (s : St) := !noptF 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC0 : ((rowAt5P12X.drop 0).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC8 : ((rowAt5P12X.drop 8).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC16 : ((rowAt5P12X.drop 16).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC24 : ((rowAt5P12X.drop 24).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC32 : ((rowAt5P12X.drop 32).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC40 : ((rowAt5P12X.drop 40).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC48 : ((rowAt5P12X.drop 48).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC56 : ((rowAt5P12X.drop 56).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC64 : ((rowAt5P12X.drop 64).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC72 : ((rowAt5P12X.drop 72).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC80 : ((rowAt5P12X.drop 80).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC88 : ((rowAt5P12X.drop 88).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC96 : ((rowAt5P12X.drop 96).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC104 : ((rowAt5P12X.drop 104).take 8).all rowAt5P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12XC112 : ((rowAt5P12X.drop 112).take 4).all rowAt5P12F = true := by decide +kernel
abbrev rowAt5P12XJoin := joinAt rowAt5P12X rowAt5P12F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P12 : ((rowAt5Kids.drop 12).take 3).all rowAt5ChildTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 7 ((rowAt5Kids.drop 12).take 3)
  · decide +kernel
  · exact (rowAt5P12XJoin 0 8 rowAt5P12XC0 (rowAt5P12XJoin 8 8 rowAt5P12XC8 (rowAt5P12XJoin 16 8 rowAt5P12XC16 (rowAt5P12XJoin 24 8 rowAt5P12XC24 (rowAt5P12XJoin 32 8 rowAt5P12XC32 (rowAt5P12XJoin 40 8 rowAt5P12XC40 (rowAt5P12XJoin 48 8 rowAt5P12XC48 (rowAt5P12XJoin 56 8 rowAt5P12XC56 (rowAt5P12XJoin 64 8 rowAt5P12XC64 (rowAt5P12XJoin 72 8 rowAt5P12XC72 (rowAt5P12XJoin 80 8 rowAt5P12XC80 (rowAt5P12XJoin 88 8 rowAt5P12XC88 (rowAt5P12XJoin 96 8 rowAt5P12XC96 (rowAt5P12XJoin 104 8 rowAt5P12XC104 (rowAt5P12XJoin 112 4 rowAt5P12XC112 (by change (rowAt5P12X.drop 116).all rowAt5P12F = true; decide +kernel))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P15 : ((rowAt5Kids.drop 15).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P18 : ((rowAt5Kids.drop 18).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P21 : ((rowAt5Kids.drop 21).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P24 : ((rowAt5Kids.drop 24).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P27 : ((rowAt5Kids.drop 27).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P30 : ((rowAt5Kids.drop 30).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P33 : ((rowAt5Kids.drop 33).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P36 : ((rowAt5Kids.drop 36).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P39 : ((rowAt5Kids.drop 39).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P42 : ((rowAt5Kids.drop 42).take 3).all rowAt5ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5P45 : ((rowAt5Kids.drop 45).take 2).all rowAt5ChildTest = true := by decide +kernel
abbrev rowAt5KidsJoin := joinAt rowAt5Kids rowAt5ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rowAt5 : ((rowFront.drop 5).take 1).all rowTest = true := by
  apply expand_refute 33554400 22658432 10895968 (2 ^ 96 - 1 : Nat) 2233928386592 8 ((rowFront.drop 5).take 1)
  · decide +kernel
  · exact (rowAt5KidsJoin 0 3 rowAt5P0 (rowAt5KidsJoin 3 3 rowAt5P3 (rowAt5KidsJoin 6 3 rowAt5P6 (rowAt5KidsJoin 9 3 rowAt5P9 (rowAt5KidsJoin 12 3 rowAt5P12 (rowAt5KidsJoin 15 3 rowAt5P15 (rowAt5KidsJoin 18 3 rowAt5P18 (rowAt5KidsJoin 21 3 rowAt5P21 (rowAt5KidsJoin 24 3 rowAt5P24 (rowAt5KidsJoin 27 3 rowAt5P27 (rowAt5KidsJoin 30 3 rowAt5P30 (rowAt5KidsJoin 33 3 rowAt5P33 (rowAt5KidsJoin 36 3 rowAt5P36 (rowAt5KidsJoin 39 3 rowAt5P39 (rowAt5KidsJoin 42 3 rowAt5P42 (rowAt5KidsJoin 45 2 rowAt5P45 (by change (rowAt5Kids.drop 47).all rowAt5ChildTest = true; decide +kernel)))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_235 : Lower (without 2) 25190400 3 := by
  apply @ofRun (without 2) _ 16785408 8404992 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_243 : Lower (without 2) 811008 3 := by
  apply @ofRun (without 2) _ 532480 278528 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_371 : Lower (without 2) 675840 3 := by
  apply @ofRun (without 2) _ 528384 147456 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_427 : Lower (without 2) 18892800 3 := by
  apply @ofRun (without 2) _ 16779264 2113536 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_807 : Lower (without 2) 6488064 2 := b2_2_807
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_707 : Lower (without 2) 9741312 2 := by
  apply @ofRun (without 2) _ 1090560 8650752 0xff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_237 : Lower (without 2) 25166592 2 := b2_2_237
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_245 : Lower (without 2) 787200 2 := b2_2_245
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_373 : Lower (without 2) 656000 2 := b2_2_373
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_107 : Lower (without 2) 29388800 4 := by
  apply @ofRun (without 2) _ 20983808 8404992 0xff 32 32 _ [(25190400, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_235
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_227 : Lower (without 2) 25976832 4 := by
  apply @ofRun (without 2) _ 17309696 8667136 0x1ff 2080 2080 _ [(25190400, 4), (811008, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_235, b0_2_243⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_355 : Lower (without 2) 21647360 4 := by
  apply @ofRun (without 2) _ 21499904 147456 0xff 32 32 _ [(675840, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_371
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_179 : Lower (without 2) 878592 4 := by
  apply @ofRun (without 2) _ 600064 278528 0xff 32 32 _ [(811008, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_243
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_419 : Lower (without 2) 19482624 4 := by
  apply @ofRun (without 2) _ 17369088 2113536 0xff 32 32 _ [(18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_427
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_299 : Lower (without 2) 23091200 4 := by
  apply @ofRun (without 2) _ 20977664 2113536 0xff 32 32 _ [(18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_427
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_307 : Lower (without 2) 743424 4 := by
  apply @ofRun (without 2) _ 595968 147456 0xff 32 32 _ [(675840, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_371
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_295 : Lower (without 2) 23789568 3 := b2_2_295
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_803 : Lower (without 2) 6494208 3 := by
  apply @ofRun (without 2) _ 4265984 2228224 0xff 32 32 _ [(6488064, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_807
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_203 : Lower (without 2) 26240000 4 := by
  apply @ofRun (without 2) _ 17835008 8404992 0xff 32 32 _ [(25190400, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_235
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_211 : Lower (without 2) 844800 4 := by
  apply @ofRun (without 2) _ 566272 278528 0xff 32 32 _ [(811008, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_243
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_339 : Lower (without 2) 709632 4 := by
  apply @ofRun (without 2) _ 562176 147456 0xff 32 32 _ [(675840, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_371
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_395 : Lower (without 2) 19942400 4 := by
  apply @ofRun (without 2) _ 17828864 2113536 0xff 32 32 _ [(18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_427
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_775 : Lower (without 2) 7569408 3 := by
  apply @ofRun (without 2) _ 5341184 2228224 0xff 32 32 _ [(6488064, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_807
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_109 : Lower (without 2) 29361024 3 := b2_2_109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_117 : Lower (without 2) 918400 3 := b2_2_117
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_229 : Lower (without 2) 25953024 3 := b2_2_229
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_357 : Lower (without 2) 21627520 3 := b2_2_357
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_693 : Lower (without 2) 328000 2 := b2_2_693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_821 : Lower (without 2) 196800 2 := b2_2_821
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_185 : Lower (without 2) 27456 2 := by
  apply @ofRun (without 2) _ 10496 16960 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_681 : Lower (without 2) 10496320 2 := by
  apply @ofRun (without 2) _ 10496 10485824 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_433 : Lower (without 2) 608832 2 := by
  apply @ofRun (without 2) _ 591872 16960 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_675 : Lower (without 2) 10823680 2 := by
  apply @ofRun (without 2) _ 75776 10747904 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_313 : Lower (without 2) 23232 2 := by
  apply @ofRun (without 2) _ 6272 16960 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_809 : Lower (without 2) 6297792 2 := by
  apply @ofRun (without 2) _ 4200576 2097216 0xff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_611 : Lower (without 2) 12988416 2 := by
  apply @ofRun (without 2) _ 4206592 8781824 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_717 : Lower (without 2) 9437472 2 := by
  apply @ofRun (without 2) _ 1048832 8388640 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_725 : Lower (without 2) 295200 2 := by
  apply @ofRun (without 2) _ 33024 262176 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_853 : Lower (without 2) 164000 2 := by
  apply @ofRun (without 2) _ 32896 131104 0xf 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_217 : Lower (without 2) 26400 2 := by
  apply @ofRun (without 2) _ 9472 16928 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_457 : Lower (without 2) 17843744 2 := by
  apply @ofRun (without 2) _ 17826816 16928 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_345 : Lower (without 2) 22176 2 := by
  apply @ofRun (without 2) _ 5248 16928 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_465 : Lower (without 2) 575008 2 := by
  apply @ofRun (without 2) _ 558080 16928 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_905 : Lower (without 2) 3148896 2 := by
  apply @ofRun (without 2) _ 1051648 2097248 0x1ff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_523 : Lower (without 2) 15744000 2 := by
  apply @ofRun (without 2) _ 5258240 10485760 0xfff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_181 : Lower (without 2) 852800 3 := b2_2_181
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_309 : Lower (without 2) 721600 3 := b2_2_309
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_805 : Lower (without 2) 6488256 3 := b2_2_805
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_565 : Lower (without 2) 459200 3 := b2_2_565
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_425 : Lower (without 2) 18893376 4 := by
  apply @ofRun (without 2) _ 16779264 2114112 0xff 32 32 _ [(18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_427
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_689 : Lower (without 2) 338240 3 := by
  apply @ofRun (without 2) _ 76032 262208 0xff 32 32 _ [(328000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_693
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_553 : Lower (without 2) 14694848 3 := by
  apply @ofRun (without 2) _ 4209024 10485824 0x3ffff 2080 2080 _ [(10496320, 3), (6297792, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_681, b0_2_809⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_817 : Lower (without 2) 202944 3 := by
  apply @ofRun (without 2) _ 71808 131136 0xff 32 32 _ [(196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_821
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_589 : Lower (without 2) 13631904 3 := by
  apply @ofRun (without 2) _ 5243264 8388640 0xff 32 32 _ [(9437472, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_717
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_99 : Lower (without 2) 30306304 6 := by
  apply @ofRun (without 2) _ 21508096 8798208 0xfffff 34905131040 37086697569 _ [(29388800, 5), (25976832, 5), (21647360, 5), (25190400, 4), (811008, 4), (675840, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_107, b0_2_227, b0_2_355, b0_2_235, b0_2_243, b0_2_371⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_163 : Lower (without 2) 28141568 6 := by
  apply @ofRun (without 2) _ 17377280 10764288 0xfffff 34905131040 37086697569 _ [(878592, 5), (25976832, 5), (19482624, 5), (25190400, 4), (811008, 4), (18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_179, b0_2_227, b0_2_419, b0_2_235, b0_2_243, b0_2_427⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_291 : Lower (without 2) 23812096 5 := by
  apply @ofRun (without 2) _ 21567488 2244608 0x3ffff 9150170671482912 9717588481411104 _ [(23091200, 5), (743424, 5), (21647360, 5), (19482624, 5), (675840, 4), (18892800, 4), (23789568, 4), (6494208, 4), (6488064, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_299, b0_2_307, b0_2_355, b0_2_419, b0_2_371, b0_2_427, b0_2_295, b0_2_803, b0_2_807⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_195 : Lower (without 2) 27059200 5 := by
  apply @ofRun (without 2) _ 18392064 8667136 0x3ffff 34905131040 37069654048 _ [(26240000, 5), (844800, 5), (25976832, 5), (25190400, 4), (811008, 4), (9741312, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_203, b0_2_211, b0_2_227, b0_2_235, b0_2_243, b0_2_707⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_323 : Lower (without 2) 22729728 5 := by
  apply @ofRun (without 2) _ 22582272 147456 0x3fff 133152 137248 _ [(709632, 5), (21647360, 5), (675840, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_339, b0_2_355, b0_2_371⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_387 : Lower (without 2) 20564992 5 := by
  apply @ofRun (without 2) _ 18451456 2113536 0x3fff 133152 137248 _ [(19942400, 5), (19482624, 5), (18892800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_395, b0_2_419, b0_2_427⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_101 : Lower (without 2) 30278528 5 := b2_2_101
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_165 : Lower (without 2) 28115776 5 := b2_2_165
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_293 : Lower (without 2) 23790272 5 := b2_2_293
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_549 : Lower (without 2) 15139264 5 := b2_2_549
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_53 : Lower (without 2) 984000 4 := b2_2_53
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_169 : Lower (without 2) 27290432 5 := by
  apply @ofRun (without 2) _ 16787712 10502720 0xfffff 34905131040 37086697568 _ [(18893376, 5), (25190400, 4), (18892800, 4), (25166592, 3), (27456, 3), (10496320, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_425, b0_2_235, b0_2_427, b0_2_237, b0_2_185, b0_2_681⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_177 : Lower (without 2) 879424 5 := by
  apply @ofRun (without 2) _ 600320 279104 0xfffff 142971416741920 151907130021984 _ [(878592, 5), (811008, 4), (852800, 4), (338240, 4), (787200, 3), (328000, 3), (27456, 3), (608832, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_179, b0_2_243, b0_2_181, b0_2_689, b0_2_245, b0_2_693, b0_2_185, b0_2_433⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_417 : Lower (without 2) 19483200 5 := by
  apply @ofRun (without 2) _ 17369088 2114112 0xffff 8521760 9050144 _ [(19482624, 5), (18893376, 5), (18892800, 4), (608832, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_419, b0_2_425, b0_2_427, b0_2_433⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_673 : Lower (without 2) 10824000 4 := by
  apply @ofRun (without 2) _ 76032 10747968 0xffff 8521760 8788064 _ [(338240, 4), (328000, 3), (10823680, 3), (10496320, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_689, b0_2_693, b0_2_675, b0_2_681⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_297 : Lower (without 2) 23091904 5 := by
  apply @ofRun (without 2) _ 20977792 2114112 0xfffff 545392672 579475488 _ [(23091200, 5), (18893376, 5), (18892800, 4), (23232, 3), (6297792, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_299, b0_2_425, b0_2_427, b0_2_313, b0_2_809⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_305 : Lower (without 2) 744128 5 := by
  apply @ofRun (without 2) _ 596096 148032 0xfffff 142971416741920 151907130021984 _ [(743424, 5), (675840, 4), (721600, 4), (202944, 4), (656000, 3), (196800, 3), (23232, 3), (608832, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_307, b0_2_371, b0_2_309, b0_2_817, b0_2_373, b0_2_821, b0_2_313, b0_2_433⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_561 : Lower (without 2) 473536 4 := by
  apply @ofRun (without 2) _ 80256 393280 0x3ffff 545392672 562432032 _ [(459200, 4), (338240, 4), (202944, 4), (328000, 3), (196800, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_565, b0_2_689, b0_2_817, b0_2_693, b0_2_821⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_597 : Lower (without 2) 426400 3 := by
  apply @ofRun (without 2) _ 33152 393248 0x1ff 2080 2080 _ [(295200, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_725, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_709 : Lower (without 2) 9732384 3 := by
  apply @ofRun (without 2) _ 1081600 8650784 0x1ff 2080 2080 _ [(9437472, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_717, b0_2_725⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_837 : Lower (without 2) 5406880 3 := by
  apply @ofRun (without 2) _ 5275776 131104 0xff 32 32 _ [(164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_853
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_205 : Lower (without 2) 26215200 3 := by
  apply @ofRun (without 2) _ 17826048 8389152 0x1ff 2080 2080 _ [(25166592, 3), (9437472, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_237, b0_2_717⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_213 : Lower (without 2) 820000 3 := by
  apply @ofRun (without 2) _ 557312 262688 0x1ff 2080 2080 _ [(787200, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_245, b0_2_725⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_341 : Lower (without 2) 688800 3 := by
  apply @ofRun (without 2) _ 557184 131616 0x1ff 2080 2080 _ [(656000, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_373, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_713 : Lower (without 2) 9446688 3 := by
  apply @ofRun (without 2) _ 1058048 8388640 0xff 32 32 _ [(9437472, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_717
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_329 : Lower (without 2) 22042272 3 := by
  apply @ofRun (without 2) _ 22025344 16928 0x3ffff 2080 2080 _ [(22176, 3), (17843744, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_345, b0_2_457⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_721 : Lower (without 2) 304416 3 := by
  apply @ofRun (without 2) _ 42240 262176 0xff 32 32 _ [(295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_725
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_849 : Lower (without 2) 169120 3 := by
  apply @ofRun (without 2) _ 38016 131104 0xff 32 32 _ [(164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact b0_2_853
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_449 : Lower (without 2) 18400800 3 := by
  apply @ofRun (without 2) _ 18383872 16928 0x7fff 2080 2080 _ [(17843744, 3), (575008, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_457, b0_2_465⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_579 : Lower (without 2) 14070784 3 := by
  apply @ofRun (without 2) _ 5288960 8781824 0x3ffff 2080 2080 _ [(12988416, 3), (9741312, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_611, b0_2_707⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_661 : Lower (without 2) 360800 3 := by
  apply @ofRun (without 2) _ 98560 262240 0x1ff 2080 2080 _ [(328000, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_693, b0_2_725⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_643 : Lower (without 2) 11906048 3 := by
  apply @ofRun (without 2) _ 1158144 10747904 0x3ffff 2080 2080 _ [(10823680, 3), (9741312, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_675, b0_2_707⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_777 : Lower (without 2) 7347424 3 := by
  apply @ofRun (without 2) _ 5250176 2097248 0x3ffff 2080 2080 _ [(6297792, 3), (3148896, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_809, b0_2_905⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_789 : Lower (without 2) 229600 3 := by
  apply @ofRun (without 2) _ 98432 131168 0x1ff 2080 2080 _ [(196800, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_821, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_801 : Lower (without 2) 6494400 4 := by
  apply @ofRun (without 2) _ 4266112 2228288 0x7fff 34905131040 35995912224 _ [(6494208, 4), (6488256, 4), (202944, 4), (6488064, 3), (196800, 3), (6297792, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_803, b0_2_805, b0_2_817, b0_2_807, b0_2_821, b0_2_809⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_547 : Lower (without 2) 15153152 4 := by
  apply @ofRun (without 2) _ 4274176 10878976 0xfffff 8521760 8788064 _ [(6494208, 4), (6488064, 3), (12988416, 3), (10823680, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_803, b0_2_807, b0_2_611, b0_2_675⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_581 : Lower (without 2) 14057888 5 := by
  apply @ofRun (without 2) _ 5276032 8781856 0xfffff 2233928386592 2373548644449 _ [(13631904, 4), (426400, 4), (9732384, 4), (5406880, 4), (9437472, 3), (295200, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_589, b0_2_597, b0_2_709, b0_2_837, b0_2_717, b0_2_725, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_77 : Lower (without 2) 30409632 4 := by
  apply @ofRun (without 2) _ 22020480 8389152 0x7fff 545392672 562432032 _ [(29361024, 4), (26215200, 4), (13631904, 4), (25166592, 3), (9437472, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_109, b0_2_205, b0_2_589, b0_2_237, b0_2_717⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_85 : Lower (without 2) 951200 4 := by
  apply @ofRun (without 2) _ 557440 393760 0xffff 142971416741920 147439273248800 _ [(918400, 4), (820000, 4), (688800, 4), (426400, 4), (787200, 3), (656000, 3), (295200, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_117, b0_2_213, b0_2_341, b0_2_597, b0_2_245, b0_2_373, b0_2_725, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_325 : Lower (without 2) 22708896 4 := by
  apply @ofRun (without 2) _ 22577280 131616 0x3ffff 545392672 562432032 _ [(688800, 4), (21627520, 4), (5406880, 4), (656000, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_341, b0_2_357, b0_2_837, b0_2_373, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_201 : Lower (without 2) 26240800 5 := by
  apply @ofRun (without 2) _ 17835264 8405536 0xfffff 142971416741920 151907130021984 _ [(26240000, 5), (25190400, 4), (26215200, 4), (9446688, 4), (25166592, 3), (9437472, 3), (26400, 3), (17843744, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_203, b0_2_235, b0_2_205, b0_2_713, b0_2_237, b0_2_717, b0_2_217, b0_2_457⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_209 : Lower (without 2) 845600 5 := by
  apply @ofRun (without 2) _ 566528 279072 0xfffff 142971416741920 151907130021984 _ [(844800, 5), (811008, 4), (820000, 4), (304416, 4), (787200, 3), (295200, 3), (26400, 3), (575008, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_211, b0_2_243, b0_2_213, b0_2_721, b0_2_245, b0_2_725, b0_2_217, b0_2_465⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_337 : Lower (without 2) 710304 5 := by
  apply @ofRun (without 2) _ 562304 148000 0xfffff 142971416741920 151907130021984 _ [(709632, 5), (675840, 4), (688800, 4), (169120, 4), (656000, 3), (164000, 3), (22176, 3), (575008, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_339, b0_2_371, b0_2_341, b0_2_849, b0_2_373, b0_2_853, b0_2_345, b0_2_465⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_35 : Lower (without 2) 32471040 8 := by
  apply @ofRun (without 2) _ 21575680 10895360 0x7ffffffff 133152 141409 _ [(30306304, 7), (28141568, 7), (23812096, 6)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_99, b0_2_163, b0_2_291⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_67 : Lower (without 2) 31388672 7 := by
  apply @ofRun (without 2) _ 22590464 8798208 0xffffffff 9150170671482912 9722056338446432 _ [(30306304, 7), (27059200, 6), (22729728, 6), (29388800, 5), (26240000, 5), (844800, 5), (25976832, 5), (709632, 5), (21647360, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_99, b0_2_195, b0_2_323, b0_2_107, b0_2_203, b0_2_211, b0_2_227, b0_2_339, b0_2_355⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_131 : Lower (without 2) 29223936 7 := by
  apply @ofRun (without 2) _ 18459648 10764288 0xffffffff 9150170671482912 9722056338446432 _ [(28141568, 7), (27059200, 6), (20564992, 6), (878592, 5), (26240000, 5), (844800, 5), (25976832, 5), (19942400, 5), (19482624, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_163, b0_2_195, b0_2_387, b0_2_179, b0_2_203, b0_2_211, b0_2_227, b0_2_395, b0_2_419⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_259 : Lower (without 2) 24894464 6 := by
  apply @ofRun (without 2) _ 22649856 2244608 0x7ffffff (9824920946 * 1000000000000000 + 709367261104160 : Nat) (10438978505 * 1000000000000000 + 592759881435168 : Nat) _ [(23812096, 6), (22729728, 6), (20564992, 6), (23091200, 5), (743424, 5), (709632, 5), (21647360, 5), (19942400, 5), (19482624, 5), (675840, 4), (18892800, 4), (23789568, 4), (7569408, 4), (6494208, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_291, b0_2_323, b0_2_387, b0_2_299, b0_2_307, b0_2_339, b0_2_355, b0_2_395, b0_2_419, b0_2_371, b0_2_427, b0_2_295, b0_2_775, b0_2_803⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_37 : Lower (without 2) 32441280 7 := b2_2_37
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_161 : Lower (without 2) 28142400 7 := by
  apply @ofRun (without 2) _ 17377536 10764864 0xfffffffff 585610922974906400 622211605643794528 _ [(28141568, 7), (28115776, 6), (27290432, 6), (879424, 6), (19483200, 6), (878592, 5), (25976832, 5), (19482624, 5), (18893376, 5), (10824000, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_163, b0_2_165, b0_2_169, b0_2_177, b0_2_417, b0_2_179, b0_2_227, b0_2_419, b0_2_425, b0_2_673⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_41 : Lower (without 2) 31488960 6 := by
  apply @ofRun (without 2) _ 20986240 10502720 0x7ffffffff 9150170671482912 9722056321407008 _ [(27290432, 6), (23091904, 6), (29388800, 5), (23091200, 5), (18893376, 5), (25190400, 4), (18892800, 4), (29361024, 4), (14694848, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_169, b0_2_297, b0_2_107, b0_2_299, b0_2_425, b0_2_235, b0_2_427, b0_2_109, b0_2_553⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_49 : Lower (without 2) 1014720 6 := by
  apply @ofRun (without 2) _ 604544 410176 0x7ffffffff (9824920946 * 1000000000000000 + 709367261104160 : Nat) (10438978505 * 1000000000000000 + 878701624137760 : Nat) _ [(879424, 6), (744128, 6), (878592, 5), (743424, 5), (984000, 5), (473536, 5), (811008, 4), (675840, 4), (918400, 4), (852800, 4), (721600, 4), (459200, 4), (338240, 4), (202944, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_177, b0_2_305, b0_2_179, b0_2_307, b0_2_53, b0_2_561, b0_2_243, b0_2_371, b0_2_117, b0_2_181, b0_2_309, b0_2_565, b0_2_689, b0_2_817⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_289 : Lower (without 2) 23812800 6 := by
  apply @ofRun (without 2) _ 21567616 2245184 0x7ffffffff (628794940589 * 1000000000000000 + 399504710666272 : Nat) (668094623205 * 1000000000000000 + 15127788226592 : Nat) _ [(23812096, 6), (23790272, 6), (23091904, 6), (744128, 6), (19483200, 6), (23091200, 5), (743424, 5), (21647360, 5), (19482624, 5), (18893376, 5), (6494400, 5), (675840, 4), (18892800, 4), (23789568, 4), (721600, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_291, b0_2_293, b0_2_297, b0_2_305, b0_2_417, b0_2_299, b0_2_307, b0_2_355, b0_2_419, b0_2_425, b0_2_801, b0_2_371, b0_2_427, b0_2_295, b0_2_309⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_3 : Lower (without 2) 33553408 9 := by
  apply @ofRun (without 2) _ 22658048 10895360 0x3ffffffffffff 34905131040 37086697568 _ [(32471040, 9), (31388672, 8), (29223936, 8), (30306304, 7), (28141568, 7), (24894464, 7)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_35, b0_2_67, b0_2_131, b0_2_99, b0_2_163, b0_2_259⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_593 : Lower (without 2) 439712 4 := by
  apply @ofRun (without 2) _ 46464 393248 0x3ffff 545392672 562432032 _ [(426400, 4), (304416, 4), (169120, 4), (295200, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_597, b0_2_721, b0_2_849, b0_2_725, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_705 : Lower (without 2) 9741600 4 := by
  apply @ofRun (without 2) _ 1090816 8650784 0x7fff 34905131040 35995912224 _ [(9732384, 4), (9446688, 4), (304416, 4), (9437472, 3), (295200, 3), (9741312, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_709, b0_2_713, b0_2_721, b0_2_717, b0_2_725, b0_2_707⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_393 : Lower (without 2) 19943008 5 := by
  apply @ofRun (without 2) _ 17828864 2114144 0xfffff 545392672 579475488 _ [(19942400, 5), (18893376, 5), (18892800, 4), (17843744, 3), (3148896, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_395, b0_2_425, b0_2_427, b0_2_457, b0_2_905⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_649 : Lower (without 2) 11545952 4 := by
  apply @ofRun (without 2) _ 1060096 10485856 0xfffff 8521760 8788064 _ [(9446688, 4), (9437472, 3), (10496320, 3), (3148896, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_713, b0_2_717, b0_2_681, b0_2_905⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_657 : Lower (without 2) 372064 4 := by
  apply @ofRun (without 2) _ 109824 262240 0x3ffff 545392672 562432032 _ [(360800, 4), (338240, 4), (304416, 4), (328000, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_661, b0_2_689, b0_2_721, b0_2_693, b0_2_725⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_645 : Lower (without 2) 11895136 5 := by
  apply @ofRun (without 2) _ 1147136 10748000 0xfffff 545392672 579479649 _ [(360800, 4), (9732384, 4), (328000, 3), (9437472, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_661, b0_2_709, b0_2_693, b0_2_717, b0_2_725⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_785 : Lower (without 2) 236768 4 := by
  apply @ofRun (without 2) _ 105600 131168 0x3ffff 545392672 562432032 _ [(229600, 4), (202944, 4), (169120, 4), (196800, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_789, b0_2_817, b0_2_849, b0_2_821, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_773 : Lower (without 2) 7569632 5 := by
  apply @ofRun (without 2) _ 5341312 2228320 0xfffff 2233928386592 2373548644449 _ [(7569408, 4), (229600, 4), (6488256, 4), (5406880, 4), (6488064, 3), (196800, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_775, b0_2_789, b0_2_805, b0_2_837, b0_2_807, b0_2_821, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_533 : Lower (without 2) 492000 4 := by
  apply @ofRun (without 2) _ 98688 393312 0xffff 142971416741920 147439273248800 _ [(459200, 4), (426400, 4), (360800, 4), (229600, 4), (328000, 3), (295200, 3), (196800, 3), (164000, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_565, b0_2_597, b0_2_661, b0_2_789, b0_2_693, b0_2_725, b0_2_821, b0_2_853⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_545 : Lower (without 2) 15153600 6 := by
  apply @ofRun (without 2) _ 4274560 10879040 0x7ffffffff 37479099070394009632 39821542762276591712 _ [(15139264, 6), (15153152, 5), (473536, 5), (10824000, 5), (6494400, 5), (459200, 4), (338240, 4), (6494208, 4), (6488256, 4), (202944, 4), (14694848, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_549, b0_2_547, b0_2_561, b0_2_673, b0_2_801, b0_2_565, b0_2_689, b0_2_803, b0_2_805, b0_2_817, b0_2_553⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_69 : Lower (without 2) 31359904 6 := by
  apply @ofRun (without 2) _ 22577536 8782368 0x7ffffffff (628794940589 * 1000000000000000 + 399504710666272 : Nat) (668094624376 * 1000000000000000 + 236973738039328 : Nat) _ [(30278528, 6), (14057888, 6), (30409632, 5), (951200, 5), (22708896, 5), (29361024, 4), (918400, 4), (26215200, 4), (820000, 4), (25953024, 4), (688800, 4), (21627520, 4), (13631904, 4), (426400, 4), (9732384, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_101, b0_2_581, b0_2_77, b0_2_85, b0_2_325, b0_2_109, b0_2_117, b0_2_205, b0_2_213, b0_2_229, b0_2_341, b0_2_357, b0_2_589, b0_2_597, b0_2_709⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_73 : Lower (without 2) 30439328 6 := by
  apply @ofRun (without 2) _ 22033792 8405536 0xffffffff 585610922974906400 622211605660571744 _ [(26240800, 6), (29388800, 5), (26240000, 5), (30409632, 5), (25190400, 4), (29361024, 4), (26215200, 4), (13631904, 4), (9446688, 4), (22042272, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_201, b0_2_107, b0_2_203, b0_2_77, b0_2_235, b0_2_109, b0_2_205, b0_2_589, b0_2_713, b0_2_329⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_81 : Lower (without 2) 980896 6 := by
  apply @ofRun (without 2) _ 570752 410144 0x7ffffffff (9824920946 * 1000000000000000 + 709367261104160 : Nat) (10438978505 * 1000000000000000 + 878701624137760 : Nat) _ [(845600, 6), (710304, 6), (844800, 5), (709632, 5), (951200, 5), (439712, 5), (811008, 4), (675840, 4), (918400, 4), (820000, 4), (688800, 4), (426400, 4), (304416, 4), (169120, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_209, b0_2_337, b0_2_211, b0_2_339, b0_2_85, b0_2_593, b0_2_243, b0_2_371, b0_2_117, b0_2_213, b0_2_341, b0_2_597, b0_2_721, b0_2_849⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_193 : Lower (without 2) 27060000 6 := by
  apply @ofRun (without 2) _ 18392320 8667680 0x7ffffffff (628794940589 * 1000000000000000 + 399504710666272 : Nat) (668094624376 * 1000000000000000 + 236903944816672 : Nat) _ [(27059200, 6), (26240800, 6), (845600, 6), (26240000, 5), (844800, 5), (25976832, 5), (9741600, 5), (25190400, 4), (811008, 4), (26215200, 4), (820000, 4), (25953024, 4), (9732384, 4), (9446688, 4), (304416, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_195, b0_2_201, b0_2_209, b0_2_203, b0_2_211, b0_2_227, b0_2_705, b0_2_235, b0_2_243, b0_2_205, b0_2_213, b0_2_229, b0_2_709, b0_2_713, b0_2_721⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_321 : Lower (without 2) 22730400 6 := by
  apply @ofRun (without 2) _ 22582400 148000 0xffffffff (2398662 * 1000000000000000 + 340505216616480 : Nat) (2548578 * 1000000000000000 + 736786775611424 : Nat) _ [(22729728, 6), (710304, 6), (709632, 5), (21647360, 5), (22708896, 5), (675840, 4), (688800, 4), (21627520, 4), (5406880, 4), (169120, 4), (22042272, 4), (18400800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_323, b0_2_337, b0_2_339, b0_2_355, b0_2_325, b0_2_371, b0_2_341, b0_2_357, b0_2_837, b0_2_849, b0_2_329, b0_2_449⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_577 : Lower (without 2) 14071200 6 := by
  apply @ofRun (without 2) _ 5289344 8781856 0xffffffff 37479099070394009632 39821542762293631072 _ [(14057888, 6), (439712, 5), (9741600, 5), (13631904, 4), (426400, 4), (9732384, 4), (9446688, 4), (304416, 4), (5406880, 4), (169120, 4), (14070784, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_581, b0_2_593, b0_2_705, b0_2_589, b0_2_597, b0_2_709, b0_2_713, b0_2_721, b0_2_837, b0_2_849, b0_2_579⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_137 : Lower (without 2) 28340064 6 := by
  apply @ofRun (without 2) _ 17837312 10502752 0xfffffffff 37479099070394009632 39821542692483368992 _ [(27290432, 6), (26240800, 6), (19943008, 6), (26240000, 5), (19942400, 5), (18893376, 5), (11545952, 5), (25190400, 4), (18892800, 4), (26215200, 4), (9446688, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_169, b0_2_201, b0_2_393, b0_2_203, b0_2_395, b0_2_425, b0_2_649, b0_2_235, b0_2_427, b0_2_205, b0_2_713⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_145 : Lower (without 2) 913248 6 := by
  apply @ofRun (without 2) _ 634112 279136 0x7ffffffff 37479099070394009632 39821542762276591648 _ [(879424, 6), (845600, 6), (878592, 5), (844800, 5), (372064, 5), (811008, 4), (852800, 4), (820000, 4), (360800, 4), (338240, 4), (304416, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_177, b0_2_209, b0_2_179, b0_2_211, b0_2_657, b0_2_243, b0_2_181, b0_2_213, b0_2_661, b0_2_689, b0_2_721⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_33 : Lower (without 2) 32472000 9 := by
  apply @ofRun (without 2) _ 21576064 10895936 0x7fffffffffffffff 9150170671482912 9722056338446432 _ [(32471040, 9), (32441280, 8), (28142400, 8), (30306304, 7), (28141568, 7), (31488960, 7), (1014720, 7), (23812800, 7), (15153600, 7)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_35, b0_2_37, b0_2_161, b0_2_99, b0_2_163, b0_2_41, b0_2_49, b0_2_289, b0_2_545⟩
  · decide +kernel
def b0_2_65Front := front (without 2) 31389600 22590848 1152921504606846975 142971416741920 151907130288289 9 [(31388672, 8), (30306304, 7), (31359904, 7), (30439328, 7), (980896, 7), (27060000, 7), (22730400, 7), (14071200, 7)]
def b0_2_65Test (v : St) := !noptF 31389600 22590848 8798752 1152921504606846975 142971416741920 9 v.ls v.pz v.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65End : b0_2_65Front.drop 5 = [] := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65At0 : ((b0_2_65Front.drop 0).take 1).all b0_2_65Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65At1 : ((b0_2_65Front.drop 1).take 1).all b0_2_65Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65At2 : ((b0_2_65Front.drop 2).take 1).all b0_2_65Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65At3 : ((b0_2_65Front.drop 3).take 1).all b0_2_65Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65At4 : ((b0_2_65Front.drop 4).take 1).all b0_2_65Test = true := by decide +kernel
abbrev b0_2_65FrontJoin := joinAt b0_2_65Front b0_2_65Test
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_65 : Lower (without 2) 31389600 9 := by
  apply @ofRun (without 2) _ 22590848 8798752 0xfffffffffffffff 142971416741920 151907130288289 _ [(31388672, 8), (30306304, 7), (31359904, 7), (30439328, 7), (980896, 7), (27060000, 7), (22730400, 7), (14071200, 7)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_67, b0_2_99, b0_2_69, b0_2_73, b0_2_81, b0_2_193, b0_2_321, b0_2_577⟩
  · unfold run
    simp only [Bool.and_eq_true]
    constructor
    · decide +kernel
    · exact (b0_2_65FrontJoin 0 1 b0_2_65At0 (b0_2_65FrontJoin 1 1 b0_2_65At1 (b0_2_65FrontJoin 2 1 b0_2_65At2 (b0_2_65FrontJoin 3 1 b0_2_65At3 (b0_2_65FrontJoin 4 1 b0_2_65At4 (by rw [b0_2_65End]; rfl))))))
def b0_2_129Front := front (without 2) 29224800 18459904 9223372036854775807 142971416741920 151907130288225 9 [(29223936, 8), (28142400, 8), (28141568, 7), (28340064, 7), (913248, 7), (27060000, 7), (20565600, 7), (11906400, 7)]
def b0_2_129Test (v : St) := !noptF 29224800 18459904 10764896 9223372036854775807 142971416741920 9 v.ls v.pz v.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129End : b0_2_129Front.drop 5 = [] := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129At0 : ((b0_2_129Front.drop 0).take 1).all b0_2_129Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129At1 : ((b0_2_129Front.drop 1).take 1).all b0_2_129Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129At2 : ((b0_2_129Front.drop 2).take 1).all b0_2_129Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129At3 : ((b0_2_129Front.drop 3).take 1).all b0_2_129Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129At4 : ((b0_2_129Front.drop 4).take 1).all b0_2_129Test = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_531 : Lower (without 2) 506880 2 := by
  apply @ofRun (without 2) _ 113664 393216 0xfff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_537 : Lower (without 2) 15840 2 := by
  apply @ofRun (without 2) _ 15744 96 0xfff 0 0 _ []
  · simp
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_385 : Lower (without 2) 20565600 6 := by
  apply @ofRun (without 2) _ 18451456 2114144 0x7ffffffff 142971416741920 151906039498784 _ [(20564992, 6), (19943008, 6), (19483200, 6), (19942400, 5), (19482624, 5), (18893376, 5), (18892800, 4), (18400800, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_387, b0_2_393, b0_2_417, b0_2_395, b0_2_419, b0_2_425, b0_2_427, b0_2_449⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_641 : Lower (without 2) 11906400 6 := by
  apply @ofRun (without 2) _ 1158400 10748000 0x7ffffffff 37479099070394009632 39821542762276591712 _ [(11895136, 6), (11545952, 5), (372064, 5), (10824000, 5), (9741600, 5), (360800, 4), (338240, 4), (9732384, 4), (9446688, 4), (304416, 4), (11906048, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_645, b0_2_649, b0_2_657, b0_2_673, b0_2_705, b0_2_661, b0_2_689, b0_2_709, b0_2_713, b0_2_721, b0_2_643⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_265 : Lower (without 2) 24141536 6 := by
  apply @ofRun (without 2) _ 22027392 2114144 0x7ffffffff 142971416741920 151907113244704 _ [(23091904, 6), (19943008, 6), (23091200, 5), (19942400, 5), (18893376, 5), (18892800, 4), (22042272, 4), (7347424, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_297, b0_2_393, b0_2_299, b0_2_395, b0_2_425, b0_2_427, b0_2_329, b0_2_777⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_273 : Lower (without 2) 777952 6 := by
  apply @ofRun (without 2) _ 629888 148064 0x7ffffffff 37479099070394009632 39821542762276591648 _ [(744128, 6), (710304, 6), (743424, 5), (709632, 5), (236768, 5), (675840, 4), (721600, 4), (688800, 4), (229600, 4), (202944, 4), (169120, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_305, b0_2_337, b0_2_307, b0_2_339, b0_2_785, b0_2_371, b0_2_309, b0_2_341, b0_2_789, b0_2_817, b0_2_849⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_769 : Lower (without 2) 7576800 6 := by
  apply @ofRun (without 2) _ 5348480 2228320 0xffffffff 37479099070394009632 39821542762293631072 _ [(7569632, 6), (236768, 5), (6494400, 5), (7569408, 4), (229600, 4), (6494208, 4), (6488256, 4), (202944, 4), (5406880, 4), (169120, 4), (7347424, 4)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_773, b0_2_785, b0_2_801, b0_2_775, b0_2_789, b0_2_803, b0_2_805, b0_2_817, b0_2_837, b0_2_849, b0_2_777⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_517 : Lower (without 2) 16220640 7 := by
  apply @ofRun (without 2) _ 5341568 10879072 0xfffffffff 545392672 579213409 _ [(15139264, 6), (14057888, 6), (11895136, 6), (7569632, 6), (492000, 5)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_549, b0_2_581, b0_2_645, b0_2_773, b0_2_533⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_515 : Lower (without 2) 16235520 5 := by
  apply @ofRun (without 2) _ 5356544 10878976 0xffffffff 37479099070394009632 39821542762276591712 _ [(15153152, 5), (7569408, 4), (6494208, 4), (14070784, 4), (11906048, 4), (6488064, 3), (12988416, 3), (10823680, 3), (9741312, 3), (15744000, 3), (506880, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_547, b0_2_775, b0_2_803, b0_2_579, b0_2_643, b0_2_807, b0_2_611, b0_2_675, b0_2_707, b0_2_523, b0_2_531⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_521 : Lower (without 2) 15744480 5 := by
  apply @ofRun (without 2) _ 5258624 10485856 0xffffffff 37479099070394009632 39821542762276591712 _ [(11545952, 5), (13631904, 4), (9446688, 4), (14694848, 4), (7347424, 4), (9437472, 3), (10496320, 3), (6297792, 3), (3148896, 3), (15744000, 3), (15840, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_649, b0_2_589, b0_2_713, b0_2_553, b0_2_777, b0_2_717, b0_2_681, b0_2_809, b0_2_905, b0_2_523, b0_2_537⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_529 : Lower (without 2) 507360 5 := by
  apply @ofRun (without 2) _ 114048 393312 0xffffffff (628794940589 * 1000000000000000 + 399504710666272 : Nat) (668089827051 * 1000000000000000 + 555963304806432 : Nat) _ [(492000, 5), (473536, 5), (439712, 5), (372064, 5), (236768, 5), (459200, 4), (426400, 4), (360800, 4), (338240, 4), (304416, 4), (229600, 4), (202944, 4), (169120, 4), (328000, 3), (295200, 3)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_533, b0_2_561, b0_2_593, b0_2_657, b0_2_785, b0_2_565, b0_2_597, b0_2_661, b0_2_689, b0_2_721, b0_2_789, b0_2_817, b0_2_849, b0_2_693, b0_2_725⟩
  · decide +kernel
abbrev b0_2_129FrontJoin := joinAt b0_2_129Front b0_2_129Test
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_129 : Lower (without 2) 29224800 9 := by
  apply @ofRun (without 2) _ 18459904 10764896 0x7fffffffffffffff 142971416741920 151907130288225 _ [(29223936, 8), (28142400, 8), (28141568, 7), (28340064, 7), (913248, 7), (27060000, 7), (20565600, 7), (11906400, 7)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_131, b0_2_161, b0_2_163, b0_2_137, b0_2_145, b0_2_193, b0_2_385, b0_2_641⟩
  · unfold run
    simp only [Bool.and_eq_true]
    constructor
    · decide +kernel
    · exact (b0_2_129FrontJoin 0 1 b0_2_129At0 (b0_2_129FrontJoin 1 1 b0_2_129At1 (b0_2_129FrontJoin 2 1 b0_2_129At2 (b0_2_129FrontJoin 3 1 b0_2_129At3 (b0_2_129FrontJoin 4 1 b0_2_129At4 (by rw [b0_2_129End]; rfl))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_257 : Lower (without 2) 24895200 8 := by
  apply @ofRun (without 2) _ 22649984 2245216 0xfffffffffffffff (628794940589 * 1000000000000000 + 399504710666272 : Nat) (668094624376 * 1000000000000000 + 236903944820833 : Nat) _ [(24894464, 7), (24141536, 7), (777952, 7), (23812800, 7), (22730400, 7), (20565600, 7), (7576800, 7), (23812096, 6), (23790272, 6), (23091904, 6), (744128, 6), (22729728, 6), (710304, 6), (20564992, 6), (19943008, 6)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_259, b0_2_265, b0_2_273, b0_2_289, b0_2_321, b0_2_385, b0_2_769, b0_2_291, b0_2_293, b0_2_297, b0_2_305, b0_2_323, b0_2_337, b0_2_387, b0_2_393⟩
  · decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0_2_513 : Lower (without 2) 16236000 8 := by
  apply @ofRun (without 2) _ 5356928 10879072 0xfffffffffffffff (2398662 * 1000000000000000 + 340505216616480 : Nat) (2548578 * 1000000000000000 + 736786775611488 : Nat) _ [(16220640, 8), (15153600, 7), (14071200, 7), (11906400, 7), (7576800, 7), (15139264, 6), (14057888, 6), (11895136, 6), (7569632, 6), (16235520, 6), (15744480, 6), (507360, 6)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_517, b0_2_545, b0_2_577, b0_2_641, b0_2_769, b0_2_549, b0_2_581, b0_2_645, b0_2_773, b0_2_515, b0_2_521, b0_2_529⟩
  · decide +kernel
abbrev rowFrontJoin := joinAt rowFront rowTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row : Lower (without 2) 33554400 11 := by
  apply @ofRun (without 2) _ 22658432 10895968 0xffffffffffffffffffffffff 2233928386592 2373548644449 _ [(33553408, 10), (32472000, 10), (31389600, 10), (29224800, 10), (32471040, 9), (24895200, 9), (16236000, 9)]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨b0_2_3, b0_2_33, b0_2_65, b0_2_129, b0_2_35, b0_2_257, b0_2_513⟩
  · unfold run
    simp only [Bool.and_eq_true]
    constructor
    · decide +kernel
    · exact (rowFrontJoin 0 1 rowAt0 (rowFrontJoin 1 1 rowAt1 (rowFrontJoin 2 1 rowAt2 (rowFrontJoin 3 1 rowAt3 (rowFrontJoin 4 1 rowAt4 (rowFrontJoin 5 1 rowAt5 (by rw [rowEnd]; rfl)))))))
def ring0Kids := ((cycle36Front.drop 0).take 1).flatMap (kidsL 32441310 18446744073709551615 142971416741920 9)
def ring0ChildTest (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P0 : ((ring0Kids.drop 0).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P3 : ((ring0Kids.drop 3).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P6 : ((ring0Kids.drop 6).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P9 : ((ring0Kids.drop 9).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P12 : ((ring0Kids.drop 12).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P15 : ((ring0Kids.drop 15).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P18 : ((ring0Kids.drop 18).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P21 : ((ring0Kids.drop 21).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P24 : ((ring0Kids.drop 24).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P27 : ((ring0Kids.drop 27).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P30 : ((ring0Kids.drop 30).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P33 : ((ring0Kids.drop 33).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P36 : ((ring0Kids.drop 36).take 3).all ring0ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0P39 : ((ring0Kids.drop 39).take 1).all ring0ChildTest = true := by decide +kernel
abbrev ring0KidsJoin := joinAt ring0Kids ring0ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring0 : ((cycle36Front.drop 0).take 1).all cycle36Test = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 7 ((cycle36Front.drop 0).take 1)
  · decide +kernel
  · exact (ring0KidsJoin 0 3 ring0P0 (ring0KidsJoin 3 3 ring0P3 (ring0KidsJoin 6 3 ring0P6 (ring0KidsJoin 9 3 ring0P9 (ring0KidsJoin 12 3 ring0P12 (ring0KidsJoin 15 3 ring0P15 (ring0KidsJoin 18 3 ring0P18 (ring0KidsJoin 21 3 ring0P21 (ring0KidsJoin 24 3 ring0P24 (ring0KidsJoin 27 3 ring0P27 (ring0KidsJoin 30 3 ring0P30 (ring0KidsJoin 33 3 ring0P33 (ring0KidsJoin 36 3 ring0P36 (ring0KidsJoin 39 1 ring0P39 (by change (ring0Kids.drop 40).all ring0ChildTest = true; decide +kernel)))))))))))))))
def ring2Kids := ((cycle36Front.drop 2).take 1).flatMap (kidsL 32441310 18446744073709551615 142971416741920 9)
def ring2ChildTest (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P0 : ((ring2Kids.drop 0).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P3 : ((ring2Kids.drop 3).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P6 : ((ring2Kids.drop 6).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P9 : ((ring2Kids.drop 9).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P12 : ((ring2Kids.drop 12).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P15 : ((ring2Kids.drop 15).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P18 : ((ring2Kids.drop 18).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P21 : ((ring2Kids.drop 21).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P24 : ((ring2Kids.drop 24).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P27 : ((ring2Kids.drop 27).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P30 : ((ring2Kids.drop 30).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P33 : ((ring2Kids.drop 33).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P36 : ((ring2Kids.drop 36).take 3).all ring2ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2P39 : ((ring2Kids.drop 39).take 1).all ring2ChildTest = true := by decide +kernel
abbrev ring2KidsJoin := joinAt ring2Kids ring2ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring2 : ((cycle36Front.drop 2).take 1).all cycle36Test = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 7 ((cycle36Front.drop 2).take 1)
  · decide +kernel
  · exact (ring2KidsJoin 0 3 ring2P0 (ring2KidsJoin 3 3 ring2P3 (ring2KidsJoin 6 3 ring2P6 (ring2KidsJoin 9 3 ring2P9 (ring2KidsJoin 12 3 ring2P12 (ring2KidsJoin 15 3 ring2P15 (ring2KidsJoin 18 3 ring2P18 (ring2KidsJoin 21 3 ring2P21 (ring2KidsJoin 24 3 ring2P24 (ring2KidsJoin 27 3 ring2P27 (ring2KidsJoin 30 3 ring2P30 (ring2KidsJoin 33 3 ring2P33 (ring2KidsJoin 36 3 ring2P36 (ring2KidsJoin 39 1 ring2P39 (by change (ring2Kids.drop 40).all ring2ChildTest = true; decide +kernel)))))))))))))))
def ring4Kids := ((cycle36Front.drop 4).take 1).flatMap (kidsL 32441310 18446744073709551615 142971416741920 9)
def ring4ChildTest (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 9 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P0 : ((ring4Kids.drop 0).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P3 : ((ring4Kids.drop 3).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P6 : ((ring4Kids.drop 6).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P9 : ((ring4Kids.drop 9).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P12 : ((ring4Kids.drop 12).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P15 : ((ring4Kids.drop 15).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P18 : ((ring4Kids.drop 18).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P21 : ((ring4Kids.drop 21).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P24 : ((ring4Kids.drop 24).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P27 : ((ring4Kids.drop 27).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P30 : ((ring4Kids.drop 30).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P33 : ((ring4Kids.drop 33).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P36 : ((ring4Kids.drop 36).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P39 : ((ring4Kids.drop 39).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P42 : ((ring4Kids.drop 42).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P45 : ((ring4Kids.drop 45).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P48 : ((ring4Kids.drop 48).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P51 : ((ring4Kids.drop 51).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P54 : ((ring4Kids.drop 54).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P57 : ((ring4Kids.drop 57).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P60 : ((ring4Kids.drop 60).take 3).all ring4ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4P63 : ((ring4Kids.drop 63).take 3).all ring4ChildTest = true := by decide +kernel
abbrev ring4KidsJoin := joinAt ring4Kids ring4ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring4 : ((cycle36Front.drop 4).take 1).all cycle36Test = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 7 ((cycle36Front.drop 4).take 1)
  · decide +kernel
  · exact (ring4KidsJoin 0 3 ring4P0 (ring4KidsJoin 3 3 ring4P3 (ring4KidsJoin 6 3 ring4P6 (ring4KidsJoin 9 3 ring4P9 (ring4KidsJoin 12 3 ring4P12 (ring4KidsJoin 15 3 ring4P15 (ring4KidsJoin 18 3 ring4P18 (ring4KidsJoin 21 3 ring4P21 (ring4KidsJoin 24 3 ring4P24 (ring4KidsJoin 27 3 ring4P27 (ring4KidsJoin 30 3 ring4P30 (ring4KidsJoin 33 3 ring4P33 (ring4KidsJoin 36 3 ring4P36 (ring4KidsJoin 39 3 ring4P39 (ring4KidsJoin 42 3 ring4P42 (ring4KidsJoin 45 3 ring4P45 (ring4KidsJoin 48 3 ring4P48 (ring4KidsJoin 51 3 ring4P51 (ring4KidsJoin 54 3 ring4P54 (ring4KidsJoin 57 3 ring4P57 (ring4KidsJoin 60 3 ring4P60 (ring4KidsJoin 63 3 ring4P63 (by change (ring4Kids.drop 66).all ring4ChildTest = true; decide +kernel)))))))))))))))))))))))
def ring24Kids := ((cycle36Front.drop 24).take 1).flatMap (kidsL 32441310 18446744073709551615 142971416741920 9)
def ring24ChildTest (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 9 s.ls s.pz s.ws
def ring24P0X := ((ring24Kids.drop 0).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P0F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC0 : ((ring24P0X.drop 0).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC8 : ((ring24P0X.drop 8).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC16 : ((ring24P0X.drop 16).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC24 : ((ring24P0X.drop 24).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC32 : ((ring24P0X.drop 32).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC40 : ((ring24P0X.drop 40).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC48 : ((ring24P0X.drop 48).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC56 : ((ring24P0X.drop 56).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC64 : ((ring24P0X.drop 64).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC72 : ((ring24P0X.drop 72).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC80 : ((ring24P0X.drop 80).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC88 : ((ring24P0X.drop 88).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC96 : ((ring24P0X.drop 96).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC104 : ((ring24P0X.drop 104).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC112 : ((ring24P0X.drop 112).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC120 : ((ring24P0X.drop 120).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC128 : ((ring24P0X.drop 128).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC136 : ((ring24P0X.drop 136).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC144 : ((ring24P0X.drop 144).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC152 : ((ring24P0X.drop 152).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC160 : ((ring24P0X.drop 160).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC168 : ((ring24P0X.drop 168).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC176 : ((ring24P0X.drop 176).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC184 : ((ring24P0X.drop 184).take 8).all ring24P0F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0XC192 : ((ring24P0X.drop 192).take 4).all ring24P0F = true := by decide +kernel
abbrev ring24P0XJoin := joinAt ring24P0X ring24P0F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P0 : ((ring24Kids.drop 0).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 0).take 6)
  · decide +kernel
  · exact (ring24P0XJoin 0 8 ring24P0XC0 (ring24P0XJoin 8 8 ring24P0XC8 (ring24P0XJoin 16 8 ring24P0XC16 (ring24P0XJoin 24 8 ring24P0XC24 (ring24P0XJoin 32 8 ring24P0XC32 (ring24P0XJoin 40 8 ring24P0XC40 (ring24P0XJoin 48 8 ring24P0XC48 (ring24P0XJoin 56 8 ring24P0XC56 (ring24P0XJoin 64 8 ring24P0XC64 (ring24P0XJoin 72 8 ring24P0XC72 (ring24P0XJoin 80 8 ring24P0XC80 (ring24P0XJoin 88 8 ring24P0XC88 (ring24P0XJoin 96 8 ring24P0XC96 (ring24P0XJoin 104 8 ring24P0XC104 (ring24P0XJoin 112 8 ring24P0XC112 (ring24P0XJoin 120 8 ring24P0XC120 (ring24P0XJoin 128 8 ring24P0XC128 (ring24P0XJoin 136 8 ring24P0XC136 (ring24P0XJoin 144 8 ring24P0XC144 (ring24P0XJoin 152 8 ring24P0XC152 (ring24P0XJoin 160 8 ring24P0XC160 (ring24P0XJoin 168 8 ring24P0XC168 (ring24P0XJoin 176 8 ring24P0XC176 (ring24P0XJoin 184 8 ring24P0XC184 (ring24P0XJoin 192 4 ring24P0XC192 (by change (ring24P0X.drop 196).all ring24P0F = true; decide +kernel))))))))))))))))))))))))))
def ring24P6X := ((ring24Kids.drop 6).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P6F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC0 : ((ring24P6X.drop 0).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC8 : ((ring24P6X.drop 8).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC16 : ((ring24P6X.drop 16).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC24 : ((ring24P6X.drop 24).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC32 : ((ring24P6X.drop 32).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC40 : ((ring24P6X.drop 40).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC48 : ((ring24P6X.drop 48).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC56 : ((ring24P6X.drop 56).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC64 : ((ring24P6X.drop 64).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC72 : ((ring24P6X.drop 72).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC80 : ((ring24P6X.drop 80).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC88 : ((ring24P6X.drop 88).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC96 : ((ring24P6X.drop 96).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC104 : ((ring24P6X.drop 104).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC112 : ((ring24P6X.drop 112).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC120 : ((ring24P6X.drop 120).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC128 : ((ring24P6X.drop 128).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC136 : ((ring24P6X.drop 136).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC144 : ((ring24P6X.drop 144).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC152 : ((ring24P6X.drop 152).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC160 : ((ring24P6X.drop 160).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC168 : ((ring24P6X.drop 168).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC176 : ((ring24P6X.drop 176).take 8).all ring24P6F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6XC184 : ((ring24P6X.drop 184).take 1).all ring24P6F = true := by decide +kernel
abbrev ring24P6XJoin := joinAt ring24P6X ring24P6F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P6 : ((ring24Kids.drop 6).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 6).take 6)
  · decide +kernel
  · exact (ring24P6XJoin 0 8 ring24P6XC0 (ring24P6XJoin 8 8 ring24P6XC8 (ring24P6XJoin 16 8 ring24P6XC16 (ring24P6XJoin 24 8 ring24P6XC24 (ring24P6XJoin 32 8 ring24P6XC32 (ring24P6XJoin 40 8 ring24P6XC40 (ring24P6XJoin 48 8 ring24P6XC48 (ring24P6XJoin 56 8 ring24P6XC56 (ring24P6XJoin 64 8 ring24P6XC64 (ring24P6XJoin 72 8 ring24P6XC72 (ring24P6XJoin 80 8 ring24P6XC80 (ring24P6XJoin 88 8 ring24P6XC88 (ring24P6XJoin 96 8 ring24P6XC96 (ring24P6XJoin 104 8 ring24P6XC104 (ring24P6XJoin 112 8 ring24P6XC112 (ring24P6XJoin 120 8 ring24P6XC120 (ring24P6XJoin 128 8 ring24P6XC128 (ring24P6XJoin 136 8 ring24P6XC136 (ring24P6XJoin 144 8 ring24P6XC144 (ring24P6XJoin 152 8 ring24P6XC152 (ring24P6XJoin 160 8 ring24P6XC160 (ring24P6XJoin 168 8 ring24P6XC168 (ring24P6XJoin 176 8 ring24P6XC176 (ring24P6XJoin 184 1 ring24P6XC184 (by change (ring24P6X.drop 185).all ring24P6F = true; decide +kernel)))))))))))))))))))))))))
def ring24P12X := ((ring24Kids.drop 12).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P12F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC0 : ((ring24P12X.drop 0).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC8 : ((ring24P12X.drop 8).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC16 : ((ring24P12X.drop 16).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC24 : ((ring24P12X.drop 24).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC32 : ((ring24P12X.drop 32).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC40 : ((ring24P12X.drop 40).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC48 : ((ring24P12X.drop 48).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC56 : ((ring24P12X.drop 56).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC64 : ((ring24P12X.drop 64).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC72 : ((ring24P12X.drop 72).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC80 : ((ring24P12X.drop 80).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC88 : ((ring24P12X.drop 88).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC96 : ((ring24P12X.drop 96).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC104 : ((ring24P12X.drop 104).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC112 : ((ring24P12X.drop 112).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC120 : ((ring24P12X.drop 120).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC128 : ((ring24P12X.drop 128).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC136 : ((ring24P12X.drop 136).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC144 : ((ring24P12X.drop 144).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC152 : ((ring24P12X.drop 152).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC160 : ((ring24P12X.drop 160).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC168 : ((ring24P12X.drop 168).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC176 : ((ring24P12X.drop 176).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC184 : ((ring24P12X.drop 184).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC192 : ((ring24P12X.drop 192).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC200 : ((ring24P12X.drop 200).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC208 : ((ring24P12X.drop 208).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC216 : ((ring24P12X.drop 216).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC224 : ((ring24P12X.drop 224).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC232 : ((ring24P12X.drop 232).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC240 : ((ring24P12X.drop 240).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC248 : ((ring24P12X.drop 248).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC256 : ((ring24P12X.drop 256).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC264 : ((ring24P12X.drop 264).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC272 : ((ring24P12X.drop 272).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC280 : ((ring24P12X.drop 280).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC288 : ((ring24P12X.drop 288).take 8).all ring24P12F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12XC296 : ((ring24P12X.drop 296).take 7).all ring24P12F = true := by decide +kernel
abbrev ring24P12XJoin := joinAt ring24P12X ring24P12F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P12 : ((ring24Kids.drop 12).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 12).take 6)
  · decide +kernel
  · exact (ring24P12XJoin 0 8 ring24P12XC0 (ring24P12XJoin 8 8 ring24P12XC8 (ring24P12XJoin 16 8 ring24P12XC16 (ring24P12XJoin 24 8 ring24P12XC24 (ring24P12XJoin 32 8 ring24P12XC32 (ring24P12XJoin 40 8 ring24P12XC40 (ring24P12XJoin 48 8 ring24P12XC48 (ring24P12XJoin 56 8 ring24P12XC56 (ring24P12XJoin 64 8 ring24P12XC64 (ring24P12XJoin 72 8 ring24P12XC72 (ring24P12XJoin 80 8 ring24P12XC80 (ring24P12XJoin 88 8 ring24P12XC88 (ring24P12XJoin 96 8 ring24P12XC96 (ring24P12XJoin 104 8 ring24P12XC104 (ring24P12XJoin 112 8 ring24P12XC112 (ring24P12XJoin 120 8 ring24P12XC120 (ring24P12XJoin 128 8 ring24P12XC128 (ring24P12XJoin 136 8 ring24P12XC136 (ring24P12XJoin 144 8 ring24P12XC144 (ring24P12XJoin 152 8 ring24P12XC152 (ring24P12XJoin 160 8 ring24P12XC160 (ring24P12XJoin 168 8 ring24P12XC168 (ring24P12XJoin 176 8 ring24P12XC176 (ring24P12XJoin 184 8 ring24P12XC184 (ring24P12XJoin 192 8 ring24P12XC192 (ring24P12XJoin 200 8 ring24P12XC200 (ring24P12XJoin 208 8 ring24P12XC208 (ring24P12XJoin 216 8 ring24P12XC216 (ring24P12XJoin 224 8 ring24P12XC224 (ring24P12XJoin 232 8 ring24P12XC232 (ring24P12XJoin 240 8 ring24P12XC240 (ring24P12XJoin 248 8 ring24P12XC248 (ring24P12XJoin 256 8 ring24P12XC256 (ring24P12XJoin 264 8 ring24P12XC264 (ring24P12XJoin 272 8 ring24P12XC272 (ring24P12XJoin 280 8 ring24P12XC280 (ring24P12XJoin 288 8 ring24P12XC288 (ring24P12XJoin 296 7 ring24P12XC296 (by change (ring24P12X.drop 303).all ring24P12F = true; decide +kernel)))))))))))))))))))))))))))))))))))))))
def ring24P18X := ((ring24Kids.drop 18).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P18F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC0 : ((ring24P18X.drop 0).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC8 : ((ring24P18X.drop 8).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC16 : ((ring24P18X.drop 16).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC24 : ((ring24P18X.drop 24).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC32 : ((ring24P18X.drop 32).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC40 : ((ring24P18X.drop 40).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC48 : ((ring24P18X.drop 48).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC56 : ((ring24P18X.drop 56).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC64 : ((ring24P18X.drop 64).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC72 : ((ring24P18X.drop 72).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC80 : ((ring24P18X.drop 80).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC88 : ((ring24P18X.drop 88).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC96 : ((ring24P18X.drop 96).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC104 : ((ring24P18X.drop 104).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC112 : ((ring24P18X.drop 112).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC120 : ((ring24P18X.drop 120).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC128 : ((ring24P18X.drop 128).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC136 : ((ring24P18X.drop 136).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC144 : ((ring24P18X.drop 144).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC152 : ((ring24P18X.drop 152).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC160 : ((ring24P18X.drop 160).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC168 : ((ring24P18X.drop 168).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC176 : ((ring24P18X.drop 176).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC184 : ((ring24P18X.drop 184).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC192 : ((ring24P18X.drop 192).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC200 : ((ring24P18X.drop 200).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC208 : ((ring24P18X.drop 208).take 8).all ring24P18F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18XC216 : ((ring24P18X.drop 216).take 3).all ring24P18F = true := by decide +kernel
abbrev ring24P18XJoin := joinAt ring24P18X ring24P18F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P18 : ((ring24Kids.drop 18).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 18).take 6)
  · decide +kernel
  · exact (ring24P18XJoin 0 8 ring24P18XC0 (ring24P18XJoin 8 8 ring24P18XC8 (ring24P18XJoin 16 8 ring24P18XC16 (ring24P18XJoin 24 8 ring24P18XC24 (ring24P18XJoin 32 8 ring24P18XC32 (ring24P18XJoin 40 8 ring24P18XC40 (ring24P18XJoin 48 8 ring24P18XC48 (ring24P18XJoin 56 8 ring24P18XC56 (ring24P18XJoin 64 8 ring24P18XC64 (ring24P18XJoin 72 8 ring24P18XC72 (ring24P18XJoin 80 8 ring24P18XC80 (ring24P18XJoin 88 8 ring24P18XC88 (ring24P18XJoin 96 8 ring24P18XC96 (ring24P18XJoin 104 8 ring24P18XC104 (ring24P18XJoin 112 8 ring24P18XC112 (ring24P18XJoin 120 8 ring24P18XC120 (ring24P18XJoin 128 8 ring24P18XC128 (ring24P18XJoin 136 8 ring24P18XC136 (ring24P18XJoin 144 8 ring24P18XC144 (ring24P18XJoin 152 8 ring24P18XC152 (ring24P18XJoin 160 8 ring24P18XC160 (ring24P18XJoin 168 8 ring24P18XC168 (ring24P18XJoin 176 8 ring24P18XC176 (ring24P18XJoin 184 8 ring24P18XC184 (ring24P18XJoin 192 8 ring24P18XC192 (ring24P18XJoin 200 8 ring24P18XC200 (ring24P18XJoin 208 8 ring24P18XC208 (ring24P18XJoin 216 3 ring24P18XC216 (by change (ring24P18X.drop 219).all ring24P18F = true; decide +kernel)))))))))))))))))))))))))))))
def ring24P24X := ((ring24Kids.drop 24).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P24F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC0 : ((ring24P24X.drop 0).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC8 : ((ring24P24X.drop 8).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC16 : ((ring24P24X.drop 16).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC24 : ((ring24P24X.drop 24).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC32 : ((ring24P24X.drop 32).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC40 : ((ring24P24X.drop 40).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC48 : ((ring24P24X.drop 48).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC56 : ((ring24P24X.drop 56).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC64 : ((ring24P24X.drop 64).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC72 : ((ring24P24X.drop 72).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC80 : ((ring24P24X.drop 80).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC88 : ((ring24P24X.drop 88).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC96 : ((ring24P24X.drop 96).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC104 : ((ring24P24X.drop 104).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC112 : ((ring24P24X.drop 112).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC120 : ((ring24P24X.drop 120).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC128 : ((ring24P24X.drop 128).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC136 : ((ring24P24X.drop 136).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC144 : ((ring24P24X.drop 144).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC152 : ((ring24P24X.drop 152).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC160 : ((ring24P24X.drop 160).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC168 : ((ring24P24X.drop 168).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC176 : ((ring24P24X.drop 176).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC184 : ((ring24P24X.drop 184).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC192 : ((ring24P24X.drop 192).take 8).all ring24P24F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24XC200 : ((ring24P24X.drop 200).take 3).all ring24P24F = true := by decide +kernel
abbrev ring24P24XJoin := joinAt ring24P24X ring24P24F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P24 : ((ring24Kids.drop 24).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 24).take 6)
  · decide +kernel
  · exact (ring24P24XJoin 0 8 ring24P24XC0 (ring24P24XJoin 8 8 ring24P24XC8 (ring24P24XJoin 16 8 ring24P24XC16 (ring24P24XJoin 24 8 ring24P24XC24 (ring24P24XJoin 32 8 ring24P24XC32 (ring24P24XJoin 40 8 ring24P24XC40 (ring24P24XJoin 48 8 ring24P24XC48 (ring24P24XJoin 56 8 ring24P24XC56 (ring24P24XJoin 64 8 ring24P24XC64 (ring24P24XJoin 72 8 ring24P24XC72 (ring24P24XJoin 80 8 ring24P24XC80 (ring24P24XJoin 88 8 ring24P24XC88 (ring24P24XJoin 96 8 ring24P24XC96 (ring24P24XJoin 104 8 ring24P24XC104 (ring24P24XJoin 112 8 ring24P24XC112 (ring24P24XJoin 120 8 ring24P24XC120 (ring24P24XJoin 128 8 ring24P24XC128 (ring24P24XJoin 136 8 ring24P24XC136 (ring24P24XJoin 144 8 ring24P24XC144 (ring24P24XJoin 152 8 ring24P24XC152 (ring24P24XJoin 160 8 ring24P24XC160 (ring24P24XJoin 168 8 ring24P24XC168 (ring24P24XJoin 176 8 ring24P24XC176 (ring24P24XJoin 184 8 ring24P24XC184 (ring24P24XJoin 192 8 ring24P24XC192 (ring24P24XJoin 200 3 ring24P24XC200 (by change (ring24P24X.drop 203).all ring24P24F = true; decide +kernel)))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
def middleChildren := ((ring24Kids.drop 30).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def middleRejects (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice0 : ((middleChildren.drop 0).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice8 : ((middleChildren.drop 8).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice16 : ((middleChildren.drop 16).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice24 : ((middleChildren.drop 24).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice32 : ((middleChildren.drop 32).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice40 : ((middleChildren.drop 40).take 8).all middleRejects = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice48 : ((middleChildren.drop 48).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice56 : ((middleChildren.drop 56).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice64 : ((middleChildren.drop 64).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice72 : ((middleChildren.drop 72).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice80 : ((middleChildren.drop 80).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice88 : ((middleChildren.drop 88).take 8).all middleRejects = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice96 : ((middleChildren.drop 96).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice104 : ((middleChildren.drop 104).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice112 : ((middleChildren.drop 112).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice120 : ((middleChildren.drop 120).take 8).all middleRejects = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleSlice128 : ((middleChildren.drop 128).take 3).all middleRejects = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
abbrev middleChildrenJoin := joinAt middleChildren middleRejects
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem middleCase : ((ring24Kids.drop 30).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 30).take 6)
  · decide +kernel
  · exact (middleChildrenJoin 0 8 middleSlice0 (middleChildrenJoin 8 8 middleSlice8 (middleChildrenJoin 16 8 middleSlice16 (middleChildrenJoin 24 8 middleSlice24 (middleChildrenJoin 32 8 middleSlice32 (middleChildrenJoin 40 8 middleSlice40 (middleChildrenJoin 48 8 middleSlice48 (middleChildrenJoin 56 8 middleSlice56 (middleChildrenJoin 64 8 middleSlice64 (middleChildrenJoin 72 8 middleSlice72 (middleChildrenJoin 80 8 middleSlice80 (middleChildrenJoin 88 8 middleSlice88 (middleChildrenJoin 96 8 middleSlice96 (middleChildrenJoin 104 8 middleSlice104 (middleChildrenJoin 112 8 middleSlice112 (middleChildrenJoin 120 8 middleSlice120 (middleChildrenJoin 128 3 middleSlice128 (by change (middleChildren.drop 131).all middleRejects = true; decide +kernel))))))))))))))))))
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P30 : ((ring24Kids.drop 30).take 6).all ring24ChildTest = true := middleCase
def ring24P36X := ((ring24Kids.drop 36).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P36F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC0 : ((ring24P36X.drop 0).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC8 : ((ring24P36X.drop 8).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC16 : ((ring24P36X.drop 16).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC24 : ((ring24P36X.drop 24).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC32 : ((ring24P36X.drop 32).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC40 : ((ring24P36X.drop 40).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC48 : ((ring24P36X.drop 48).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC56 : ((ring24P36X.drop 56).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC64 : ((ring24P36X.drop 64).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC72 : ((ring24P36X.drop 72).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC80 : ((ring24P36X.drop 80).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC88 : ((ring24P36X.drop 88).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC96 : ((ring24P36X.drop 96).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC104 : ((ring24P36X.drop 104).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC112 : ((ring24P36X.drop 112).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC120 : ((ring24P36X.drop 120).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC128 : ((ring24P36X.drop 128).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC136 : ((ring24P36X.drop 136).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC144 : ((ring24P36X.drop 144).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC152 : ((ring24P36X.drop 152).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC160 : ((ring24P36X.drop 160).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC168 : ((ring24P36X.drop 168).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC176 : ((ring24P36X.drop 176).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36XC184 : ((ring24P36X.drop 184).take 8).all ring24P36F = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At192 : ((ring24P36X.drop 192).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At200 : ((ring24P36X.drop 200).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At208 : ((ring24P36X.drop 208).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At216 : ((ring24P36X.drop 216).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At224 : ((ring24P36X.drop 224).take 8).all ring24P36F = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At232 : ((ring24P36X.drop 232).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At240 : ((ring24P36X.drop 240).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At248 : ((ring24P36X.drop 248).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At256 : ((ring24P36X.drop 256).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At264 : ((ring24P36X.drop 264).take 8).all ring24P36F = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At272 : ((ring24P36X.drop 272).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At280 : ((ring24P36X.drop 280).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At288 : ((ring24P36X.drop 288).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At296 : ((ring24P36X.drop 296).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At304 : ((ring24P36X.drop 304).take 8).all ring24P36F = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At312 : ((ring24P36X.drop 312).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At320 : ((ring24P36X.drop 320).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At328 : ((ring24P36X.drop 328).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At336 : ((ring24P36X.drop 336).take 8).all ring24P36F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tail36At344 : ((ring24P36X.drop 344).take 8).all ring24P36F = true := by decide +kernel
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
abbrev ring24P36XJoin := joinAt ring24P36X ring24P36F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P36 : ((ring24Kids.drop 36).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 36).take 6)
  · decide +kernel
  · exact (ring24P36XJoin 0 8 ring24P36XC0 (ring24P36XJoin 8 8 ring24P36XC8 (ring24P36XJoin 16 8 ring24P36XC16 (ring24P36XJoin 24 8 ring24P36XC24 (ring24P36XJoin 32 8 ring24P36XC32 (ring24P36XJoin 40 8 ring24P36XC40 (ring24P36XJoin 48 8 ring24P36XC48 (ring24P36XJoin 56 8 ring24P36XC56 (ring24P36XJoin 64 8 ring24P36XC64 (ring24P36XJoin 72 8 ring24P36XC72 (ring24P36XJoin 80 8 ring24P36XC80 (ring24P36XJoin 88 8 ring24P36XC88 (ring24P36XJoin 96 8 ring24P36XC96 (ring24P36XJoin 104 8 ring24P36XC104 (ring24P36XJoin 112 8 ring24P36XC112 (ring24P36XJoin 120 8 ring24P36XC120 (ring24P36XJoin 128 8 ring24P36XC128 (ring24P36XJoin 136 8 ring24P36XC136 (ring24P36XJoin 144 8 ring24P36XC144 (ring24P36XJoin 152 8 ring24P36XC152 (ring24P36XJoin 160 8 ring24P36XC160 (ring24P36XJoin 168 8 ring24P36XC168 (ring24P36XJoin 176 8 ring24P36XC176 (ring24P36XJoin 184 8 ring24P36XC184 (ring24P36XJoin 192 8 tail36At192 (ring24P36XJoin 200 8 tail36At200 (ring24P36XJoin 208 8 tail36At208 (ring24P36XJoin 216 8 tail36At216 (ring24P36XJoin 224 8 tail36At224 (ring24P36XJoin 232 8 tail36At232 (ring24P36XJoin 240 8 tail36At240 (ring24P36XJoin 248 8 tail36At248 (ring24P36XJoin 256 8 tail36At256 (ring24P36XJoin 264 8 tail36At264 (ring24P36XJoin 272 8 tail36At272 (ring24P36XJoin 280 8 tail36At280 (ring24P36XJoin 288 8 tail36At288 (ring24P36XJoin 296 8 tail36At296 (ring24P36XJoin 304 8 tail36At304 (ring24P36XJoin 312 8 tail36At312 (ring24P36XJoin 320 8 tail36At320 (ring24P36XJoin 328 8 tail36At328 (ring24P36XJoin 336 8 tail36At336 (ring24P36XJoin 344 8 tail36At344 (by change (ring24P36X.drop 352).all ring24P36F = true; decide +kernel)))))))))))))))))))))))))))))))))))))))))))))
def ring24P42X := ((ring24Kids.drop 42).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P42F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC0 : ((ring24P42X.drop 0).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC8 : ((ring24P42X.drop 8).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC16 : ((ring24P42X.drop 16).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC24 : ((ring24P42X.drop 24).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC32 : ((ring24P42X.drop 32).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC40 : ((ring24P42X.drop 40).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC48 : ((ring24P42X.drop 48).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC56 : ((ring24P42X.drop 56).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC64 : ((ring24P42X.drop 64).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC72 : ((ring24P42X.drop 72).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC80 : ((ring24P42X.drop 80).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC88 : ((ring24P42X.drop 88).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC96 : ((ring24P42X.drop 96).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC104 : ((ring24P42X.drop 104).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC112 : ((ring24P42X.drop 112).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC120 : ((ring24P42X.drop 120).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC128 : ((ring24P42X.drop 128).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC136 : ((ring24P42X.drop 136).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC144 : ((ring24P42X.drop 144).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC152 : ((ring24P42X.drop 152).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC160 : ((ring24P42X.drop 160).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC168 : ((ring24P42X.drop 168).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC176 : ((ring24P42X.drop 176).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC184 : ((ring24P42X.drop 184).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC192 : ((ring24P42X.drop 192).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC200 : ((ring24P42X.drop 200).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC208 : ((ring24P42X.drop 208).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC216 : ((ring24P42X.drop 216).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC224 : ((ring24P42X.drop 224).take 8).all ring24P42F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42XC232 : ((ring24P42X.drop 232).take 2).all ring24P42F = true := by decide +kernel
abbrev ring24P42XJoin := joinAt ring24P42X ring24P42F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P42 : ((ring24Kids.drop 42).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 42).take 6)
  · decide +kernel
  · exact (ring24P42XJoin 0 8 ring24P42XC0 (ring24P42XJoin 8 8 ring24P42XC8 (ring24P42XJoin 16 8 ring24P42XC16 (ring24P42XJoin 24 8 ring24P42XC24 (ring24P42XJoin 32 8 ring24P42XC32 (ring24P42XJoin 40 8 ring24P42XC40 (ring24P42XJoin 48 8 ring24P42XC48 (ring24P42XJoin 56 8 ring24P42XC56 (ring24P42XJoin 64 8 ring24P42XC64 (ring24P42XJoin 72 8 ring24P42XC72 (ring24P42XJoin 80 8 ring24P42XC80 (ring24P42XJoin 88 8 ring24P42XC88 (ring24P42XJoin 96 8 ring24P42XC96 (ring24P42XJoin 104 8 ring24P42XC104 (ring24P42XJoin 112 8 ring24P42XC112 (ring24P42XJoin 120 8 ring24P42XC120 (ring24P42XJoin 128 8 ring24P42XC128 (ring24P42XJoin 136 8 ring24P42XC136 (ring24P42XJoin 144 8 ring24P42XC144 (ring24P42XJoin 152 8 ring24P42XC152 (ring24P42XJoin 160 8 ring24P42XC160 (ring24P42XJoin 168 8 ring24P42XC168 (ring24P42XJoin 176 8 ring24P42XC176 (ring24P42XJoin 184 8 ring24P42XC184 (ring24P42XJoin 192 8 ring24P42XC192 (ring24P42XJoin 200 8 ring24P42XC200 (ring24P42XJoin 208 8 ring24P42XC208 (ring24P42XJoin 216 8 ring24P42XC216 (ring24P42XJoin 224 8 ring24P42XC224 (ring24P42XJoin 232 2 ring24P42XC232 (by change (ring24P42X.drop 234).all ring24P42F = true; decide +kernel)))))))))))))))))))))))))))))))
def ring24P48X := ((ring24Kids.drop 48).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P48F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC0 : ((ring24P48X.drop 0).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC8 : ((ring24P48X.drop 8).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC16 : ((ring24P48X.drop 16).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC24 : ((ring24P48X.drop 24).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC32 : ((ring24P48X.drop 32).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC40 : ((ring24P48X.drop 40).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC48 : ((ring24P48X.drop 48).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC56 : ((ring24P48X.drop 56).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC64 : ((ring24P48X.drop 64).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC72 : ((ring24P48X.drop 72).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC80 : ((ring24P48X.drop 80).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC88 : ((ring24P48X.drop 88).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC96 : ((ring24P48X.drop 96).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC104 : ((ring24P48X.drop 104).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC112 : ((ring24P48X.drop 112).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC120 : ((ring24P48X.drop 120).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC128 : ((ring24P48X.drop 128).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC136 : ((ring24P48X.drop 136).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC144 : ((ring24P48X.drop 144).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC152 : ((ring24P48X.drop 152).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC160 : ((ring24P48X.drop 160).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC168 : ((ring24P48X.drop 168).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC176 : ((ring24P48X.drop 176).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC184 : ((ring24P48X.drop 184).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC192 : ((ring24P48X.drop 192).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC200 : ((ring24P48X.drop 200).take 8).all ring24P48F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48XC208 : ((ring24P48X.drop 208).take 6).all ring24P48F = true := by decide +kernel
abbrev ring24P48XJoin := joinAt ring24P48X ring24P48F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P48 : ((ring24Kids.drop 48).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 48).take 6)
  · decide +kernel
  · exact (ring24P48XJoin 0 8 ring24P48XC0 (ring24P48XJoin 8 8 ring24P48XC8 (ring24P48XJoin 16 8 ring24P48XC16 (ring24P48XJoin 24 8 ring24P48XC24 (ring24P48XJoin 32 8 ring24P48XC32 (ring24P48XJoin 40 8 ring24P48XC40 (ring24P48XJoin 48 8 ring24P48XC48 (ring24P48XJoin 56 8 ring24P48XC56 (ring24P48XJoin 64 8 ring24P48XC64 (ring24P48XJoin 72 8 ring24P48XC72 (ring24P48XJoin 80 8 ring24P48XC80 (ring24P48XJoin 88 8 ring24P48XC88 (ring24P48XJoin 96 8 ring24P48XC96 (ring24P48XJoin 104 8 ring24P48XC104 (ring24P48XJoin 112 8 ring24P48XC112 (ring24P48XJoin 120 8 ring24P48XC120 (ring24P48XJoin 128 8 ring24P48XC128 (ring24P48XJoin 136 8 ring24P48XC136 (ring24P48XJoin 144 8 ring24P48XC144 (ring24P48XJoin 152 8 ring24P48XC152 (ring24P48XJoin 160 8 ring24P48XC160 (ring24P48XJoin 168 8 ring24P48XC168 (ring24P48XJoin 176 8 ring24P48XC176 (ring24P48XJoin 184 8 ring24P48XC184 (ring24P48XJoin 192 8 ring24P48XC192 (ring24P48XJoin 200 8 ring24P48XC200 (ring24P48XJoin 208 6 ring24P48XC208 (by change (ring24P48X.drop 214).all ring24P48F = true; decide +kernel))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P54 : ((ring24Kids.drop 54).take 6).all ring24ChildTest = true := by decide +kernel
def ring24P60X := ((ring24Kids.drop 60).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P60F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC0 : ((ring24P60X.drop 0).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC8 : ((ring24P60X.drop 8).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC16 : ((ring24P60X.drop 16).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC24 : ((ring24P60X.drop 24).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC32 : ((ring24P60X.drop 32).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC40 : ((ring24P60X.drop 40).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC48 : ((ring24P60X.drop 48).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC56 : ((ring24P60X.drop 56).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC64 : ((ring24P60X.drop 64).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC72 : ((ring24P60X.drop 72).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC80 : ((ring24P60X.drop 80).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC88 : ((ring24P60X.drop 88).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC96 : ((ring24P60X.drop 96).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC104 : ((ring24P60X.drop 104).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC112 : ((ring24P60X.drop 112).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC120 : ((ring24P60X.drop 120).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC128 : ((ring24P60X.drop 128).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC136 : ((ring24P60X.drop 136).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC144 : ((ring24P60X.drop 144).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC152 : ((ring24P60X.drop 152).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC160 : ((ring24P60X.drop 160).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC168 : ((ring24P60X.drop 168).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC176 : ((ring24P60X.drop 176).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC184 : ((ring24P60X.drop 184).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC192 : ((ring24P60X.drop 192).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC200 : ((ring24P60X.drop 200).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC208 : ((ring24P60X.drop 208).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC216 : ((ring24P60X.drop 216).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC224 : ((ring24P60X.drop 224).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC232 : ((ring24P60X.drop 232).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC240 : ((ring24P60X.drop 240).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC248 : ((ring24P60X.drop 248).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC256 : ((ring24P60X.drop 256).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC264 : ((ring24P60X.drop 264).take 8).all ring24P60F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60XC272 : ((ring24P60X.drop 272).take 6).all ring24P60F = true := by decide +kernel
abbrev ring24P60XJoin := joinAt ring24P60X ring24P60F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P60 : ((ring24Kids.drop 60).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 60).take 6)
  · decide +kernel
  · exact (ring24P60XJoin 0 8 ring24P60XC0 (ring24P60XJoin 8 8 ring24P60XC8 (ring24P60XJoin 16 8 ring24P60XC16 (ring24P60XJoin 24 8 ring24P60XC24 (ring24P60XJoin 32 8 ring24P60XC32 (ring24P60XJoin 40 8 ring24P60XC40 (ring24P60XJoin 48 8 ring24P60XC48 (ring24P60XJoin 56 8 ring24P60XC56 (ring24P60XJoin 64 8 ring24P60XC64 (ring24P60XJoin 72 8 ring24P60XC72 (ring24P60XJoin 80 8 ring24P60XC80 (ring24P60XJoin 88 8 ring24P60XC88 (ring24P60XJoin 96 8 ring24P60XC96 (ring24P60XJoin 104 8 ring24P60XC104 (ring24P60XJoin 112 8 ring24P60XC112 (ring24P60XJoin 120 8 ring24P60XC120 (ring24P60XJoin 128 8 ring24P60XC128 (ring24P60XJoin 136 8 ring24P60XC136 (ring24P60XJoin 144 8 ring24P60XC144 (ring24P60XJoin 152 8 ring24P60XC152 (ring24P60XJoin 160 8 ring24P60XC160 (ring24P60XJoin 168 8 ring24P60XC168 (ring24P60XJoin 176 8 ring24P60XC176 (ring24P60XJoin 184 8 ring24P60XC184 (ring24P60XJoin 192 8 ring24P60XC192 (ring24P60XJoin 200 8 ring24P60XC200 (ring24P60XJoin 208 8 ring24P60XC208 (ring24P60XJoin 216 8 ring24P60XC216 (ring24P60XJoin 224 8 ring24P60XC224 (ring24P60XJoin 232 8 ring24P60XC232 (ring24P60XJoin 240 8 ring24P60XC240 (ring24P60XJoin 248 8 ring24P60XC248 (ring24P60XJoin 256 8 ring24P60XC256 (ring24P60XJoin 264 8 ring24P60XC264 (ring24P60XJoin 272 6 ring24P60XC272 (by change (ring24P60X.drop 278).all ring24P60F = true; decide +kernel))))))))))))))))))))))))))))))))))))
def ring24P66X := ((ring24Kids.drop 66).take 6).flatMap (kidsL 32441310 18446744073709551615 142971416741920 8)
def ring24P66F (s : St) := !noptF 32441310 21561738 10879572 18446744073709551615 142971416741920 8 s.ls s.pz s.ws
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC0 : ((ring24P66X.drop 0).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC8 : ((ring24P66X.drop 8).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC16 : ((ring24P66X.drop 16).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC24 : ((ring24P66X.drop 24).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC32 : ((ring24P66X.drop 32).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC40 : ((ring24P66X.drop 40).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC48 : ((ring24P66X.drop 48).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC56 : ((ring24P66X.drop 56).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC64 : ((ring24P66X.drop 64).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC72 : ((ring24P66X.drop 72).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC80 : ((ring24P66X.drop 80).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC88 : ((ring24P66X.drop 88).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC96 : ((ring24P66X.drop 96).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC104 : ((ring24P66X.drop 104).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC112 : ((ring24P66X.drop 112).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC120 : ((ring24P66X.drop 120).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC128 : ((ring24P66X.drop 128).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC136 : ((ring24P66X.drop 136).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC144 : ((ring24P66X.drop 144).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC152 : ((ring24P66X.drop 152).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC160 : ((ring24P66X.drop 160).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC168 : ((ring24P66X.drop 168).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC176 : ((ring24P66X.drop 176).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC184 : ((ring24P66X.drop 184).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC192 : ((ring24P66X.drop 192).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC200 : ((ring24P66X.drop 200).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC208 : ((ring24P66X.drop 208).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC216 : ((ring24P66X.drop 216).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC224 : ((ring24P66X.drop 224).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC232 : ((ring24P66X.drop 232).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC240 : ((ring24P66X.drop 240).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC248 : ((ring24P66X.drop 248).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC256 : ((ring24P66X.drop 256).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC264 : ((ring24P66X.drop 264).take 8).all ring24P66F = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66XC272 : ((ring24P66X.drop 272).take 6).all ring24P66F = true := by decide +kernel
abbrev ring24P66XJoin := joinAt ring24P66X ring24P66F
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P66 : ((ring24Kids.drop 66).take 6).all ring24ChildTest = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 6 ((ring24Kids.drop 66).take 6)
  · decide +kernel
  · exact (ring24P66XJoin 0 8 ring24P66XC0 (ring24P66XJoin 8 8 ring24P66XC8 (ring24P66XJoin 16 8 ring24P66XC16 (ring24P66XJoin 24 8 ring24P66XC24 (ring24P66XJoin 32 8 ring24P66XC32 (ring24P66XJoin 40 8 ring24P66XC40 (ring24P66XJoin 48 8 ring24P66XC48 (ring24P66XJoin 56 8 ring24P66XC56 (ring24P66XJoin 64 8 ring24P66XC64 (ring24P66XJoin 72 8 ring24P66XC72 (ring24P66XJoin 80 8 ring24P66XC80 (ring24P66XJoin 88 8 ring24P66XC88 (ring24P66XJoin 96 8 ring24P66XC96 (ring24P66XJoin 104 8 ring24P66XC104 (ring24P66XJoin 112 8 ring24P66XC112 (ring24P66XJoin 120 8 ring24P66XC120 (ring24P66XJoin 128 8 ring24P66XC128 (ring24P66XJoin 136 8 ring24P66XC136 (ring24P66XJoin 144 8 ring24P66XC144 (ring24P66XJoin 152 8 ring24P66XC152 (ring24P66XJoin 160 8 ring24P66XC160 (ring24P66XJoin 168 8 ring24P66XC168 (ring24P66XJoin 176 8 ring24P66XC176 (ring24P66XJoin 184 8 ring24P66XC184 (ring24P66XJoin 192 8 ring24P66XC192 (ring24P66XJoin 200 8 ring24P66XC200 (ring24P66XJoin 208 8 ring24P66XC208 (ring24P66XJoin 216 8 ring24P66XC216 (ring24P66XJoin 224 8 ring24P66XC224 (ring24P66XJoin 232 8 ring24P66XC232 (ring24P66XJoin 240 8 ring24P66XC240 (ring24P66XJoin 248 8 ring24P66XC248 (ring24P66XJoin 256 8 ring24P66XC256 (ring24P66XJoin 264 8 ring24P66XC264 (ring24P66XJoin 272 6 ring24P66XC272 (by change (ring24P66X.drop 278).all ring24P66F = true; decide +kernel))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P72 : ((ring24Kids.drop 72).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P78 : ((ring24Kids.drop 78).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P84 : ((ring24Kids.drop 84).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P90 : ((ring24Kids.drop 90).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P96 : ((ring24Kids.drop 96).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P102 : ((ring24Kids.drop 102).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P108 : ((ring24Kids.drop 108).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P114 : ((ring24Kids.drop 114).take 6).all ring24ChildTest = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24P120 : ((ring24Kids.drop 120).take 4).all ring24ChildTest = true := by decide +kernel
abbrev ring24KidsJoin := joinAt ring24Kids ring24ChildTest
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ring24 : ((cycle36Front.drop 24).take 1).all cycle36Test = true := by
  apply expand_refute 32441310 21561738 10879572 18446744073709551615 142971416741920 7 ((cycle36Front.drop 24).take 1)
  · decide +kernel
  · exact (ring24KidsJoin 0 6 ring24P0 (ring24KidsJoin 6 6 ring24P6 (ring24KidsJoin 12 6 ring24P12 (ring24KidsJoin 18 6 ring24P18 (ring24KidsJoin 24 6 ring24P24 (ring24KidsJoin 30 6 ring24P30 (ring24KidsJoin 36 6 ring24P36 (ring24KidsJoin 42 6 ring24P42 (ring24KidsJoin 48 6 ring24P48 (ring24KidsJoin 54 6 ring24P54 (ring24KidsJoin 60 6 ring24P60 (ring24KidsJoin 66 6 ring24P66 (ring24KidsJoin 72 6 ring24P72 (ring24KidsJoin 78 6 ring24P78 (ring24KidsJoin 84 6 ring24P84 (ring24KidsJoin 90 6 ring24P90 (ring24KidsJoin 96 6 ring24P96 (ring24KidsJoin 102 6 ring24P102 (ring24KidsJoin 108 6 ring24P108 (ring24KidsJoin 114 6 ring24P114 (ring24KidsJoin 120 4 ring24P120 (by change (ring24Kids.drop 124).all ring24ChildTest = true; decide +kernel))))))))))))))))))))))
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

namespace PEqualNP.Outside.V_meta_123966__k13_aux.Basis
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem exact_result : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C →
  13 ≤ C.size) :=
  exact_of_two row (fromFull 2 (CycleIso.cycle_of_four
    ring0 ring2 ring4 ring24))
end PEqualNP.Outside.V_meta_123966__k13_aux.Basis

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_123966__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C →
  13 ≤ C.size)) :=
  PEqualNP.Outside.V_meta_123966__k13_aux.Basis.exact_result
