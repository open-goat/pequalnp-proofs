import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124979__k13_aux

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

theorem sbn {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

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

def guardB : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * guardB L

def initB (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * initB K rest

lemma packedGuard_lt (L : ℕ) : guardB L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold guardB; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (guardB L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold guardB
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * guardB L) / 64 = guardB L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& guardB L = guardB L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [guardB]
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
    unfold guardB
    have hm : (32 + 64 * guardB L) % 64 = 32 := by omega
    have hd : (32 + 64 * guardB L) / 64 = guardB L := by omega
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
    initB K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (initB K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [initB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold initB
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * initB K rest) / 64 = initB K rest := by omega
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
    pz &&& guardB lanes.length = guardB lanes.length := by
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
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2) ⟨ls, pz, ws⟩,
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
    let gd := guardB lanes.length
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
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) k ls pz ws = true := by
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
        change stepF M target (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)) ⟨ls, pz, ws⟩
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
def tableT : ℕ := 9562382057

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubLB (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (tableT &&& M) k (avM M)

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
  Nat.beq target (Nat.land tableT M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (guardB lanes.length) &&
  Nat.beq binit (initB K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land tableT p.1) 0 && !Nat.beq (Nat.land tableT p.1) p.1 &&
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
    (hL : ∀ p ∈ lanes, SubLB p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubLB M K := by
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
    have htp_eq : target &&& p.1 = tableT &&& p.1 := by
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
  have hsub_bi := laneVal_sub_packed lanes.length (initB K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    (ht0 : tableT ≠ 0) (ht1 : tableT ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = tableT →
      build (bopM CELL_FULL) (uopM CELL_FULL) tableT gs.length av := by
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
lemma hTARGET_proper : tableT ≠ 0 ∧ tableT ≠ CELL_FULL ∧ tableT &&& CELL_FULL = tableT := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (9562382057 : ℕ).testBit (6 * p.1.val + p.2.val))) = tableT := by decide +kernel

def runNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)

theorem prove_node {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubLB p.1 (p.2 - 1))
    (h : runNode M target ngoal m60 guard binit K lanes = true) : SubLB M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2

end CircP
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core {K : Nat} (main_refute : SubLB CELL_FULL K) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ K)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9562382057 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hfin : beh (stepAll C.gates X_FULL) C.output = tableT := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

theorem lower {K : Nat} (h : SubLB CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) => (9562382057 : ℕ).testBit (6 * u.val + v.val)) C) : K+1 ≤ C.size := by
  by_contra! hlt
  exact refute_core h C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
namespace Reduced
abbrev Cfg := Nat × Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)
def cfg (m k f g b : Nat) (ls : List (Nat × Nat)) : Cfg :=
  (m,tableT &&& m,m ^^^ (tableT &&& m),f,g,b,k,ls)
def ftest (p : Cfg) (k : Nat) (s : St) : Bool :=
  let (m,t,n,f,g,_,_,_) := p
  !noptF m t n f g k s.ls s.pz s.ws
abbrev A (p : Cfg) (k : Nat) (L : List St) := L.all (ftest p k) = true
abbrev B (p : Cfg) (k : Nat) (L : List St) (i n : Nat) := A p k ((L.drop i).take n)
abbrev D (p : Cfg) (k : Nat) (L : List St) (i : Nat) := A p k (L.drop i)
def root (p : Cfg) : List St :=
  let (m,t,_,f,g,b,k,ls) := p
  ((mkInpw m t ls).sublists.filter (okRoot f g b k)).map fun ws => ⟨0,b-sumC ws,ws⟩
def nx (p : Cfg) (k : Nat) (L : List St) (i : Nat) : List St :=
  let (m,_,_,f,g,_,_,_) := p
  ((L.drop i).take 1).flatMap (kidsL m f g k)
abbrev valid (p : Cfg) : Prop :=
  let (m,t,n,f,g,b,k,ls) := p
  runNode m t n f g b k ls = true

theorem lc {m k : Nat} {xs : List (Nat × Nat)} (h : SubLB m k)
    (tail : ∀ p ∈ xs, SubLB p.1 (p.2-1)) : ∀ p ∈ (m,k+1)::xs, SubLB p.1 (p.2-1) :=
  ball_cons (by simpa using h) tail
theorem start (p : Cfg) {k : Nat} {L : List St} (h : D p k L 0) : A p k L := h

theorem jb {p : Cfg} {k : Nat} {L : List St} {i : Nat} (n : Nat)
    (a : B p k L i n) (b : D p k L (i+n)) : D p k L i := all_next _ _ _ _ a b

theorem branch {p : Cfg} {k : Nat} {L : List St} {i : Nat} (a : A p (k+2) (nx p (k+2) L i))
    (b : ((L.drop i).take 1).all (fun s => !isGoalW p.2.1 s.ws) = true) : B p (k+3) L i 1 := by
  rcases p with ⟨m,t,n,f,g,b0,K,ls⟩
  exact expand_refute m t n f g k _ b a

theorem rootOK {p : Cfg} (a : A p p.2.2.2.2.2.2.1 (root p))
    (b : (let (m,t,n,f,g,b,k,ls) := p; checkNode m t n f g b k ls (mkInpw m t ls)) = true) : valid p := by
  rcases p with ⟨m,t,n,f,g,b0,K,ls⟩
  exact Bool.and_eq_true_iff.mpr ⟨b,a⟩

theorem bound {m k f g b : Nat} {ls : List (Nat × Nat)} (h : valid (cfg m k f g b ls)) (prev : ∀ p ∈ ls, SubLB p.1 (p.2-1)) : SubLB m k :=
  prove_node (target:=tableT &&& m) (ngoal:=m ^^^ (tableT &&& m)) (m60:=f) (guard:=g) (binit:=b) prev h
end Reduced
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux.Reduced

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

def wires (d : List W) (n : Nat) : Nat → List W
  | 0 => []
  | k+1 => d.getD (n%64) (word 0 0 0 0 0) :: wires d (n/64) k

def state (d : List W) (ps : List Nat) (n : Nat) : St :=
  let idx := n%32
  let isRoot := (n/32)%2
  let l := wires d (n/1024) ((n/64)%16)
  ⟨if isRoot = 1 then 0 else (l.headD (word 0 0 0 0 0)).tt,ps.getD idx 0,l⟩

def children (p : Cfg) (k : Nat) (s : St) : List St :=
  let (m,_,_,f,g,_,_,_) := p
  kidsL m f g k s

theorem jx {p : Cfg} {k : Nat} {L : List St} {i : Nat} (n : Nat) (b : D p k L (i+n))
    (a : B p k L i n := by decide +kernel) : D p k L i := jb n a b

theorem jc {p : Cfg} {k : Nat} {L : List St} {i : Nat} {s : St}
    (h : A p (k+2) (children p (k+2) s))
    (hi : ((L.drop i).take 1).map ss = [ss s] := by decide +kernel)
    (hg : isGoalW p.2.1 s.ws = false := by decide +kernel) : B p (k+3) L i 1 := by
  have he : (L.drop i).take 1 = [s] := List.map_injective_iff.mpr stInj hi
  apply branch (p:=p) (k:=k)
  · rcases p with ⟨m,t,n,f,g,b,c,l⟩
    simpa [nx,he,children] using h
  · simp [he,hg]

theorem rootCached {p : Cfg} {xs : List St} (h : A p p.2.2.2.2.2.2.1 xs)
    (same : (root p).map ss = xs.map ss := by decide +kernel)
    (node : (let (m,t,n,f,g,b,k,l) := p; checkNode m t n f g b k l (mkInpw m t l)) = true := by decide +kernel) : valid p := by
  apply rootOK _ node
  rwa [List.map_injective_iff.mpr stInj same]
end PEqualNP.Outside.V_meta_124979__k13_aux.Reduced

namespace PEqualNP.Outside.V_meta_124979__k13_aux
open Reduced
def c0 := cfg 24960 2 0xf 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v0 : valid c0 := by decide +kernel
theorem h0 : SubLB 24960 2 := bound v0 sbn
def c1 := cfg 83200 2 0xf 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1 : valid c1 := by decide +kernel
theorem h1 : SubLB 83200 2 := bound v1 sbn
def c2 := cfg 1573248 2 0xf 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2 : valid c2 := by decide +kernel
theorem h2 : SubLB 1573248 2 := bound v2 sbn
def c3 := cfg 12884951052 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v3 : valid c3 := by decide +kernel
theorem h3 : SubLB 12884951052 3 := bound v3 sbn
def c4 := cfg 12884951808 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v4 : valid c4 := by decide +kernel
theorem h4 : SubLB 12884951808 3 := bound v4 sbn
def c5 := cfg 13086277632 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v5 : valid c5 := by decide +kernel
theorem h5 : SubLB 13086277632 3 := bound v5 sbn
def c6 := cfg 13958696960 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v6 : valid c6 := by decide +kernel
theorem h6 : SubLB 13958696960 3 := bound v6 sbn
def c7 := cfg 29120 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v7 : valid c7 := by decide +kernel
theorem h7 : SubLB 29120 3 := bound v7 sbn
def c8 := cfg 87360 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v8 : valid c8 := by decide +kernel
theorem h8 : SubLB 87360 3 := bound v8 sbn
def c9 := cfg 91520 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v9 : valid c9 := by decide +kernel
theorem h9 : SubLB 91520 3 := bound v9 sbn
def c10 := cfg 158080 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v10 : valid c10 := by decide +kernel
theorem h10 : SubLB 158080 3 := bound v10 sbn
def c11 := cfg 216320 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v11 : valid c11 := by decide +kernel
theorem h11 : SubLB 216320 3 := bound v11 sbn
def c12 := cfg 1597824 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v12 : valid c12 := by decide +kernel
theorem h12 : SubLB 1597824 3 := bound v12 sbn
def c13 := cfg 1835456 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v13 : valid c13 := by decide +kernel
theorem h13 : SubLB 1835456 3 := bound v13 sbn
def c14 := cfg 5326080 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v14 : valid c14 := by decide +kernel
theorem h14 : SubLB 5326080 3 := bound v14 sbn
def c15 := cfg 5768576 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v15 : valid c15 := by decide +kernel
theorem h15 : SubLB 5768576 3 := bound v15 sbn
def c16 := cfg 9963904 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v16 : valid c16 := by decide +kernel
theorem h16 : SubLB 9963904 3 := bound v16 sbn
def c17 := cfg 62400 4 0x7fff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v17 : valid c17 := by decide +kernel
theorem h17 : SubLB 62400 4 := bound v17 sbn
def c18 := cfg 95680 4 0x7fff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v18 : valid c18 := by decide +kernel
theorem h18 : SubLB 95680 4 := bound v18 sbn
def c19 := cfg 224640 4 0x7fff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v19 : valid c19 := by decide +kernel
theorem h19 : SubLB 224640 4 := bound v19 sbn
def c20 := cfg 13958697792 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v20 : valid c20 := by decide +kernel
theorem h20 : SubLB 13958697792 5 := bound v20 sbn
def c21 := cfg 14176800768 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v21 : valid c21 := by decide +kernel
theorem h21 : SubLB 14176800768 5 := bound v21 sbn
def c22 := cfg 15032443776 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v22 : valid c22 := by decide +kernel
theorem h22 : SubLB 15032443776 5 := bound v22 sbn
def c23 := cfg 30064887552 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v23 : valid c23 := by decide +kernel
theorem h23 : SubLB 30064887552 5 := bound v23 sbn
def c24 := cfg 30534647808 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v24 : valid c24 := by decide +kernel
theorem h24 : SubLB 30534647808 5 := bound v24 sbn
def c25 := cfg 47244820524 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v25 : valid c25 := by decide +kernel
theorem h25 : SubLB 47244820524 5 := bound v25 sbn
def c26 := cfg 47244823296 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v26 : valid c26 := by decide +kernel
theorem h26 : SubLB 47244823296 5 := bound v26 sbn
def c27 := cfg 47983017984 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v27 : valid c27 := by decide +kernel
theorem h27 : SubLB 47983017984 5 := bound v27 sbn
def c28 := cfg 54093 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v28 : valid c28 := by decide +kernel
theorem h28 : SubLB 54093 4 := bound v28 sbn
def c29 := cfg 218157069 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v29 : valid c29 := by decide +kernel
theorem h29 : SubLB 218157069 4 := bound v29 sbn
def c30 := cfg 218157888 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v30 : valid c30 := by decide +kernel
theorem h30 : SubLB 218157888 4 := bound v30 sbn
def c31 := cfg 7516221888 4 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v31 : valid c31 := by decide +kernel
theorem h31 : SubLB 7516221888 4 := bound v31 sbn
def c32 := cfg 11811205131 4 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v32 : valid c32 := by decide +kernel
theorem h32 : SubLB 11811205131 4 := bound v32 sbn
def c33 := cfg 11995754496 4 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v33 : valid c33 := by decide +kernel
theorem h33 : SubLB 11995754496 4 := bound v33 sbn
def c34 := cfg 58254 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v34 : valid c34 := by decide +kernel
theorem h34 : SubLB 58254 5 := bound v34 sbn
def c35 := cfg 234939264 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v35 : valid c35 := by decide +kernel
theorem h35 : SubLB 234939264 5 := bound v35 sbn
def c36 := cfg 13958696973 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v36 : valid c36 := by decide +kernel
theorem h36 : SubLB 13958696973 5 := bound v36 sbn
def c37 := cfg 116508 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v37 : valid c37 := by decide +kernel
theorem h37 : SubLB 116508 5 := bound v37 sbn
def c38 := cfg 469876764 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v38 : valid c38 := by decide +kernel
theorem h38 : SubLB 469876764 5 := bound v38 sbn
def c39 := cfg 369190272 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v39 : valid c39 := by decide +kernel
theorem h39 : SubLB 369190272 5 := bound v39 sbn
def c40 := cfg 1864128 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v40 : valid c40 := by decide +kernel
theorem h40 : SubLB 1864128 4 := bound v40 sbn
def c41 := cfg 5768598 4 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v41 : valid c41 := by decide +kernel
theorem h41 : SubLB 5768598 4 := bound v41 sbn
def c42 := cfg 10119552 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v42 : valid c42 := by decide +kernel
theorem h42 : SubLB 10119552 4 := bound v42 sbn
def c43 := cfg 5858688 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v43 : valid c43 := by decide +kernel
theorem h43 : SubLB 5858688 5 := bound v43 sbn
def c44 := cfg 62415 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v44 : valid c44 := by decide +kernel
theorem h44 : SubLB 62415 6 := bound v44 sbn
def c45 := cfg 120669 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v45 : valid c45 := by decide +kernel
theorem h45 : SubLB 120669 6 := bound v45 sbn
def c46 := cfg 191406 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v46 : valid c46 := by decide +kernel
theorem h46 : SubLB 191406 6 := bound v46 sbn
def c47 := cfg 249660 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v47 : valid c47 := by decide +kernel
theorem h47 : SubLB 249660 6 := bound v47 sbn
def c48 := cfg 251720640 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v48 : valid c48 := by decide +kernel
theorem h48 : SubLB 251720640 6 := bound v48 sbn
def c49 := cfg 385971648 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v49 : valid c49 := by decide +kernel
theorem h49 : SubLB 385971648 6 := bound v49 sbn
def c50 := cfg 486658077 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v50 : valid c50 := by decide +kernel
theorem h50 : SubLB 486658077 6 := bound v50 sbn
def c51 := cfg 771943296 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v51 : valid c51 := by decide +kernel
theorem h51 : SubLB 771943296 6 := bound v51 sbn
def c52 := cfg 906194304 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v52 : valid c52 := by decide +kernel
theorem h52 : SubLB 906194304 6 := bound v52 sbn
def c53 := cfg 1006878780 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v53 : valid c53 := by decide +kernel
theorem h53 : SubLB 1006878780 6 := bound v53 sbn
def c54 := cfg 16106188815 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v54 : valid c54 := by decide +kernel
theorem h54 : SubLB 16106188815 6 := bound v54 sbn
def c55 := cfg 16106189760 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v55 : valid c55 := by decide +kernel
theorem h55 : SubLB 16106189760 6 := bound v55 sbn
def c56 := cfg 16357847040 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v56 : valid c56 := by decide +kernel
theorem h56 : SubLB 16357847040 6 := bound v56 sbn
def c57 := cfg 31138631709 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v57 : valid c57 := by decide +kernel
theorem h57 : SubLB 31138631709 6 := bound v57 sbn
def c58 := cfg 31138633536 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v58 : valid c58 := by decide +kernel
theorem h58 : SubLB 31138633536 6 := bound v58 sbn
def c59 := cfg 31625170944 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v59 : valid c59 := by decide +kernel
theorem h59 : SubLB 31625170944 6 := bound v59 sbn
def c60 := cfg 49392312366 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v60 : valid c60 := by decide +kernel
theorem h60 : SubLB 49392312366 6 := bound v60 sbn
def c61 := cfg 49392315264 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v61 : valid c61 := by decide +kernel
theorem h61 : SubLB 49392315264 6 := bound v61 sbn
def c62 := cfg 50164064256 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v62 : valid c62 := by decide +kernel
theorem h62 : SubLB 50164064256 6 := bound v62 sbn
def c63 := cfg 64424755260 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v63 : valid c63 := by decide +kernel
theorem h63 : SubLB 64424755260 6 := bound v63 sbn
def c64 := cfg 64424759040 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v64 : valid c64 := by decide +kernel
theorem h64 : SubLB 64424759040 6 := bound v64 sbn
def c65 := cfg 65431388160 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v65 : valid c65 := by decide +kernel
theorem h65 : SubLB 65431388160 6 := bound v65 sbn
def c66 := cfg 234939278 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v66 : valid c66 := by decide +kernel
theorem h66 : SubLB 234939278 5 := bound v66 sbn
def c67 := cfg 7516221895 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v67 : valid c67 := by decide +kernel
theorem h67 : SubLB 7516221895 5 := bound v67 sbn
def c68 := cfg 7633662400 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v68 : valid c68 := by decide +kernel
theorem h68 : SubLB 7633662400 5 := bound v68 sbn
def c69 := cfg 11811205835 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v69 : valid c69 := by decide +kernel
theorem h69 : SubLB 11811205835 5 := bound v69 sbn
def c70 := cfg 11995755200 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v70 : valid c70 := by decide +kernel
theorem h70 : SubLB 11995755200 5 := bound v70 sbn
def c71 := cfg 13958697805 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v71 : valid c71 := by decide +kernel
theorem h71 : SubLB 13958697805 5 := bound v71 sbn
def c72 := cfg 14176800781 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v72 : valid c72 := by decide +kernel
theorem h72 : SubLB 14176800781 5 := bound v72 sbn
def c73 := cfg 14176801600 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v73 : valid c73 := by decide +kernel
theorem h73 : SubLB 14176801600 5 := bound v73 sbn
def c74 := cfg 15032443790 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v74 : valid c74 := by decide +kernel
theorem h74 : SubLB 15032443790 5 := bound v74 sbn
def c75 := cfg 15267324800 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v75 : valid c75 := by decide +kernel
theorem h75 : SubLB 15267324800 5 := bound v75 sbn
def c76 := cfg 47244823340 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v76 : valid c76 := by decide +kernel
theorem h76 : SubLB 47244823340 5 := bound v76 sbn
def c77 := cfg 47983018028 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v77 : valid c77 := by decide +kernel
theorem h77 : SubLB 47983018028 5 := bound v77 sbn
def c78 := cfg 47983020800 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v78 : valid c78 := by decide +kernel
theorem h78 : SubLB 47983020800 5 := bound v78 sbn
def c79 := cfg 3994560 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v79 : valid c79 := by decide +kernel
theorem h79 : SubLB 3994560 6 := bound v79 sbn
def c80 := cfg 5858710 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v80 : valid c80 := by decide +kernel
theorem h80 : SubLB 5858710 6 := bound v80 sbn
def c81 := cfg 6124992 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v81 : valid c81 := by decide +kernel
theorem h81 : SubLB 6124992 6 := bound v81 sbn
def c82 := cfg 7456540 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v82 : valid c82 := by decide +kernel
theorem h82 : SubLB 7456540 6 := bound v82 sbn
def c83 := cfg 12249984 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v83 : valid c83 := by decide +kernel
theorem h83 : SubLB 12249984 6 := bound v83 sbn
def c84 := cfg 14380416 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v84 : valid c84 := by decide +kernel
theorem h84 : SubLB 14380416 6 := bound v84 sbn
def c85 := cfg 13962104845 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v85 : valid c85 := by decide +kernel
theorem h85 : SubLB 13962104845 6 := bound v85 sbn
def c86 := cfg 13962105664 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v86 : valid c86 := by decide +kernel
theorem h86 : SubLB 13962105664 6 := bound v86 sbn
def c87 := cfg 15036113792 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v87 : valid c87 := by decide +kernel
theorem h87 : SubLB 15036113792 6 := bound v87 sbn
def c88 := cfg 23628178816 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v88 : valid c88 := by decide +kernel
theorem h88 : SubLB 23628178816 6 := bound v88 sbn
def c89 := cfg 30072227584 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v89 : valid c89 := by decide +kernel
theorem h89 : SubLB 30072227584 6 := bound v89 sbn
def c90 := cfg 47256354860 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v90 : valid c90 := by decide +kernel
theorem h90 : SubLB 47256354860 6 := bound v90 sbn
def c91 := cfg 47256357632 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v91 : valid c91 := by decide +kernel
theorem h91 : SubLB 47256357632 6 := bound v91 sbn
def c92 := cfg 10226151 4 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v92 : valid c92 := by decide +kernel
theorem h92 : SubLB 10226151 4 := bound v92 sbn
def c93 := cfg 10385856 4 0x7ffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v93 : valid c93 := by decide +kernel
theorem h93 : SubLB 10385856 4 := bound v93 sbn
def c94 := cfg 13847860 4 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v94 : valid c94 := by decide +kernel
theorem h94 : SubLB 13847860 4 := bound v94 sbn
def c95 := cfg 14377014 4 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v95 : valid c95 := by decide +kernel
theorem h95 : SubLB 14377014 4 := bound v95 sbn
def c96 := cfg 6030807 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v96 : valid c96 := by decide +kernel
theorem h96 : SubLB 6030807 5 := bound v96 sbn
def c97 := cfg 14159286 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v97 : valid c97 := by decide +kernel
theorem h97 : SubLB 14159286 5 := bound v97 sbn
def c98 := cfg 22548665685 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v98 : valid c98 := by decide +kernel
theorem h98 : SubLB 22548665685 5 := bound v98 sbn
def c99 := cfg 40802347430 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v99 : valid c99 := by decide +kernel
theorem h99 : SubLB 40802347430 5 := bound v99 sbn
def c100 := cfg 40812153254 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v100 : valid c100 := by decide +kernel
theorem h100 : SubLB 40812153254 5 := bound v100 sbn
def c101 := cfg 40812308864 5 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v101 : valid c101 := by decide +kernel
theorem h101 : SubLB 40812308864 5 := bound v101 sbn
def c102 := cfg 55834791220 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v102 : valid c102 := by decide +kernel
theorem h102 : SubLB 55834791220 5 := bound v102 sbn
def c103 := cfg 33806217216 7 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v103 : valid c103 := by decide +kernel
theorem h103 : SubLB 33806217216 7 := bound v103 sbn
def c104 := cfg 67612434432 7 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v104 : valid c104 := by decide +kernel
theorem h104 : SubLB 67612434432 7 := bound v104 sbn
def c105 := cfg 22900987221 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v105 : valid c105 := by decide +kernel
theorem h105 : SubLB 22900987221 6 := bound v105 sbn
def c106 := cfg 27263080025 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v106 : valid c106 := by decide +kernel
theorem h106 : SubLB 27263080025 6 := bound v106 sbn
def c107 := cfg 30534649628 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v107 : valid c107 := by decide +kernel
theorem h107 : SubLB 30534649628 6 := bound v107 sbn
def c108 := cfg 50466058287 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v108 : valid c108 := by decide +kernel
theorem h108 : SubLB 50466058287 6 := bound v108 sbn
def c109 := cfg 50466061248 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v109 : valid c109 := by decide +kernel
theorem h109 : SubLB 50466061248 6 := bound v109 sbn
def c110 := cfg 51254587392 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v110 : valid c110 := by decide +kernel
theorem h110 : SubLB 51254587392 6 := bound v110 sbn
def c111 := cfg 56707206452 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v111 : valid c111 := by decide +kernel
theorem h111 : SubLB 56707206452 6 := bound v111 sbn
def c112 := cfg 61069299256 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v112 : valid c112 := by decide +kernel
theorem h112 : SubLB 61069299256 6 := bound v112 sbn
def c113 := cfg 65498501181 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v113 : valid c113 := by decide +kernel
theorem h113 : SubLB 65498501181 6 := bound v113 sbn
def c114 := cfg 65498505024 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v114 : valid c114 := by decide +kernel
theorem h114 : SubLB 65498505024 6 := bound v114 sbn
def c115 := cfg 66521911296 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v115 : valid c115 := by decide +kernel
theorem h115 : SubLB 66521911296 6 := bound v115 sbn
def c116 := cfg 922975680 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v116 : valid c116 := by decide +kernel
theorem h116 : SubLB 922975680 6 := bound v116 sbn
def c117 := cfg 1023660093 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v117 : valid c117 := by decide +kernel
theorem h117 : SubLB 1023660093 6 := bound v117 sbn
def c118 := cfg 1040441406 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v118 : valid c118 := by decide +kernel
theorem h118 : SubLB 1040441406 6 := bound v118 sbn
def c119 := cfg 1040445312 6 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v119 : valid c119 := by decide +kernel
theorem h119 : SubLB 1040445312 6 := bound v119 sbn
def c120 := cfg 228855 5 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v120 : valid c120 := by decide +kernel
theorem h120 : SubLB 228855 5 := bound v120 sbn
def c121 := cfg 14643255 5 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v121 : valid c121 := by decide +kernel
theorem h121 : SubLB 14643255 5 := bound v121 sbn
def c122 := cfg 14421495 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v122 : valid c122 := by decide +kernel
theorem h122 : SubLB 14421495 6 := bound v122 sbn
def c123 := cfg 14646720 6 0xfffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v123 : valid c123 := by decide +kernel
theorem h123 : SubLB 14646720 6 := bound v123 sbn
def c124 := cfg 7518056903 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v124 : valid c124 := by decide +kernel
theorem h124 : SubLB 7518056903 6 := bound v124 sbn
def c125 := cfg 22554170709 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v125 : valid c125 := by decide +kernel
theorem h125 : SubLB 22554170709 6 := bound v125 sbn
def c126 := cfg 23628178838 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v126 : valid c126 := by decide +kernel
theorem h126 : SubLB 23628178838 6 := bound v126 sbn
def c127 := cfg 40812308902 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v127 : valid c127 := by decide +kernel
theorem h127 : SubLB 40812308902 6 := bound v127 sbn
def c128 := cfg 55848422708 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v128 : valid c128 := by decide +kernel
theorem h128 : SubLB 55848422708 6 := bound v128 sbn
def c129 := cfg 33286123551 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v129 : valid c129 := by decide +kernel
theorem h129 : SubLB 33286123551 6 := bound v129 sbn
def c130 := cfg 33294249984 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v130 : valid c130 := by decide +kernel
theorem h130 : SubLB 33294249984 6 := bound v130 sbn
def c131 := cfg 63366475776 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v131 : valid c131 := by decide +kernel
theorem h131 : SubLB 63366475776 6 := bound v131 sbn
def c132 := cfg 66572247102 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v132 : valid c132 := by decide +kernel
theorem h132 : SubLB 66572247102 6 := bound v132 sbn
def c133 := cfg 66588499968 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v133 : valid c133 := by decide +kernel
theorem h133 : SubLB 66588499968 6 := bound v133 sbn
def c134 := cfg 503441310 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v134 : valid c134 := by decide +kernel
theorem h134 : SubLB 503441310 7 := bound v134 sbn
def c135 := cfg 16106189775 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v135 : valid c135 := by decide +kernel
theorem h135 : SubLB 16106189775 7 := bound v135 sbn
def c136 := cfg 16357848000 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v136 : valid c136 := by decide +kernel
theorem h136 : SubLB 16357848000 7 := bound v136 sbn
def c137 := cfg 25082033600 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v137 : valid c137 := by decide +kernel
theorem h137 : SubLB 25082033600 7 := bound v137 sbn
def c138 := cfg 31138633565 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v138 : valid c138 := by decide +kernel
theorem h138 : SubLB 31138633565 7 := bound v138 sbn
def c139 := cfg 31625170973 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v139 : valid c139 := by decide +kernel
theorem h139 : SubLB 31625170973 7 := bound v139 sbn
def c140 := cfg 32715696000 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v140 : valid c140 := by decide +kernel
theorem h140 : SubLB 32715696000 7 := bound v140 sbn
def c141 := cfg 49392315310 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v141 : valid c141 := by decide +kernel
theorem h141 : SubLB 49392315310 7 := bound v141 sbn
def c142 := cfg 50164067200 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v142 : valid c142 := by decide +kernel
theorem h142 : SubLB 50164067200 7 := bound v142 sbn
def c143 := cfg 58888252800 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v143 : valid c143 := by decide +kernel
theorem h143 : SubLB 58888252800 7 := bound v143 sbn
def c144 := cfg 64424759100 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v144 : valid c144 := by decide +kernel
theorem h144 : SubLB 64424759100 7 := bound v144 sbn
def c145 := cfg 65431388220 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v145 : valid c145 := by decide +kernel
theorem h145 : SubLB 65431388220 7 := bound v145 sbn
def c146 := cfg 251720655 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v146 : valid c146 := by decide +kernel
theorem h146 : SubLB 251720655 6 := bound v146 sbn
def c147 := cfg 16357847055 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v147 : valid c147 := by decide +kernel
theorem h147 : SubLB 16357847055 6 := bound v147 sbn
def c148 := cfg 31625172800 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v148 : valid c148 := by decide +kernel
theorem h148 : SubLB 31625172800 6 := bound v148 sbn
def c149 := cfg 771943342 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v149 : valid c149 := by decide +kernel
theorem h149 : SubLB 771943342 6 := bound v149 sbn
def c150 := cfg 50164064302 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v150 : valid c150 := by decide +kernel
theorem h150 : SubLB 50164064302 6 := bound v150 sbn
def c151 := cfg 46171077355 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v151 : valid c151 := by decide +kernel
theorem h151 : SubLB 46171077355 6 := bound v151 sbn
def c152 := cfg 48318569325 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v152 : valid c152 := by decide +kernel
theorem h152 : SubLB 48318569325 6 := bound v152 sbn
def c153 := cfg 46892497600 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v153 : valid c153 := by decide +kernel
theorem h153 : SubLB 46892497600 6 := bound v153 sbn
def c154 := cfg 49073544000 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v154 : valid c154 := by decide +kernel
theorem h154 : SubLB 49073544000 6 := bound v154 sbn
def c155 := cfg 65431392000 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v155 : valid c155 := by decide +kernel
theorem h155 : SubLB 65431392000 6 := bound v155 sbn
def c156 := cfg 61203521145 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v156 : valid c156 := by decide +kernel
theorem h156 : SubLB 61203521145 6 := bound v156 sbn
def c157 := cfg 49073541165 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v157 : valid c157 := by decide +kernel
theorem h157 : SubLB 49073541165 6 := bound v157 sbn
def c158 := cfg 62159818809 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v158 : valid c158 := by decide +kernel
theorem h158 : SubLB 62159818809 6 := bound v158 sbn
def c159 := cfg 1006882620 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v159 : valid c159 := by decide +kernel
theorem h159 : SubLB 1006882620 6 := bound v159 sbn
def c160 := cfg 3994575 7 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v160 : valid c160 := by decide +kernel
theorem h160 : SubLB 3994575 7 := bound v160 sbn
def c161 := cfg 6125015 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v161 : valid c161 := by decide +kernel
theorem h161 : SubLB 6125015 7 := bound v161 sbn
def c162 := cfg 7722845 7 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v162 : valid c162 := by decide +kernel
theorem h162 : SubLB 7722845 7 := bound v162 sbn
def c163 := cfg 7989150 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v163 : valid c163 := by decide +kernel
theorem h163 : SubLB 7989150 7 := bound v163 sbn
def c164 := cfg 12250030 7 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v164 : valid c164 := by decide +kernel
theorem h164 : SubLB 12250030 7 := bound v164 sbn
def c165 := cfg 14380470 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v165 : valid c165 := by decide +kernel
theorem h165 : SubLB 14380470 7 := bound v165 sbn
def c166 := cfg 15978300 7 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v166 : valid c166 := by decide +kernel
theorem h166 : SubLB 15978300 7 := bound v166 sbn
def c167 := cfg 16110120975 7 0xffffffffffffffff 32 32 [(16106188815,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v167 : valid c167 := by decide +kernel
theorem h167 : SubLB 16110120975 7 := bound v167 (lc h54 sbn)
def c168 := cfg 16110121920 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v168 : valid c168 := by decide +kernel
theorem h168 : SubLB 16110121920 7 := bound v168 sbn
def c169 := cfg 24702186944 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v169 : valid c169 := by decide +kernel
theorem h169 : SubLB 24702186944 7 := bound v169 sbn
def c170 := cfg 31146233885 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v170 : valid c170 := by decide +kernel
theorem h170 : SubLB 31146233885 7 := bound v170 sbn
def c171 := cfg 31146235712 7 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v171 : valid c171 := by decide +kernel
theorem h171 : SubLB 31146235712 7 := bound v171 sbn
def c172 := cfg 32220243840 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v172 : valid c172 := by decide +kernel
theorem h172 : SubLB 32220243840 7 := bound v172 sbn
def c173 := cfg 49404370990 7 0xffffffffffffffff 32 32 [(49392312366,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v173 : valid c173 := by decide +kernel
theorem h173 : SubLB 49404370990 7 := bound v173 (lc h60 sbn)
def c174 := cfg 49404373888 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v174 : valid c174 := by decide +kernel
theorem h174 : SubLB 49404373888 7 := bound v174 sbn
def c175 := cfg 57996438912 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v175 : valid c175 := by decide +kernel
theorem h175 : SubLB 57996438912 7 := bound v175 sbn
def c176 := cfg 64440483900 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v176 : valid c176 := by decide +kernel
theorem h176 : SubLB 64440483900 7 := bound v176 sbn
def c177 := cfg 64440487680 7 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v177 : valid c177 := by decide +kernel
theorem h177 : SubLB 64440487680 7 := bound v177 sbn
def c178 := cfg 10385895 5 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v178 : valid c178 := by decide +kernel
theorem h178 : SubLB 10385895 5 := bound v178 sbn
def c179 := cfg 14114165 5 0xffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v179 : valid c179 := by decide +kernel
theorem h179 : SubLB 14114165 5 := bound v179 sbn
def c180 := cfg 24702092759 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v180 : valid c180 := by decide +kernel
theorem h180 : SubLB 24702092759 6 := bound v180 sbn
def c181 := cfg 57996217782 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v181 : valid c181 := by decide +kernel
theorem h181 : SubLB 57996217782 6 := bound v181 sbn
def c182 := cfg 48330362925 6 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v182 : valid c182 := by decide +kernel
theorem h182 : SubLB 48330362925 6 := bound v182 sbn
def c183 := cfg 61218459705 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v183 : valid c183 := by decide +kernel
theorem h183 : SubLB 61218459705 6 := bound v183 sbn
def c184 := cfg 62292467770 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v184 : valid c184 := by decide +kernel
theorem h184 : SubLB 62292467770 6 := bound v184 sbn
def c185 := cfg 262143 7 0x1fffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v185 : valid c185 := by decide +kernel
theorem h185 : SubLB 262143 7 := bound v185 sbn
def c186 := cfg 1057222719 7 0xffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v186 : valid c186 := by decide +kernel
theorem h186 : SubLB 1057222719 7 := bound v186 sbn
def c187 := cfg 1057226688 7 0xffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v187 : valid c187 := by decide +kernel
theorem h187 : SubLB 1057226688 7 := bound v187 sbn
def c188 := cfg 67645993023 7 0x1fffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v188 : valid c188 := by decide +kernel
theorem h188 : SubLB 67645993023 7 := bound v188 sbn
def c189 := cfg 520222687 8 0x7ffffffffffffffffffffffff 32 32 [(503441310,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v189 : valid c189 := by decide +kernel
theorem h189 : SubLB 520222687 8 := bound v189 (lc h134 sbn)
def c190 := cfg 1040445374 8 0x7ffffffffffffffffffffffff 32 32 [(503441310,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v190 : valid c190 := by decide +kernel
theorem h190 : SubLB 1040445374 8 := bound v190 (lc h134 sbn)
def c191 := cfg 16357848015 8 0xfffffffffffffffffffffffff 53491957672917936100529791839324664034994334171707485081554782240 60178452282396142630745095001327621910956525310160834675224221728 [(16357848000,8),(16106189775,8),(16357847040,7),(16106189760,7),(16106188815,7),(251720640,7),(62415,7),(15032443776,6),(14176800768,6),(13958697792,6),(13958696973,6),(234939264,6),(58254,6),(16357847055,7),(251720655,7),(15267324800,6),(15032443790,6),(14176801600,6),(14176800781,6),(13958697805,6),(11995755200,6),(11811205835,6),(7633662400,6),(7516221895,6),(234939278,6),(11995754496,5),(11811205131,5),(7516221888,5),(218157888,5),(218157069,5),(62400,5),(54093,5),(13958696960,4),(13086277632,4),(12884951808,4),(12884951052,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v191 : valid c191 := by decide +kernel
theorem h191 : SubLB 16357848015 8 := bound v191 (lc h136 (lc h135 (lc h56 (lc h55 (lc h54 (lc h48 (lc h44 (lc h22 (lc h21 (lc h20 (lc h36 (lc h35 (lc h34 (lc h147 (lc h146 (lc h75 (lc h74 (lc h73 (lc h72 (lc h71 (lc h70 (lc h69 (lc h68 (lc h67 (lc h66 (lc h33 (lc h32 (lc h31 (lc h30 (lc h29 (lc h17 (lc h28 (lc h6 (lc h5 (lc h4 (lc h3 sbn))))))))))))))))))))))))))))))))))))
def c192 := cfg 31625172829 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684090060594092064 [(31625170973,8),(31138633565,8),(31625170944,7),(31138633536,7),(31138631709,7),(486658077,7),(120669,7),(30534647808,6),(30064887552,6),(14176800768,6),(13958697792,6),(13958696973,6),(469876764,6),(116508,6),(31625172800,7),(30534649628,7),(27263080025,7),(22900987221,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v192 : valid c192 := by decide +kernel
theorem h192 : SubLB 31625172829 8 := bound v192 (lc h139 (lc h138 (lc h59 (lc h58 (lc h57 (lc h50 (lc h45 (lc h24 (lc h23 (lc h21 (lc h20 (lc h36 (lc h38 (lc h37 (lc h148 (lc h107 (lc h106 (lc h105 sbn))))))))))))))))))
def c193 := cfg 33806217247 8 0xffffffffffffffffffffffff 32 32 [(33806217216,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v193 : valid c193 := by decide +kernel
theorem h193 : SubLB 33806217247 8 := bound v193 (lc h103 sbn)
def c194 := cfg 33806219200 8 0xfffffffffffffffffffffffff 32 32 [(33806217216,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v194 : valid c194 := by decide +kernel
theorem h194 : SubLB 33806219200 8 := bound v194 (lc h103 sbn)
def c195 := cfg 50164067246 8 0xfffffffffffffffffffffffff 164834820905867543762872899340320 175136977567439696510258556311584 [(50164067200,8),(49392315310,8),(50164064256,7),(49392315264,7),(49392312366,7),(771943296,7),(191406,7),(47983017984,6),(47244823296,6),(47244820524,6),(15032443776,6),(234939264,6),(58254,6),(50164064302,7),(771943342,7),(47983020800,6),(47983018028,6),(47244823340,6)]
def a195xW : List W := [word 2944 0x3fffffff00000 0x100401004010040100401004 0x1000040000040040001001000 0,word 0x2e000 0x3ffffc000000000000 0x601806018060180601806018 0 0,word 0xb80000000 0xffc0000000000000000000000 0xe0380e0380e0380e0380e0380 0x1001040000001040000000 0,word 0x82002082 0x3ff00000 0x2a4a92a4a92a4a92a4a92a4a9 0x41040000000041040000000000 0,word 0x104004104 0xffc000000000000 0x5194651946519465194651946 0 0,word 0x208008208 0xffc00ffc0000000ffc00003ff 0x401004010040100401004010 0 0,word 0x820020820 0x3ff003ff003ff00000ffc00 0x8020080200802008020080200 0x1041000000000000000 0]
def a195xS := state a195xW [0x860860821862821820820860820,0x860860820821821820820860820,0x8a18a0820821862860820860820]
def a195x0 := [0x510308101a0,0x610308101a1,0x614308101a1,0x614408101a2,0x18510308101e1].map a195xS
def a195x1 := children c195 7 (a195xS 0x510308101a0)
def a195x2 := children c195 7 (a195xS 0x610308101a1)
def a195x3 := children c195 7 (a195xS 0x614308101a1)
def a195x4 := children c195 7 (a195xS 0x614408101a2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195x4h : A c195 7 a195x4 := start c195 (jx 4 (jx 4 (jx 8 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195x3h : A c195 7 a195x3 := start c195 (jx 11 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195x2h : A c195 7 a195x2 := start c195 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195x1h : A c195 7 a195x1 := start c195 (jx 2 (jx 1 (jx 3 (jx 6 (jx 7 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195x0h : A c195 8 a195x0 := start c195 (jb 1 (jc a195x1h) (jb 1 (jc a195x2h) (jb 1 (jc a195x3h) (jb 1 (jc a195x4h) (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v195 : valid c195  := rootCached a195x0h
theorem h195 : SubLB 50164067246 8 := bound v195 (lc h142 (lc h141 (lc h62 (lc h61 (lc h60 (lc h51 (lc h46 (lc h27 (lc h26 (lc h25 (lc h22 (lc h35 (lc h34 (lc h150 (lc h149 (lc h78 (lc h77 (lc h76 sbn))))))))))))))))))
def c196 := cfg 50466061295 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684085662547580960 [(49392315310,8),(16106189775,8),(49392315264,7),(49392312366,7),(16106189760,7),(16106188815,7),(191406,7),(62415,7),(47244823296,6),(47244820524,6),(15032443776,6),(13958697792,6),(13958696973,6),(58254,6),(50466061248,7),(50466058287,7),(48318569325,7),(46171077355,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v196 : valid c196 := by decide +kernel
theorem h196 : SubLB 50466061295 8 := bound v196 (lc h141 (lc h135 (lc h61 (lc h60 (lc h55 (lc h54 (lc h46 (lc h44 (lc h26 (lc h25 (lc h22 (lc h20 (lc h36 (lc h34 (lc h109 (lc h108 (lc h152 (lc h151 sbn))))))))))))))))))
def c197 := cfg 51254590400 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684085662547580960 [(50164067200,8),(16357848000,8),(50164064256,7),(49392315264,7),(16357847040,7),(16106189760,7),(771943296,7),(251720640,7),(47983017984,6),(47244823296,6),(15032443776,6),(14176800768,6),(13958697792,6),(234939264,6),(51254587392,7),(50466061248,7),(49073544000,7),(46892497600,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v197 : valid c197 := by decide +kernel
theorem h197 : SubLB 51254590400 8 := bound v197 (lc h142 (lc h136 (lc h62 (lc h61 (lc h56 (lc h55 (lc h51 (lc h48 (lc h27 (lc h26 (lc h22 (lc h21 (lc h20 (lc h35 (lc h110 (lc h109 (lc h154 (lc h153 sbn))))))))))))))))))
def c198 := cfg 65431392060 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684090060594092064 [(65431388220,8),(64424759100,8),(65431388160,7),(64424759040,7),(64424755260,7),(1006878780,7),(249660,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(469876764,6),(116508,6),(65431392000,7),(61069299256,7),(56707206452,7),(30534649628,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v198 : valid c198 := by decide +kernel
theorem h198 : SubLB 65431392060 8 := bound v198 (lc h145 (lc h144 (lc h65 (lc h64 (lc h63 (lc h53 (lc h47 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h38 (lc h37 (lc h155 (lc h112 (lc h111 (lc h107 sbn))))))))))))))))))
def c199 := cfg 65498505085 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684085662547580960 [(64424759100,8),(31138633565,8),(64424759040,7),(64424755260,7),(31138633536,7),(31138631709,7),(249660,7),(120669,7),(47244823296,6),(47244820524,6),(30064887552,6),(13958697792,6),(13958696973,6),(116508,6),(65498505024,7),(65498501181,7),(61203521145,7),(48318569325,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v199 : valid c199 := by decide +kernel
theorem h199 : SubLB 65498505085 8 := bound v199 (lc h144 (lc h138 (lc h64 (lc h63 (lc h58 (lc h57 (lc h47 (lc h45 (lc h26 (lc h25 (lc h23 (lc h20 (lc h36 (lc h37 (lc h114 (lc h113 (lc h156 (lc h152 sbn))))))))))))))))))
def c200 := cfg 66521911357 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684085662547580960 [(65431388220,8),(31625170973,8),(65431388160,7),(64424755260,7),(31625170944,7),(31138631709,7),(1006878780,7),(486658077,7),(47983017984,6),(47244820524,6),(30534647808,6),(14176800768,6),(13958696973,6),(469876764,6),(66521911296,7),(65498501181,7),(62159818809,7),(49073541165,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v200 : valid c200 := by decide +kernel
theorem h200 : SubLB 66521911357 8 := bound v200 (lc h145 (lc h139 (lc h65 (lc h63 (lc h59 (lc h57 (lc h53 (lc h50 (lc h27 (lc h25 (lc h24 (lc h21 (lc h36 (lc h38 (lc h115 (lc h113 (lc h158 (lc h157 sbn))))))))))))))))))
def c201 := cfg 67612434494 8 0xffffffffffffffffffffffff 32 32 [(67612434432,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v201 : valid c201 := by decide +kernel
theorem h201 : SubLB 67612434494 8 := bound v201 (lc h104 sbn)
def c202 := cfg 67612438400 8 0xfffffffffffffffffffffffff 32 32 [(67612434432,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v202 : valid c202 := by decide +kernel
theorem h202 : SubLB 67612438400 8 := bound v202 (lc h104 sbn)
def c203 := cfg 922975735 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v203 : valid c203 := by decide +kernel
theorem h203 : SubLB 922975735 7 := bound v203 sbn
def c204 := cfg 1023663997 7 0xfffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v204 : valid c204 := by decide +kernel
theorem h204 : SubLB 1023663997 7 := bound v204 sbn
def c205 := cfg 62159822457 7 0xfffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v205 : valid c205 := by decide +kernel
theorem h205 : SubLB 62159822457 7 := bound v205 sbn
def c206 := cfg 66521915200 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v206 : valid c206 := by decide +kernel
theorem h206 : SubLB 66521915200 7 := bound v206 sbn
def c207 := cfg 66572251070 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v207 : valid c207 := by decide +kernel
theorem h207 : SubLB 66572251070 7 := bound v207 sbn
def c208 := cfg 8255455 8 0xffffffffffffffffffffffff 32 32 [(7989150,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v208 : valid c208 := by decide +kernel
theorem h208 : SubLB 8255455 8 := bound v208 (lc h163 sbn)
def c209 := cfg 14646775 8 0x7ffffffffffffffffffffff 53491957672917936100529791839324664034994334171707485081554782240 58506828605117474944004451230689062357163765444640229632854333472 [(14380470,8),(6125015,8),(14380416,7),(6124992,7),(5858710,7),(5858688,6),(14646720,7),(14421495,7),(14159286,6),(6030807,6),(10119552,5),(5768598,5),(1864128,5),(224640,5),(95680,5),(9963904,4),(5768576,4),(5326080,4),(1835456,4),(1597824,4),(216320,4),(158080,4),(91520,4),(87360,4),(29120,4),(1573248,3),(83200,3),(24960,3),(14643255,6),(14114165,6),(10385895,6),(228855,6),(14377014,5),(13847860,5),(10385856,5),(10226151,5)]
def a209xW : List W := [word 55 16383 0x70e1c3870e1c3870e1c387 0x1000000000041041041041041041041041001000001040041000 0,word 3520 0x3ffffffc000 0x8102040810204081020408 0x1000001000000000000000000000000000000000000000000 0,word 0x37000 0x7ffffc0000000000 0x3060c183060c183060c1830 0x40000000000000040000000001001040000040041040000000000 0,word 0x82082 0xfe00000 0x51a3468d1a3468d1a3468d1 0x40000040001000040001000040000000000000000000000000 0,word 0x104104 0x1fc000fe000000000000 0xa142850a142850a142850a 0 0,word 0x410410 0xfe00000000007f0000000 0x24489122448912244891224 0x41000001000040041000040041000040001001000000000000000 0,word 0xdc0000 0x7ffffff8000000000000000 0x40810204081020408102040 0x40000041001041041000000001040000000000000000000 0]
def a209xS := state a209xW [0x8618a28a18618e38a28a38a28a18a28628a18a1861820861820820,0x8a18a28618618a28e18628618a28a38a18618e18a2860861820820,0x8618a38618628a28a18628618a18a28618618a1861820861820820,0x8628a28618618e38e28a38a28e28e38a28a28a28618218a1861820,0x8618a28618618a28a18628618a18a28618618a1861820861820820]
def a209x0 := [0x510308101a0,0x510318101a1,0x510318201a2,0x510318205a3,0x1440c608101e4].map a209xS
def a209x1 := children c209 7 (a209xS 0x510308101a0)
def a209x2 := children c209 7 (a209xS 0x510318101a1)
def a209x3 := children c209 7 (a209xS 0x510318205a3)
def a209x4 := children c209 7 (a209xS 0x1440c608101e4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209x4h : A c209 7 a209x4 := start c209 (jx 8 (jx 9 (jx 15 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209x3h : A c209 7 a209x3 := start c209 (jx 8 (jx 4 (jx 10 (jx 9 (jx 3 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209x2h : A c209 7 a209x2 := start c209 (jx 3 (jx 8 (jx 17 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209x1h : A c209 7 a209x1 := start c209 (jx 3 (jx 7 (jx 13 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209x0h : A c209 8 a209x0 := start c209 (jb 1 (jc a209x1h) (jb 1 (jc a209x2h) (jx 1 (jb 1 (jc a209x3h) (jb 1 (jc a209x4h) (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v209 : valid c209  := rootCached a209x0h
theorem h209 : SubLB 14646775 8 := bound v209 (lc h165 (lc h161 (lc h84 (lc h81 (lc h80 (lc h43 (lc h123 (lc h122 (lc h97 (lc h96 (lc h42 (lc h41 (lc h40 (lc h19 (lc h18 (lc h16 (lc h15 (lc h14 (lc h13 (lc h12 (lc h11 (lc h10 (lc h9 (lc h8 (lc h7 (lc h2 (lc h1 (lc h0 (lc h121 (lc h179 (lc h178 (lc h120 (lc h95 (lc h94 (lc h93 (lc h92 sbn))))))))))))))))))))))))))))))))))))
def c210 := cfg 16510910 8 0xffffffffffffffffffffffff 32 32 [(15978300,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v210 : valid c210 := by decide +kernel
theorem h210 : SubLB 16510910 8 := bound v210 (lc h166 sbn)
def c211 := cfg 16110121935 8 0x7ffffffffffffffffffffffff 32 32 [(16110121920,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v211 : valid c211 := by decide +kernel
theorem h211 : SubLB 16110121935 8 := bound v211 (lc h168 sbn)
def c212 := cfg 24702186967 8 0x7ffffffffffffffffffffffff 2080 2080 [(24702186944,8),(6125015,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v212 : valid c212 := by decide +kernel
theorem h212 : SubLB 24702186967 8 := bound v212 (lc h169 (lc h161 sbn))
def c213 := cfg 31146235741 8 0xffffffffffffffffffffffff 32 32 [(31146235712,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v213 : valid c213 := by decide +kernel
theorem h213 : SubLB 31146235741 8 := bound v213 (lc h171 sbn)
def c214 := cfg 33294250015 8 0x7ffffffffffffffffffffffff 2080 2080 [(31146233885,8),(16110120975,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v214 : valid c214 := by decide +kernel
theorem h214 : SubLB 33294250015 8 := bound v214 (lc h170 (lc h167 sbn))
def c215 := cfg 33294251968 8 0x7ffffffffffffffffffffffff 32 32 [(32220243840,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v215 : valid c215 := by decide +kernel
theorem h215 : SubLB 33294251968 8 := bound v215 (lc h172 sbn)
def c216 := cfg 49404373934 8 0x7ffffffffffffffffffffffff 32 32 [(49404373888,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v216 : valid c216 := by decide +kernel
theorem h216 : SubLB 49404373934 8 := bound v216 (lc h174 sbn)
def c217 := cfg 57996438966 8 0x7ffffffffffffffffffffffff 2080 2080 [(57996438912,8),(14380470,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v217 : valid c217 := by decide +kernel
theorem h217 : SubLB 57996438966 8 := bound v217 (lc h175 (lc h165 sbn))
def c218 := cfg 64440487740 8 0xffffffffffffffffffffffff 32 32 [(64440487680,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v218 : valid c218 := by decide +kernel
theorem h218 : SubLB 64440487740 8 := bound v218 (lc h177 sbn)
def c219 := cfg 66588500030 8 0x7ffffffffffffffffffffffff 2080 2080 [(64440483900,8),(49404370990,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v219 : valid c219 := by decide +kernel
theorem h219 : SubLB 66588500030 8 := bound v219 (lc h176 (lc h173 sbn))
def c220 := cfg 66588503936 8 0x7ffffffffffffffffffffffff 32 32 [(64440487680,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v220 : valid c220 := by decide +kernel
theorem h220 : SubLB 66588503936 8 := bound v220 (lc h177 sbn)
def c221 := cfg 59070221815 7 0xfffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v221 : valid c221 := by decide +kernel
theorem h221 : SubLB 59070221815 7 := bound v221 sbn
def c222 := cfg 59070447040 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v222 : valid c222 := by decide +kernel
theorem h222 : SubLB 59070447040 7 := bound v222 sbn
def c223 := cfg 50478379055 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v223 : valid c223 := by decide +kernel
theorem h223 : SubLB 50478379055 7 := bound v223 sbn
def c224 := cfg 63366475835 7 0xfffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v224 : valid c224 := by decide +kernel
theorem h224 : SubLB 63366475835 7 := bound v224 sbn
def c225 := cfg 65514491965 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v225 : valid c225 := by decide +kernel
theorem h225 : SubLB 65514491965 7 := bound v225 sbn
def c226 := cfg 1057226751 9 0x7fffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 201919210333011585031220141339534187360916840519712 [(1040445374,9),(520222687,9),(503441310,8),(1006878780,7),(906194304,7),(771943296,7),(486658077,7),(385971648,7),(251720640,7),(249660,7),(191406,7),(120669,7),(62415,7),(469876764,6),(369190272,6),(234939264,6),(116508,6),(58254,6),(1057226688,8),(1057222719,8),(1023663997,8),(922975735,8),(262143,8),(1040445312,7),(1040441406,7),(1023660093,7),(1006882620,7),(922975680,7)]
def a226xW : List W := [word 63 0x7ffffff 0x1c0e070381c0e070381c0e070381c0e07 0x40000040000001000041000000001040041000000 0,word 4032 0xfffffffffff8000000 0x201008040201008040201008040201008 0x41000000040000000040000000001000040000 0,word 0x3f000 0x7ffffff000000000000000000 0x1c0e070381c0e070381c0e070381c0e070 0 0,word 0x2002082 0x1ff000000000 0x245229148a45229148a45229148a452291 0x1040000001000001000040040040001000040000 0,word 0x4004104 0x3fe00000000000000000000 0x42a150a8542a150a8542a150a8542a150a 0 0,word 0x8008208 0x1ff00000000000003fe0000003fe00 0x804020100804020100804020100804020 0x40000000040000000001000000000040001000000 0,word 0x10010410 0x3fe00000000000007fc0000000000000 0x1108844221108844221108844221108844 0x40040001001001000040000000 0,word 0x3f000000 0x7ffffffff8000000000000000000000000 0x6030180c06030180c06030180c06030180 0x1000000041000001041040000000000000 0]
def a226xS := state a226xW [0x8218218618208208a2861861861860820820821820,0x821821860820820861861860820820820820821820,0x8218628608208608618618a0820820821820861820,0x8618218a08208218618a2860820821860861821820]
def a226x0 := [0x18510308101e0,0x1851031c101e1,0x1851031c201e2,0x1851031c205e3,0x61440c70810221].map a226xS
def a226x1 := children c226 8 (a226xS 0x18510308101e0)
def a226x2 := children c226 8 (a226xS 0x1851031c201e2)
def a226x3 := children c226 8 (a226xS 0x1851031c205e3)
def a226x4 := children c226 8 (a226xS 0x61440c70810221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226x4h : A c226 8 a226x4 := start c226 (jx 7 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226x3h : A c226 8 a226x3 := start c226 (jx 8 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226x2h : A c226 8 a226x2 := start c226 (jx 5 (jx 5 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226x1h : A c226 8 a226x1 := start c226 (jx 3 (jx 4 (jx 4 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226x0h : A c226 9 a226x0 := start c226 (jb 1 (jc a226x1h) (jx 1 (jb 1 (jc a226x2h) (jb 1 (jc a226x3h) (jb 1 (jc a226x4h) (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v226 : valid c226  := rootCached a226x0h
theorem h226 : SubLB 1057226751 9 := bound v226 (lc h190 (lc h189 (lc h134 (lc h53 (lc h52 (lc h51 (lc h50 (lc h49 (lc h48 (lc h47 (lc h46 (lc h45 (lc h44 (lc h38 (lc h39 (lc h35 (lc h37 (lc h34 (lc h187 (lc h186 (lc h204 (lc h203 (lc h185 (lc h119 (lc h118 (lc h117 (lc h159 (lc h116 sbn))))))))))))))))))))))))))))
def c227 := cfg 68702957631 9 0x7fffffffffffffffffffffffffffffffffff 2080 2080 [(67612434494,9),(66521911357,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v227 : valid c227 := by decide +kernel
theorem h227 : SubLB 68702957631 9 := bound v227 (lc h201 (lc h200 sbn))
def c228 := cfg 68702961600 9 0x7fffffffffffffffffffffffffffffffffff 2080 2080 [(67612438400,9),(51254590400,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v228 : valid c228 := by decide +kernel
theorem h228 : SubLB 68702961600 9 := bound v228 (lc h202 (lc h197 sbn))
def c229 := cfg 16777215 9 0xffffffffffffffffffffffffffffffff 2080 2080 [(16510910,9),(14646775,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v229 : valid c229 := by decide +kernel
theorem h229 : SubLB 16777215 9 := bound v229 (lc h210 (lc h209 sbn))
def c230 := cfg 67662508095 9 0xffffffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 201919210338542523805084988396587373610909143799840 [(66588500030,9),(33294250015,9),(64440483900,8),(49404370990,8),(31146233885,8),(16110120975,8),(64424755260,7),(49392312366,7),(47256354860,7),(31138631709,7),(16106188815,7),(13962104845,7),(47244820524,6),(13958696973,6),(67645993023,8),(65514491965,8),(63366475835,8),(50478379055,8),(66588499968,7),(66572247102,7),(65498501181,7),(63366475776,7),(62292467770,7),(61218459705,7),(50466058287,7),(48330362925,7),(33294249984,7),(33286123551,7)]
def a230xW : List W := [word 63 0xfffffffff 0x7007007007007007007007007007007007 0x1000000040001000000000000000000000000000 0,word 0x3f000 0xfffffffff000000000 0x38038038038038038038038038038038038 0 0,word 0xfc0000 0xfffffffffffffff000000000000000000 0x40040040040040040040040040040040040 0x40001000001040000001041001040041000000000 0,word 0x80082002 0 0x149149149149149149149149149149149149 0x40040001000000040041040041001001001000 0,word 0x100104004 0xfff000000fff000000000000 0x202202202202202202202202202202202202 0x41040000001000000000000000000000000 0,word 0x200208008 0xfff000000fff000000000000000000fff000 0x10010010010010010010010010010010010 0 0,word 0x400410010 0xfff000000000000000000000000000 0x424424424424424424424424424424424424 0x41000000000040000041041001040040040000 0,word 0xfc0000000 0xfff000000000000000000000000000000000 0xf80f80f80f80f80f80f80f80f80f80f80f80 0 0,word 0x10013f004 0xfff000fffffffff000000000 0x23a23a23a23a23a23a23a23a23a23a23a23a 0 0]
def a230xS := state a230xW [0x861820821820861820820820820820820820820820,0x8a18218218218a1820821861821860861820820820,0x862820821860862820820820820820820820820820]
def a230x0 := [0x18510308101e0,0x1851031c101e1,0x1851031c201e0,0x1851031c205e2,0x61440c70810220].map a230xS
def a230x1 := children c230 8 (a230xS 0x18510308101e0)
def a230x2 := children c230 8 (a230xS 0x1851031c101e1)
def a230x3 := children c230 8 (a230xS 0x1851031c201e0)
def a230x4 := children c230 8 (a230xS 0x1851031c205e2)
def a230x5 := children c230 8 (a230xS 0x61440c70810220)
def a230x6 := children c230 7 (a230xS 0x61431c02181)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x6h : A c230 7 a230x6 := start c230 (jx 6 (jx 7 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x5h : A c230 8 a230x5 := start c230 (jx 5 (jx 10 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x4h : A c230 8 a230x4 := start c230 (jx 3 (jx 2 (jx 2 (jx 1 (jx 6 (jx 8 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x3h : A c230 8 a230x3 := start c230 (jx 7 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x2h : A c230 8 a230x2 := start c230 (jx 3 (jx 3 (jb 1 (jc a230x6h) (jx 3 (jx 3 (jx 5 (jx 5 (jx 1 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x1h : A c230 8 a230x1 := start c230 (jx 6 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230x0h : A c230 9 a230x0 := start c230 (jb 1 (jc a230x1h) (jb 1 (jc a230x2h) (jb 1 (jc a230x3h) (jb 1 (jc a230x4h) (jb 1 (jc a230x5h) (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v230 : valid c230  := rootCached a230x0h
theorem h230 : SubLB 67662508095 9 := bound v230 (lc h219 (lc h214 (lc h176 (lc h173 (lc h170 (lc h167 (lc h63 (lc h60 (lc h90 (lc h57 (lc h54 (lc h85 (lc h25 (lc h36 (lc h188 (lc h225 (lc h224 (lc h223 (lc h133 (lc h132 (lc h113 (lc h131 (lc h184 (lc h183 (lc h108 (lc h182 (lc h130 (lc h129 sbn))))))))))))))))))))))))))))
def c231 := cfg 66521915261 9 0x3fffffffffffffffffffffffffffffffffffff 53491957672917936100529791839324664034994334171707485081554782240 56835205025918498117502132821145306109093557907575388540210645024 [(66521911357,9),(65498505085,9),(65431392060,9),(31625172829,9),(65431388220,8),(64424759100,8),(31625170973,8),(31138633565,8),(65431388160,7),(64424759040,7),(64424755260,7),(31625170944,7),(31138633536,7),(31138631709,7),(1006878780,7),(486658077,7),(249660,7),(120669,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(14176800768,6),(13958697792,6),(13958696973,6),(469876764,6),(116508,6),(66521915200,8),(62159822457,8),(1023663997,8),(66521911296,7),(65498505024,7),(65498501181,7),(65431392000,7),(62159818809,7)]
def a231xW : List W := [word 61 0x3fffffff 0x300c0300c0300c0300c0300c0300c0300c03 0x1001040001000001041040041000000001040041000000000000 0,word 0x3d000 0xfffffffc00000000000000000 0x1806018060180601806018060180601806018 0 0,word 0xf40000000 0x3ff00000000000000000000000000000000000 0x3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0 0x1000041000000000000041041000000000000000000000 0,word 0x104004104 0x3ff00000000000000000000 0xa5294a5294a5294a5294a5294a5294a5294a5 0x40000000040000000000000000000000000000000000000000000 0,word 0x208008208 0x3ff00000ffc000000000000003ff00000ffc00 0x802008020080200802008020080200802008 0 0,word 0x410010410 0x3ff000000000000000ffc000000000000 0x11244912449124491244912449124491244912 0x41040001041000000000000000000000000000 0,word 0x3d03d 0xfffffffc0000000003fffffff 0x1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b 0 0,word 0x20800823d 0x3ff00000ffc000000000000003ff003fffffff 0xb02c0b02c0b02c0b02c0b02c0b02c0b02c0b 0 0,word 0x10403d104 0xfffffffc00000000000000000 0xbd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd 0 0,word 32768 0 0x802008020080200802008020080200802008 0 0,word 0x20803d208 0x3ff00000ffc00fffffffc00003ff00000ffc00 0x1806018060180601806018060180601806018 0 0,word 0xf44004104 0x3ff0000000000003ff00000000000000000000 0x3e5f97e5f97e5f97e5f97e5f97e5f97e5f97e5 0 0]
def a231xS := state a231xW [0x8618a18608208a28a18628a28618618618a1862861861861820820]
def a231x0 := [0x510308101a0].map a231xS
def a231x1 := children c231 8 (a231xS 0x510308101a0)
def a231x2 := children c231 7 (a231xS 0x51030811980)
def a231x3 := children c231 7 (a231xS 0x1430811d40)
def a231x4 := children c231 7 (a231xS 0x50c20441d80)
def a231x5 := children c231 7 (a231xS 0x51020012180)
def a231x6 := children c231 7 (a231xS 0x14308010125c0)
def a231x7 := children c231 7 (a231xS 0x14308010129c0)
def a231x8 := children c231 7 (a231xS 0x1440402d40)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x8h : A c231 7 a231x8 := start c231 (jx 6 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x7h : A c231 7 a231x7 := start c231 (jx 13 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x6h : A c231 7 a231x6 := start c231 (jx 8 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x5h : A c231 7 a231x5 := start c231 (jx 8 (jx 3 (jx 2 (jx 9 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x4h : A c231 7 a231x4 := start c231 (jx 10 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x3h : A c231 7 a231x3 := start c231 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x2h : A c231 7 a231x2 := start c231 (jx 6 (jx 7 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x1h : A c231 8 a231x1 := start c231 (jb 1 (jc a231x2h) (jb 1 (jc a231x3h) (jb 1 (jc a231x4h) (jx 1 (jb 1 (jc a231x5h) (jb 1 (jc a231x6h) (jb 1 (jc a231x7h) (jx 1 (jb 1 (jc a231x8h) (jx 2 (jx 2 (jx 5 (jx 2 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231x0h : A c231 9 a231x0 := start c231 (jb 1 (jc a231x1h) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v231 : valid c231  := rootCached a231x0h
theorem h231 : SubLB 66521915261 9 := bound v231 (lc h200 (lc h199 (lc h198 (lc h192 (lc h145 (lc h144 (lc h139 (lc h138 (lc h65 (lc h64 (lc h63 (lc h59 (lc h58 (lc h57 (lc h53 (lc h50 (lc h47 (lc h45 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h21 (lc h20 (lc h36 (lc h38 (lc h37 (lc h206 (lc h205 (lc h204 (lc h115 (lc h114 (lc h113 (lc h155 (lc h158 sbn))))))))))))))))))))))))))))))))))))
def c232 := cfg 33806219231 10 0xfffffffffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 213796810592712001518008512325004993358683403851873 [(33806219200,9),(33806217247,9),(31625172829,9),(16357848015,9),(520222687,9),(33806217216,8),(32715696000,8),(31625170973,8),(31138633565,8),(25082033600,8),(16357848000,8),(16106189775,8),(503441310,8),(31625170944,7),(31138633536,7),(31138631709,7),(16357847040,7),(16106189760,7),(16106188815,7),(486658077,7),(385971648,7),(251720640,7),(120669,7),(62415,7),(30534647808,6),(30064887552,6),(15032443776,6),(14176800768,6)]
def a232xW : List W := [word 31 0x3ffffff 0x3801c00e007003801c00e007003801c00e007 0x41041000041000041001040001040001040000001 0,word 1984 0x3ffffffffffffc000000 0x4002001000800400200100080040020010008 0x40001000000041001040040000000040040000040 0,word 0x1f000 0xffffffc0000000000000000000 0x3801c00e007003801c00e007003801c00e0070 0 0,word 0x1f000000 0x7fffffffff00000000000000000000000000 0xc006003001800c006003001800c00600300180 0x1040041000001040041000040001000000000000 0,word 0x41001041 0x1fff0007ffc0000000007ffc001fff 0x100080040020010008004002001000800400200 0x1041000000000000000001000000001000000000 0,word 0x82002082 0xfff8000000000 0x248924492249124892449224912489244922491 0x40041001000040000041040000001040000001000 0,word 0x104004104 0xfff80000000000000000000000 0x485242921490a485242921490a485242921490a 0 0,word 0x208008208 0xfff8003ffe0000000000001fff0000003ffe000 0x10008004002001000800400200100080040020 0x1000000000000000040000000000000 0,word 0x8201f082 0xffffffc000000fff8000000000 0x27893c49e24f127893c49e24f127893c49e24f1 0 0,word 0x7c0000000 0xfff800000000000000000000000000000000000 0xf007803c01e00f007803c01e00f007803c01e00 0x41041040000000001000000000001000000 0,word 0x410010410 0x7ffc0000000000003ffe0000000000000000 0x822411208904482241120890448224112089044 0x41000040040001041000000041000000000040000 0,word 0x410017c1 0x1fff0007fffffffffffffffc001fff 0x104082041020810408204102081040820410208 0x1000000000000000000000000000000000000 0,word 0x5f001041 0x7fffffffff0007ffc0000000007ffc001fff 0x1c00e007003801c00e007003801c00e00700380 0x1040000000000000000000000000000000000000 0,word 0x8200209f 0xfff8003ffffff 0x24b925c92e49724b925c92e49724b925c92e497 0x40041000000000000001040000000000000000000 0,word 0x11f004104 0x7ffffffffffff80000000000000000000000 0x4c5262931498a4c5262931498a4c5262931498a 0 0,word 0x2080087c8 0xfff8003ffe0000000003fffffffffffffffe000 0x1400a005002801400a005002801400a0050028 0 0,word 0x10401f104 0xffffffc0000000000000000000 0x4bd25e92f497a4bd25e92f497a4bd25e92f497a 0 0,word 0x145005145 0x1fffffffffc0000000007ffc001fff 0x5852c29614b0a5852c29614b0a5852c29614b0a 0 0]
def a232xS := state a232xW [0x8618208a18a1861861820821861820820821860820,0x8628608a18608228a18618208a1821820820860820,0x8618618208628208618218608218a0821860820821,0x820820820821820820820820820860820820820820,0x820820861861860820820821820820820821820820,0x821860861820821860861820860821820820820820,0x820820820820820820820820820820820820820820,0x860821820820861821860860820820860860820860,0x861861820861820861821860821860821860820821,0x8608618628618a0820861861820821860821821820,0x8618a18628208618608a2860860822860820821820,0x861820860860821861820820861820820820860820,0x860861821820860820861860820821860820821820,0x8a08628218208a18218a18a08208218a0860821860,0x8a18a28218618608618628a0821861861860821821,0x821861861861860820820822820820821821820820,0x8228a1861820821860861821860821821820820820,0x821861820820820820820821820820821820820820,0x861862820820861821860861820820861860820860,0x8628a2820861820861821861821860822860820821,0x8a1821860860862862860860861820860860860860,0x8a28618608a18218a2821860862860821860860821,0x820820861862860820820821820860820821820820,0x821860861821821860861820860861820820820820,0x860821820821861821860860820860860860820860]
def a232x0 := [0x71851030810220,0x71851090810221,0x71851090c1022b,0x71851090c20234,0x71851090c20635,0x1c6144243081026b,0xa1851030810236,0xa1851090810237,0xa1851090c10223,0xa1851090c20238,0xa1851090c20622,0x2861442430810263,0xa1c51030810224,0xa1c51090810225,0xa1c51090c10226,0xa1c51090c20227,0xa1c51090c20628,0x2871442430810266,0xa1c61030810229,0xa1c6109081022a,0xa1c61090c1022c,0xa1c61090c2022d,0xa1c61090c2062e,0x287184243081026c,0xa1c6143081022f,0xa1c61490810230,0xa1c61490c10231,0xa1c61490c20232,0xa1c61490c20633,0x2871852430810271,0x2871851030810264,0x2871851090810265,0x2871851090c10266,0x2871851090c20267,0x2871851090c20668,0xa1c614424308102a6].map a232xS
def a232x1 := children c232 9 (a232xS 0x71851030810220)
def a232x2 := children c232 9 (a232xS 0x71851090810221)
def a232x3 := children c232 9 (a232xS 0x71851090c20234)
def a232x4 := children c232 9 (a232xS 0x71851090c20635)
def a232x5 := children c232 9 (a232xS 0x1c6144243081026b)
def a232x6 := children c232 9 (a232xS 0xa1851030810236)
def a232x7 := children c232 9 (a232xS 0xa1851090810237)
def a232x8 := children c232 9 (a232xS 0xa1851090c20238)
def a232x9 := children c232 9 (a232xS 0xa1851090c20622)
def a232x10 := children c232 9 (a232xS 0xa1c51090c20628)
def a232x11 := children c232 9 (a232xS 0xa1c61030810229)
def a232x12 := children c232 9 (a232xS 0xa1c6109081022a)
def a232x13 := children c232 9 (a232xS 0xa1c61090c2022d)
def a232x14 := children c232 9 (a232xS 0xa1c61090c2062e)
def a232x15 := children c232 9 (a232xS 0x287184243081026c)
def a232x16 := children c232 9 (a232xS 0xa1c6143081022f)
def a232x17 := children c232 9 (a232xS 0xa1c61490810230)
def a232x18 := children c232 9 (a232xS 0xa1c61490c20232)
def a232x19 := children c232 9 (a232xS 0xa1c61490c20633)
def a232x20 := children c232 9 (a232xS 0x2871852430810271)
def a232x21 := children c232 9 (a232xS 0x2871851030810264)
def a232x22 := children c232 9 (a232xS 0x2871851090810265)
def a232x23 := children c232 9 (a232xS 0x2871851090c20267)
def a232x24 := children c232 9 (a232xS 0x2871851090c20668)
def a232x25 := children c232 9 (a232xS 0xa1c614424308102a6)
def a232x26 := children c232 8 (a232xS 0x1c610304021c0)
def a232x27 := children c232 8 (a232xS 0x1c610908135c1)
def a232x28 := children c232 8 (a232xS 0x1c61490802dc1)
def a232x29 := children c232 8 (a232xS 0x1c610904021c1)
def a232x30 := children c232 8 (a232xS 0x71842410022201)
def a232x31 := children c232 8 (a232xS 0x1c61490c22dd5)
def a232x32 := children c232 8 (a232xS 0x1c61090c121d5)
def a232x33 := children c232 8 (a232xS 0x71842430422215)
def a232x34 := children c232 8 (a232xS 0x1c614908131d5)
def a232x35 := children c232 8 (a232xS 0x71490c20464615)
def a232x36 := children c232 8 (a232xS 0x2861490c22dc2)
def a232x37 := children c232 8 (a232xS 0x28614908131c2)
def a232x38 := children c232 8 (a232xS 0x2871890802dca)
def a232x39 := children c232 8 (a232xS 0x2871890c22dce)
def a232x40 := children c232 8 (a232xS 0x28710908139ce)
def a232x41 := children c232 8 (a232xS 0x2861490c23dd3)
def a232x42 := children c232 8 (a232xS 0xa1c52430424213)
def a232x43 := children c232 7 (a232xS 0x71890cb2195)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x43h : A c232 7 a232x43 := start c232 (jx 16 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x42h : A c232 8 a232x42 := start c232 (jx 8 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x41h : A c232 8 a232x41 := start c232 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x40h : A c232 8 a232x40 := start c232 (jx 8 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x39h : A c232 8 a232x39 := start c232 (jx 7 (jx 5 (jx 12 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x38h : A c232 8 a232x38 := start c232 (jx 10 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x37h : A c232 8 a232x37 := start c232 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x36h : A c232 8 a232x36 := start c232 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x35h : A c232 8 a232x35 := start c232 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x34h : A c232 8 a232x34 := start c232 (jx 5 (jx 4 (jx 5 (jx 10 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x33h : A c232 8 a232x33 := start c232 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x32h : A c232 8 a232x32 := start c232 (jx 7 (jx 7 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x31h : A c232 8 a232x31 := start c232 (jx 7 (jb 1 (jc a232x43h) (jx 3 (jx 6 (jx 8 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x30h : A c232 8 a232x30 := start c232 (jx 10 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x29h : A c232 8 a232x29 := start c232 (jx 8 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x28h : A c232 8 a232x28 := start c232 (jx 4 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x27h : A c232 8 a232x27 := start c232 (jx 6 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x26h : A c232 8 a232x26 := start c232 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x25h : A c232 9 a232x25 := start c232 (jx 8 (jx 6 (jx 1 (jx 2 (jx 6 (jx 10 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x24h : A c232 9 a232x24 := start c232 (jx 5 (jx 9 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x23h : A c232 9 a232x23 := start c232 (jx 16 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x22h : A c232 9 a232x22 := start c232 (jx 10 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x21h : A c232 9 a232x21 := start c232 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x20h : A c232 9 a232x20 := start c232 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x19h : A c232 9 a232x19 := start c232 (jx 2 (jb 1 (jc a232x41h) (jx 3 (jb 1 (jc a232x42h) (jx 2 (jx 3 (jx 5 (jx 8 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x18h : A c232 9 a232x18 := start c232 (jx 3 (jx 4 (jx 2 (jx 6 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x17h : A c232 9 a232x17 := start c232 (jx 2 (jx 3 (jx 1 (jx 4 (jx 4 (jx 3 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x16h : A c232 9 a232x16 := start c232 (jx 5 (jx 4 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x15h : A c232 9 a232x15 := start c232 (jx 3 (jx 3 (jx 7 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x14h : A c232 9 a232x14 := start c232 (jx 1 (jb 1 (jc a232x39h) (jx 1 (jx 1 (jx 3 (jx 2 (jx 3 (jb 1 (jc a232x40h) (jx 1 (jx 1 (jx 4 (jx 1 (jx 8 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x13h : A c232 9 a232x13 := start c232 (jx 3 (jx 6 (jx 3 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x12h : A c232 9 a232x12 := start c232 (jx 1 (jx 1 (jx 2 (jb 1 (jc a232x38h) (jx 1 (jx 3 (jx 2 (jx 3 (jx 6 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x11h : A c232 9 a232x11 := start c232 (jx 2 (jx 3 (jx 1 (jx 2 (jx 4 (jx 2 (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x10h : A c232 9 a232x10 := start c232 (jx 4 (jx 3 (jx 9 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x9h : A c232 9 a232x9 := start c232 (jx 1 (jb 1 (jc a232x36h) (jx 5 (jx 2 (jb 1 (jc a232x37h) (jx 7 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x8h : A c232 9 a232x8 := start c232 (jx 2 (jx 5 (jx 4 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x7h : A c232 9 a232x7 := start c232 (jx 2 (jx 2 (jx 2 (jx 6 (jx 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x6h : A c232 9 a232x6 := start c232 (jx 5 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x5h : A c232 9 a232x5 := start c232 (jx 7 (jx 10 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x4h : A c232 9 a232x4 := start c232 (jx 1 (jb 1 (jc a232x31h) (jx 1 (jx 1 (jx 1 (jx 2 (jb 1 (jc a232x32h) (jb 1 (jc a232x33h) (jx 1 (jx 1 (jx 1 (jb 1 (jc a232x34h) (jx 1 (jx 3 (jx 3 (jb 1 (jc a232x35h) (jx 8 (by decide +kernel))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x3h : A c232 9 a232x3 := start c232 (jx 3 (jx 5 (jx 3 (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x2h : A c232 9 a232x2 := start c232 (jx 1 (jb 1 (jc a232x27h) (jx 1 (jx 2 (jb 1 (jc a232x28h) (jx 2 (jx 1 (jb 1 (jc a232x29h) (jb 1 (jc a232x30h) (jx 1 (jx 3 (jx 2 (jx 5 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x1h : A c232 9 a232x1 := start c232 (jx 1 (jx 2 (jx 3 (jx 2 (jb 1 (jc a232x26h) (jx 3 (jx 6 (jx 1 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232x0h : A c232 10 a232x0 := start c232 (jb 1 (jc a232x1h) (jb 1 (jc a232x2h) (jx 1 (jb 1 (jc a232x3h) (jb 1 (jc a232x4h) (jb 1 (jc a232x5h) (jb 1 (jc a232x6h) (jb 1 (jc a232x7h) (jx 1 (jb 1 (jc a232x8h) (jb 1 (jc a232x9h) (jx 1 (jx 1 (jx 2 (jx 1 (jb 1 (jc a232x10h) (jx 1 (jb 1 (jc a232x11h) (jb 1 (jc a232x12h) (jx 1 (jb 1 (jc a232x13h) (jb 1 (jc a232x14h) (jb 1 (jc a232x15h) (jb 1 (jc a232x16h) (jb 1 (jc a232x17h) (jx 1 (jb 1 (jc a232x18h) (jb 1 (jc a232x19h) (jb 1 (jc a232x20h) (jb 1 (jc a232x21h) (jb 1 (jc a232x22h) (jx 1 (jb 1 (jc a232x23h) (jb 1 (jc a232x24h) (jb 1 (jc a232x25h) (by decide +kernel))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v232 : valid c232  := rootCached a232x0h
theorem h232 : SubLB 33806219231 10 := bound v232 (lc h194 (lc h193 (lc h192 (lc h191 (lc h189 (lc h103 (lc h140 (lc h139 (lc h138 (lc h137 (lc h136 (lc h135 (lc h134 (lc h59 (lc h58 (lc h57 (lc h56 (lc h55 (lc h54 (lc h50 (lc h49 (lc h48 (lc h45 (lc h44 (lc h24 (lc h23 (lc h22 (lc h21 sbn))))))))))))))))))))))))))))
def c233 := cfg 67612438462 10 0xfffffffffffffffffffffffffffffffffffffff 53491957672917936100529791839324664034994334171707485081554782240 56887443267390266028785723474043029670305664720638244291323762785 [(67612438400,9),(67612434494,9),(65431392060,9),(50164067246,9),(1040445374,9),(67612434432,8),(65431388220,8),(64424759100,8),(58888252800,8),(50164067200,8),(49392315310,8),(32715696000,8),(503441310,8),(65431388160,7),(64424759040,7),(64424755260,7),(50164064256,7),(49392315264,7),(49392312366,7),(1006878780,7),(906194304,7),(771943296,7),(249660,7),(191406,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(15032443776,6),(469876764,6),(369190272,6),(234939264,6),(116508,6),(58254,6),(66572251070,8)]
def a233xW : List W := [word 62 0x3ffffff 0x3801c00e007003801c00e007003801c00e007 0x1040041040041000041000041001040040041000040000001 0,word 3968 0x3ffffffffffffc000000 0x4002001000800400200100080040020010008 0x1000041001000000041001040040000000001040000040 0,word 0x3e000 0xffffffc0000000000000000000 0x3801c00e007003801c00e007003801c00e0070 0 0,word 0x3e000000 0x7fffffffff00000000000000000000000000 0xc006003001800c006003001800c00600300180 0x41040000041001040041000001040041000001000040000000000 0,word 0x82002082 0x7ffc000000 0x1488a445222911488a445222911488a44522291 0x40001001041041001000040000041040000000041000001000 0,word 0x104004104 0x7ffc0000000000000000000 0x2851428a1450a2851428a1450a2851428a1450a 0 0,word 0x208008208 0xfff8000001fff0000000000000fff8000001fff 0x10008004002001000800400200100080040020 0x40000000000000001000000000000000001000000000000 0,word 0x410010410 0x3ffe0000000000001fff0000000000000 0x422211108884442221110888444222111088844 0x1001000040001041040040001041000000001040000000040000 0,word 0xf80000000 0xfff800000000000000000000000000000000000 0xf007803c01e00f007803c01e00f007803c01e00 0x1041041000000000041041040000000001000000000001000000 0,word 0x820020820 0x7ffc000000fff8003ffe0000000003ffe000 0x800400200100080040020010008004002001000 0x1041041041040000000000000000000001040000000000000000 0,word 0x208008f88 0xfff8000001fff0000003ffffffffffffc001fff 0x1400a005002801400a005002801400a0050028 0 0,word 0x8203e082 0xffffffc0000000007ffc000000 0x1788bc45e22f11788bc45e22f11788bc45e22f1 0 0,word 0x13e004104 0x7fffffffff0007ffc0000000000000000000 0x2c51628b1458a2c51628b1458a2c51628b1458a 0 0,word 0x820020fa0 0x7ffc000000fff8003fffffffffffffffe000 0x804402201100880440220110088044022011008 0x1000040000000000000000000000000000000000000000 0,word 16384 0x7ffc0000000000000000000 0 0 0,word 0x10403e104 0xffffffc0000000000000000000 0x2bd15e8af457a2bd15e8af457a2bd15e8af457a 0 0,word 0x820020be 0x7fffffffff 0x14b8a5c52e29714b8a5c52e29714b8a5c52e297 0x1040041000000000000001040000000000000000000 0]
def a233xS := state a233xW [0x8628a28a2861860820861861860820820822860820820821820820,0x8a28a18618a2861860861820821860861821861820860820820820,0x8618228608a18618a28608a18218a28218608618a1820860860821,0x861821820860821861860860821861820820821860820820860820,0x8618618a1820820820861862860820820821820821820821820820,0x8a1860860861821860861821821860861820821821860820820820,0x860820860820820820820821820820820820820821820820820820,0x860820861820861821820821861821860860820821821860820860,0x8608218a0861860861820862820861821860860862820860820821,0x861861861820820820861861860820820821820820820821820820,0x8a1860820861821860861820821860861820821820860820820820,0x861861861861860820820820820820820821860820820820820820,0x860820820820820820820820820820820820820820820820820820,0x860820821820861821820820861821860860820820821860820860,0x860821860861860861820861820861821860860861820860820821,0x8618a18628218618618628618a0820861861820820861821821820,0x8a18a08218628628a18628208618608a28608218208a1820821820,0x860860821821861861821820860820861860820820861820821820,0x8608608228218a28628218208a18218a18a0820820862860821860,0x8608618618628a18a28218618608618628a0860861861860821821,0x8618618628618a1821820820861821860861860820821860820860,0x8618628a18a28a08618208618208618218618a0861820860820821,0x8628628618608218618a18a1861861820821821860820821860820,0x8a28618208a18228a18a18608228a1861820822860860820860820,0x861821821860862862860860862862860860821860821860860860]
def a233x0 := [0x71851030810220,0x71851080810221,0x71851080c1022b,0x71851080c20234,0x71851080c20635,0x1c6144203081026b,0x91851030810236,0x91851080810237,0x91851080c10223,0x91851080c20238,0x91851080c20622,0x2461442030810263,0x91c51030810224,0x91c51080810225,0x91c51080c10226,0x91c51080c20227,0x91c51080c20628,0x2471442030810266,0x91c61030810229,0x91c6108081022a,0x91c61080c1022c,0x91c61080c2022d,0x91c61080c2062e,0x247184203081026c,0x91c6143081022f,0x91c61480810230,0x91c61480c10231,0x91c61480c20232,0x91c61480c20633,0x2471852030810271,0x2471851030810269,0x247185108081026a,0x2471851080c1026c,0x2471851080c2026d,0x2471851080c2066e,0x91c614420308102ac].map a233xS
def a233x1 := children c233 9 (a233xS 0x71851030810220)
def a233x2 := children c233 9 (a233xS 0x71851080810221)
def a233x3 := children c233 9 (a233xS 0x71851080c20234)
def a233x4 := children c233 9 (a233xS 0x71851080c20635)
def a233x5 := children c233 9 (a233xS 0x1c6144203081026b)
def a233x6 := children c233 9 (a233xS 0x91851030810236)
def a233x7 := children c233 9 (a233xS 0x91851080810237)
def a233x8 := children c233 9 (a233xS 0x91851080c20238)
def a233x9 := children c233 9 (a233xS 0x91851080c20622)
def a233x10 := children c233 9 (a233xS 0x2461442030810263)
def a233x11 := children c233 9 (a233xS 0x91c51030810224)
def a233x12 := children c233 9 (a233xS 0x91c51080810225)
def a233x13 := children c233 9 (a233xS 0x91c51080c20227)
def a233x14 := children c233 9 (a233xS 0x91c51080c20628)
def a233x15 := children c233 9 (a233xS 0x91c61080c2062e)
def a233x16 := children c233 9 (a233xS 0x91c6143081022f)
def a233x17 := children c233 9 (a233xS 0x91c61480810230)
def a233x18 := children c233 9 (a233xS 0x91c61480c20232)
def a233x19 := children c233 9 (a233xS 0x91c61480c20633)
def a233x20 := children c233 9 (a233xS 0x2471852030810271)
def a233x21 := children c233 9 (a233xS 0x2471851030810269)
def a233x22 := children c233 9 (a233xS 0x247185108081026a)
def a233x23 := children c233 9 (a233xS 0x2471851080c2026d)
def a233x24 := children c233 9 (a233xS 0x2471851080c2066e)
def a233x25 := children c233 9 (a233xS 0x91c614420308102ac)
def a233x26 := children c233 8 (a233xS 0x1c51080c229d5)
def a233x27 := children c233 8 (a233xS 0x71842030423e15)
def a233x28 := children c233 8 (a233xS 0x2461430402dd6)
def a233x29 := children c233 8 (a233xS 0x24614808141d7)
def a233x30 := children c233 8 (a233xS 0x2461480402dd7)
def a233x31 := children c233 8 (a233xS 0x91852010022e17)
def a233x32 := children c233 8 (a233xS 0x2451080c229c2)
def a233x33 := children c233 8 (a233xS 0x2461480c12dc2)
def a233x34 := children c233 8 (a233xS 0x91852030422e02)
def a233x35 := children c233 8 (a233xS 0x24714308029cf)
def a233x36 := children c233 8 (a233xS 0x2471480c229d3)
def a233x37 := children c233 8 (a233xS 0x1c61480c235d3)
def a233x38 := children c233 8 (a233xS 0x24718808131d3)
def a233x39 := children c233 8 (a233xS 0x91c61080c10023a8c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x39h : A c233 8 a233x39 := start c233 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x38h : A c233 8 a233x38 := start c233 (jx 11 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x37h : A c233 8 a233x37 := start c233 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x36h : A c233 8 a233x36 := start c233 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x35h : A c233 8 a233x35 := start c233 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x34h : A c233 8 a233x34 := start c233 (jx 6 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x33h : A c233 8 a233x33 := start c233 (jx 5 (jx 4 (jx 8 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x32h : A c233 8 a233x32 := start c233 (jx 10 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x31h : A c233 8 a233x31 := start c233 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x30h : A c233 8 a233x30 := start c233 (jx 7 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x29h : A c233 8 a233x29 := start c233 (jx 4 (jx 7 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x28h : A c233 8 a233x28 := start c233 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x27h : A c233 8 a233x27 := start c233 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x26h : A c233 8 a233x26 := start c233 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x25h : A c233 9 a233x25 := start c233 (jx 7 (jx 5 (jx 2 (jb 1 (jc a233x39h) (jx 4 (jx 14 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x24h : A c233 9 a233x24 := start c233 (jx 8 (jx 9 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x23h : A c233 9 a233x23 := start c233 (jx 16 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x22h : A c233 9 a233x22 := start c233 (jx 9 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x21h : A c233 9 a233x21 := start c233 (jx 6 (jx 8 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x20h : A c233 9 a233x20 := start c233 (jx 3 (jx 5 (jx 3 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x19h : A c233 9 a233x19 := start c233 (jx 1 (jx 1 (jb 1 (jc a233x36h) (jx 1 (jb 1 (jc a233x37h) (jx 3 (jx 1 (jx 1 (jx 1 (jx 1 (jb 1 (jc a233x38h) (jx 1 (jx 1 (jx 5 (jx 7 (jx 1 (by decide +kernel)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x18h : A c233 9 a233x18 := start c233 (jx 5 (jx 4 (jx 4 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x17h : A c233 9 a233x17 := start c233 (jx 1 (jx 1 (jx 2 (jx 1 (jx 2 (jx 2 (jx 2 (jx 2 (jx 6 (jx 1 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x16h : A c233 9 a233x16 := start c233 (jx 2 (jx 3 (jx 1 (jb 1 (jc a233x35h) (jx 2 (jx 3 (jx 2 (jx 5 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x15h : A c233 9 a233x15 := start c233 (jx 4 (jx 5 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x14h : A c233 9 a233x14 := start c233 (jx 5 (jx 2 (jx 3 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x13h : A c233 9 a233x13 := start c233 (jx 3 (jx 5 (jx 5 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x12h : A c233 9 a233x12 := start c233 (jx 3 (jx 5 (jx 1 (jx 5 (jx 3 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x11h : A c233 9 a233x11 := start c233 (jx 5 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x10h : A c233 9 a233x10 := start c233 (jx 8 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x9h : A c233 9 a233x9 := start c233 (jx 1 (jx 1 (jb 1 (jc a233x32h) (jx 1 (jx 2 (jx 1 (jb 1 (jc a233x33h) (jb 1 (jc a233x34h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 1 (jx 2 (jx 4 (jx 1 (jx 3 (jx 5 (by decide +kernel)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x8h : A c233 9 a233x8 := start c233 (jx 3 (jx 5 (jx 3 (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x7h : A c233 9 a233x7 := start c233 (jx 1 (jb 1 (jc a233x29h) (jx 1 (jx 2 (jx 1 (jx 1 (jx 2 (jb 1 (jc a233x30h) (jb 1 (jc a233x31h) (jx 2 (jx 4 (jx 5 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x6h : A c233 9 a233x6 := start c233 (jx 1 (jx 1 (jx 2 (jx 3 (jx 1 (jb 1 (jc a233x28h) (jx 3 (jx 6 (jx 1 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x5h : A c233 9 a233x5 := start c233 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x4h : A c233 9 a233x4 := start c233 (jx 2 (jb 1 (jc a233x26h) (jx 3 (jb 1 (jc a233x27h) (jx 2 (jx 3 (jx 4 (jx 2 (jx 7 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x3h : A c233 9 a233x3 := start c233 (jx 5 (jx 3 (jx 4 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x2h : A c233 9 a233x2 := start c233 (jx 2 (jx 3 (jx 3 (jx 4 (jx 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x1h : A c233 9 a233x1 := start c233 (jx 4 (jx 3 (jx 3 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233x0h : A c233 10 a233x0 := start c233 (jb 1 (jc a233x1h) (jb 1 (jc a233x2h) (jx 1 (jb 1 (jc a233x3h) (jb 1 (jc a233x4h) (jb 1 (jc a233x5h) (jb 1 (jc a233x6h) (jb 1 (jc a233x7h) (jx 1 (jb 1 (jc a233x8h) (jb 1 (jc a233x9h) (jb 1 (jc a233x10h) (jb 1 (jc a233x11h) (jb 1 (jc a233x12h) (jx 1 (jb 1 (jc a233x13h) (jb 1 (jc a233x14h) (jx 1 (jx 1 (jx 3 (jb 1 (jc a233x15h) (jx 1 (jb 1 (jc a233x16h) (jb 1 (jc a233x17h) (jx 1 (jb 1 (jc a233x18h) (jb 1 (jc a233x19h) (jb 1 (jc a233x20h) (jb 1 (jc a233x21h) (jb 1 (jc a233x22h) (jx 1 (jb 1 (jc a233x23h) (jb 1 (jc a233x24h) (jb 1 (jc a233x25h) (by decide +kernel)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v233 : valid c233  := rootCached a233x0h
theorem h233 : SubLB 67612438462 10 := bound v233 (lc h202 (lc h201 (lc h198 (lc h195 (lc h190 (lc h104 (lc h145 (lc h144 (lc h143 (lc h142 (lc h141 (lc h140 (lc h134 (lc h65 (lc h64 (lc h63 (lc h62 (lc h61 (lc h60 (lc h53 (lc h52 (lc h51 (lc h47 (lc h46 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h22 (lc h38 (lc h39 (lc h35 (lc h37 (lc h34 (lc h207 sbn))))))))))))))))))))))))))))))))))))
def c234 := cfg 59070447095 9 0xfffffffffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 207858010637086365132983731670126318892984199153696 [(57996438966,9),(24702186967,9),(14646775,9),(57996438912,8),(24702186944,8),(14380470,8),(6125015,8),(23628178816,7),(14380416,7),(6124992,7),(5858710,7),(5858688,6),(59070447040,8),(59070221815,8),(57996217782,7),(55848422708,7),(40812308902,7),(24702092759,7),(23628178838,7),(22554170709,7),(7518056903,7),(14646720,7),(14421495,7),(55834791220,6),(40812308864,6),(40812153254,6),(40802347430,6),(22548665685,6)]
def a234xW : List W := [word 55 0xffffff 0x7007007007007007007007007007007007007 0x1000040000000000001040041040001040000 0,word 3520 0xffffffffffff000000 0x8008008008008008008008008008008008008 0 0,word 0x37000 0xfffffffff000000000000000000 0x30030030030030030030030030030030030030 0x40001000000040001040000000000000000000 0,word 0xdc0000 0xffffffffffff000000000000000000000000000 0x40040040040040040040040040040040040040 0x41000040000000000000000000000000000000000 0,word 0x80082082 0xfff000000000 0x151151151151151151151151151151151151151 0x40000040000040000040000000000000000000000 0,word 0x100104104 0xfff000000fff000000000000000000000 0x20a20a20a20a20a20a20a20a20a20a20a20a20a 0 0,word 0x400410410 0xfff000000000000000000fff000000000000 0x424424424424424424424424424424424424424 0x1041000001000001000000000000000000000000 0,word 3575 0xffffffffffffffffff 0xf00f00f00f00f00f00f00f00f00f00f00f00f 0 0]
def a234xS := state a234xW [0x8618618618618628618618208a2861861860820820]
def a234x0 := [0x18510308101e0].map a234xS
def a234x1 := children c234 8 (a234xS 0x18510308101e0)
def a234x2 := children c234 7 (a234xS 0x1851030811dc0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a234x2h : A c234 7 a234x2 := start c234 (jx 24 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a234x1h : A c234 8 a234x1 := start c234 (jb 1 (jc a234x2h) (jx 2 (jx 2 (jx 4 (jx 4 (jx 4 (jx 6 (jx 16 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a234x0h : A c234 9 a234x0 := start c234 (jb 1 (jc a234x1h) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v234 : valid c234  := rootCached a234x0h
theorem h234 : SubLB 59070447095 9 := bound v234 (lc h217 (lc h212 (lc h209 (lc h175 (lc h169 (lc h165 (lc h161 (lc h88 (lc h84 (lc h81 (lc h80 (lc h43 (lc h222 (lc h221 (lc h181 (lc h128 (lc h127 (lc h180 (lc h126 (lc h125 (lc h124 (lc h123 (lc h122 (lc h102 (lc h101 (lc h100 (lc h99 (lc h98 sbn))))))))))))))))))))))))))))
def c235 := cfg 65514495869 9 0xffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 175136997212483094026206505732128 [(65498505085,9),(64440487740,9),(31146235741,9),(64440487680,8),(64440483900,8),(64424759100,8),(31146235712,8),(31146233885,8),(31138633565,8),(15978300,8),(7722845,8),(64424759040,7),(64424755260,7),(47256357632,7),(47256354860,7),(31138633536,7),(31138631709,7),(30072227584,7)]
def a235xW : List W := [word 61 0x7ffffff 0x180c06030180c06030180c06030180c0603 0x40040040040000001000040000 0,word 3904 0x7ffffffff8000000 0x20100804020100804020100804020100804 0x1001001000000040001000000 0,word 0x3d000 0x3ffffff8000000000000000 0xc06030180c06030180c06030180c0603018 0 0,word 0xf40000000 0xff8000000000000000000000000000000000 0xf0783c1e0f0783c1e0f0783c1e0f0783c1e0 0x1040000000000000 0,word 0x100104104 0xff80001ff000000000000000000 0x229148a45229148a45229148a45229148a45 0 0,word 0x200208208 0xff80001ff0000000000000001ff00003fe00 0x40201008040201008040201008040201008 0 0,word 0x400410410 0x3fe0000000000000003fe00000000000 0x492492492492492492492492492492492492 0x1040000000000000000000 0,word 0x10013d104 0xff803ffffff8000000000000000 0x2e974ba5d2e974ba5d2e974ba5d2e974ba5d 0 0]
def a235xS := state a235xW [0x861860821860821820860820820]
def a235x0 := [0x18510308101e0].map a235xS
def a235x1 := children c235 8 (a235xS 0x18510308101e0)
def a235x2 := children c235 7 (a235xS 0x61430401d80)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a235x2h : A c235 7 a235x2 := start c235 (jx 4 (jx 4 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a235x1h : A c235 8 a235x1 := start c235 (jx 2 (jx 2 (jx 1 (jx 3 (jb 1 (jc a235x2h) (jx 1 (jx 2 (jx 8 (jx 3 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a235x0h : A c235 9 a235x0 := start c235 (jb 1 (jc a235x1h) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v235 : valid c235  := rootCached a235x0h
theorem h235 : SubLB 65514495869 9 := bound v235 (lc h199 (lc h218 (lc h213 (lc h177 (lc h176 (lc h144 (lc h171 (lc h170 (lc h138 (lc h166 (lc h162 (lc h64 (lc h63 (lc h91 (lc h90 (lc h58 (lc h57 (lc h89 sbn))))))))))))))))))
def c236 := cfg 33294251999 10 0xfffffffffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 207858010642617303917150754721896335386252870555745 [(33294251968,9),(33294250015,9),(31146235741,9),(24702186967,9),(16110121935,9),(8255455,9),(32220243840,8),(31146235712,8),(31146233885,8),(31138633565,8),(24702186944,8),(16110121920,8),(16110120975,8),(16106189775,8),(7989150,8),(7722845,8),(6125015,8),(3994575,8),(31138633536,7),(31138631709,7),(30072227584,7),(23628178816,7),(16106189760,7),(16106188815,7),(15036113792,7),(13962105664,7),(13962104845,7),(7456540,7)]
def a236xW : List W := [word 31 0xffffff 0x7007007007007007007007007007007007007 0x41001041001000000000041000041000000001 0,word 1984 0xffffffffffff000000 0x8008008008008008008008008008008008008 0x1000040000040000000001000001000000000040 0,word 0x1f000 0xffffff000000000000000000 0x70070070070070070070070070070070070070 0 0,word 0x7c0000 0xffffffffffff000000000000000000000000 0x80080080080080080080080080080080080080 0x41000041000000040000040000000000000 0,word 0x40041041 0xfff000fff000000000fff000fff 0x100100100100100100100100100100100100100 0x40001000041000000001000000000001000000000 0,word 0x80082082 0xfff000000000 0x291291291291291291291291291291291291291 0x41040000001041000040000000041040000001000 0,word 0x100104104 0xfff000fff000000000000000000000 0x40a40a40a40a40a40a40a40a40a40a40a40a40a 0 0,word 0x200208208 0xfff000fff000000000000000fff000000fff000 0x20020020020020020020020020020020020020 0x40000001000000001000000000040000 0,word 0x7df000 0xffffffffffffffffff000000000000000000 0xf00f00f00f00f00f00f00f00f00f00f00f00f0 0 0,word 0x8009f082 0xffffff000000fff000000000 0x2f12f12f12f12f12f12f12f12f12f12f12f12f1 0 0,word 0x7c0000000 0xfff000000000000000000000000000000000000 0xf00f00f00f00f00f00f00f00f00f00f00f00f00 0x40000000000000041041000000000000040000000 0,word 0x400410410 0xfff000000000000000fff000000000000000 0x844844844844844844844844844844844844844 0x1041041000000040000041040000000001000000 0,word 0x400417c1 0xfff000fffffffffffffff000fff 0x108108108108108108108108108108108108108 0 0,word 0x407c1041 0xffffffffffff000fff000000000fff000fff 0x180180180180180180180180180180180180180 0 0,word 0x2002087c8 0xfff000fff000000000000fffffffffffffff000 0x28028028028028028028028028028028028028 0 0,word 0x10011f104 0xfff000ffffff000000000000000000 0x47a47a47a47a47a47a47a47a47a47a47a47a47a 0 0,word 0x2007c8208 0xfffffffffffffff000000000fff000000fff000 0xa00a00a00a00a00a00a00a00a00a00a00a00a0 0 0,word 16384 0xfff000000000000000000000 0 0 0]
def a236xS := state a236xW [0x8618618618208208a1861861860820820861820820,0x8218618a28208618608208a1860860820821820820,0x8208618218a1821821820820862820861820860821,0x820820820860820821820820821820820820860820,0x860820820820820861861820820820820860820820,0x820820861820861820820860820860820820820820,0x820820820820820820820820820820820820820820,0x821820860820860820820821820821820820820860,0x820861821861821820820820861820861820820821,0x8a18608208218618618a1820820861860860821820,0x8618608618218a28208608608208a1860820821820,0x821861861820820860820861860820820821820820,0x861860820821861820860820820861860820821820,0x8628608608218a1820860821820862860820821860,0x8618a18218628628208608208618618a1820821821,0x8a0821820861820861862820820820821860820820,0x860821861861861820821860820860821820820820,0x860821820861820820821820820820821820820820,0x861821860861860820821821820821821820820860,0x8608628218a2821820821820861820862820820821,0x8228618a1820860860820862860821820821820860,0x8218a28628618218608208618a1820861821820821,0x860820820860820862861820821820820860860820,0x820820861860861821820860821860820820860820,0x821820860860860821820821821821820820860860]
def a236x0 := [0x71851030810220,0x718510a0810221,0x718510a0c1022b,0x718510a0c20234,0x718510a0c20635,0x1c6144283081026b,0xb1851030810236,0xb18510a0810237,0xb18510a0c10223,0xb18510a0c20238,0xb18510a0c20622,0x2c61442830810263,0xb1c51030810224,0xb1c510a0810225,0xb1c510a0c10226,0xb1c510a0c20227,0xb1c510a0c20628,0x2c71442830810266,0xb1c61030810229,0xb1c610a081022a,0xb1c610a0c1022c,0xb1c610a0c2022d,0xb1c610a0c2062e,0x2c7184283081026c,0xb1c6143081022f,0xb1c614a0810230,0xb1c614a0c10231,0xb1c614a0c20232,0xb1c614a0c20633,0x2c71852830810271,0x2c71851030810264,0x2c718510a0810265,0x2c718510a0c10266,0x2c718510a0c20267,0x2c718510a0c20668,0xb1c614428308102a6].map a236xS
def a236x1 := children c236 9 (a236xS 0x71851030810220)
def a236x2 := children c236 9 (a236xS 0x718510a0810221)
def a236x3 := children c236 9 (a236xS 0x718510a0c1022b)
def a236x4 := children c236 9 (a236xS 0x718510a0c20234)
def a236x5 := children c236 9 (a236xS 0x718510a0c20635)
def a236x6 := children c236 9 (a236xS 0x1c6144283081026b)
def a236x7 := children c236 9 (a236xS 0xb1851030810236)
def a236x8 := children c236 9 (a236xS 0xb18510a0810237)
def a236x9 := children c236 9 (a236xS 0xb18510a0c10223)
def a236x10 := children c236 9 (a236xS 0xb18510a0c20238)
def a236x11 := children c236 9 (a236xS 0xb18510a0c20622)
def a236x12 := children c236 9 (a236xS 0xb1c51030810224)
def a236x13 := children c236 9 (a236xS 0xb1c510a0c20227)
def a236x14 := children c236 9 (a236xS 0xb1c510a0c20628)
def a236x15 := children c236 9 (a236xS 0xb1c61030810229)
def a236x16 := children c236 9 (a236xS 0xb1c610a081022a)
def a236x17 := children c236 9 (a236xS 0xb1c610a0c1022c)
def a236x18 := children c236 9 (a236xS 0xb1c610a0c2022d)
def a236x19 := children c236 9 (a236xS 0xb1c610a0c2062e)
def a236x20 := children c236 9 (a236xS 0x2c7184283081026c)
def a236x21 := children c236 9 (a236xS 0xb1c6143081022f)
def a236x22 := children c236 9 (a236xS 0xb1c614a0810230)
def a236x23 := children c236 9 (a236xS 0xb1c614a0c20232)
def a236x24 := children c236 9 (a236xS 0xb1c614a0c20633)
def a236x25 := children c236 9 (a236xS 0x2c71852830810271)
def a236x26 := children c236 9 (a236xS 0x2c71851030810264)
def a236x27 := children c236 9 (a236xS 0x2c718510a0810265)
def a236x28 := children c236 9 (a236xS 0x2c718510a0c20668)
def a236x29 := children c236 9 (a236xS 0xb1c614428308102a6)
def a236x30 := children c236 8 (a236xS 0x71851010022200)
def a236x31 := children c236 8 (a236xS 0x1c610304025c0)
def a236x32 := children c236 8 (a236xS 0x1c614a08031c1)
def a236x33 := children c236 8 (a236xS 0x1c614a08035d4)
def a236x34 := children c236 8 (a236xS 0x1c614a0c231d5)
def a236x35 := children c236 8 (a236xS 0x718510a0422215)
def a236x36 := children c236 8 (a236xS 0x1c610a0c125d5)
def a236x37 := children c236 8 (a236xS 0x71842830422615)
def a236x38 := children c236 8 (a236xS 0x1c510a0c11824655)
def a236x39 := children c236 8 (a236xS 0x1c614a08135d5)
def a236x40 := children c236 8 (a236xS 0x2c614a08031d7)
def a236x41 := children c236 8 (a236xS 0x2c614a0c231c2)
def a236x42 := children c236 8 (a236xS 0x2c614a08135c2)
def a236x43 := children c236 8 (a236xS 0x2c718a0c231ce)
def a236x44 := children c236 8 (a236xS 0xb1c610a042220e)
def a236x45 := children c236 8 (a236xS 0x2c614a08039d0)
def a236x46 := children c236 8 (a236xS 0x2c714a0403dd0)
def a236x47 := children c236 8 (a236xS 0x2c614a0c239d3)
def a236x48 := children c236 8 (a236xS 0x2c614a08141d3)
def a236x49 := children c236 7 (a236xS 0x718a0cc2595)
def a236x50 := children c236 7 (a236xS 0xb14a00f3990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x50h : A c236 7 a236x50 := start c236 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x49h : A c236 7 a236x49 := start c236 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x48h : A c236 8 a236x48 := start c236 (jx 10 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x47h : A c236 8 a236x47 := start c236 (jx 12 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x46h : A c236 8 a236x46 := start c236 (jx 1 (jb 1 (jc a236x50h) (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x45h : A c236 8 a236x45 := start c236 (jx 3 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x44h : A c236 8 a236x44 := start c236 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x43h : A c236 8 a236x43 := start c236 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x42h : A c236 8 a236x42 := start c236 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x41h : A c236 8 a236x41 := start c236 (jx 9 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x40h : A c236 8 a236x40 := start c236 (jx 13 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x39h : A c236 8 a236x39 := start c236 (jx 5 (jx 7 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x38h : A c236 8 a236x38 := start c236 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x37h : A c236 8 a236x37 := start c236 (jx 8 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x36h : A c236 8 a236x36 := start c236 (jx 5 (jx 3 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x35h : A c236 8 a236x35 := start c236 (jx 4 (jx 6 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x34h : A c236 8 a236x34 := start c236 (jx 6 (jb 1 (jc a236x49h) (jx 3 (jx 5 (jx 3 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x33h : A c236 8 a236x33 := start c236 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x32h : A c236 8 a236x32 := start c236 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x31h : A c236 8 a236x31 := start c236 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x30h : A c236 8 a236x30 := start c236 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x29h : A c236 9 a236x29 := start c236 (jx 8 (jx 6 (jx 7 (jx 10 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x28h : A c236 9 a236x28 := start c236 (jx 4 (jx 3 (jx 7 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x27h : A c236 9 a236x27 := start c236 (jx 4 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x26h : A c236 9 a236x26 := start c236 (jx 7 (jx 2 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x25h : A c236 9 a236x25 := start c236 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x24h : A c236 9 a236x24 := start c236 (jx 2 (jb 1 (jc a236x47h) (jx 2 (jx 1 (jb 1 (jc a236x48h) (jx 6 (jx 3 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x23h : A c236 9 a236x23 := start c236 (jx 5 (jx 3 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x22h : A c236 9 a236x22 := start c236 (jx 3 (jb 1 (jc a236x45h) (jx 2 (jb 1 (jc a236x46h) (jx 7 (jx 1 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x21h : A c236 9 a236x21 := start c236 (jx 4 (jx 3 (jx 4 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x20h : A c236 9 a236x20 := start c236 (jx 3 (jx 4 (jx 5 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x19h : A c236 9 a236x19 := start c236 (jx 1 (jb 1 (jc a236x43h) (jx 1 (jx 1 (jb 1 (jc a236x44h) (jx 4 (jx 4 (jx 2 (jx 3 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x18h : A c236 9 a236x18 := start c236 (jx 9 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x17h : A c236 9 a236x17 := start c236 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x16h : A c236 9 a236x16 := start c236 (jx 2 (jx 1 (jx 4 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x15h : A c236 9 a236x15 := start c236 (jx 3 (jx 3 (jx 1 (jx 1 (jx 4 (jx 5 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x14h : A c236 9 a236x14 := start c236 (jx 5 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x13h : A c236 9 a236x13 := start c236 (jx 6 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x12h : A c236 9 a236x12 := start c236 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x11h : A c236 9 a236x11 := start c236 (jx 1 (jb 1 (jc a236x41h) (jx 7 (jb 1 (jc a236x42h) (jx 6 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x10h : A c236 9 a236x10 := start c236 (jx 3 (jx 4 (jx 4 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x9h : A c236 9 a236x9 := start c236 (jx 5 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x8h : A c236 9 a236x8 := start c236 (jx 3 (jb 1 (jc a236x40h) (jx 11 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x7h : A c236 9 a236x7 := start c236 (jx 8 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x6h : A c236 9 a236x6 := start c236 (jx 5 (jx 11 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x5h : A c236 9 a236x5 := start c236 (jx 1 (jb 1 (jc a236x34h) (jx 1 (jx 1 (jb 1 (jc a236x35h) (jx 1 (jb 1 (jc a236x36h) (jb 1 (jc a236x37h) (jb 1 (jc a236x38h) (jx 2 (jb 1 (jc a236x39h) (jx 2 (jx 2 (jx 5 (by decide +kernel)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x4h : A c236 9 a236x4 := start c236 (jx 3 (jx 4 (jb 1 (jc a236x33h) (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x3h : A c236 9 a236x3 := start c236 (jx 2 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x2h : A c236 9 a236x2 := start c236 (jx 1 (jx 2 (jb 1 (jc a236x32h) (jx 2 (jx 3 (jx 7 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x1h : A c236 9 a236x1 := start c236 (jx 2 (jx 2 (jx 3 (jb 1 (jc a236x30h) (jb 1 (jc a236x31h) (jx 3 (jx 6 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236x0h : A c236 10 a236x0 := start c236 (jb 1 (jc a236x1h) (jb 1 (jc a236x2h) (jb 1 (jc a236x3h) (jb 1 (jc a236x4h) (jb 1 (jc a236x5h) (jb 1 (jc a236x6h) (jb 1 (jc a236x7h) (jb 1 (jc a236x8h) (jb 1 (jc a236x9h) (jb 1 (jc a236x10h) (jb 1 (jc a236x11h) (jx 1 (jb 1 (jc a236x12h) (jx 1 (jx 1 (jb 1 (jc a236x13h) (jb 1 (jc a236x14h) (jx 1 (jb 1 (jc a236x15h) (jb 1 (jc a236x16h) (jb 1 (jc a236x17h) (jb 1 (jc a236x18h) (jb 1 (jc a236x19h) (jb 1 (jc a236x20h) (jb 1 (jc a236x21h) (jb 1 (jc a236x22h) (jx 1 (jb 1 (jc a236x23h) (jb 1 (jc a236x24h) (jb 1 (jc a236x25h) (jb 1 (jc a236x26h) (jb 1 (jc a236x27h) (jx 1 (jx 1 (jb 1 (jc a236x28h) (jb 1 (jc a236x29h) (by decide +kernel)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v236 : valid c236  := rootCached a236x0h
theorem h236 : SubLB 33294251999 10 := bound v236 (lc h215 (lc h214 (lc h213 (lc h212 (lc h211 (lc h208 (lc h172 (lc h171 (lc h170 (lc h138 (lc h169 (lc h168 (lc h167 (lc h135 (lc h163 (lc h162 (lc h161 (lc h160 (lc h58 (lc h57 (lc h89 (lc h88 (lc h55 (lc h54 (lc h87 (lc h86 (lc h85 (lc h82 sbn))))))))))))))))))))))))))))
def c237 := cfg 66588503998 10 0xfffffffffffffffffffffffffffffffffffffff 190041609730392963586104542057330007889228561778720 207858010642617303917150754721896335386252870555745 [(66588503936,9),(66588500030,9),(64440487740,9),(57996438966,9),(49404373934,9),(16510910,9),(64440487680,8),(64440483900,8),(64424759100,8),(57996438912,8),(49404373888,8),(49404370990,8),(49392315310,8),(32220243840,8),(15978300,8),(14380470,8),(12250030,8),(7989150,8),(64424759040,7),(64424755260,7),(49392315264,7),(49392312366,7),(47256357632,7),(47256354860,7),(30072227584,7),(23628178816,7),(15036113792,7),(14380416,7)]
def a237xW : List W := [word 62 0xffffff 0x7007007007007007007007007007007007007 0x41041001001001000000040001040001000000001 0,word 3968 0xffffffffffff000000 0x8008008008008008008008008008008008008 0x40040040000000000040000040000000040 0,word 0x3e000 0xffffff000000000000000000 0x70070070070070070070070070070070070070 0 0,word 0xf80000 0xffffffffffff000000000000000000000000 0x80080080080080080080080080080080080080 0x41041000000001000001000000000000 0,word 0x80082082 0xfff000000 0x191191191191191191191191191191191191191 0x1041000041000001000000001041000001000 0,word 0x100104104 0xfff000fff000000000000000000 0x20a20a20a20a20a20a20a20a20a20a20a20a20a 0 0,word 0x200208208 0xfff000000fff000000000000000fff000000fff 0x20020020020020020020020020020020020020 0x40040000000000000040000000040000000040000 0,word 0x400410410 0xfff000000000000000fff000000000000 0x444444444444444444444444444444444444444 0x1000041041000001000001041000000001000000 0,word 0xf80000000 0xfff000000000000000000000000000000000000 0xf00f00f00f00f00f00f00f00f00f00f00f00f00 0x40000000000000041041000000000000040000000 0,word 0x800820820 0xfff000000000fff000fff000000000fff000 0x800800800800800800800800800800800800800 0x1041000000000040000040000000000000000000 0,word 0x200f88208 0xfffffffffffffff000000000000fff000000fff 0xa00a00a00a00a00a00a00a00a00a00a00a00a0 0 0,word 0x200208f88 0xfff000000fff000000000ffffffffffff000fff 0x28028028028028028028028028028028028028 0 0,word 0xfbe000 0xffffffffffffffffff000000000000000000 0xf00f00f00f00f00f00f00f00f00f00f00f00f0 0 0,word 0x800be082 0xffffff000000000fff000000 0x1f11f11f11f11f11f11f11f11f11f11f11f11f1 0 0,word 16384 0xfff000000000000000000 0 0 0,word 0x10013e104 0xfffffffff000000000000000000 0x27a27a27a27a27a27a27a27a27a27a27a27a27a 0 0,word 0x800820be 0xfffffffff 0x197197197197197197197197197197197197197 0x1001000001000000000000000001000000000 0]
def a237xS := state a237xW [0x8618618208208208a1861860820820820860820820,0x821861820861861860820861820821820820820820,0x862861862862821821820861862860821821820821,0x821820861861820821820821861820820821820820,0x8a08608208208208618a1820820860820860860820,0x860860820861861820860821820861820820860820,0x860860820820820820860820820860820820860820,0x860860860860860820860820860860860820860860,0x8a18a18218218218208608608218a0821820860821,0x860820820820820861861820820820820860820820,0x820820820861861820820821820821820820820820,0x821861820820820860820860820820820820820820,0x820820820820820820820820820820820820820820,0x820820860860860820820820860820860820820860,0x861861821821821820820860821860821820820821,0x860821861820861861862820820821861860821820,0x8208218618618a2820821821820822861820821820,0x820821861820861820821820820821861820821820,0x8208218a18608a18208218208608218a1820821860,0x861862862821862820821860821861862820821821,0x821861860860860860820860860820860820820860,0x8628a28218218218608208a0821860821820820821,0x861820861861820862861821861820820861820820,0x8218208618a2861821820822861821820821820820,0x8218208a18a18608218208218a1820860821820860]
def a237x0 := [0x71851030810220,0x71851080810221,0x71851080c1022b,0x71851080c20234,0x71851080c20635,0x1c6144203081026b,0x91851030810236,0x91851080810237,0x91851080c10223,0x91851080c20238,0x91851080c20622,0x2461442030810263,0x91c51030810224,0x91c51080810225,0x91c51080c10226,0x91c51080c20227,0x91c51080c20628,0x2471442030810266,0x91c61030810229,0x91c6108081022a,0x91c61080c1022c,0x91c61080c2022d,0x91c61080c2062e,0x247184203081026c,0x91c6143081022f,0x91c61480810230,0x91c61480c10231,0x91c61480c20232,0x91c61480c20633,0x2471852030810271,0x2471851030810269,0x247185108081026a,0x2471851080c1026c,0x2471851080c2026d,0x2471851080c2066e,0x91c614420308102ac].map a237xS
def a237x1 := children c237 9 (a237xS 0x71851030810220)
def a237x2 := children c237 9 (a237xS 0x71851080810221)
def a237x3 := children c237 9 (a237xS 0x71851080c20234)
def a237x4 := children c237 9 (a237xS 0x71851080c20635)
def a237x5 := children c237 9 (a237xS 0x1c6144203081026b)
def a237x6 := children c237 9 (a237xS 0x91851030810236)
def a237x7 := children c237 9 (a237xS 0x91851080810237)
def a237x8 := children c237 9 (a237xS 0x91851080c10223)
def a237x9 := children c237 9 (a237xS 0x91851080c20238)
def a237x10 := children c237 9 (a237xS 0x91851080c20622)
def a237x11 := children c237 9 (a237xS 0x2461442030810263)
def a237x12 := children c237 9 (a237xS 0x91c51030810224)
def a237x13 := children c237 9 (a237xS 0x91c51080810225)
def a237x14 := children c237 9 (a237xS 0x91c51080c10226)
def a237x15 := children c237 9 (a237xS 0x91c51080c20227)
def a237x16 := children c237 9 (a237xS 0x91c51080c20628)
def a237x17 := children c237 9 (a237xS 0x91c61030810229)
def a237x18 := children c237 9 (a237xS 0x91c61080c2022d)
def a237x19 := children c237 9 (a237xS 0x91c61080c2062e)
def a237x20 := children c237 9 (a237xS 0x91c6143081022f)
def a237x21 := children c237 9 (a237xS 0x91c61480810230)
def a237x22 := children c237 9 (a237xS 0x91c61480c10231)
def a237x23 := children c237 9 (a237xS 0x91c61480c20232)
def a237x24 := children c237 9 (a237xS 0x91c61480c20633)
def a237x25 := children c237 9 (a237xS 0x2471852030810271)
def a237x26 := children c237 9 (a237xS 0x2471851030810269)
def a237x27 := children c237 9 (a237xS 0x247185108081026a)
def a237x28 := children c237 9 (a237xS 0x2471851080c2066e)
def a237x29 := children c237 9 (a237xS 0x91c614420308102ac)
def a237x30 := children c237 8 (a237xS 0x1c51080802dc1)
def a237x31 := children c237 8 (a237xS 0x1c61080403dc1)
def a237x32 := children c237 8 (a237xS 0x1c51080c22dd5)
def a237x33 := children c237 8 (a237xS 0x1c510808129d5)
def a237x34 := children c237 8 (a237xS 0x91851010023216)
def a237x35 := children c237 8 (a237xS 0x24614304035d6)
def a237x36 := children c237 8 (a237xS 0x24614808141d7)
def a237x37 := children c237 8 (a237xS 0x2451080802dd7)
def a237x38 := children c237 8 (a237xS 0x2451080c22dc2)
def a237x39 := children c237 8 (a237xS 0x91851080423202)
def a237x40 := children c237 8 (a237xS 0x2461480c135c2)
def a237x41 := children c237 8 (a237xS 0x91852030423602)
def a237x42 := children c237 8 (a237xS 0x2461080c11423a42)
def a237x43 := children c237 8 (a237xS 0x24510808129c2)
def a237x44 := children c237 8 (a237xS 0x2471430802dcf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x44h : A c237 8 a237x44 := start c237 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x43h : A c237 8 a237x43 := start c237 (jx 5 (jx 2 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x42h : A c237 8 a237x42 := start c237 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x41h : A c237 8 a237x41 := start c237 (jx 5 (jx 5 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x40h : A c237 8 a237x40 := start c237 (jx 3 (jx 2 (jx 2 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x39h : A c237 8 a237x39 := start c237 (jx 3 (jx 7 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x38h : A c237 8 a237x38 := start c237 (jx 8 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x37h : A c237 8 a237x37 := start c237 (jx 9 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x36h : A c237 8 a237x36 := start c237 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x35h : A c237 8 a237x35 := start c237 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x34h : A c237 8 a237x34 := start c237 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x33h : A c237 8 a237x33 := start c237 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x32h : A c237 8 a237x32 := start c237 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x31h : A c237 8 a237x31 := start c237 (jx 5 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x30h : A c237 8 a237x30 := start c237 (jx 3 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x29h : A c237 9 a237x29 := start c237 (jx 8 (jx 7 (jx 16 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x28h : A c237 9 a237x28 := start c237 (jx 4 (jx 6 (jx 9 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x27h : A c237 9 a237x27 := start c237 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x26h : A c237 9 a237x26 := start c237 (jx 7 (jx 4 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x25h : A c237 9 a237x25 := start c237 (jx 5 (jx 6 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x24h : A c237 9 a237x24 := start c237 (jx 2 (jx 1 (jx 1 (jx 2 (jx 2 (jx 2 (jx 8 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x23h : A c237 9 a237x23 := start c237 (jx 8 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x22h : A c237 9 a237x22 := start c237 (jx 6 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x21h : A c237 9 a237x21 := start c237 (jx 2 (jx 2 (jx 4 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x20h : A c237 9 a237x20 := start c237 (jx 3 (jx 3 (jb 1 (jc a237x44h) (jx 1 (jx 4 (jx 5 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x19h : A c237 9 a237x19 := start c237 (jx 5 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x18h : A c237 9 a237x18 := start c237 (jx 7 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x17h : A c237 9 a237x17 := start c237 (jx 6 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x16h : A c237 9 a237x16 := start c237 (jx 3 (jx 3 (jx 2 (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x15h : A c237 9 a237x15 := start c237 (jx 3 (jx 5 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x14h : A c237 9 a237x14 := start c237 (jx 6 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x13h : A c237 9 a237x13 := start c237 (jx 4 (jx 2 (jx 2 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x12h : A c237 9 a237x12 := start c237 (jx 5 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x11h : A c237 9 a237x11 := start c237 (jx 5 (jx 5 (jx 9 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x10h : A c237 9 a237x10 := start c237 (jx 1 (jx 1 (jb 1 (jc a237x38h) (jx 1 (jb 1 (jc a237x39h) (jx 1 (jb 1 (jc a237x40h) (jb 1 (jc a237x41h) (jb 1 (jc a237x42h) (jx 1 (jx 1 (jb 1 (jc a237x43h) (jx 2 (jx 2 (jx 2 (jx 3 (by decide +kernel)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x9h : A c237 9 a237x9 := start c237 (jx 1 (jx 2 (jx 3 (jx 2 (jx 6 (jx 2 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x8h : A c237 9 a237x8 := start c237 (jx 3 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x7h : A c237 9 a237x7 := start c237 (jx 1 (jb 1 (jc a237x36h) (jx 1 (jb 1 (jc a237x37h) (jx 2 (jx 1 (jx 2 (jx 7 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x6h : A c237 9 a237x6 := start c237 (jx 2 (jx 2 (jx 3 (jb 1 (jc a237x34h) (jb 1 (jc a237x35h) (jx 3 (jx 6 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x5h : A c237 9 a237x5 := start c237 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x4h : A c237 9 a237x4 := start c237 (jx 2 (jb 1 (jc a237x32h) (jx 3 (jb 1 (jc a237x33h) (jx 9 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x3h : A c237 9 a237x3 := start c237 (jx 5 (jx 3 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x2h : A c237 9 a237x2 := start c237 (jx 3 (jb 1 (jc a237x30h) (jx 2 (jb 1 (jc a237x31h) (jx 8 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x1h : A c237 9 a237x1 := start c237 (jx 5 (jx 3 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237x0h : A c237 10 a237x0 := start c237 (jb 1 (jc a237x1h) (jb 1 (jc a237x2h) (jx 1 (jb 1 (jc a237x3h) (jb 1 (jc a237x4h) (jb 1 (jc a237x5h) (jb 1 (jc a237x6h) (jb 1 (jc a237x7h) (jb 1 (jc a237x8h) (jb 1 (jc a237x9h) (jb 1 (jc a237x10h) (jb 1 (jc a237x11h) (jb 1 (jc a237x12h) (jb 1 (jc a237x13h) (jb 1 (jc a237x14h) (jb 1 (jc a237x15h) (jb 1 (jc a237x16h) (jx 1 (jb 1 (jc a237x17h) (jx 1 (jx 1 (jb 1 (jc a237x18h) (jb 1 (jc a237x19h) (jx 1 (jb 1 (jc a237x20h) (jb 1 (jc a237x21h) (jb 1 (jc a237x22h) (jb 1 (jc a237x23h) (jb 1 (jc a237x24h) (jb 1 (jc a237x25h) (jb 1 (jc a237x26h) (jb 1 (jc a237x27h) (jx 2 (jb 1 (jc a237x28h) (jb 1 (jc a237x29h) (by decide +kernel))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v237 : valid c237  := rootCached a237x0h
theorem h237 : SubLB 66588503998 10 := bound v237 (lc h220 (lc h219 (lc h218 (lc h217 (lc h216 (lc h210 (lc h177 (lc h176 (lc h144 (lc h175 (lc h174 (lc h173 (lc h141 (lc h172 (lc h166 (lc h165 (lc h164 (lc h163 (lc h64 (lc h63 (lc h61 (lc h60 (lc h91 (lc h90 (lc h89 (lc h88 (lc h87 (lc h84 sbn))))))))))))))))))))))))))))
def c238 := cfg 68702961663 11 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160 23140860782009453823337747580834135729330282817134192763262416985450030633133437898073798495958915422232858600020000 [(67612438462,11),(33806219231,11),(68702961600,10),(68702957631,10),(66521915261,10),(1057226751,10),(67612438400,9),(67612434494,9),(66521911357,9),(65498505085,9),(65431392060,9),(51254590400,9),(50466061295,9),(50164067246,9),(33806219200,9),(33806217247,9),(31625172829,9),(16357848015,9),(1040445374,9),(520222687,9),(67612434432,8),(65431388220,8),(64424759100,8),(58888252800,8),(50164067200,8),(49392315310,8),(33806217216,8),(32715696000,8),(31625170973,8),(31138633565,8),(25082033600,8),(16357848000,8),(16106189775,8),(503441310,8),(65431388160,7),(64424759040,7),(64424755260,7),(50164064256,7),(49392315264,7),(49392312366,7),(31625170944,7),(31138633536,7),(31138631709,7),(16357847040,7),(16106189760,7),(16106188815,7),(1006878780,7),(906194304,7),(771943296,7),(486658077,7),(385971648,7),(251720640,7),(249660,7),(191406,7),(120669,7),(62415,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(15032443776,6),(14176800768,6),(13958697792,6)]
def a238xW : List W := [word 63 0x3ffffffffff 0x1c007001c007001c007001c007001c007001c007001c007001c007 0x41041040041000000041001040001040041001040041000041000041001040001000000001000040000001000001000 0,word 4032 0xfffffffffffffffffc0000000000 0x200080020008002000800200080020008002000800200080020008 0x1000041001000000000040001040041001040041001000000001001000000041000000040000000001040000040000 0,word 0x3f000 0x3ffffffffff0000000000000000000000000000 0x1c007001c007001c007001c007001c007001c007001c007001c0070 0 0,word 0x3f000000 0x3fffffffffffffc00000000000000000000000000000000000000 0x6001800600180060018006001800600180060018006001800600180 0x40041001040041041000000000041001040041001040001000040000040001000000000000001000040000000000000 0,word 0x82002082 0x3fff00000000000000 0x12444911244491124449112444911244491124449112444911244491 0x41001041041001001000040001000001041000001041000000041000000001040000001000000001041000001000000 0,word 0x104004104 0xfffc0000000000000000000000000000000 0x242890a242890a242890a242890a242890a242890a242890a242890a 0 0,word 0x208008208 0xfffc0000003fff000000000000000000000fffc0000000000fffc000 0x800200080020008002000800200080020008002000800200080020 0x1000040000000000000000000000001000000000040000000000000000000000000000000000 0,word 0x410010410 0xfffc000000000000000000003fff000000000000000000000 0x41110444111044411104441110444111044411104441110444111044 0x41040001041040040040001000041040000041040000001040000000041000000000040000041040000000000000000 0,word 0x3f03f 0x3ffffffffff000000000000000003ffffffffff 0x1dc07701dc07701dc07701dc07701dc07701dc07701dc07701dc077 0 0,word 0x10400413f 0xfffc000000000000000000003ffffffffff 0x243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f 0 0,word 0x10403f104 0x3ffffffffff0000000000000000000000000000 0x25e897a25e897a25e897a25e897a25e897a25e897a25e897a25e897a 0 0,word 0x208008fc8 0xfffc0000003fff00000000000000fffffffffffffffffc000fffc000 0xa002800a002800a002800a002800a002800a002800a002800a0028 0 0,word 0x23f008208 0xfffffffffffffffffc00000000000000000fffc0000000000fffc000 0x6801a006801a006801a006801a006801a006801a006801a006801a0 0 0,word 0x20803f208 0xfffc0000003fff0003ffffffffff0000000fffc0000000000fffc000 0x1c007001c007001c007001c007001c007001c007001c007001c0070 0 0,word 0x13f004104 0x3fffffffffffffc000fffc0000000000000000000000000000000 0x262898a262898a262898a262898a262898a262898a262898a262898a 0 0,word 0x186006186 0xfffc00000000000003fff00000000000000 0x366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b 0 0,word 0x23f008fc8 0xfffffffffffffffffc0000000000fffffffffffffffffc000fffc000 0x6a01a806a01a806a01a806a01a806a01a806a01a806a01a806a01a8 0 0,word 32768 0 0x800200080020008002000800200080020008002000800200080020 0 0,word 0x28a00a28a 0xfffc0000003fff000000000000000000000fffffff0000000fffc000 0x12c44b112c44b112c44b112c44b112c44b112c44b112c44b112c44b1 0 0,word 0x30c00c30c 0xfffc0000003fff0000000fffc0000000000fffc0000000000fffc000 0x24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a 0 0,word 0x104004fc4 0xfffc000fffffffffffffffffc0000000000 0x242890a242890a242890a242890a242890a242890a242890a242890a 0 0,word 0x20800823f 0xfffc0000003fff000000000000000000000fffc0000003ffffffffff 0x9c027009c027009c027009c027009c027009c027009c027009c027 0x1000040000000000000000000000001000000000040000000000000000000000000000000000 0,word 0x3ffc0 0x3fffffffffffffffffffffffffffc0000000000 0x1e007801e007801e007801e007801e007801e007801e007801e0078 0 0,word 0x208008fff 0xfffc0000003fff00000000000000ffffffffffffffffffffffffffff 0xbc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f 0 0,word 0x3f03f000 0x3ffffffffffffffffffffffff0000000000000000000000000000 0x7c01f007c01f007c01f007c01f007c01f007c01f007c01f007c01f0 0 0,word 16384 0xfffc0000000000000000000000000000000 0 0 0,word 0xfc0000000 0xfffc0000000000000000000000000000000000000000000000000000 0xf803e00f803e00f803e00f803e00f803e00f803e00f803e00f803e00 0x41041041041041000000000000000000040000000000000000000041000000000000000000040000000 0,word 0x410010fd0 0xfffc00000000000000000fffffffffffffffffc0000000000 0x413104c413104c413104c413104c413104c413104c413104c413104c 0x1000001001000000000000000040040000040040000000000000000000000000000000000000000000000000000000 0,word 0x618018618 0xfffc000fffffff000000000000000003ffffffc0000000000fffc000 0x41910644191064419106441910644191064419106441910644191064 0 0,word 0x10403f13f 0x3ffffffffff000000000000000003ffffffffff 0x25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f 0 0,word 0x20803ffc8 0xfffc0000003fff0003fffffffffffffffffffffffffffc000fffc000 0x1e007801e007801e007801e007801e007801e007801e007801e0078 0 0,word 0xfc2002082 0xfffc00000000000000000000000000000000003fff00000000000000 0xfa47e91fa47e91fa47e91fa47e91fa47e91fa47e91fa47e91fa47e91 0x1001000040001000000000000000000000000000000000000000000000000000000000000000000000 0,word 0xfc20020bf 0xfffc00000000000000000000000000000000003fff0003ffffffffff 0xfa5fe97fa5fe97fa5fe97fa5fe97fa5fe97fa5fe97fa5fe97fa5fe97 0 0,word 0x3d03df7d 0x3ffffffffffffffffffffffffffffffffffc000ffffffffffffff 0x5b816e05b816e05b816e05b816e05b816e05b816e05b816e05b816e 0 0x1001000040001000000000000000000000000000000000000000000000000000000000000000000000,word 0xfc4004104 0xfffc00000000000000000fffc0000000000000000000000000000000 0xfc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0a 0 0,word 0xfc400413f 0xfffc00000000000000000fffc000000000000000000003ffffffffff 0xfc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0f 0 0,word 0x3b03befb 0x3fffffffffffffffff0003fffffffffffffffffffffffffffffff 0x3d40f503d40f503d40f503d40f503d40f503d40f503d40f503d40f5 0 0,word 0xfc8008208 0xfffc0000003fff000000000000000000000fffc0000000000fffc000 0xf883e20f883e20f883e20f883e20f883e20f883e20f883e20f883e20 0x1000040000000000000000000000000000000000000000000000000000000000000000000000 0,word 0x514014514 0xfffc0000000000fffc0000003fff000000000000000000000 0x653994e653994e653994e653994e653994e653994e653994e653994e 0 0,word 0xfff000fff 0xfffffffffffffffffc0000000000ffffffffffffffffffffffffffff 0xfe3ff8ffe3ff8ffe3ff8ffe3ff8ffe3ff8ffe3ff8ffe3ff8ffe3ff8f 0 0,word 0x28a00afca 0xfffc0000003fff00000000000000fffffffffffffffffc000fffc000 0x12e44b912e44b912e44b912e44b912e44b912e44b912e44b912e44b9 0 0,word 0x618018fd8 0xfffc000fffffff00000000000000fffffffffffffffffc000fffc000 0x41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c 0 0,word 0x492012fd2 0xfffc00000000000000000fffffffffffffffffc0000000000 0x53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd 0x1000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0,word 0x23f00823f 0xfffffffffffffffffc00000000000000000fffc0000003ffffffffff 0x69c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7 0 0,word 0x43f010410 0x3fffffffffffffc00000000000003fff000000000000000000000 0x47111c447111c447111c447111c447111c447111c447111c447111c4 0x40040001040040040000000000041000000041000000001000000000040000000000000000001000000000000000000 0,word 0x13f004fc4 0x3fffffffffffffc000fffc000fffffffffffffffffc0000000000 0x262898a262898a262898a262898a262898a262898a262898a262898a 0 0,word 0xfd0010410 0xfffc000fffc000000000000000000003fff000000000000000000000 0xf913e44f913e44f913e44f913e44f913e44f913e44f913e44f913e44 0x40040040001000000000000000000000000000000000000000000000000000000000000000000000000 0,word 0x23f03f208 0xffffffffffffffffffffffffffff0000000fffc0000000000fffc000 0x7c01f007c01f007c01f007c01f007c01f007c01f007c01f007c01f0 0 0,word 0x63f018618 0xfffffffffffffffffc00000000000003ffffffc0000000000fffc000 0x47911e447911e447911e447911e447911e447911e447911e447911e4 0 0,word 0xfd8018618 0xfffc000fffffff000000000000000003ffffffc0000000000fffc000 0xf993e64f993e64f993e64f993e64f993e64f993e64f993e64f993e64 0 0,word 0x2f02fbef 0x3fff0003ffffffffffffffffffffc000fffffffffffffffffffff 0x6ec1bb06ec1bb06ec1bb06ec1bb06ec1bb06ec1bb06ec1bb06ec1bb 0 0x40040040001000000000000000000000000000000000000000000000000000000000000000000000000,word 0x30c00cfcc 0xfffc0000003fff0000000fffc000fffffffffffffffffc000fffc000 0x24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a 0 0,word 0x104000104 0 0x242890a242890a242890a242890a242890a242890a242890a242890a 0 0,word 0xefb03befb 0xfffffffffffffffffffff0003fffffffffffffffffffffffffffffff 0xdbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5 0 0,word 0xfc8008fc8 0xfffc0000003fff00000000000000fffffffffffffffffc000fffc000 0xf8a3e28f8a3e28f8a3e28f8a3e28f8a3e28f8a3e28f8a3e28f8a3e28 0 0,word 0xdf7037df7 0x3ffffffc000fffffffffffffffffffff0003ffffffffff0003fff 0xff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdf 0 0x1000040000000000000000000000001000000000040000000000000000000000000000000000,word 0x10403ffc4 0x3fffffffffffffffffffffffffffc0000000000 0x25e897a25e897a25e897a25e897a25e897a25e897a25e897a25e897a 0 0,word 0x13f03f104 0x3ffffffffffffffffffffffff0000000000000000000000000000 0x27e89fa27e89fa27e89fa27e89fa27e89fa27e89fa27e89fa27e89fa 0 0,word 32768 0 0x800200080020008002000800200080020008002000800200080020 0x1000040000000000000000000000001000000000040000000000000000000000000000000000 0,word 0x8200a082 0x3fff00000000000000 0x12c44b112c44b112c44b112c44b112c44b112c44b112c44b112c44b1 0 0,word 0x82002fc2 0xfffffffffffffffffc0000000000 0x12644991264499126449912644991264499126449912644991264499 0x1000041001000000000040001000001001000001001000000001000000000040000000000000000001000000000000 0]
def a238xS := state a238xW [0x8618a28a18618a28a28a28a28a28618618618618618618e18618618a18618618618a2861861860821820861860820820,0x8618a28a18618a28a28a18a28628618618618618618618e18608618a18618218618a2861861860821820861860820820,0x8a18e38a28a18a28a28618618618a28628a18a28628a18a28618a18a18a1862861861861861861821860861820820820,0x8a18e38a28a18a28a28608618218a28628a18a28628a18a28608a18a18a1822861861861861861821860861820820820,0x8a18e38a28a18a18a18618218608a28628a18a28628a18a28618a18a18a1862861861861861861821860861820820820,0x8a08e38a18a08a28a28618618618628228a18628228a18a28618a18a18a1862861861861861861821860861820820820,0x8618a28a18618618618618618618618618618618618618a18618618a1861861861861861861860821820861820820820,0x8628a28e28628618618618a18628a18a28628a18a28628a18618628a28618618a28618618a18608218218a1820860820,0x8628a28e28628618618608a18228a18a28628a18a28628a18608628a28618218a28618618a18608218218a1820860820,0x8a28e38e18a28618618a28628a18628a18a28628a18a28a18a28618e28628a1862861861862860861820862820821820,0x8a28e38e18a28618618a18628618628a18a28628a18a28a18a18618e2862861862861861862860861820862820821820,0x8a28e38e18a28608608a28228a08628a18a28628a18a28a18a28618e28628a1862861861862860861820862820821820,0x8a28e38e18a28218218628618a18628a18a28628a18a28a18a28618e28628a1862861861862860861820862820821820,0x8a28e38e18a28618618a08628218628a18a28628a18a28a18a08618e2862821862861861862860861820862820821820,0x8618a28a18618618618608618218618618618618618618a18608618a1861821861861861861860821820861820820820]
def a238x0 := [0x71851030810220,0x718511a0810222,0x718511a0c10226,0x718511a0c20227,0x718511a0c20629,0x1c61446830810266].map a238xS
def a238x1 := children c238 10 (a238xS 0x71851030810220)
def a238x2 := children c238 10 (a238xS 0x718511a0810222)
def a238x3 := children c238 10 (a238xS 0x718511a0c10226)
def a238x4 := children c238 10 (a238xS 0x718511a0c20227)
def a238x5 := children c238 10 (a238xS 0x718511a0c20629)
def a238x6 := children c238 10 (a238xS 0x1c61446830810266)
def a238x7 := children c238 9 (a238xS 0x71851030422200)
def a238x8 := children c238 9 (a238xS 0x71840c20452600)
def a238x9 := children c238 9 (a238xS 0x1c510308155c0)
def a238x10 := children c238 9 (a238xS 0x71440c20465601)
def a238x11 := children c238 9 (a238xS 0x71851030025a00)
def a238x12 := children c238 9 (a238xS 0x71840c20055200)
def a238x13 := children c238 9 (a238xS 0x1c51030802dc0)
def a238x14 := children c238 9 (a238xS 0x71440c20062e01)
def a238x15 := children c238 9 (a238xS 0x71851010026200)
def a238x16 := children c238 9 (a238xS 0x1c61030401426640)
def a238x17 := children c238 9 (a238xS 0x71840c10022a00)
def a238x18 := children c238 9 (a238xS 0x1c61030401422a40)
def a238x19 := children c238 9 (a238xS 0x1c51030401823641)
def a238x20 := children c238 9 (a238xS 0x71840810053a00)
def a238x21 := children c238 9 (a238xS 0x1c510204031c0)
def a238x22 := children c238 9 (a238xS 0x71440810063201)
def a238x23 := children c238 9 (a238xS 0x71830810053e00)
def a238x24 := children c238 9 (a238xS 0x71430810064a01)
def a238x25 := children c238 9 (a238xS 0x71030810054e00)
def a238x26 := children c238 9 (a238xS 0x718511a0422202)
def a238x27 := children c238 9 (a238xS 0x71846820452602)
def a238x28 := children c238 9 (a238xS 0x1c511a08155c2)
def a238x29 := children c238 9 (a238xS 0x71446820465603)
def a238x30 := children c238 9 (a238xS 0x718511a0025a02)
def a238x31 := children c238 9 (a238xS 0x71846820055202)
def a238x32 := children c238 9 (a238xS 0x1c511a0802dc2)
def a238x33 := children c238 9 (a238xS 0x71446820062e03)
def a238x34 := children c238 9 (a238xS 0x18511a0806dc2)
def a238x35 := children c238 9 (a238xS 0x1c611a0401426642)
def a238x36 := children c238 9 (a238xS 0x71846810022a02)
def a238x37 := children c238 9 (a238xS 0x1c611a0401422a42)
def a238x38 := children c238 9 (a238xS 0x1c511a0401823643)
def a238x39 := children c238 9 (a238xS 0x1c61420407dc2)
def a238x40 := children c238 9 (a238xS 0x1c610204089c2)
def a238x41 := children c238 9 (a238xS 0x71840810058a02)
def a238x42 := children c238 9 (a238xS 0x71440810069603)
def a238x43 := children c238 9 (a238xS 0x719a0810053e02)
def a238x44 := children c238 9 (a238xS 0x715a0810064a03)
def a238x45 := children c238 9 (a238xS 0x711a0810054e02)
def a238x46 := children c238 9 (a238xS 0x711a0810064e03)
def a238x47 := children c238 9 (a238xS 0x1c46820401854e43)
def a238x48 := children c238 9 (a238xS 0x611a0810059a02)
def a238x49 := children c238 9 (a238xS 0x511a0810067203)
def a238x50 := children c238 9 (a238xS 0x718511a0409e02)
def a238x51 := children c238 9 (a238xS 0x1c61430407dc6)
def a238x52 := children c238 9 (a238xS 0x719a0c10053e06)
def a238x53 := children c238 9 (a238xS 0x718511a0c22207)
def a238x54 := children c238 9 (a238xS 0x71846830852607)
def a238x55 := children c238 9 (a238xS 0x1c511a0c255c7)
def a238x56 := children c238 9 (a238xS 0x71446830865608)
def a238x57 := children c238 9 (a238xS 0x718511a0026207)
def a238x58 := children c238 9 (a238xS 0x1c611a0c01426647)
def a238x59 := children c238 9 (a238xS 0x71846830022a07)
def a238x60 := children c238 9 (a238xS 0x1c611a0c01422a47)
def a238x61 := children c238 9 (a238xS 0x1c511a0c01823648)
def a238x62 := children c238 9 (a238xS 0x71846820053a07)
def a238x63 := children c238 9 (a238xS 0x1c511a08031c7)
def a238x64 := children c238 9 (a238xS 0x71446820063208)
def a238x65 := children c238 9 (a238xS 0x18511a080b1c7)
def a238x66 := children c238 9 (a238xS 0x1c610308089c7)
def a238x67 := children c238 9 (a238xS 0x719a0c20053e07)
def a238x68 := children c238 9 (a238xS 0x715a0c20064a08)
def a238x69 := children c238 9 (a238xS 0x711a0c20054e07)
def a238x70 := children c238 9 (a238xS 0x711a0c20064e08)
def a238x71 := children c238 9 (a238xS 0x1c46830801854e48)
def a238x72 := children c238 9 (a238xS 0x611a0c20059a07)
def a238x73 := children c238 9 (a238xS 0x511a0c20067208)
def a238x74 := children c238 9 (a238xS 0x718511a0c25a09)
def a238x75 := children c238 9 (a238xS 0x71846830855209)
def a238x76 := children c238 9 (a238xS 0x1c511a0c22dc9)
def a238x77 := children c238 9 (a238xS 0x71446830862e0a)
def a238x78 := children c238 9 (a238xS 0x718511a0426209)
def a238x79 := children c238 9 (a238xS 0x1c611a0c11426649)
def a238x80 := children c238 9 (a238xS 0x71846830422a09)
def a238x81 := children c238 9 (a238xS 0x1c611a0c11422a49)
def a238x82 := children c238 9 (a238xS 0x1c511a0c1182ea4d)
def a238x83 := children c238 9 (a238xS 0x1c511a0c1182364a)
def a238x84 := children c238 9 (a238xS 0x71846820453a09)
def a238x85 := children c238 9 (a238xS 0x1c511a08131c9)
def a238x86 := children c238 9 (a238xS 0x7144682046320a)
def a238x87 := children c238 9 (a238xS 0x1c61430817dc9)
def a238x88 := children c238 9 (a238xS 0x1c610308189c9)
def a238x89 := children c238 9 (a238xS 0x71840c20458a09)
def a238x90 := children c238 9 (a238xS 0x71440c2046960a)
def a238x91 := children c238 9 (a238xS 0x185103081b9c9)
def a238x92 := children c238 9 (a238xS 0x719a0c20453e09)
def a238x93 := children c238 9 (a238xS 0x715a0c20464a0a)
def a238x94 := children c238 9 (a238xS 0x711a0c20454e09)
def a238x95 := children c238 9 (a238xS 0x711a0c20464e0a)
def a238x96 := children c238 9 (a238xS 0x1c46830811854e4a)
def a238x97 := children c238 9 (a238xS 0x611a0c20459a09)
def a238x98 := children c238 9 (a238xS 0x511a0c2046720a)
def a238x99 := children c238 9 (a238xS 0x718511a0c19e09)
def a238x100 := children c238 9 (a238xS 0x1c61446830429e49)
def a238x101 := children c238 9 (a238xS 0x7184683081d609)
def a238x102 := children c238 9 (a238xS 0x7144683081de0a)
def a238x103 := children c238 9 (a238xS 0x1c61446830422246)
def a238x104 := children c238 9 (a238xS 0x1c611a0c20452646)
def a238x105 := children c238 9 (a238xS 0x1c511a0c2046564e)
def a238x106 := children c238 9 (a238xS 0x7185683080f206)
def a238x107 := children c238 9 (a238xS 0x1c611a0c20055246)
def a238x108 := children c238 9 (a238xS 0x71446830802e06)
def a238x109 := children c238 9 (a238xS 0x1c511a0c20062e4e)
def a238x110 := children c238 9 (a238xS 0x61446830806e06)
def a238x111 := children c238 9 (a238xS 0x71846830402a06)
def a238x112 := children c238 9 (a238xS 0x1c611a0c10022a46)
def a238x113 := children c238 9 (a238xS 0x1c611a0c10052a46)
def a238x114 := children c238 9 (a238xS 0x1c511a0c1006364e)
def a238x115 := children c238 9 (a238xS 0x7144683040182368e)
def a238x116 := children c238 9 (a238xS 0x1c611a0810053a46)
def a238x117 := children c238 9 (a238xS 0x71446820403206)
def a238x118 := children c238 9 (a238xS 0x1c511a081006324e)
def a238x119 := children c238 9 (a238xS 0x6144682040b206)
def a238x120 := children c238 9 (a238xS 0x71850c20407e06)
def a238x121 := children c238 9 (a238xS 0x71840c20408a06)
def a238x122 := children c238 9 (a238xS 0x1c66830810053e46)
def a238x123 := children c238 9 (a238xS 0x1c56830810064a4e)
def a238x124 := children c238 8 (a238xS 0x1c610308951c0)
def a238x125 := children c238 8 (a238xS 0x1c60c20493dc0)
def a238x126 := children c238 8 (a238xS 0x1c510308b5dc0)
def a238x127 := children c238 8 (a238xS 0x71440c008b4600)
def a238x128 := children c238 8 (a238xS 0x1c40c008a2dc0)
def a238x129 := children c238 8 (a238xS 0x71030022862e01)
def a238x130 := children c238 8 (a238xS 0x1c404008a31c0)
def a238x131 := children c238 8 (a238xS 0x1c608100e3dc0)
def a238x132 := children c238 8 (a238xS 0x1c510200c41c0)
def a238x133 := children c238 8 (a238xS 0x714404008c4600)
def a238x134 := children c238 8 (a238xS 0x1c204014f31c0)
def a238x135 := children c238 8 (a238xS 0x1c614468859c2)
def a238x136 := children c238 8 (a238xS 0x71846812022a02)
def a238x137 := children c238 8 (a238xS 0x1c511a0882dc2)
def a238x138 := children c238 8 (a238xS 0x18511a0886dc2)
def a238x139 := children c238 8 (a238xS 0x511a0422067203)
def a238x140 := children c238 8 (a238xS 0x1c611a08951c2)
def a238x141 := children c238 8 (a238xS 0x1c66820493dc2)
def a238x142 := children c238 8 (a238xS 0x18468204999c2)
def a238x143 := children c238 8 (a238xS 0x1c46821492dc2)
def a238x144 := children c238 8 (a238xS 0x711a0852462e03)
def a238x145 := children c238 8 (a238xS 0x1846821496dc2)
def a238x146 := children c238 8 (a238xS 0x1c511a0952dc3)
def a238x147 := children c238 8 (a238xS 0x1c511a08b5dc2)
def a238x148 := children c238 8 (a238xS 0x714468008b7a02)
def a238x149 := children c238 8 (a238xS 0x1c568200ba1c2)
def a238x150 := children c238 8 (a238xS 0x14468200ba5c2)
def a238x151 := children c238 8 (a238xS 0x714200b7d82)
def a238x152 := children c238 8 (a238xS 0x11a0802c599c2)
def a238x153 := children c238 8 (a238xS 0x1c568200b49c3)
def a238x154 := children c238 8 (a238xS 0x14468200b71c3)
def a238x155 := children c238 8 (a238xS 0x1c508018b7dc3)
def a238x156 := children c238 8 (a238xS 0x18568201ba9c5)
def a238x157 := children c238 8 (a238xS 0x610201b8982)
def a238x158 := children c238 8 (a238xS 0x718468108a7602)
def a238x159 := children c238 8 (a238xS 0x711a0402863603)
def a238x160 := children c238 8 (a238xS 0x711a0422865603)
def a238x161 := children c238 8 (a238xS 0x1c468008a2dc2)
def a238x162 := children c238 8 (a238xS 0x711a0022862e03)
def a238x163 := children c238 8 (a238xS 0x18468008a6dc2)
def a238x164 := children c238 8 (a238xS 0x1c604008a7dc2)
def a238x165 := children c238 8 (a238xS 0x76810022864a03)
def a238x166 := children c238 8 (a238xS 0x715a04008d4a03)
def a238x167 := children c238 8 (a238xS 0x1c614205f81c4)
def a238x168 := children c238 8 (a238xS 0x1c614204085c4)
def a238x169 := children c238 8 (a238xS 0x1c61020628dc2)
def a238x170 := children c238 8 (a238xS 0x1c610204091c2)
def a238x171 := children c238 8 (a238xS 0x1da08100f4dc2)
def a238x172 := children c238 8 (a238xS 0x1da08114f55c2)
def a238x173 := children c238 8 (a238xS 0x1da08014f2dc2)
def a238x174 := children c238 8 (a238xS 0x15a08101271c3)
def a238x175 := children c238 8 (a238xS 0x15a0801926dc3)
def a238x176 := children c238 8 (a238xS 0x1c611a08939c7)
def a238x177 := children c238 8 (a238xS 0x1c66830893dc7)
def a238x178 := children c238 8 (a238xS 0x1c468214931c7)
def a238x179 := children c238 8 (a238xS 0x711a0c02863608)
def a238x180 := children c238 8 (a238xS 0x1c468008a31c7)
def a238x181 := children c238 8 (a238xS 0x1c668200e3dc7)
def a238x182 := children c238 8 (a238xS 0x1c511a08cadc7)
def a238x183 := children c238 8 (a238xS 0x610202c8987)
def a238x184 := children c238 8 (a238xS 0x1c61030a28dc7)
def a238x185 := children c238 8 (a238xS 0x1da0c214f55c7)
def a238x186 := children c238 8 (a238xS 0x1da08014f31c7)
def a238x187 := children c238 8 (a238xS 0x1c614469661c9)
def a238x188 := children c238 8 (a238xS 0x718511a5826209)
def a238x189 := children c238 8 (a238xS 0x71846835822a09)
def a238x190 := children c238 8 (a238xS 0x1c511a09631c9)
def a238x191 := children c238 8 (a238xS 0x1c4683085cdc9)
def a238x192 := children c238 8 (a238xS 0x71846835022a09)
def a238x193 := children c238 8 (a238xS 0x1c611a09439c9)
def a238x194 := children c238 8 (a238xS 0x71846825053a09)
def a238x195 := children c238 8 (a238xS 0x1c468215431c9)
def a238x196 := children c238 8 (a238xS 0x714468308b4609)
def a238x197 := children c238 8 (a238xS 0x714468308b7a09)
def a238x198 := children c238 8 (a238xS 0x1c511a08b41c9)
def a238x199 := children c238 8 (a238xS 0x1c510308bd9c9)
def a238x200 := children c238 8 (a238xS 0x1c568308ba1c9)
def a238x201 := children c238 8 (a238xS 0x1c4683085cdc9)
def a238x202 := children c238 8 (a238xS 0x14468308ba5c9)
def a238x203 := children c238 8 (a238xS 0x714308b7d89)
def a238x204 := children c238 8 (a238xS 0x510308bb989)
def a238x205 := children c238 8 (a238xS 0x11a0c22c599c9)
def a238x206 := children c238 8 (a238xS 0x1c511a0c608b7a4a)
def a238x207 := children c238 8 (a238xS 0x714468218b420a)
def a238x208 := children c238 8 (a238xS 0x1c511a08b31ca)
def a238x209 := children c238 8 (a238xS 0x1c510308b95ca)
def a238x210 := children c238 8 (a238xS 0x1c568308b49ca)
def a238x211 := children c238 8 (a238xS 0x14468308b71ca)
def a238x212 := children c238 8 (a238xS 0x1c50c218b7dca)
def a238x213 := children c238 8 (a238xS 0x1440c218bb9ca)
def a238x214 := children c238 8 (a238xS 0x71846816022a09)
def a238x215 := children c238 8 (a238xS 0x1c511a0982dc9)
def a238x216 := children c238 8 (a238xS 0x718468308ae209)
def a238x217 := children c238 8 (a238xS 0x718468108ae609)
def a238x218 := children c238 8 (a238xS 0x711a0c1286360a)
def a238x219 := children c238 8 (a238xS 0x1c468308a2dc9)
def a238x220 := children c238 8 (a238xS 0x711a0c22862e0a)
def a238x221 := children c238 8 (a238xS 0x1c468108a31c9)
def a238x222 := children c238 8 (a238xS 0x711a042286320a)
def a238x223 := children c238 8 (a238xS 0x718468108a3a09)
def a238x224 := children c238 8 (a238xS 0x715a0c1182ee0d)
def a238x225 := children c238 8 (a238xS 0x71446830ba2e0d)
def a238x226 := children c238 8 (a238xS 0x715a0c108d4a0a)
def a238x227 := children c238 8 (a238xS 0x511a0c108d720a)
def a238x228 := children c238 8 (a238xS 0x718468214eb609)
def a238x229 := children c238 8 (a238xS 0x1c668204e3dc9)
def a238x230 := children c238 8 (a238xS 0x719a0813853e09)
def a238x231 := children c238 8 (a238xS 0x1c468214e2dc9)
def a238x232 := children c238 8 (a238xS 0x711a0853862e0a)
def a238x233 := children c238 8 (a238xS 0x1c511a08c41c9)
def a238x234 := children c238 8 (a238xS 0x714468108c4609)
def a238x235 := children c238 8 (a238xS 0x714468108cbe09)
def a238x236 := children c238 8 (a238xS 0x14468204cc1c9)
def a238x237 := children c238 8 (a238xS 0x510204cb989)
def a238x238 := children c238 8 (a238xS 0x1c510204c95ca)
def a238x239 := children c238 8 (a238xS 0x14468204c71ca)
def a238x240 := children c238 8 (a238xS 0x14408118cb9ca)
def a238x241 := children c238 8 (a238xS 0x1c614308185cb)
def a238x242 := children c238 8 (a238xS 0x1440c2046c5ca)
def a238x243 := children c238 8 (a238xS 0x1440c2046c5ca)
def a238x244 := children c238 8 (a238xS 0x185103081c9cc)
def a238x245 := children c238 8 (a238xS 0x1da0c204f4dc9)
def a238x246 := children c238 8 (a238xS 0x1da0c214f2dc9)
def a238x247 := children c238 8 (a238xS 0x76830853c62e0a)
def a238x248 := children c238 8 (a238xS 0x1da08114f31c9)
def a238x249 := children c238 8 (a238xS 0x76820453c6320a)
def a238x250 := children c238 8 (a238xS 0x1c4683085cdc9)
def a238x251 := children c238 8 (a238xS 0x1440c2046c5ca)
def a238x252 := children c238 8 (a238xS 0x7184683067d209)
def a238x253 := children c238 8 (a238xS 0x7184683042d209)
def a238x254 := children c238 8 (a238xS 0x714468308b5e06)
def a238x255 := children c238 8 (a238xS 0x714468200b4206)
def a238x256 := children c238 8 (a238xS 0x715a0c200ba206)
def a238x257 := children c238 8 (a238xS 0x511a0c200ba606)
def a238x258 := children c238 8 (a238xS 0x14468200bb1c6)
def a238x259 := children c238 8 (a238xS 0x1c50c200b7dc6)
def a238x260 := children c238 8 (a238xS 0x1c468300a2dc6)
def a238x261 := children c238 8 (a238xS 0x711a0c02862e0e)
def a238x262 := children c238 8 (a238xS 0x1c468100a31c6)
def a238x263 := children c238 7 (a238xS 0x1c468028b79c2)
def a238x264 := children c238 7 (a238xS 0x511a090a589)
def a238x265 := children c238 7 (a238xS 0x1c468328b79c9)
def a238x266 := children c238 7 (a238xS 0x1c468228c41c9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x266h : A c238 7 a238x266 := start c238 (jx 15 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x265h : A c238 7 a238x265 := start c238 (jx 8 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x264h : A c238 7 a238x264 := start c238 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x263h : A c238 7 a238x263 := start c238 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x262h : A c238 8 a238x262 := start c238 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x261h : A c238 8 a238x261 := start c238 (jx 5 (jx 6 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x260h : A c238 8 a238x260 := start c238 (jx 2 (jx 1 (jx 1 (jx 2 (jx 2 (jx 5 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x259h : A c238 8 a238x259 := start c238 (jx 8 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x258h : A c238 8 a238x258 := start c238 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x257h : A c238 8 a238x257 := start c238 (jx 11 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x256h : A c238 8 a238x256 := start c238 (jx 14 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x255h : A c238 8 a238x255 := start c238 (jx 12 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x254h : A c238 8 a238x254 := start c238 (jx 12 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x253h : A c238 8 a238x253 := start c238 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x252h : A c238 8 a238x252 := start c238 (jx 4 (jx 3 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x251h : A c238 8 a238x251 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x250h : A c238 8 a238x250 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x249h : A c238 8 a238x249 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x248h : A c238 8 a238x248 := start c238 (jx 4 (jx 5 (jx 7 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x247h : A c238 8 a238x247 := start c238 (jx 7 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x246h : A c238 8 a238x246 := start c238 (jx 6 (jx 7 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x245h : A c238 8 a238x245 := start c238 (jx 4 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x244h : A c238 8 a238x244 := start c238 (jx 4 (jx 13 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x243h : A c238 8 a238x243 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x242h : A c238 8 a238x242 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x241h : A c238 8 a238x241 := start c238 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x240h : A c238 8 a238x240 := start c238 (jx 8 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x239h : A c238 8 a238x239 := start c238 (jx 4 (jx 7 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x238h : A c238 8 a238x238 := start c238 (jx 11 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x237h : A c238 8 a238x237 := start c238 (jx 4 (jx 5 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x236h : A c238 8 a238x236 := start c238 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x235h : A c238 8 a238x235 := start c238 (jx 10 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x234h : A c238 8 a238x234 := start c238 (jx 5 (jx 12 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x233h : A c238 8 a238x233 := start c238 (jx 8 (jx 3 (jx 4 (jx 4 (jx 3 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x232h : A c238 8 a238x232 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x231h : A c238 8 a238x231 := start c238 (jx 6 (jx 8 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x230h : A c238 8 a238x230 := start c238 (jx 7 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x229h : A c238 8 a238x229 := start c238 (jx 7 (jx 3 (jx 2 (jx 8 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x228h : A c238 8 a238x228 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x227h : A c238 8 a238x227 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x226h : A c238 8 a238x226 := start c238 (jx 15 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x225h : A c238 8 a238x225 := start c238 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x224h : A c238 8 a238x224 := start c238 (jx 9 (jx 4 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x223h : A c238 8 a238x223 := start c238 (jx 9 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x222h : A c238 8 a238x222 := start c238 (jx 6 (jx 3 (jx 6 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x221h : A c238 8 a238x221 := start c238 (jx 3 (jx 2 (jb 1 (jc a238x266h) (jx 8 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x220h : A c238 8 a238x220 := start c238 (jx 2 (jx 6 (jx 3 (jx 2 (jx 2 (jx 6 (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x219h : A c238 8 a238x219 := start c238 (jx 3 (jb 1 (jc a238x265h) (jx 1 (jx 1 (jx 2 (jx 4 (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x218h : A c238 8 a238x218 := start c238 (jx 5 (jx 5 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x217h : A c238 8 a238x217 := start c238 (jx 6 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x216h : A c238 8 a238x216 := start c238 (jx 10 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x215h : A c238 8 a238x215 := start c238 (jx 9 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x214h : A c238 8 a238x214 := start c238 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x213h : A c238 8 a238x213 := start c238 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x212h : A c238 8 a238x212 := start c238 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x211h : A c238 8 a238x211 := start c238 (jx 5 (jx 7 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x210h : A c238 8 a238x210 := start c238 (jx 4 (jx 6 (jx 6 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x209h : A c238 8 a238x209 := start c238 (jx 8 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x208h : A c238 8 a238x208 := start c238 (jx 9 (jx 8 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x207h : A c238 8 a238x207 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x206h : A c238 8 a238x206 := start c238 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x205h : A c238 8 a238x205 := start c238 (jx 9 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x204h : A c238 8 a238x204 := start c238 (jx 4 (jx 5 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x203h : A c238 8 a238x203 := start c238 (jx 6 (jx 5 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x202h : A c238 8 a238x202 := start c238 (jx 8 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x201h : A c238 8 a238x201 := start c238 (jx 11 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x200h : A c238 8 a238x200 := start c238 (jx 9 (jx 8 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x199h : A c238 8 a238x199 := start c238 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x198h : A c238 8 a238x198 := start c238 (jx 6 (jx 4 (jb 1 (jc a238x264h) (jx 5 (jx 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x197h : A c238 8 a238x197 := start c238 (jx 6 (jx 3 (jx 4 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x196h : A c238 8 a238x196 := start c238 (jx 7 (jx 12 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x195h : A c238 8 a238x195 := start c238 (jx 9 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x194h : A c238 8 a238x194 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x193h : A c238 8 a238x193 := start c238 (jx 9 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x192h : A c238 8 a238x192 := start c238 (jx 9 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x191h : A c238 8 a238x191 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x190h : A c238 8 a238x190 := start c238 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x189h : A c238 8 a238x189 := start c238 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x188h : A c238 8 a238x188 := start c238 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x187h : A c238 8 a238x187 := start c238 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x186h : A c238 8 a238x186 := start c238 (jx 9 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x185h : A c238 8 a238x185 := start c238 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x184h : A c238 8 a238x184 := start c238 (jx 11 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x183h : A c238 8 a238x183 := start c238 (jx 5 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x182h : A c238 8 a238x182 := start c238 (jx 18 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x181h : A c238 8 a238x181 := start c238 (jx 8 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x180h : A c238 8 a238x180 := start c238 (jx 5 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x179h : A c238 8 a238x179 := start c238 (jx 8 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x178h : A c238 8 a238x178 := start c238 (jx 16 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x177h : A c238 8 a238x177 := start c238 (jx 9 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x176h : A c238 8 a238x176 := start c238 (jx 18 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x175h : A c238 8 a238x175 := start c238 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x174h : A c238 8 a238x174 := start c238 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x173h : A c238 8 a238x173 := start c238 (jx 10 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x172h : A c238 8 a238x172 := start c238 (jx 10 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x171h : A c238 8 a238x171 := start c238 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x170h : A c238 8 a238x170 := start c238 (jx 11 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x169h : A c238 8 a238x169 := start c238 (jx 8 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x168h : A c238 8 a238x168 := start c238 (jx 6 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x167h : A c238 8 a238x167 := start c238 (jx 10 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x166h : A c238 8 a238x166 := start c238 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x165h : A c238 8 a238x165 := start c238 (jx 15 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x164h : A c238 8 a238x164 := start c238 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x163h : A c238 8 a238x163 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x162h : A c238 8 a238x162 := start c238 (jx 5 (jx 5 (jx 5 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x161h : A c238 8 a238x161 := start c238 (jx 3 (jb 1 (jc a238x263h) (jx 2 (jx 5 (jx 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x160h : A c238 8 a238x160 := start c238 (jx 8 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x159h : A c238 8 a238x159 := start c238 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x158h : A c238 8 a238x158 := start c238 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x157h : A c238 8 a238x157 := start c238 (jx 4 (jx 5 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x156h : A c238 8 a238x156 := start c238 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x155h : A c238 8 a238x155 := start c238 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x154h : A c238 8 a238x154 := start c238 (jx 8 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x153h : A c238 8 a238x153 := start c238 (jx 4 (jx 7 (jx 10 (jx 1 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x152h : A c238 8 a238x152 := start c238 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x151h : A c238 8 a238x151 := start c238 (jx 3 (jx 6 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x150h : A c238 8 a238x150 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x149h : A c238 8 a238x149 := start c238 (jx 9 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x148h : A c238 8 a238x148 := start c238 (jx 7 (jx 9 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x147h : A c238 8 a238x147 := start c238 (jx 9 (jx 10 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x146h : A c238 8 a238x146 := start c238 (jx 10 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x145h : A c238 8 a238x145 := start c238 (jx 8 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x144h : A c238 8 a238x144 := start c238 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x143h : A c238 8 a238x143 := start c238 (jx 8 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x142h : A c238 8 a238x142 := start c238 (jx 8 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x141h : A c238 8 a238x141 := start c238 (jx 9 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x140h : A c238 8 a238x140 := start c238 (jx 10 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x139h : A c238 8 a238x139 := start c238 (jx 6 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x138h : A c238 8 a238x138 := start c238 (jx 14 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x137h : A c238 8 a238x137 := start c238 (jx 6 (jx 6 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x136h : A c238 8 a238x136 := start c238 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x135h : A c238 8 a238x135 := start c238 (jx 11 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x134h : A c238 8 a238x134 := start c238 (jx 10 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x133h : A c238 8 a238x133 := start c238 (jx 14 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x132h : A c238 8 a238x132 := start c238 (jx 13 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x131h : A c238 8 a238x131 := start c238 (jx 9 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x130h : A c238 8 a238x130 := start c238 (jx 6 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x129h : A c238 8 a238x129 := start c238 (jx 10 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x128h : A c238 8 a238x128 := start c238 (jx 5 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x127h : A c238 8 a238x127 := start c238 (jx 24 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x126h : A c238 8 a238x126 := start c238 (jx 17 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x125h : A c238 8 a238x125 := start c238 (jx 9 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x124h : A c238 8 a238x124 := start c238 (jx 14 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x123h : A c238 9 a238x123 := start c238 (jx 8 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x122h : A c238 9 a238x122 := start c238 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x121h : A c238 9 a238x121 := start c238 (jx 9 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x120h : A c238 9 a238x120 := start c238 (jx 9 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x119h : A c238 9 a238x119 := start c238 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x118h : A c238 9 a238x118 := start c238 (jx 8 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x117h : A c238 9 a238x117 := start c238 (jx 1 (jx 3 (jx 5 (jx 5 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x116h : A c238 9 a238x116 := start c238 (jx 6 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x115h : A c238 9 a238x115 := start c238 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x114h : A c238 9 a238x114 := start c238 (jx 8 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x113h : A c238 9 a238x113 := start c238 (jx 3 (jx 1 (jx 8 (jx 2 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x112h : A c238 9 a238x112 := start c238 (jx 4 (jx 1 (jx 2 (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x111h : A c238 9 a238x111 := start c238 (jx 3 (jx 1 (jb 1 (jc a238x260h) (jb 1 (jc a238x261h) (jx 1 (jb 1 (jc a238x262h) (jx 1 (jx 4 (jx 2 (jx 2 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x110h : A c238 9 a238x110 := start c238 (jx 7 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x109h : A c238 9 a238x109 := start c238 (jx 4 (jx 4 (jx 2 (jx 3 (jx 7 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x108h : A c238 9 a238x108 := start c238 (jb 1 (jc a238x254h) (jx 3 (jb 1 (jc a238x255h) (jx 1 (jb 1 (jc a238x256h) (jx 2 (jb 1 (jc a238x257h) (jx 1 (jb 1 (jc a238x258h) (jb 1 (jc a238x259h) (jx 6 (jx 1 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x107h : A c238 9 a238x107 := start c238 (jx 12 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x106h : A c238 9 a238x106 := start c238 (jx 5 (jx 3 (jx 7 (jx 8 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x105h : A c238 9 a238x105 := start c238 (jx 2 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x104h : A c238 9 a238x104 := start c238 (jx 4 (jx 3 (jx 3 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x103h : A c238 9 a238x103 := start c238 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x102h : A c238 9 a238x102 := start c238 (jx 6 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x101h : A c238 9 a238x101 := start c238 (jx 7 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x100h : A c238 9 a238x100 := start c238 (jb 1 (jc a238x253h) (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x99h : A c238 9 a238x99 := start c238 (jb 1 (jc a238x252h) (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x98h : A c238 9 a238x98 := start c238 (jx 2 (jb 1 (jc a238x251h) (jx 6 (jx 1 (jx 2 (jx 3 (jx 2 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x97h : A c238 9 a238x97 := start c238 (jx 5 (jx 4 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x96h : A c238 9 a238x96 := start c238 (jx 2 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x95h : A c238 9 a238x95 := start c238 (jx 3 (jx 4 (jx 5 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x94h : A c238 9 a238x94 := start c238 (jb 1 (jc a238x250h) (jx 1 (jx 1 (jx 3 (jx 7 (jx 4 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x93h : A c238 9 a238x93 := start c238 (jx 2 (jx 1 (jx 2 (jx 4 (jx 1 (jx 2 (jx 3 (jx 2 (jx 2 (jx 4 (jx 1 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x92h : A c238 9 a238x92 := start c238 (jx 3 (jx 3 (jx 2 (jb 1 (jc a238x245h) (jx 1 (jx 1 (jx 2 (jb 1 (jc a238x246h) (jb 1 (jc a238x247h) (jx 1 (jb 1 (jc a238x248h) (jb 1 (jc a238x249h) (jx 5 (jx 2 (by decide +kernel)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x91h : A c238 9 a238x91 := start c238 (jx 2 (jx 2 (jx 2 (jb 1 (jc a238x243h) (jx 1 (jb 1 (jc a238x244h) (jx 1 (jx 1 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x90h : A c238 9 a238x90 := start c238 (jx 6 (jx 3 (jb 1 (jc a238x242h) (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x89h : A c238 9 a238x89 := start c238 (jx 8 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x88h : A c238 9 a238x88 := start c238 (jx 1 (jx 3 (jx 2 (jx 2 (jx 2 (jx 2 (jx 2 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x87h : A c238 9 a238x87 := start c238 (jx 3 (jx 3 (jx 2 (jx 1 (jb 1 (jc a238x241h) (jx 1 (jx 1 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x86h : A c238 9 a238x86 := start c238 (jx 1 (jx 1 (jx 3 (jx 2 (jb 1 (jc a238x238h) (jx 3 (jx 1 (jb 1 (jc a238x239h) (jx 3 (jx 2 (jb 1 (jc a238x240h) (jx 3 (jx 3 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x85h : A c238 9 a238x85 := start c238 (jb 1 (jc a238x233h) (jb 1 (jc a238x234h) (jb 1 (jc a238x235h) (jx 1 (jx 1 (jx 1 (jx 1 (jb 1 (jc a238x236h) (jx 2 (jb 1 (jc a238x237h) (jx 1 (jx 2 (jx 1 (jx 2 (jx 1 (by decide +kernel))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x84h : A c238 9 a238x84 := start c238 (jb 1 (jc a238x228h) (jx 3 (jx 3 (jx 2 (jb 1 (jc a238x229h) (jb 1 (jc a238x230h) (jx 2 (jx 1 (jb 1 (jc a238x231h) (jb 1 (jc a238x232h) (jx 3 (jx 3 (jx 5 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x83h : A c238 9 a238x83 := start c238 (jx 2 (jx 5 (jx 3 (jx 3 (jb 1 (jc a238x226h) (jx 3 (jb 1 (jc a238x227h) (jx 2 (jx 2 (jx 5 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x82h : A c238 9 a238x82 := start c238 (jx 3 (jb 1 (jc a238x224h) (jx 2 (jx 1 (jx 3 (jx 1 (jb 1 (jc a238x225h) (jx 2 (jx 3 (jx 3 (jx 2 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x81h : A c238 9 a238x81 := start c238 (jx 4 (jx 1 (jb 1 (jc a238x223h) (jx 2 (jx 1 (jx 1 (jx 1 (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x80h : A c238 9 a238x80 := start c238 (jb 1 (jc a238x216h) (jb 1 (jc a238x217h) (jx 2 (jx 2 (jx 2 (jb 1 (jc a238x218h) (jx 1 (jb 1 (jc a238x219h) (jb 1 (jc a238x220h) (jb 1 (jc a238x221h) (jb 1 (jc a238x222h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 3 (jx 2 (by decide +kernel))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x79h : A c238 9 a238x79 := start c238 (jx 4 (jx 3 (jx 3 (jx 1 (jx 2 (jx 6 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x78h : A c238 9 a238x78 := start c238 (jx 6 (jb 1 (jc a238x214h) (jx 2 (jb 1 (jc a238x215h) (jx 1 (jx 5 (jx 2 (jx 7 (jx 1 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x77h : A c238 9 a238x77 := start c238 (jx 1 (jx 1 (jb 1 (jc a238x206h) (jb 1 (jc a238x207h) (jx 3 (jx 2 (jx 1 (jb 1 (jc a238x208h) (jx 1 (jb 1 (jc a238x209h) (jx 1 (jb 1 (jc a238x210h) (jx 2 (jx 1 (jb 1 (jc a238x211h) (jx 2 (jb 1 (jc a238x212h) (jx 2 (jb 1 (jc a238x213h) (jx 3 (jx 1 (jx 2 (by decide +kernel)))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x76h : A c238 9 a238x76 := start c238 (jb 1 (jc a238x196h) (jb 1 (jc a238x197h) (jb 1 (jc a238x198h) (jb 1 (jc a238x199h) (jb 1 (jc a238x200h) (jx 1 (jb 1 (jc a238x201h) (jx 1 (jb 1 (jc a238x202h) (jx 1 (jb 1 (jc a238x203h) (jx 1 (jb 1 (jc a238x204h) (jb 1 (jc a238x205h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 2 (by decide +kernel))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x75h : A c238 9 a238x75 := start c238 (jx 3 (jx 1 (jb 1 (jc a238x191h) (jx 3 (jb 1 (jc a238x192h) (jb 1 (jc a238x193h) (jb 1 (jc a238x194h) (jx 2 (jx 1 (jx 2 (jx 3 (jb 1 (jc a238x195h) (jx 2 (jx 3 (jx 5 (by decide +kernel))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x74h : A c238 9 a238x74 := start c238 (jx 4 (jb 1 (jc a238x187h) (jb 1 (jc a238x188h) (jx 2 (jb 1 (jc a238x189h) (jx 2 (jb 1 (jc a238x190h) (jx 2 (jx 4 (jx 2 (jx 8 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x73h : A c238 9 a238x73 := start c238 (jx 5 (jx 7 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x72h : A c238 9 a238x72 := start c238 (jx 5 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x71h : A c238 9 a238x71 := start c238 (jx 9 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x70h : A c238 9 a238x70 := start c238 (jx 5 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x69h : A c238 9 a238x69 := start c238 (jx 3 (jx 12 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x68h : A c238 9 a238x68 := start c238 (jx 5 (jx 3 (jx 1 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x67h : A c238 9 a238x67 := start c238 (jx 5 (jx 1 (jx 2 (jx 2 (jb 1 (jc a238x185h) (jx 2 (jb 1 (jc a238x186h) (jx 1 (jx 7 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x66h : A c238 9 a238x66 := start c238 (jb 1 (jc a238x184h) (jx 1 (jx 3 (jx 1 (jx 3 (jx 1 (jx 3 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x65h : A c238 9 a238x65 := start c238 (jx 2 (jx 1 (jb 1 (jc a238x183h) (jx 3 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x64h : A c238 9 a238x64 := start c238 (jx 5 (jx 4 (jx 2 (jx 4 (jx 3 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x63h : A c238 9 a238x63 := start c238 (jb 1 (jc a238x182h) (jx 2 (jx 3 (jx 4 (jx 5 (jx 2 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x62h : A c238 9 a238x62 := start c238 (jx 5 (jx 3 (jx 2 (jb 1 (jc a238x181h) (jx 2 (jx 2 (jx 3 (jx 8 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x61h : A c238 9 a238x61 := start c238 (jx 7 (jx 2 (jx 2 (jx 2 (jx 1 (jx 1 (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x60h : A c238 9 a238x60 := start c238 (jx 4 (jx 5 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x59h : A c238 9 a238x59 := start c238 (jx 1 (jx 6 (jb 1 (jc a238x179h) (jx 2 (jx 1 (jb 1 (jc a238x180h) (jx 1 (jx 3 (jx 4 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x58h : A c238 9 a238x58 := start c238 (jx 5 (jx 6 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x57h : A c238 9 a238x57 := start c238 (jx 6 (jx 2 (jx 2 (jx 5 (jx 9 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x56h : A c238 9 a238x56 := start c238 (jx 2 (jx 1 (jx 3 (jx 2 (jx 6 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x55h : A c238 9 a238x55 := start c238 (jx 3 (jx 4 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x54h : A c238 9 a238x54 := start c238 (jx 3 (jx 2 (jx 2 (jb 1 (jc a238x176h) (jx 1 (jx 2 (jb 1 (jc a238x177h) (jx 2 (jx 2 (jx 3 (jb 1 (jc a238x178h) (jx 1 (jx 2 (jx 6 (by decide +kernel)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x53h : A c238 9 a238x53 := start c238 (jx 4 (jx 1 (jx 3 (jx 1 (jx 1 (jx 1 (jx 1 (jx 1 (jx 1 (jx 3 (jx 1 (jx 4 (jx 5 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x52h : A c238 9 a238x52 := start c238 (jx 13 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x51h : A c238 9 a238x51 := start c238 (jx 6 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x50h : A c238 9 a238x50 := start c238 (jx 2 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x49h : A c238 9 a238x49 := start c238 (jx 2 (jx 6 (jx 1 (jx 5 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x48h : A c238 9 a238x48 := start c238 (jx 3 (jx 5 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x47h : A c238 9 a238x47 := start c238 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x46h : A c238 9 a238x46 := start c238 (jx 3 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x45h : A c238 9 a238x45 := start c238 (jx 2 (jx 1 (jx 5 (jx 4 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x44h : A c238 9 a238x44 := start c238 (jx 2 (jx 3 (jx 2 (jx 1 (jx 1 (jb 1 (jc a238x174h) (jb 1 (jc a238x175h) (jx 4 (jx 4 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x43h : A c238 9 a238x43 := start c238 (jx 1 (jx 4 (jx 3 (jb 1 (jc a238x171h) (jx 2 (jx 2 (jb 1 (jc a238x172h) (jx 1 (jb 1 (jc a238x173h) (jx 1 (jx 5 (jx 3 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x42h : A c238 9 a238x42 := start c238 (jx 4 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x41h : A c238 9 a238x41 := start c238 (jx 7 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x40h : A c238 9 a238x40 := start c238 (jb 1 (jc a238x169h) (jx 1 (jx 1 (jx 3 (jx 3 (jb 1 (jc a238x170h) (jx 3 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x39h : A c238 9 a238x39 := start c238 (jb 1 (jc a238x167h) (jx 2 (jx 3 (jx 2 (jx 1 (jb 1 (jc a238x168h) (jx 2 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x38h : A c238 9 a238x38 := start c238 (jx 3 (jx 7 (jb 1 (jc a238x166h) (jx 2 (jx 2 (jx 5 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x37h : A c238 9 a238x37 := start c238 (jx 5 (jx 3 (jx 1 (jx 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x36h : A c238 9 a238x36 := start c238 (jb 1 (jc a238x158h) (jx 4 (jx 2 (jb 1 (jc a238x159h) (jx 2 (jb 1 (jc a238x160h) (jb 1 (jc a238x161h) (jb 1 (jc a238x162h) (jb 1 (jc a238x163h) (jb 1 (jc a238x164h) (jx 1 (jb 1 (jc a238x165h) (jx 4 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x35h : A c238 9 a238x35 := start c238 (jx 4 (jx 6 (jx 3 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x34h : A c238 9 a238x34 := start c238 (jx 1 (jb 1 (jc a238x156h) (jx 2 (jx 1 (jx 2 (jx 1 (jb 1 (jc a238x157h) (jx 5 (jx 3 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x33h : A c238 9 a238x33 := start c238 (jx 2 (jx 3 (jx 3 (jx 1 (jx 1 (jb 1 (jc a238x153h) (jx 1 (jb 1 (jc a238x154h) (jx 1 (jb 1 (jc a238x155h) (jx 4 (jx 3 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x32h : A c238 9 a238x32 := start c238 (jb 1 (jc a238x147h) (jx 1 (jb 1 (jc a238x148h) (jx 1 (jb 1 (jc a238x149h) (jx 1 (jx 1 (jx 1 (jb 1 (jc a238x150h) (jx 1 (jb 1 (jc a238x151h) (jx 1 (jb 1 (jc a238x152h) (jx 2 (jx 3 (jx 1 (by decide +kernel)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x31h : A c238 9 a238x31 := start c238 (jx 4 (jx 2 (jx 3 (jx 1 (jx 2 (jx 2 (jx 2 (jx 2 (jx 4 (jx 6 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x30h : A c238 9 a238x30 := start c238 (jx 6 (jx 1 (jx 2 (jx 2 (jx 4 (jx 3 (jx 7 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x29h : A c238 9 a238x29 := start c238 (jx 2 (jb 1 (jc a238x146h) (jx 2 (jx 3 (jx 3 (jx 4 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x28h : A c238 9 a238x28 := start c238 (jx 1 (jx 3 (jx 3 (jx 5 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x27h : A c238 9 a238x27 := start c238 (jx 3 (jx 2 (jx 1 (jb 1 (jc a238x140h) (jx 1 (jx 1 (jx 2 (jb 1 (jc a238x141h) (jx 1 (jx 2 (jb 1 (jc a238x142h) (jx 1 (jb 1 (jc a238x143h) (jb 1 (jc a238x144h) (jb 1 (jc a238x145h) (jx 4 (jx 1 (jx 5 (by decide +kernel)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x26h : A c238 9 a238x26 := start c238 (jx 4 (jb 1 (jc a238x135h) (jx 3 (jb 1 (jc a238x136h) (jx 2 (jb 1 (jc a238x137h) (jx 1 (jb 1 (jc a238x138h) (jx 4 (jx 2 (jx 3 (jb 1 (jc a238x139h) (jx 4 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x25h : A c238 9 a238x25 := start c238 (jx 4 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x24h : A c238 9 a238x24 := start c238 (jx 7 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x23h : A c238 9 a238x23 := start c238 (jx 2 (jx 4 (jx 4 (jx 1 (jx 2 (jx 1 (jb 1 (jc a238x134h) (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x22h : A c238 9 a238x22 := start c238 (jx 7 (jx 6 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x21h : A c238 9 a238x21 := start c238 (jx 1 (jb 1 (jc a238x132h) (jb 1 (jc a238x133h) (jx 2 (jx 3 (jx 6 (jx 1 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x20h : A c238 9 a238x20 := start c238 (jx 1 (jx 5 (jx 1 (jb 1 (jc a238x131h) (jx 4 (jx 2 (jx 3 (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x19h : A c238 9 a238x19 := start c238 (jx 9 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x18h : A c238 9 a238x18 := start c238 (jx 5 (jx 5 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x17h : A c238 9 a238x17 := start c238 (jx 1 (jx 3 (jx 3 (jx 2 (jb 1 (jc a238x128h) (jb 1 (jc a238x129h) (jb 1 (jc a238x130h) (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x16h : A c238 9 a238x16 := start c238 (jx 8 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x15h : A c238 9 a238x15 := start c238 (jx 4 (jx 2 (jx 3 (jx 3 (jx 10 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x14h : A c238 9 a238x14 := start c238 (jx 3 (jx 5 (jx 1 (jx 1 (jx 1 (jx 4 (jx 3 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x13h : A c238 9 a238x13 := start c238 (jb 1 (jc a238x126h) (jb 1 (jc a238x127h) (jx 1 (jx 1 (jx 1 (jx 3 (jx 4 (jx 4 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x12h : A c238 9 a238x12 := start c238 (jx 4 (jx 4 (jx 1 (jx 1 (jx 3 (jx 5 (jx 5 (jx 3 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x11h : A c238 9 a238x11 := start c238 (jx 4 (jx 1 (jx 2 (jx 4 (jx 4 (jx 9 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x10h : A c238 9 a238x10 := start c238 (jx 4 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x9h : A c238 9 a238x9 := start c238 (jx 2 (jx 5 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x8h : A c238 9 a238x8 := start c238 (jx 2 (jx 4 (jb 1 (jc a238x124h) (jx 1 (jx 1 (jx 1 (jx 1 (jb 1 (jc a238x125h) (jx 5 (jx 1 (jx 2 (jx 2 (jx 6 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x7h : A c238 9 a238x7 := start c238 (jx 4 (jx 1 (jx 1 (jx 1 (jx 1 (jx 2 (jx 3 (jx 3 (jx 10 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x6h : A c238 10 a238x6 := start c238 (jb 1 (jc a238x103h) (jb 1 (jc a238x104h) (jx 1 (jb 1 (jc a238x105h) (jx 1 (jb 1 (jc a238x106h) (jb 1 (jc a238x107h) (jb 1 (jc a238x108h) (jb 1 (jc a238x109h) (jb 1 (jc a238x110h) (jx 3 (jb 1 (jc a238x111h) (jb 1 (jc a238x112h) (jb 1 (jc a238x113h) (jb 1 (jc a238x114h) (jb 1 (jc a238x115h) (jb 1 (jc a238x116h) (jb 1 (jc a238x117h) (jb 1 (jc a238x118h) (jb 1 (jc a238x119h) (jb 1 (jc a238x120h) (jb 1 (jc a238x121h) (jx 2 (jx 1 (jb 1 (jc a238x122h) (jb 1 (jc a238x123h) (jx 2 (jx 2 (jx 2 (jx 2 (by decide +kernel)))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x5h : A c238 10 a238x5 := start c238 (jb 1 (jc a238x74h) (jb 1 (jc a238x75h) (jb 1 (jc a238x76h) (jb 1 (jc a238x77h) (jb 1 (jc a238x78h) (jx 1 (jb 1 (jc a238x79h) (jb 1 (jc a238x80h) (jb 1 (jc a238x81h) (jb 1 (jc a238x82h) (jb 1 (jc a238x83h) (jb 1 (jc a238x84h) (jb 1 (jc a238x85h) (jb 1 (jc a238x86h) (jb 1 (jc a238x87h) (jb 1 (jc a238x88h) (jb 1 (jc a238x89h) (jb 1 (jc a238x90h) (jb 1 (jc a238x91h) (jb 1 (jc a238x92h) (jb 1 (jc a238x93h) (jb 1 (jc a238x94h) (jb 1 (jc a238x95h) (jb 1 (jc a238x96h) (jb 1 (jc a238x97h) (jb 1 (jc a238x98h) (jb 1 (jc a238x99h) (jb 1 (jc a238x100h) (jb 1 (jc a238x101h) (jx 1 (jb 1 (jc a238x102h) (jx 1 (by decide +kernel)))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x4h : A c238 10 a238x4 := start c238 (jb 1 (jc a238x53h) (jb 1 (jc a238x54h) (jb 1 (jc a238x55h) (jb 1 (jc a238x56h) (jb 1 (jc a238x57h) (jx 1 (jb 1 (jc a238x58h) (jb 1 (jc a238x59h) (jb 1 (jc a238x60h) (jb 1 (jc a238x61h) (jb 1 (jc a238x62h) (jb 1 (jc a238x63h) (jb 1 (jc a238x64h) (jb 1 (jc a238x65h) (jb 1 (jc a238x66h) (jx 1 (jx 1 (jb 1 (jc a238x67h) (jb 1 (jc a238x68h) (jb 1 (jc a238x69h) (jb 1 (jc a238x70h) (jb 1 (jc a238x71h) (jb 1 (jc a238x72h) (jb 1 (jc a238x73h) (jx 1 (jx 2 (jx 2 (by decide +kernel))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x3h : A c238 10 a238x3 := start c238 (jb 1 (jc a238x51h) (jx 1 (jb 1 (jc a238x52h) (jx 1 (jx 1 (jx 2 (jx 2 (jx 3 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x2h : A c238 10 a238x2 := start c238 (jb 1 (jc a238x26h) (jb 1 (jc a238x27h) (jb 1 (jc a238x28h) (jb 1 (jc a238x29h) (jb 1 (jc a238x30h) (jb 1 (jc a238x31h) (jb 1 (jc a238x32h) (jb 1 (jc a238x33h) (jb 1 (jc a238x34h) (jx 1 (jb 1 (jc a238x35h) (jb 1 (jc a238x36h) (jb 1 (jc a238x37h) (jb 1 (jc a238x38h) (jb 1 (jc a238x39h) (jb 1 (jc a238x40h) (jb 1 (jc a238x41h) (jb 1 (jc a238x42h) (jb 1 (jc a238x43h) (jb 1 (jc a238x44h) (jb 1 (jc a238x45h) (jb 1 (jc a238x46h) (jb 1 (jc a238x47h) (jb 1 (jc a238x48h) (jb 1 (jc a238x49h) (jb 1 (jc a238x50h) (jx 1 (jx 2 (jx 1 (by decide +kernel))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x1h : A c238 10 a238x1 := start c238 (jb 1 (jc a238x7h) (jb 1 (jc a238x8h) (jb 1 (jc a238x9h) (jb 1 (jc a238x10h) (jb 1 (jc a238x11h) (jb 1 (jc a238x12h) (jb 1 (jc a238x13h) (jb 1 (jc a238x14h) (jb 1 (jc a238x15h) (jb 1 (jc a238x16h) (jb 1 (jc a238x17h) (jb 1 (jc a238x18h) (jb 1 (jc a238x19h) (jb 1 (jc a238x20h) (jb 1 (jc a238x21h) (jb 1 (jc a238x22h) (jb 1 (jc a238x23h) (jb 1 (jc a238x24h) (jb 1 (jc a238x25h) (jx 1 (jx 2 (jx 2 (jx 4 (by decide +kernel))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238x0h : A c238 11 a238x0 := start c238 (jb 1 (jc a238x1h) (jb 1 (jc a238x2h) (jb 1 (jc a238x3h) (jb 1 (jc a238x4h) (jb 1 (jc a238x5h) (jb 1 (jc a238x6h) (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v238 : valid c238  := rootCached a238x0h
theorem h238 : SubLB 68702961663 11 := bound v238 (lc h233 (lc h232 (lc h228 (lc h227 (lc h231 (lc h226 (lc h202 (lc h201 (lc h200 (lc h199 (lc h198 (lc h197 (lc h196 (lc h195 (lc h194 (lc h193 (lc h192 (lc h191 (lc h190 (lc h189 (lc h104 (lc h145 (lc h144 (lc h143 (lc h142 (lc h141 (lc h103 (lc h140 (lc h139 (lc h138 (lc h137 (lc h136 (lc h135 (lc h134 (lc h65 (lc h64 (lc h63 (lc h62 (lc h61 (lc h60 (lc h59 (lc h58 (lc h57 (lc h56 (lc h55 (lc h54 (lc h53 (lc h52 (lc h51 (lc h50 (lc h49 (lc h48 (lc h47 (lc h46 (lc h45 (lc h44 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h22 (lc h21 (lc h20 sbn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def c239 := cfg 67662512127 11 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160 22515432112225416692730880057224922174323927704441378020070544104965257653055339952407290360080686776021508388427808 [(66588503998,11),(33294251999,11),(67662508095,10),(65514495869,10),(59070447095,10),(16777215,10),(66588503936,9),(66588500030,9),(65498505085,9),(64440487740,9),(57996438966,9),(50466061295,9),(49404373934,9),(33294251968,9),(33294250015,9),(31146235741,9),(24702186967,9),(16110121935,9),(16510910,9),(14646775,9),(8255455,9),(64440487680,8),(64440483900,8),(64424759100,8),(57996438912,8),(49404373888,8),(49404370990,8),(49392315310,8),(32220243840,8),(31146235712,8),(31146233885,8),(31138633565,8),(24702186944,8),(16110121920,8),(16110120975,8),(16106189775,8),(15978300,8),(14380470,8),(12250030,8),(7989150,8),(7722845,8),(6125015,8),(3994575,8),(64424759040,7),(64424755260,7),(49392315264,7),(49392312366,7),(47256357632,7),(47256354860,7),(31138633536,7),(31138631709,7),(30072227584,7),(23628178816,7),(16106189760,7),(16106188815,7),(15036113792,7),(13962105664,7),(13962104845,7),(14380416,7),(12249984,7),(7456540,7),(6124992,7),(5858710,7),(3994560,7)]
def a239xW : List W := [word 63 0x7fffffffff 0x7003801c00e007003801c00e007003801c00e007003801c00e007 0x40040041001040041040040040040040000000000000041000041000041000040000000000040000000001000000000 0,word 4032 0xffffffffffffffff8000000000 0x80040020010008004002001000800400200100080040020010008 0x40001000001001001001000000000000001000001000001000001000000000001000000000040000001000 0,word 0x3f000 0x7fffffffff00000000000000000000000000 0x7003801c00e007003801c00e007003801c00e007003801c00e0070 0 0,word 0xfc0000 0xffffffffffffffff800000000000000000000000000000000000 0x800400200100080040020010008004002001000800400200100080 0x1040001040001041040000000000040000040000040000040000000000000000040001000000000000 0,word 0x80082082 0x1fff0000000000000 0x2911488a445222911488a445222911488a445222911488a44522291 0x1000041000000041041040001040001000001000000041040000000041040000000040000000041000000040000 0,word 0x100104104 0x1fff0000003ffe00000000000000000000000000000 0x40a205102881440a205102881440a205102881440a205102881440a 0 0,word 0x200208208 0x1fff0000003ffe00000000000000000000003ffe0000000003ffe000 0x200100080040020010008004002001000800400200100080040020 0x1040001000000001000000000000000040000040000001000000000001000000040001000000001000000001000000 0,word 0x400410410 0x7ffc00000000000000000000007ffc0000000000000000000 0x8444222111088844422211108884442221110888444222111088844 0x40000040041041040000001041040001000001000041040000000041040000000000040000001040000000000000000 0,word 4095 0xffffffffffffffffffffffffff 0xf007803c01e00f007803c01e00f007803c01e00f007803c01e00f 0 0,word 0x3f03f 0x7fffffffff00000000000000007fffffffff 0x7703b81dc0ee07703b81dc0ee07703b81dc0ee07703b81dc0ee077 0 0,word 0x100104fc4 0x1fff0000003ffe000ffffffffffffffff8000000000 0x40a205102881440a205102881440a205102881440a205102881440a 0 0,word 0x200208fc8 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x2801400a005002801400a005002801400a005002801400a0050028 0 0,word 0x200208fff 0x1fff0000003ffe0000000000000000ffffffffffffffffffffffffff 0x2f01780bc05e02f01780bc05e02f01780bc05e02f01780bc05e02f 0 0,word 32768 0 0x200100080040020010008004002001000800400200100080040020 0 0,word 0xfff000 0xffffffffffffffffffffffffff00000000000000000000000000 0xf007803c01e00f007803c01e00f007803c01e00f007803c01e00f0 0 0,word 0x10013f104 0x1fff0007fffffffff00000000000000000000000000 0x47a23d11e88f447a23d11e88f447a23d11e88f447a23d11e88f447a 0 0,word 16384 0x3ffe00000000000000000000000000000 0 0 0,word 0x200fc8208 0x1fffffffffffffffffff80000000000000003ffe0000000003ffe000 0xa005002801400a005002801400a005002801400a005002801400a0 0 0,word 0x180186186 0x1fff0000003ffe0000000000001fff0000000000000 0x69b34d9a6cd3669b34d9a6cd3669b34d9a6cd3669b34d9a6cd3669b 0 0,word 0x30030c30c 0x1fff0000003ffffff0000003ffe0000000003ffe0000000003ffe000 0x42a21510a885442a21510a885442a21510a885442a21510a885442a 0 0,word 0xfc003f 0xffffffffffffffff800000000000000000000000007fffffffff 0x87043821c10e087043821c10e087043821c10e087043821c10e087 0x40000040000040040000000000000000000000000000000000000000000000000000000000000000 0,word 0x10010413f 0x1fff0000003ffe00000000000000000007fffffffff 0x40f207903c81e40f207903c81e40f207903c81e40f207903c81e40f 0 0,word 0x20020823f 0x1fff0000003ffe00000000000000000000003ffe0000007fffffffff 0x27013809c04e027013809c04e027013809c04e027013809c04e027 0x40001000000001000000000000000000000000000001000000000001000000000000000000000000000000000000 0,word 0x3ffc0 0x7fffffffffffffffffffffffff8000000000 0x7803c01e00f007803c01e00f007803c01e00f007803c01e00f0078 0 0,word 0xfc0000000 0x1fff0000000000000000000000000000000000000000000000000000 0x1f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00 0x41041041000000000000000000000001041041041000000000000000000000001041000000000000000000040000000 0,word 0x400410fd0 0x7ffc0000000000000000000ffffffffffffffff8000000000 0x84c426213109884c426213109884c426213109884c426213109884c 0x40001000000001001000000000000000001000000000001000000000000000000000000000000000000000 0,word 0x480492fd2 0x7ffc0000000000000000000ffffffffffffffff8000000000 0xadd56eab755baadd56eab755baadd56eab755baadd56eab755baadd 0x40000000000001000000000000000000000000000000000000000000000000000000000000000000000000 0,word 0x600618fd8 0x1fff0007fffffe0000000000000000ffffffffffffffff8003ffe000 0x86c43621b10d886c43621b10d886c43621b10d886c43621b10d886c 0 0,word 0x10013f13f 0x1fff0007fffffffff00000000000000007fffffffff 0x47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f 0 0,word 33024 0 0x2801400a005002801400a005002801400a005002801400a0050028 0 0,word 0x30033ffcc 0x1fff0000003ffffff0007fffffffffffffffffffffffff8003ffe000 0x47a23d11e88f447a23d11e88f447a23d11e88f447a23d11e88f447a 0 0,word 0xfc0082082 0x1fff000000000000000000000000000000000001fff0000000000000 0x1f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91 0x1000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000 0,word 0xdc0df7037 0xffffffc001ffffffffffffffff00000000000000007ffc001fff 0x1fd7febff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7 0 0,word 0xfc0208fc8 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x1f28f947ca3e51f28f947ca3e51f28f947ca3e51f28f947ca3e51f28 0 0,word 0x28028afca 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x2b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b9 0 0,word 0x20023ffc8 0x1fff0000003ffe0000007fffffffffffffffffffffffff8003ffe000 0x7803c01e00f007803c01e00f007803c01e00f007803c01e00f0078 0 0,word 0x30030cfcc 0x1fff0000003ffffff0000003ffe000ffffffffffffffff8003ffe000 0x42a21510a885442a21510a885442a21510a885442a21510a885442a 0 0,word 0xfc00820bf 0x1fff000000000000000000000000000000000001fff0007fffffffff 0x1f97fcbfe5ff2ff97fcbfe5ff2ff97fcbfe5ff2ff97fcbfe5ff2ff97 0 0,word 0xf7df7d 0xfffffffffffffffffffffffffffffffffffe000fffffffffffff 0x6e03701b80dc06e03701b80dc06e03701b80dc06e03701b80dc06e 0 0x1000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000,word 0x500514514 0x7ffc001fff0000003ffe0000007ffc0000000000000000000 0xc4e627313989cc4e627313989cc4e627313989cc4e627313989cc4e 0 0,word 0x600618618 0x1fff0007fffffe00000000000000000007fffffe0000000003ffe000 0x86443221910c886443221910c886443221910c886443221910c8864 0 0,word 0xfc0fc0fff 0x1fffffffffffffffffff8000000000ffffffffffffffffffffffffff 0x1f8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8f 0 0,word 0xec0efbefb 0x1ffffffffffffe000ffffffc001fffffffffffffffffffffffffffff 0x1bf5dfaefd77ebbf5dfaefd77ebbf5dfaefd77ebbf5dfaefd77ebbf5 0 0,word 260 0 0xa005002801400a005002801400a005002801400a005002801400a 0 0,word 0xfc028afca 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x1fb9fdcfee7f73fb9fdcfee7f73fb9fdcfee7f73fb9fdcfee7f73fb9 0 0,word 0x480492492 0x7ffc00000000000000000000007ffc001fff0000000000000 0xad556aab555aaad556aab555aaad556aab555aaad556aab555aaad5 0x41000000000001040000000000000000000000000000000000000000000000000000000000000000000000 0,word 256 0 0x80040020010008004002001000800400200100080040020010008 0 0,word 98304 0 0x6003001800c006003001800c006003001800c006003001800c0060 0 0,word 0x100fc4104 0xffffffffffffffff8003ffe00000000000000000000000000000 0x48a245122891448a245122891448a245122891448a245122891448a 0 0,word 0x200fc823f 0x1fffffffffffffffffff80000000000000003ffe0000007fffffffff 0xa7053829c14e0a7053829c14e0a7053829c14e0a7053829c14e0a7 0 0,word 0xfc0104104 0x1fff0000000001fff0000003ffe00000000000000000000000000000 0x1f0af857c2be15f0af857c2be15f0af857c2be15f0af857c2be15f0a 0 0,word 0x200fff208 0x1fffffffffffffffffffffffffffff0000003ffe0000000003ffe000 0xf007803c01e00f007803c01e00f007803c01e00f007803c01e00f0 0 0,word 0xfc0410410 0x1fff0007ffc00000000000000000000007ffc0000000000000000000 0x1f44fa27d13e89f44fa27d13e89f44fa27d13e89f44fa27d13e89f44 0x40000040000000000000000000000001000001000000000000000000000000000000000000000000000000000000000 0,word 0x200fc8fc8 0x1fffffffffffffffffff8000000000ffffffffffffffff8003ffe000 0xa805402a01500a805402a01500a805402a01500a805402a01500a8 0 0,word 0x8008a082 0x1fff0000000000000 0x2b11588ac45622b11588ac45622b11588ac45622b11588ac45622b1 0 0,word 0x300fcc30c 0x1fffffffffffffffffff8003ffe0000000003ffe0000000003ffe000 0x4aa25512a89544aa25512a89544aa25512a89544aa25512a89544aa 0 0,word 0x600fd8618 0x1fffffffffffffffffff80000000000007fffffe0000000003ffe000 0x8e447223911c88e447223911c88e447223911c88e447223911c88e4 0 0,word 0x80082fc2 0xffffffffffffffff8000000000 0x29914c8a6453229914c8a6453229914c8a6453229914c8a64532299 0x40000000001001000001000000000000000000001000000000001000000000000000000000000000000000 0,word 0x400fd0410 0xffffffffffffffff80000000000007ffc0000000000000000000 0x8c446223111888c446223111888c446223111888c446223111888c4 0x1040000000001040000000000000040000000000040000000000000000000000040000000000000000 0,word 4 0 0x20010008004002001000800400200100080040020010008004002 0x40040041001040041040040040040040000000000000041000041000041000040000000000040000000001000000000 0]
def a239xS := state a239xW [0x8a38a38a28618a18628a18618618618628a28e28a2861861861862861861861862862861861861821860861860820820,0x8638638618608618218618218218218228a28e28a2861820861821861820861822862861861821821860860860820820,0x8a38638a18618a18618a18618618618628a28e28a2861860861862861860861862862861861861821860861860820820,0x8628628618618a28a28a28a18628a28a18618a18618a18618a18628a18618a1861821861861861861861861820820820,0x8228228208608628618628618228628618618a18618a18208a18218a18208a1821821861861821861861860820820820,0x8628628618218a18a28a28a08618a28a18618a18618a08618a18628a08618a1861821861861861861861861820820820,0x8228628218208618628a28a08218628a08618a08618608218a18628608218a1861821821861860821861861820820820,0x8628618618618a28a28a28a18628a28a18608a18608a18618a18628a18618a1861821861861861861861861820820820,0x8628228608618a28a18a28a18628a28a18618a18618a18608a18628a18608a1861821861861861861861861820820820,0x8628628618618a18628a18618618618618618a1861861861861862861861861861821861861861821860861820820820,0x8228228208608618218618218218218218618a1861861820861821861820861821821861861821821860860820820820,0x8628628618a18a28628a28628628628618618a18618628618628628628618628618218618628618218608a1820821820,0x8228228208a08628218628228228228218618a18618628208628218628208628218218618628218218608a0820821820,0x8a28a28a28628e18a38e18a18a18a18a18618a18618618a28618a38618a28618a18218618618a1821860862820820820]
def a239x0 := [0x71851030810220,0x71851180810223,0x71851180c10229,0x71851180c2022b,0x71851180c2062d,0x1c61446030810269].map a239xS
def a239x1 := children c239 10 (a239xS 0x71851030810220)
def a239x2 := children c239 10 (a239xS 0x71851180810223)
def a239x3 := children c239 10 (a239xS 0x71851180c10229)
def a239x4 := children c239 10 (a239xS 0x71851180c2022b)
def a239x5 := children c239 10 (a239xS 0x71851180c2062d)
def a239x6 := children c239 10 (a239xS 0x1c61446030810269)
def a239x7 := children c239 9 (a239xS 0x71851030802201)
def a239x8 := children c239 9 (a239xS 0x71851030402601)
def a239x9 := children c239 9 (a239xS 0x71851030422600)
def a239x10 := children c239 9 (a239xS 0x1c61440c10802641)
def a239x11 := children c239 9 (a239xS 0x71851020405201)
def a239x12 := children c239 9 (a239xS 0x71840c20455600)
def a239x13 := children c239 9 (a239xS 0x1c61030811405641)
def a239x14 := children c239 9 (a239xS 0x1c510308159c0)
def a239x15 := children c239 9 (a239xS 0x71851030025e00)
def a239x16 := children c239 9 (a239xS 0x71840c20052a00)
def a239x17 := children c239 9 (a239xS 0x1c51030802dc0)
def a239x18 := children c239 9 (a239xS 0x71851010023a00)
def a239x19 := children c239 9 (a239xS 0x1c61030401424240)
def a239x20 := children c239 9 (a239xS 0x71840c10023e00)
def a239x21 := children c239 9 (a239xS 0x1c510204045c0)
def a239x22 := children c239 9 (a239xS 0x71830810054a00)
def a239x23 := children c239 9 (a239xS 0x71030810054e00)
def a239x24 := children c239 9 (a239xS 0x71851180802204)
def a239x25 := children c239 9 (a239xS 0x71851180402604)
def a239x26 := children c239 9 (a239xS 0x71851180422603)
def a239x27 := children c239 9 (a239xS 0x1c61446010802644)
def a239x28 := children c239 9 (a239xS 0x1c61180811405644)
def a239x29 := children c239 9 (a239xS 0x1c511808159c3)
def a239x30 := children c239 9 (a239xS 0x71446020405a04)
def a239x31 := children c239 9 (a239xS 0x71851180025e03)
def a239x32 := children c239 9 (a239xS 0x1c51180802dc3)
def a239x33 := children c239 9 (a239xS 0x18511808065c3)
def a239x34 := children c239 9 (a239xS 0x61446020076606)
def a239x35 := children c239 9 (a239xS 0x1c61180401424243)
def a239x36 := children c239 9 (a239xS 0x1c61180403dc3)
def a239x37 := children c239 9 (a239xS 0x71846010023e03)
def a239x38 := children c239 9 (a239xS 0x71846010053e03)
def a239x39 := children c239 9 (a239xS 0x1c61180401423e43)
def a239x40 := children c239 9 (a239xS 0x1c61420407dc3)
def a239x41 := children c239 9 (a239xS 0x71980810054a03)
def a239x42 := children c239 9 (a239xS 0x71180810054e03)
def a239x43 := children c239 9 (a239xS 0x61180810059e03)
def a239x44 := children c239 9 (a239xS 0x61180810079e06)
def a239x45 := children c239 9 (a239xS 0x5118081007a206)
def a239x46 := children c239 9 (a239xS 0x7185118040a603)
def a239x47 := children c239 9 (a239xS 0x7184602040aa03)
def a239x48 := children c239 9 (a239xS 0x71851180c0220a)
def a239x49 := children c239 9 (a239xS 0x1c6118040c1c9)
def a239x50 := children c239 9 (a239xS 0x7184601005c209)
def a239x51 := children c239 9 (a239xS 0x1c61430407dc9)
def a239x52 := children c239 9 (a239xS 0x71980c10054a09)
def a239x53 := children c239 9 (a239xS 0x71180c10054e09)
def a239x54 := children c239 9 (a239xS 0x71851180c0260c)
def a239x55 := children c239 9 (a239xS 0x71851180c2260b)
def a239x56 := children c239 9 (a239xS 0x1c6144603080264c)
def a239x57 := children c239 9 (a239xS 0x7185118080520c)
def a239x58 := children c239 9 (a239xS 0x7184603085560b)
def a239x59 := children c239 9 (a239xS 0x1c61180c2140564c)
def a239x60 := children c239 9 (a239xS 0x1c51180c259cb)
def a239x61 := children c239 9 (a239xS 0x71446030805a0c)
def a239x62 := children c239 9 (a239xS 0x71851180023a0b)
def a239x63 := children c239 9 (a239xS 0x1c61180c0142424b)
def a239x64 := children c239 9 (a239xS 0x71846030023e0b)
def a239x65 := children c239 9 (a239xS 0x1c511808045cb)
def a239x66 := children c239 9 (a239xS 0x1c6103080c9cb)
def a239x67 := children c239 9 (a239xS 0x71980c20054a0b)
def a239x68 := children c239 9 (a239xS 0x71180c20054e0b)
def a239x69 := children c239 9 (a239xS 0x71851180c25e0d)
def a239x70 := children c239 9 (a239xS 0x71846030852a0d)
def a239x71 := children c239 9 (a239xS 0x1c51180c22dcd)
def a239x72 := children c239 9 (a239xS 0x71851180423a0d)
def a239x73 := children c239 9 (a239xS 0x1c61180c1142424d)
def a239x74 := children c239 9 (a239xS 0x71846030423e0d)
def a239x75 := children c239 9 (a239xS 0x1c61180c11423e4d)
def a239x76 := children c239 9 (a239xS 0x1c511808145cd)
def a239x77 := children c239 9 (a239xS 0x1c61430817dcd)
def a239x78 := children c239 9 (a239xS 0x1c6103081c9cd)
def a239x79 := children c239 9 (a239xS 0x185103081d1cd)
def a239x80 := children c239 9 (a239xS 0x71980c20454a0d)
def a239x81 := children c239 9 (a239xS 0x71180c20454e0d)
def a239x82 := children c239 9 (a239xS 0x61180c20459e0d)
def a239x83 := children c239 9 (a239xS 0x71851180c1a60d)
def a239x84 := children c239 9 (a239xS 0x1c6144603080224a)
def a239x85 := children c239 9 (a239xS 0x1c6144603040264a)
def a239x86 := children c239 9 (a239xS 0x1c61446030422649)
def a239x87 := children c239 9 (a239xS 0x1c6144602040524a)
def a239x88 := children c239 9 (a239xS 0x1c61180c2045ee4a)
def a239x89 := children c239 9 (a239xS 0x1c61180c20455649)
def a239x90 := children c239 9 (a239xS 0x7185603080e609)
def a239x91 := children c239 9 (a239xS 0x71446030802e09)
def a239x92 := children c239 9 (a239xS 0x61446030806609)
def a239x93 := children c239 9 (a239xS 0x1c61446010023a49)
def a239x94 := children c239 9 (a239xS 0x71846030403e09)
def a239x95 := children c239 9 (a239xS 0x1c61180c10023e49)
def a239x96 := children c239 9 (a239xS 0x1c61180c10053e49)
def a239x97 := children c239 9 (a239xS 0x7184602040c209)
def a239x98 := children c239 9 (a239xS 0x1c6118081005c249)
def a239x99 := children c239 9 (a239xS 0x71446020404609)
def a239x100 := children c239 9 (a239xS 0x71850c20407e09)
def a239x101 := children c239 9 (a239xS 0x71840c2040ca09)
def a239x102 := children c239 9 (a239xS 0x1c66030810054a49)
def a239x103 := children c239 8 (a239xS 0x1c510309631c2)
def a239x104 := children c239 8 (a239xS 0x1c510308b31c0)
def a239x105 := children c239 8 (a239xS 0x71440c008b3600)
def a239x106 := children c239 8 (a239xS 0x1c610100e3dc0)
def a239x107 := children c239 8 (a239xS 0x1c510008e2dc0)
def a239x108 := children c239 8 (a239xS 0x1c40c008f2dc0)
def a239x109 := children c239 8 (a239xS 0x71440400913600)
def a239x110 := children c239 8 (a239xS 0x1c511808031c4)
def a239x111 := children c239 8 (a239xS 0x1c61180083dc4)
def a239x112 := children c239 8 (a239xS 0x1c51180892dc3)
def a239x113 := children c239 8 (a239xS 0x1c511809631c8)
def a239x114 := children c239 8 (a239xS 0x1c511808031c4)
def a239x115 := children c239 8 (a239xS 0x1c511808b31c3)
def a239x116 := children c239 8 (a239xS 0x1c511808031c4)
def a239x117 := children c239 8 (a239xS 0x714460200b3204)
def a239x118 := children c239 8 (a239xS 0x714460008b3603)
def a239x119 := children c239 8 (a239xS 0x714460008b8e03)
def a239x120 := children c239 8 (a239xS 0x1c510200b85c3)
def a239x121 := children c239 8 (a239xS 0x1c560200b89c3)
def a239x122 := children c239 8 (a239xS 0x711808014bba03)
def a239x123 := children c239 8 (a239xS 0x711808014b9203)
def a239x124 := children c239 8 (a239xS 0x14460200b6dc3)
def a239x125 := children c239 8 (a239xS 0x1446020076dc6)
def a239x126 := children c239 8 (a239xS 0x51180801cb6e06)
def a239x127 := children c239 8 (a239xS 0x714200b7d83)
def a239x128 := children c239 8 (a239xS 0x1580802c7b5c6)
def a239x129 := children c239 8 (a239xS 0x1c511808081c3)
def a239x130 := children c239 8 (a239xS 0x714460200b8203)
def a239x131 := children c239 8 (a239xS 0x1c460200ba9c3)
def a239x132 := children c239 8 (a239xS 0x18560201969c5)
def a239x133 := children c239 8 (a239xS 0x1446020196dc5)
def a239x134 := children c239 8 (a239xS 0x1446020076dc6)
def a239x135 := children c239 8 (a239xS 0x718460100f7204)
def a239x136 := children c239 8 (a239xS 0x711804f5983)
def a239x137 := children c239 8 (a239xS 0x711800f2d83)
def a239x138 := children c239 8 (a239xS 0x611800f6583)
def a239x139 := children c239 8 (a239xS 0x1846003c765c6)
def a239x140 := children c239 8 (a239xS 0x718100f7d83)
def a239x141 := children c239 8 (a239xS 0x1c460008f2dc3)
def a239x142 := children c239 8 (a239xS 0x1c460014f2dc3)
def a239x143 := children c239 8 (a239xS 0x711800508f2e03)
def a239x144 := children c239 8 (a239xS 0x1c614205f95c7)
def a239x145 := children c239 8 (a239xS 0x1c614204099c7)
def a239x146 := children c239 8 (a239xS 0x1d80801522dc3)
def a239x147 := children c239 8 (a239xS 0x1446020076dc6)
def a239x148 := children c239 8 (a239xS 0x1c511808945cb)
def a239x149 := children c239 8 (a239xS 0x1c460215545cb)
def a239x150 := children c239 8 (a239xS 0x1c5118091c5cb)
def a239x151 := children c239 8 (a239xS 0x7144600091ce0b)
def a239x152 := children c239 8 (a239xS 0x7102011c98b)
def a239x153 := children c239 8 (a239xS 0x1d808015245cb)
def a239x154 := children c239 8 (a239xS 0x1c614461739cd)
def a239x155 := children c239 8 (a239xS 0x1c511809745cd)
def a239x156 := children c239 8 (a239xS 0x1c460214a45cd)
def a239x157 := children c239 8 (a239xS 0x714460308b360d)
def a239x158 := children c239 8 (a239xS 0x714460308b8e0d)
def a239x159 := children c239 8 (a239xS 0x1c511808bd5cd)
def a239x160 := children c239 8 (a239xS 0x1c510308b85cd)
def a239x161 := children c239 8 (a239xS 0x1c560308b89cd)
def a239x162 := children c239 8 (a239xS 0x14460308b6dcd)
def a239x163 := children c239 8 (a239xS 0x714308b7d8d)
def a239x164 := children c239 8 (a239xS 0x510308bd18d)
def a239x165 := children c239 8 (a239xS 0x1180c22c59dcd)
def a239x166 := children c239 8 (a239xS 0x1c51180c281cd)
def a239x167 := children c239 8 (a239xS 0x1c611804e3dcd)
def a239x168 := children c239 8 (a239xS 0x1c511808e2dcd)
def a239x169 := children c239 8 (a239xS 0x1c460308f2dcd)
def a239x170 := children c239 8 (a239xS 0x1c460108f45cd)
def a239x171 := children c239 8 (a239xS 0x71180c508f2e0d)
def a239x172 := children c239 8 (a239xS 0x1c5118091d5cd)
def a239x173 := children c239 8 (a239xS 0x7144601091360d)
def a239x174 := children c239 8 (a239xS 0x7144601091ce0d)
def a239x175 := children c239 8 (a239xS 0x1c4602051ddcd)
def a239x176 := children c239 8 (a239xS 0x144602051e1cd)
def a239x177 := children c239 8 (a239xS 0x7102051c98d)
def a239x178 := children c239 8 (a239xS 0x5102051d18d)
def a239x179 := children c239 8 (a239xS 0x1d80c21522dcd)
def a239x180 := children c239 8 (a239xS 0x1d808115245cd)
def a239x181 := children c239 8 (a239xS 0x718460307b3e0a)
def a239x182 := children c239 8 (a239xS 0x71180c217b2e0a)
def a239x183 := children c239 8 (a239xS 0x714460308b3209)
def a239x184 := children c239 8 (a239xS 0x714460200bd609)
def a239x185 := children c239 8 (a239xS 0x71440c200b8609)
def a239x186 := children c239 8 (a239xS 0x71580c200b8a09)
def a239x187 := children c239 8 (a239xS 0x51180c200b6e09)
def a239x188 := children c239 8 (a239xS 0x14460200be9c9)
def a239x189 := children c239 8 (a239xS 0x1c50c200b7dc9)
def a239x190 := children c239 8 (a239xS 0x718460304fee0a)
def a239x191 := children c239 8 (a239xS 0x1c460300f2dc9)
def a239x192 := children c239 8 (a239xS 0x71180c014f2e09)
def a239x193 := children c239 8 (a239xS 0x7144602051c609)
def a239x194 := children c239 8 (a239xS 0x14460201165c9)
def a239x195 := children c239 7 (a239xS 0x1c46022ccadc3)
def a239x196 := children c239 7 (a239xS 0x71422cc7d83)
def a239x197 := children c239 7 (a239xS 0x714200bb183)
def a239x198 := children c239 7 (a239xS 0x714200bb183)
def a239x199 := children c239 7 (a239xS 0x1446002dbbdc3)
def a239x200 := children c239 7 (a239xS 0x50802db7d83)
def a239x201 := children c239 7 (a239xS 0x714200bb183)
def a239x202 := children c239 7 (a239xS 0x71422df9587)
def a239x203 := children c239 7 (a239xS 0x714200b9987)
def a239x204 := children c239 7 (a239xS 0x1c50802e07dc3)
def a239x205 := children c239 7 (a239xS 0x1c46003cb75c3)
def a239x206 := children c239 7 (a239xS 0x1c46003cb79c3)
def a239x207 := children c239 7 (a239xS 0x71183cb3183)
def a239x208 := children c239 7 (a239xS 0x71003cb8583)
def a239x209 := children c239 7 (a239xS 0x76003cb8983)
def a239x210 := children c239 7 (a239xS 0x46003cb6d83)
def a239x211 := children c239 7 (a239xS 0x1c03cb7d43)
def a239x212 := children c239 7 (a239xS 0x1c46003cb81c3)
def a239x213 := children c239 7 (a239xS 0x1c46003cb8dc3)
def a239x214 := children c239 7 (a239xS 0x1c46023cb31c3)
def a239x215 := children c239 7 (a239xS 0x1d80023cb89c3)
def a239x216 := children c239 7 (a239xS 0x1c46003cb91c3)
def a239x217 := children c239 7 (a239xS 0x1c46053cb31c3)
def a239x218 := children c239 7 (a239xS 0x1d80053cb89c3)
def a239x219 := children c239 7 (a239xS 0x711838f2d8d)
def a239x220 := children c239 7 (a239xS 0x1c46033cb8dcd)
def a239x221 := children c239 7 (a239xS 0x1c5601091d9cd)
def a239x222 := children c239 7 (a239xS 0x1c4603ecf2dca)
def a239x223 := children c239 7 (a239xS 0x1c46033fb2dca)
def a239x224 := children c239 7 (a239xS 0x1c46033cb31c9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x224h : A c239 7 a239x224 := start c239 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x223h : A c239 7 a239x223 := start c239 (jx 9 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x222h : A c239 7 a239x222 := start c239 (jx 9 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x221h : A c239 7 a239x221 := start c239 (jx 19 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x220h : A c239 7 a239x220 := start c239 (jx 7 (jx 8 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x219h : A c239 7 a239x219 := start c239 (jx 6 (jx 7 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x218h : A c239 7 a239x218 := start c239 (jx 13 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x217h : A c239 7 a239x217 := start c239 (jx 17 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x216h : A c239 7 a239x216 := start c239 (jx 11 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x215h : A c239 7 a239x215 := start c239 (jx 21 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x214h : A c239 7 a239x214 := start c239 (jx 11 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x213h : A c239 7 a239x213 := start c239 (jx 9 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x212h : A c239 7 a239x212 := start c239 (jx 11 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x211h : A c239 7 a239x211 := start c239 (jx 3 (jx 3 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x210h : A c239 7 a239x210 := start c239 (jx 6 (jx 5 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x209h : A c239 7 a239x209 := start c239 (jx 4 (jx 5 (jx 6 (jx 10 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x208h : A c239 7 a239x208 := start c239 (jx 6 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x207h : A c239 7 a239x207 := start c239 (jx 8 (jx 4 (jx 5 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x206h : A c239 7 a239x206 := start c239 (jx 12 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x205h : A c239 7 a239x205 := start c239 (jx 5 (jx 6 (jx 12 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x204h : A c239 7 a239x204 := start c239 (jx 11 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x203h : A c239 7 a239x203 := start c239 (jx 14 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x202h : A c239 7 a239x202 := start c239 (jx 8 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x201h : A c239 7 a239x201 := start c239 (jx 8 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x200h : A c239 7 a239x200 := start c239 (jx 10 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x199h : A c239 7 a239x199 := start c239 (jx 15 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x198h : A c239 7 a239x198 := start c239 (jx 7 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x197h : A c239 7 a239x197 := start c239 (jx 8 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x196h : A c239 7 a239x196 := start c239 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x195h : A c239 7 a239x195 := start c239 (jx 15 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x194h : A c239 8 a239x194 := start c239 (jx 16 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x193h : A c239 8 a239x193 := start c239 (jx 17 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x192h : A c239 8 a239x192 := start c239 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x191h : A c239 8 a239x191 := start c239 (jx 2 (jb 1 (jc a239x224h) (jx 3 (jx 1 (jx 1 (jx 2 (jx 3 (jx 3 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x190h : A c239 8 a239x190 := start c239 (jx 5 (jb 1 (jc a239x223h) (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x189h : A c239 8 a239x189 := start c239 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x188h : A c239 8 a239x188 := start c239 (jx 8 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x187h : A c239 8 a239x187 := start c239 (jx 9 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x186h : A c239 8 a239x186 := start c239 (jx 7 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x185h : A c239 8 a239x185 := start c239 (jx 8 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x184h : A c239 8 a239x184 := start c239 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x183h : A c239 8 a239x183 := start c239 (jx 7 (jx 8 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x182h : A c239 8 a239x182 := start c239 (jx 7 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x181h : A c239 8 a239x181 := start c239 (jx 3 (jb 1 (jc a239x222h) (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x180h : A c239 8 a239x180 := start c239 (jx 10 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x179h : A c239 8 a239x179 := start c239 (jx 10 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x178h : A c239 8 a239x178 := start c239 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x177h : A c239 8 a239x177 := start c239 (jx 6 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x176h : A c239 8 a239x176 := start c239 (jx 8 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x175h : A c239 8 a239x175 := start c239 (jx 12 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x174h : A c239 8 a239x174 := start c239 (jx 10 (jx 6 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x173h : A c239 8 a239x173 := start c239 (jx 4 (jb 1 (jc a239x221h) (jx 11 (jx 9 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x172h : A c239 8 a239x172 := start c239 (jx 9 (jx 5 (jx 6 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x171h : A c239 8 a239x171 := start c239 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x170h : A c239 8 a239x170 := start c239 (jx 9 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x169h : A c239 8 a239x169 := start c239 (jx 2 (jx 1 (jb 1 (jc a239x220h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 3 (jx 2 (jx 4 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x168h : A c239 8 a239x168 := start c239 (jx 2 (jx 3 (jx 1 (jx 2 (jx 3 (jx 4 (jx 4 (jx 3 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x167h : A c239 8 a239x167 := start c239 (jx 4 (jb 1 (jc a239x219h) (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x166h : A c239 8 a239x166 := start c239 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x165h : A c239 8 a239x165 := start c239 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x164h : A c239 8 a239x164 := start c239 (jx 4 (jx 5 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x163h : A c239 8 a239x163 := start c239 (jx 4 (jx 6 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x162h : A c239 8 a239x162 := start c239 (jx 8 (jx 6 (jx 1 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x161h : A c239 8 a239x161 := start c239 (jx 8 (jx 8 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x160h : A c239 8 a239x160 := start c239 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x159h : A c239 8 a239x159 := start c239 (jx 5 (jx 4 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x158h : A c239 8 a239x158 := start c239 (jx 6 (jx 4 (jx 6 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x157h : A c239 8 a239x157 := start c239 (jx 8 (jx 10 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x156h : A c239 8 a239x156 := start c239 (jx 8 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x155h : A c239 8 a239x155 := start c239 (jx 10 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x154h : A c239 8 a239x154 := start c239 (jx 12 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x153h : A c239 8 a239x153 := start c239 (jx 11 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x152h : A c239 8 a239x152 := start c239 (jx 5 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x151h : A c239 8 a239x151 := start c239 (jx 12 (jx 10 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x150h : A c239 8 a239x150 := start c239 (jx 11 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x149h : A c239 8 a239x149 := start c239 (jx 12 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x148h : A c239 8 a239x148 := start c239 (jx 14 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x147h : A c239 8 a239x147 := start c239 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x146h : A c239 8 a239x146 := start c239 (jx 15 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x145h : A c239 8 a239x145 := start c239 (jx 3 (jx 11 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x144h : A c239 8 a239x144 := start c239 (jx 8 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x143h : A c239 8 a239x143 := start c239 (jx 4 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x142h : A c239 8 a239x142 := start c239 (jx 2 (jx 1 (jb 1 (jc a239x216h) (jx 1 (jb 1 (jc a239x217h) (jx 3 (jb 1 (jc a239x218h) (jx 2 (jx 4 (jx 3 (jx 5 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x141h : A c239 8 a239x141 := start c239 (jx 2 (jx 1 (jb 1 (jc a239x213h) (jx 1 (jb 1 (jc a239x214h) (jx 2 (jx 1 (jb 1 (jc a239x215h) (jx 5 (jx 2 (jx 3 (jx 5 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x140h : A c239 8 a239x140 := start c239 (jx 6 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x139h : A c239 8 a239x139 := start c239 (jx 4 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x138h : A c239 8 a239x138 := start c239 (jx 3 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x137h : A c239 8 a239x137 := start c239 (jb 1 (jc a239x205h) (jb 1 (jc a239x206h) (jb 1 (jc a239x207h) (jx 1 (jx 1 (jb 1 (jc a239x208h) (jb 1 (jc a239x209h) (jb 1 (jc a239x210h) (jx 1 (jx 1 (jx 2 (jb 1 (jc a239x211h) (jx 1 (jx 1 (jb 1 (jc a239x212h) (jx 1 (jx 3 (by decide +kernel))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x136h : A c239 8 a239x136 := start c239 (jx 6 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x135h : A c239 8 a239x135 := start c239 (jx 2 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x134h : A c239 8 a239x134 := start c239 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x133h : A c239 8 a239x133 := start c239 (jx 3 (jx 12 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x132h : A c239 8 a239x132 := start c239 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x131h : A c239 8 a239x131 := start c239 (jx 6 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x130h : A c239 8 a239x130 := start c239 (jx 6 (jx 5 (jb 1 (jc a239x204h) (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x129h : A c239 8 a239x129 := start c239 (jx 10 (jx 3 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x128h : A c239 8 a239x128 := start c239 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x127h : A c239 8 a239x127 := start c239 (jb 1 (jc a239x201h) (jx 1 (jb 1 (jc a239x202h) (jx 3 (jx 2 (jx 2 (jb 1 (jc a239x203h) (jx 3 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x126h : A c239 8 a239x126 := start c239 (jx 9 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x125h : A c239 8 a239x125 := start c239 (jx 10 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x124h : A c239 8 a239x124 := start c239 (jx 1 (jb 1 (jc a239x199h) (jx 3 (jx 3 (jx 3 (jb 1 (jc a239x200h) (jx 5 (jx 4 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x123h : A c239 8 a239x123 := start c239 (jx 9 (jx 6 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x122h : A c239 8 a239x122 := start c239 (jx 3 (jx 6 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x121h : A c239 8 a239x121 := start c239 (jx 1 (jx 3 (jb 1 (jc a239x198h) (jx 4 (jx 4 (jx 3 (jx 6 (jx 5 (jx 4 (jx 4 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x120h : A c239 8 a239x120 := start c239 (jx 3 (jx 3 (jb 1 (jc a239x197h) (jx 3 (jx 3 (jx 4 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x119h : A c239 8 a239x119 := start c239 (jx 9 (jx 3 (jx 12 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x118h : A c239 8 a239x118 := start c239 (jx 3 (jx 6 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x117h : A c239 8 a239x117 := start c239 (jx 9 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x116h : A c239 8 a239x116 := start c239 (jx 11 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x115h : A c239 8 a239x115 := start c239 (jx 4 (jb 1 (jc a239x195h) (jx 3 (jx 3 (jx 2 (jx 3 (jx 3 (jb 1 (jc a239x196h) (jx 6 (jx 4 (jx 3 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x114h : A c239 8 a239x114 := start c239 (jx 11 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x113h : A c239 8 a239x113 := start c239 (jx 4 (jx 12 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x112h : A c239 8 a239x112 := start c239 (jx 10 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x111h : A c239 8 a239x111 := start c239 (jx 5 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x110h : A c239 8 a239x110 := start c239 (jx 12 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x109h : A c239 8 a239x109 := start c239 (jx 11 (jx 17 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x108h : A c239 8 a239x108 := start c239 (jx 4 (jx 5 (jx 7 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x107h : A c239 8 a239x107 := start c239 (jx 11 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x106h : A c239 8 a239x106 := start c239 (jx 4 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x105h : A c239 8 a239x105 := start c239 (jx 24 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x104h : A c239 8 a239x104 := start c239 (jx 15 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x103h : A c239 8 a239x103 := start c239 (jx 14 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x102h : A c239 9 a239x102 := start c239 (jx 8 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x101h : A c239 9 a239x101 := start c239 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x100h : A c239 9 a239x100 := start c239 (jx 8 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x99h : A c239 9 a239x99 := start c239 (jx 1 (jb 1 (jc a239x193h) (jx 4 (jx 3 (jx 5 (jb 1 (jc a239x194h) (jx 3 (jx 6 (jx 1 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x98h : A c239 9 a239x98 := start c239 (jx 7 (jx 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x97h : A c239 9 a239x97 := start c239 (jx 9 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x96h : A c239 9 a239x96 := start c239 (jx 2 (jb 1 (jc a239x192h) (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x95h : A c239 9 a239x95 := start c239 (jx 3 (jx 2 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x94h : A c239 9 a239x94 := start c239 (jb 1 (jc a239x190h) (jx 3 (jx 1 (jb 1 (jc a239x191h) (jx 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x93h : A c239 9 a239x93 := start c239 (jx 4 (jx 4 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x92h : A c239 9 a239x92 := start c239 (jx 6 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x91h : A c239 9 a239x91 := start c239 (jx 1 (jb 1 (jc a239x183h) (jx 2 (jx 2 (jx 1 (jb 1 (jc a239x184h) (jb 1 (jc a239x185h) (jb 1 (jc a239x186h) (jx 2 (jb 1 (jc a239x187h) (jx 2 (jb 1 (jc a239x188h) (jb 1 (jc a239x189h) (jx 2 (jx 4 (jx 2 (by decide +kernel)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x90h : A c239 9 a239x90 := start c239 (jx 10 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x89h : A c239 9 a239x89 := start c239 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x88h : A c239 9 a239x88 := start c239 (jx 2 (jx 3 (jb 1 (jc a239x181h) (jx 2 (jb 1 (jc a239x182h) (jx 3 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x87h : A c239 9 a239x87 := start c239 (jx 6 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x86h : A c239 9 a239x86 := start c239 (jx 6 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x85h : A c239 9 a239x85 := start c239 (jx 11 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x84h : A c239 9 a239x84 := start c239 (jx 3 (jx 5 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x83h : A c239 9 a239x83 := start c239 (jx 2 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x82h : A c239 9 a239x82 := start c239 (jx 8 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x81h : A c239 9 a239x81 := start c239 (jx 1 (jx 4 (jx 6 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x80h : A c239 9 a239x80 := start c239 (jx 6 (jx 2 (jx 2 (jb 1 (jc a239x179h) (jx 1 (jb 1 (jc a239x180h) (jx 4 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x79h : A c239 9 a239x79 := start c239 (jx 4 (jx 3 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x78h : A c239 9 a239x78 := start c239 (jx 4 (jx 4 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x77h : A c239 9 a239x77 := start c239 (jx 4 (jx 4 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x76h : A c239 9 a239x76 := start c239 (jb 1 (jc a239x172h) (jb 1 (jc a239x173h) (jb 1 (jc a239x174h) (jx 1 (jx 1 (jb 1 (jc a239x175h) (jx 1 (jb 1 (jc a239x176h) (jx 1 (jb 1 (jc a239x177h) (jx 1 (jb 1 (jc a239x178h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 3 (by decide +kernel))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x75h : A c239 9 a239x75 := start c239 (jx 3 (jb 1 (jc a239x171h) (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x74h : A c239 9 a239x74 := start c239 (jx 4 (jb 1 (jc a239x169h) (jb 1 (jc a239x170h) (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x73h : A c239 9 a239x73 := start c239 (jx 3 (jx 4 (jx 1 (jx 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x72h : A c239 9 a239x72 := start c239 (jx 5 (jb 1 (jc a239x167h) (jx 1 (jx 1 (jx 1 (jb 1 (jc a239x168h) (jx 3 (jx 3 (jx 4 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x71h : A c239 9 a239x71 := start c239 (jb 1 (jc a239x157h) (jb 1 (jc a239x158h) (jb 1 (jc a239x159h) (jb 1 (jc a239x160h) (jb 1 (jc a239x161h) (jx 1 (jx 1 (jx 1 (jb 1 (jc a239x162h) (jx 1 (jb 1 (jc a239x163h) (jx 1 (jb 1 (jc a239x164h) (jb 1 (jc a239x165h) (jb 1 (jc a239x166h) (jx 1 (jx 1 (jx 1 (jx 1 (jx 1 (by decide +kernel)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x70h : A c239 9 a239x70 := start c239 (jx 3 (jx 1 (jx 5 (jx 3 (jx 1 (jb 1 (jc a239x156h) (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x69h : A c239 9 a239x69 := start c239 (jx 3 (jb 1 (jc a239x154h) (jx 4 (jb 1 (jc a239x155h) (jx 4 (jx 6 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x68h : A c239 9 a239x68 := start c239 (jx 7 (jx 9 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x67h : A c239 9 a239x67 := start c239 (jx 4 (jx 2 (jx 3 (jx 1 (jx 2 (jb 1 (jc a239x153h) (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x66h : A c239 9 a239x66 := start c239 (jx 3 (jx 4 (jx 5 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x65h : A c239 9 a239x65 := start c239 (jb 1 (jc a239x150h) (jx 2 (jx 1 (jb 1 (jc a239x151h) (jx 2 (jx 1 (jx 1 (jx 2 (jx 1 (jb 1 (jc a239x152h) (jx 2 (jx 3 (jx 4 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x64h : A c239 9 a239x64 := start c239 (jx 7 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x63h : A c239 9 a239x63 := start c239 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x62h : A c239 9 a239x62 := start c239 (jx 6 (jx 4 (jx 2 (jx 4 (jx 6 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x61h : A c239 9 a239x61 := start c239 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x60h : A c239 9 a239x60 := start c239 (jx 5 (jx 6 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x59h : A c239 9 a239x59 := start c239 (jx 9 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x58h : A c239 9 a239x58 := start c239 (jx 7 (jx 1 (jx 5 (jb 1 (jc a239x149h) (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x57h : A c239 9 a239x57 := start c239 (jx 5 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x56h : A c239 9 a239x56 := start c239 (jx 7 (jx 4 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x55h : A c239 9 a239x55 := start c239 (jx 4 (jx 4 (jb 1 (jc a239x148h) (jx 8 (jx 1 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x54h : A c239 9 a239x54 := start c239 (jx 6 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x53h : A c239 9 a239x53 := start c239 (jx 4 (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x52h : A c239 9 a239x52 := start c239 (jx 10 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x51h : A c239 9 a239x51 := start c239 (jx 3 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x50h : A c239 9 a239x50 := start c239 (jx 4 (jx 2 (jx 9 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x49h : A c239 9 a239x49 := start c239 (jx 2 (jx 4 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x48h : A c239 9 a239x48 := start c239 (jx 4 (jx 3 (jx 1 (jx 1 (jx 5 (jx 3 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x47h : A c239 9 a239x47 := start c239 (jx 5 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x46h : A c239 9 a239x46 := start c239 (jx 4 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x45h : A c239 9 a239x45 := start c239 (jb 1 (jc a239x147h) (jx 6 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x44h : A c239 9 a239x44 := start c239 (jx 5 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x43h : A c239 9 a239x43 := start c239 (jx 7 (jx 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x42h : A c239 9 a239x42 := start c239 (jx 8 (jx 6 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x41h : A c239 9 a239x41 := start c239 (jx 4 (jx 2 (jx 4 (jx 2 (jb 1 (jc a239x146h) (jx 9 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x40h : A c239 9 a239x40 := start c239 (jb 1 (jc a239x144h) (jx 3 (jx 2 (jx 2 (jb 1 (jc a239x145h) (jx 3 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x39h : A c239 9 a239x39 := start c239 (jx 1 (jb 1 (jc a239x143h) (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x38h : A c239 9 a239x38 := start c239 (jx 6 (jx 2 (jb 1 (jc a239x142h) (jx 2 (jx 7 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x37h : A c239 9 a239x37 := start c239 (jx 5 (jx 1 (jb 1 (jc a239x141h) (jx 2 (jx 7 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x36h : A c239 9 a239x36 := start c239 (jb 1 (jc a239x135h) (jx 2 (jb 1 (jc a239x136h) (jx 1 (jb 1 (jc a239x137h) (jb 1 (jc a239x138h) (jb 1 (jc a239x139h) (jb 1 (jc a239x140h) (jx 1 (jx 1 (jx 4 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x35h : A c239 9 a239x35 := start c239 (jx 5 (jx 3 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x34h : A c239 9 a239x34 := start c239 (jx 1 (jb 1 (jc a239x134h) (jx 3 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x33h : A c239 9 a239x33 := start c239 (jx 2 (jb 1 (jc a239x132h) (jx 1 (jb 1 (jc a239x133h) (jx 8 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x32h : A c239 9 a239x32 := start c239 (jb 1 (jc a239x115h) (jb 1 (jc a239x116h) (jb 1 (jc a239x117h) (jb 1 (jc a239x118h) (jb 1 (jc a239x119h) (jb 1 (jc a239x120h) (jb 1 (jc a239x121h) (jb 1 (jc a239x122h) (jb 1 (jc a239x123h) (jb 1 (jc a239x124h) (jb 1 (jc a239x125h) (jb 1 (jc a239x126h) (jx 3 (jb 1 (jc a239x127h) (jb 1 (jc a239x128h) (jx 1 (jx 2 (jb 1 (jc a239x129h) (jb 1 (jc a239x130h) (jx 2 (jx 1 (jb 1 (jc a239x131h) (jx 1 (jx 1 (by decide +kernel)))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x31h : A c239 9 a239x31 := start c239 (jx 8 (jx 2 (jx 4 (jx 8 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x30h : A c239 9 a239x30 := start c239 (jb 1 (jc a239x114h) (jx 8 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x29h : A c239 9 a239x29 := start c239 (jb 1 (jc a239x113h) (jx 4 (jx 3 (jx 6 (jx 4 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x28h : A c239 9 a239x28 := start c239 (jx 5 (jx 5 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x27h : A c239 9 a239x27 := start c239 (jx 6 (jx 1 (jx 3 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x26h : A c239 9 a239x26 := start c239 (jx 3 (jx 2 (jx 4 (jb 1 (jc a239x112h) (jx 2 (jx 4 (jx 7 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x25h : A c239 9 a239x25 := start c239 (jx 5 (jx 7 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x24h : A c239 9 a239x24 := start c239 (jx 4 (jb 1 (jc a239x110h) (jx 3 (jx 3 (jx 1 (jb 1 (jc a239x111h) (jx 3 (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x23h : A c239 9 a239x23 := start c239 (jx 7 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x22h : A c239 9 a239x22 := start c239 (jx 4 (jx 4 (jx 2 (jx 5 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x21h : A c239 9 a239x21 := start c239 (jx 1 (jx 2 (jx 1 (jb 1 (jc a239x109h) (jx 2 (jx 2 (jx 3 (jx 6 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x20h : A c239 9 a239x20 := start c239 (jx 2 (jx 2 (jb 1 (jc a239x108h) (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x19h : A c239 9 a239x19 := start c239 (jx 8 (jx 1 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x18h : A c239 9 a239x18 := start c239 (jx 4 (jb 1 (jc a239x106h) (jx 2 (jx 1 (jx 3 (jb 1 (jc a239x107h) (jx 7 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x17h : A c239 9 a239x17 := start c239 (jb 1 (jc a239x104h) (jx 2 (jb 1 (jc a239x105h) (jx 1 (jx 1 (jx 1 (jx 3 (jx 3 (jx 6 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x16h : A c239 9 a239x16 := start c239 (jx 7 (jx 4 (jx 3 (jx 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x15h : A c239 9 a239x15 := start c239 (jx 4 (jx 2 (jx 5 (jx 8 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x14h : A c239 9 a239x14 := start c239 (jb 1 (jc a239x103h) (jx 2 (jx 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x13h : A c239 9 a239x13 := start c239 (jx 8 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x12h : A c239 9 a239x12 := start c239 (jx 4 (jx 1 (jx 2 (jx 1 (jx 4 (jx 1 (jx 4 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x11h : A c239 9 a239x11 := start c239 (jx 4 (jx 3 (jx 4 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x10h : A c239 9 a239x10 := start c239 (jx 4 (jx 3 (jx 2 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x9h : A c239 9 a239x9 := start c239 (jx 5 (jx 2 (jx 3 (jx 7 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x8h : A c239 9 a239x8 := start c239 (jx 5 (jx 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x7h : A c239 9 a239x7 := start c239 (jx 3 (jx 4 (jx 2 (jx 2 (jx 3 (jx 2 (jx 5 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x6h : A c239 10 a239x6 := start c239 (jb 1 (jc a239x84h) (jb 1 (jc a239x85h) (jb 1 (jc a239x86h) (jb 1 (jc a239x87h) (jx 1 (jb 1 (jc a239x88h) (jb 1 (jc a239x89h) (jx 1 (jx 1 (jx 1 (jb 1 (jc a239x90h) (jx 1 (jb 1 (jc a239x91h) (jb 1 (jc a239x92h) (jb 1 (jc a239x93h) (jx 2 (jb 1 (jc a239x94h) (jb 1 (jc a239x95h) (jb 1 (jc a239x96h) (jb 1 (jc a239x97h) (jb 1 (jc a239x98h) (jb 1 (jc a239x99h) (jx 1 (jb 1 (jc a239x100h) (jb 1 (jc a239x101h) (jx 2 (jb 1 (jc a239x102h) (jx 3 (jx 2 (by decide +kernel))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x5h : A c239 10 a239x5 := start c239 (jb 1 (jc a239x69h) (jb 1 (jc a239x70h) (jb 1 (jc a239x71h) (jb 1 (jc a239x72h) (jx 1 (jb 1 (jc a239x73h) (jb 1 (jc a239x74h) (jb 1 (jc a239x75h) (jb 1 (jc a239x76h) (jb 1 (jc a239x77h) (jb 1 (jc a239x78h) (jx 1 (jb 1 (jc a239x79h) (jb 1 (jc a239x80h) (jb 1 (jc a239x81h) (jb 1 (jc a239x82h) (jb 1 (jc a239x83h) (jx 1 (jx 2 (by decide +kernel))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x4h : A c239 10 a239x4 := start c239 (jb 1 (jc a239x54h) (jb 1 (jc a239x55h) (jb 1 (jc a239x56h) (jb 1 (jc a239x57h) (jx 1 (jb 1 (jc a239x58h) (jb 1 (jc a239x59h) (jb 1 (jc a239x60h) (jb 1 (jc a239x61h) (jb 1 (jc a239x62h) (jx 1 (jb 1 (jc a239x63h) (jb 1 (jc a239x64h) (jx 1 (jb 1 (jc a239x65h) (jx 1 (jb 1 (jc a239x66h) (jx 1 (jb 1 (jc a239x67h) (jb 1 (jc a239x68h) (jx 2 (jx 2 (jx 2 (by decide +kernel))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x3h : A c239 10 a239x3 := start c239 (jb 1 (jc a239x48h) (jx 2 (jx 2 (jb 1 (jc a239x49h) (jb 1 (jc a239x50h) (jb 1 (jc a239x51h) (jx 1 (jb 1 (jc a239x52h) (jb 1 (jc a239x53h) (jx 4 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x2h : A c239 10 a239x2 := start c239 (jb 1 (jc a239x24h) (jb 1 (jc a239x25h) (jb 1 (jc a239x26h) (jb 1 (jc a239x27h) (jx 1 (jb 1 (jc a239x28h) (jb 1 (jc a239x29h) (jb 1 (jc a239x30h) (jb 1 (jc a239x31h) (jb 1 (jc a239x32h) (jb 1 (jc a239x33h) (jb 1 (jc a239x34h) (jx 1 (jb 1 (jc a239x35h) (jb 1 (jc a239x36h) (jb 1 (jc a239x37h) (jb 1 (jc a239x38h) (jb 1 (jc a239x39h) (jx 1 (jb 1 (jc a239x40h) (jb 1 (jc a239x41h) (jx 1 (jb 1 (jc a239x42h) (jb 1 (jc a239x43h) (jb 1 (jc a239x44h) (jx 1 (jb 1 (jc a239x45h) (jx 1 (jb 1 (jc a239x46h) (jx 1 (jb 1 (jc a239x47h) (jx 2 (by decide +kernel)))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x1h : A c239 10 a239x1 := start c239 (jb 1 (jc a239x7h) (jb 1 (jc a239x8h) (jb 1 (jc a239x9h) (jb 1 (jc a239x10h) (jb 1 (jc a239x11h) (jb 1 (jc a239x12h) (jb 1 (jc a239x13h) (jb 1 (jc a239x14h) (jx 1 (jb 1 (jc a239x15h) (jb 1 (jc a239x16h) (jb 1 (jc a239x17h) (jb 1 (jc a239x18h) (jb 1 (jc a239x19h) (jb 1 (jc a239x20h) (jx 1 (jb 1 (jc a239x21h) (jb 1 (jc a239x22h) (jb 1 (jc a239x23h) (jx 4 (jx 2 (by decide +kernel))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239x0h : A c239 11 a239x0 := start c239 (jb 1 (jc a239x1h) (jb 1 (jc a239x2h) (jb 1 (jc a239x3h) (jb 1 (jc a239x4h) (jb 1 (jc a239x5h) (jb 1 (jc a239x6h) (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v239 : valid c239  := rootCached a239x0h
theorem h239 : SubLB 67662512127 11 := bound v239 (lc h237 (lc h236 (lc h230 (lc h235 (lc h234 (lc h229 (lc h220 (lc h219 (lc h199 (lc h218 (lc h217 (lc h196 (lc h216 (lc h215 (lc h214 (lc h213 (lc h212 (lc h211 (lc h210 (lc h209 (lc h208 (lc h177 (lc h176 (lc h144 (lc h175 (lc h174 (lc h173 (lc h141 (lc h172 (lc h171 (lc h170 (lc h138 (lc h169 (lc h168 (lc h167 (lc h135 (lc h166 (lc h165 (lc h164 (lc h163 (lc h162 (lc h161 (lc h160 (lc h64 (lc h63 (lc h61 (lc h60 (lc h91 (lc h90 (lc h58 (lc h57 (lc h89 (lc h88 (lc h55 (lc h54 (lc h87 (lc h86 (lc h85 (lc h84 (lc h83 (lc h82 (lc h81 (lc h80 (lc h79 sbn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def c240 := cfg 68719476735 12 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 [(67662512127,12),(68702961663,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v240 : valid c240 := by decide +kernel
theorem h240 : SubLB 68719476735 12 := bound v240 (lc h239 (lc h238 sbn))

end PEqualNP.Outside.V_meta_124979__k13_aux
namespace PEqualNP.Outside.V_meta_124979__k13_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [13, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [14, 23]⟩], 24⟩
theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem witnessBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 12 + j.val := by decide
  intro j hj
  exact h ⟨j, hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem attainable : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6*i.val+j.val)) C := by
  refine ⟨witness, witnessFan, witnessBack, by decide, by decide, ?_⟩
  decide +kernel
end PEqualNP.Outside.V_meta_124979__k13_aux

open PEqualNP.Outside.V_meta_124979__k13_aux in
theorem PEqualNP.Outside.V_meta_124979__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨attainable, fun C hfan _ _ hrep => ?_⟩
  exact lower h240 C hfan hrep
