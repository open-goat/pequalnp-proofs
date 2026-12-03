import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_125405__k14_aux
abbrev bits0 : Nat := 0x259659659659249249249238e38e59649248e29659659659659659649249249249249249249249249238e18a28a2861861
abbrev bits1 : Nat := 0x249249249249249249249249249249249249238e38e38e38e38e38e38a29249248e38e38e38a28a28a28a28a28a2861860
abbrev bits2 : Nat := 0x249669249639a49659649259249669a59659259249249649248e38a29249249249249249249238e38e38e38e28a28a1861
abbrev bits3 : Nat := 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev bits4 : Nat := 0x40000000040041040000040000040001040000000041000000000041001001040040001001000000040000000000000
abbrev bits5 : Nat := 0x40041000001000040040041000040000001000040000001001001000041041040001001000000000001000000000000
abbrev bits6 : Nat := 0x1001000000000001040001040041041000000041041040041000001041001000040001000001000000000000000000001
abbrev bits7 : Nat := 0x40000000001000000040000001040000001000040000000001000001000041000000000040000000001000040000000
abbrev bits8 : Nat := 0x41000040040040041001000001040041001000000000000000040040040000001001041040041041001000000000040
abbrev bits9 : Nat := 0x41040040000000000001041041041040001001041001041001000000001040041040041041000001040000001
abbrev bits10 : Nat := 0x41040040041000000001000001000000001000001000040000000040041041040001000000001040040001000000
abbrev bits11 : Nat := 0x1000041001040000000000040000000000000040000000040000040001001000000040000040000000000000
abbrev bits12 : Nat := 0x1000000000000000040000000001000041000001001000040040040001000041040000000001041000000000001000040
abbrev bits13 : Nat := 0x1041000000001000040040000000000000000000001041041040001001041041000000041000000000040000040040000
abbrev bits14 : Nat := 0x41000041040041000001041041040000000000000041040000040040001040041001001001040000040000001
abbrev bits15 : Nat := 0x40040001040000000040000000041000000000040040001001000040040000000000000000000040000040000000000
abbrev bits16 : Nat := 0x1000040000000000001001040000000000000000001000000000000000041041041041001001040000001001001001000
abbrev bits17 : Nat := 0x41041000001001001000001000000000000041040041000040000040001001041041001001000001000000000000000
abbrev bits18 : Nat := 0x1001001041000000001001000001040040040040001001000001041000000000000040000040040000000001000000000
abbrev bits19 : Nat := 0x41040040000001000000001040040000040000000000000000001000000001000000040000000040000040040040000
abbrev bits20 : Nat := 0x1040000040000000000001040000041040000001040000000000000001000000040040000000040000000000040000
abbrev bits21 : Nat := 0x41040000041000000000040000000000041040000000000000000000000041001000000000000000000000000000
abbrev bits22 : Nat := 0x41041000001000041041000000001000001000000040000000001001000000000040000040000000000000000
abbrev bits23 : Nat := 0x41000000000000000000000040001001000041000040001000000000000000000040040000000001000041000000040
abbrev bits24 : Nat := 0x1041001000001040040041041040040041040000001040041001040040040001001000
abbrev bits25 : Nat := 0x41000000001000001001000040000000040000000000000041000000000000040001000000000000000000
abbrev bits26 : Nat := 0x1001001000001000000041000001000000001000000000000000000000000000001001040040040000000000000000000
abbrev bits27 : Nat := 0x1001001000000000000000000000000000000001040001040000000001000000040000000000000000000000001000000
abbrev bits28 : Nat := 0x41000000000000000000001000000040000000001000000000040040000000000000001000000041000000000
abbrev bits29 : Nat := 0x1000001000000000000000000000000041000000000001000000000000000000000000000000000000000000000000000
abbrev bits30 : Nat := 0x1000000040000040000000000000040000000000000000000000000000000000000000000000000
abbrev bits31 : Nat := 0x40040040000000000000000000040000000000000040000000000000000000000000000000000000000000
abbrev bits32 : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000
abbrev bits33 : Nat := 0x9248e48e28e28a28e38a28a28e1
abbrev bits34 : Nat := 0x820820820820820820820820820
abbrev bits35 : Nat := 0x8e38a28a38e28a28a1861861
abbrev bits36 : Nat := 0x820820820820820820820820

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
def TARGET_FULL : ℕ := 11825324827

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
lemma hGOAL_eq : enc (allCells.map (fun p => (11825324827 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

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

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

end CircP




theorem checkedPart {α : Type} [Inhabited α] (xs : List α) (p : α → Bool) (j : Nat)
    (h : p xs[j]! = true) : ((xs.drop j).take 1).all p = true := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simpa using h
    | succ j =>
      apply ih
      simpa using h


abbrev Lane (A : List Nat) := {v : Nat × Nat // SubRefuteFrom v.1 A (v.2-1)}

def lane {m k : Nat} {A : List Nat} (h : SubRefuteFrom m A k) : Lane A :=
  ⟨(m,k+1),h⟩

def wholeLane {m k : Nat} (h : SubRefute m k) : Lane INP_ALL :=
  lane (subRefuteFrom_all h)

def inputLane (a : Nat) {m k : Nat} (h : SubRefute m k) : Lane (inpA a) :=
  lane (subRefuteFrom_of_full a h)

def faceTest (m k bits : Nat) (A : List Nat) (b : List (Lane A)) : Bool :=
  let t := TARGET_FULL &&& m
  let L := b.map Subtype.val
  let p := 2^bits-1
  let g := packedGuard L.length
  let z := packedBInit k L
  checkNodeS m t (m ^^^ t) p g z k L &&
    ((((mkInpwA m t L A).sublists.filter (okRoot p g z k)).map
      (fun l => (⟨0,Nat.sub z (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF m t (m ^^^ t) p g k s.ls s.pz s.ws))

theorem fromTest {m k : Nat} {A : List Nat} (bits : Nat) (b : List (Lane A))
    (h : faceTest m k bits A b = true) : SubRefuteFrom m A k := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  apply prove_submatAS h₁ _ h₂
  intro p hp
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
  exact u.property

theorem wholeTest {m k : Nat} (bits : Nat) (b : List (Lane INP_ALL))
    (h : faceTest m k bits INP_ALL b = true) : SubRefute m k :=
  subRefute_of_all (fromTest bits b h)


def provedLane (A : List Nat) (m k bits : Nat) (b : List (Lane A))
    (h : faceTest m k bits A b = true) : Lane A :=
  ⟨(m,k+1),fromTest bits b h⟩

abbrev baseLane := provedLane INP_ALL

def restrictLane (a : Nat) (b : Lane INP_ALL) : Lane (inpA a) :=
  ⟨b.val,subRefuteFrom_of_full a (subRefute_of_all b.property)⟩



def moveLane {a b : Nat} (h : (inpA a).all (fun w => (inpA b).contains w) = true)
    (x : Lane (inpA b)) : Lane (inpA a) := ⟨x.val,subRefuteFrom_mono h x.property⟩

theorem laneList {A : List Nat} {L : List (Nat × Nat)} (xs : List (Lane A))
    (h : xs.map Subtype.val = L) : ∀ p ∈ L, SubRefuteFrom p.1 A (p.2-1) := by
  intro p hp
  rw [← h] at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact x.property

abbrev part {α : Type} (xs : List α) (p : α → Bool) (j n : Nat) :=
  ((xs.drop j).take n).all p = true

abbrev on2031 := restrictLane 2031
abbrev on2047 := restrictLane 2047
abbrev on4015 := restrictLane 4015
abbrev on4079 := restrictLane 4079
abbrev on4095 := restrictLane 4095
abbrev atInputs2031 := provedLane (inpA 2031)
abbrev atInputs2047 := provedLane (inpA 2047)
abbrev atInputs4079 := provedLane (inpA 4079)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem lowerFrom {k : Nat} (refute : SubRefute CELL_FULL k)
    (C : Circuit) (fan : FanInTwo C)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 6 =>
      (11825324827 : Nat).testBit (6 * i.val + j.val)) C) : k + 1 ≤ C.size := by
  by_contra! h
  have hs : C.size ≤ k := by omega
  have hF : ∀ g ∈ C.gates, okGateN g := fun g hg => ⟨(fan g hg).1, (fan g hg).2⟩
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
    apply List.map_congr_left; intro p _; exact rep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact refute hb

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [24, 23]⟩], 25⟩
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun i j : Fin 6 =>
      (11825324827 : Nat).testBit (6 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [FanInTwo, witnessCircuit]
  · unfold NestedCover.ReadsBack
    decide +kernel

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

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (!okRoot m60 guard binit K (mkInpwA M target lanes A) ||
      !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC (mkInpwA M target lanes A))) (mkInpwA M target lanes A)) = true) :
    RootFree M A K A := by
  apply prove_rootFree (checkNodeA_mk hchk) hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl_sub, hl_cond⟩ := List.mem_filter.mp hl_filt
  have hl_s : l.Sublist (mkInpwA M target lanes A) := List.mem_sublists.mp hl_sub
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true _ _ |>.mp hl_cond
  have hsub_len : (mkInpwA M target lanes A).length ≤ l.length := by
    have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
      rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
    have hfs : ((mkInpwA M target lanes A).map W.tt).toFinset ⊆ (l.map W.tt).toFinset := by
      intro tt htt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htt)
      obtain ⟨x, hx, hxe, _, _⟩ := mem_mkInpwA hw
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
      subst hxe
      simpa [mkW, land_eq] using List.mem_toFinset.mpr hmem
    have hc := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have h2 : (l.map W.tt).toFinset.card ≤ l.length := by
      simpa [List.length_map] using List.toFinset_card_le (l.map W.tt)
    omega
  have hleq : l = mkInpwA M target lanes A := hl_s.eq_of_length (Nat.le_antisymm hl_s.length_le hsub_len)
  subst hleq
  simpa [hok] using hOne

abbrev MF : ℕ := 2 ^ 308 - 1
abbrev allMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
abbrev allRootW := mkInpwA 68719476735 11825324827 [] INP_ALL


namespace B13
abbrev validRoots := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot MF 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel

theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 11825324827 0 zs (inpA m).toFinset := by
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
  have chk : checkNodeS 68719476735 11825324827 56894151908 MF 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp


end B13

def row0 := baseLane 44034165312 5 20 [] (by decide +kernel)

def row1 := baseLane 45108169344 5 20 [] (by decide +kernel)

def row2 := baseLane 37590141120 4 20 [] (by decide +kernel)

def row3 := baseLane 11814044352 3 20 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub2015 : SubRefuteFrom 46182173376 (inpA 2015) 8 := fromTest 36 [inputLane 2015 (row0.property),inputLane 2015 (row1.property),inputLane 2015 (row2.property),inputLane 2015 (row3.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2015k13 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(46182173376,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(46182173376,9)])
    (by decide +kernel) (bc qsub2015 ball_nil) (by decide +kernel)

namespace Region0

abbrev lanes : List (Nat × Nat) := [(64356093691,11),(1005567739,11),(46903769835,11),(63265550010,11),(732871403,10),(63265312442,10),(62174531193,10),(46903769792,10),(63366479611,11),(45812984490,9),(64356089915,9),(46182173376,8),(11274987,8),(14945913,8),(732868651,8),(44722031209,8),(63265308730,8),(45812812458,8),(38177484835,8),(62174527545,8),(55629840435,8),(869216307,8),(988520506,8),(715827882,8),(45812981802,8),(45812984448,8),(988286650,8),(46903767040,8),(61083749944,8),(10750569,7),(44034165312,7),(715825194,7),(45812812416,7),(715655850,7),(61083746360,7),(45812981760,7),(954207800,7),(38177484800,7),(596520995,7),(53448278065,7),(63366237947,10),(61218229881,9),(732695275,8),(971247225,8),(46903593664,8),(44722031168,7),(698616425,7),(54774414579,9),(63366475835,9),(64340868859,9),(61218463353,9),(28360418944,8),(61218459705,8),(15445690,8),(54774411315,8),(54774205683,8),(62292467770,8),(63366237888,8),(61218229824,7),(52626197617,7),(52626395185,7),(20724920320,7),(60144451640,7),(28360417280,7),(14913080,7)]
abbrev clear (n : Nat) (s : St) : Bool := !noptF 64356335355 11824275995 52532059360 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 n s.ls s.pz s.ws
abbrev w0 : W := ⟨59,0xffffffffffffffffff,0x40001000040001000040001000040001000040001000040001,0xffffbfffeffffbfffe,0x40001000040001000040001000040001ffffbfffeffffbfffe,bits15,0,bits15⟩
abbrev w1 : W := ⟨3776,0x3ffff000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e,0x3ffe1000000000000000000,0x78001e00078001e00078001e0007bffe100078001e00078001e,bits17,0,bits17⟩
abbrev w2 : W := ⟨241664,0xffffc0000000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e0,0xff87c0000000000000000000000,0x78001e00078001e00078001e0ff87c01e00078001e00078001e0,bits9,0,bits9⟩
abbrev w3 : W := ⟨15466496,0x3fffffffffffff000000000000000000000000000,0x18000600018000600018000600018000600018000600018000600,0x3f9fffe7fff9ff000000000000000000000000000,0x1800060001803f9fffe7fff9ff018000600018000600018000600,bits32,0,bits32⟩
abbrev w4 : W := ⟨63350767616,0xfffffffffffffc0000000000000000000000000000000000000000,0xc00030000c00030000c00030000c00030000c00030000c00030000,0x3fffcffff3fffc0000000000000000000000000000000000000000,0x3fffcffff3ffff0000c00030000c00030000c00030000c00030000,bits12,0,bits12⟩
abbrev w5 : W := ⟨1090785345,0xffffc000000000000000000000000000000000003ffff,0x28880a22028880a22028880a22028880a22028880a22028880a22,0xfd774000000000000000000000000000000000003f5dd,0x28880a22fd7740a22028880a22028880a22028880a220288bf5dd,bits13,0,bits13⟩
abbrev w6 : W := ⟨2181570690,0x3ffff00000000000003ffffffffc0000000000000ffffc0000,0x40101004040101004040101004040101004040101004040101004,0x3effb00000000000003effbfbfec0000000000000fbfec0000,0x4013effb04010100404013effbfbfec1004040101004fbfec1004,bits18,0,bits18⟩
abbrev w7 : W := ⟨8726282760,0xffffc000000000000000000000000003ffff00003ffff000000000,0x91002440091002440091002440091002440091002440091002440,0xf6efc000000000000000000000000003dbbf00003dbbf000000000,0xf6efc244009100244009100244009103dbbf09103dbbf091002440,bits21,0,bits21⟩
abbrev w8 : W := ⟨17452565520,0xffffc0000000000000ffffc0000000000000,0x502214088502214088502214088502214088502214088502214088,0xafddc0000000000000afddc0000000000000,0x502214088502214088afddd4088502214088afddd4088502214088,bits24,0,bits24⟩
abbrev s0 : St := (0,0x228a28a28a28a28a28a28a28a28a1861861861861861861861861861861861861861861861861861861861820820820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8])
abbrev roots : List St := [s0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootList : (((mkInpwA 64356335355 11824275995 lanes (inpA 2031)).sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 bits0 12)).map (fun l => (⟨0,Nat.sub bits0 (sumC l),l⟩ : St))) = roots := by rfl

end Region0

theorem clear_one {m t n p g k : Nat} {s : St}
    (early : (!isGoalW t s.ws) = true)
    (late : (kidsL m p g (k+2) s).all
      (fun u => !noptF m t n p g (k+2) u.ls u.pz u.ws) = true) :
    (!noptF m t n p g (k+3) s.ls s.pz s.ws) = true := by
  have h := expand_refute m t n p g k [s] (by simpa using early) (by simpa using late)
  simpa using h

theorem joined_parts {α : Type} (p : α → Bool) (xs : List α) (n : Nat)
    (left : (xs.take n).all p = true) (right : (xs.drop n).all p = true) : xs.all p = true := by
  have h : (xs.take n ++ xs.drop n).all p = true := by rw [List.all_append, left, right]; rfl
  simpa using h

theorem part_next {α : Type} {xs : List α} {p : α → Bool} {j n : Nat}
    (a : ((xs.drop j).take n).all p = true)
    (b : (xs.drop (j+n)).all p = true) : (xs.drop j).all p = true :=
  joined_parts p (xs.drop j) n a (by simpa only [List.drop_drop, Nat.add_comm] using b)

namespace Region0

abbrev cs0 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 11 s0
abbrev p0 := clear 11

theorem g0_0n1 : part cs0 p0 0 1 := by decide +kernel

abbrev z0_1 : W := ⟨15466555,0x3fffffffffffff000000000ffffffffffffffffff,0x18040601018040601018040601018040601018040601018040601,0x3f9fefe7fbf9fe000000000fe7fbf9fefe7fbf9fe,0x1804060101807f9fefe7fbf9fe018040601fe7fbf9fefe7fbf9fe,0,0,0⟩
abbrev s0_1 : St := (15466555,0x228a28a28a28a28a28a28a28628a1861861861861861861861861861861861861861861861861861861861820820820820,[z0_1,w3,w1,w2,w4,w5,w6,w7,w8])
set_option maxRecDepth 100000 in
theorem link0_1 : cs0[1]! = s0_1 := by rfl

abbrev cs0_1 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s0_1
abbrev p0_1 := clear 10

theorem g0_1_0n7 : part cs0_1 p0_1 0 7 := by decide +kernel

theorem g0_1_7n9 : part cs0_1 p0_1 7 9 := by decide +kernel

theorem g0_1_16n7 : part cs0_1 p0_1 16 7 := by decide +kernel

theorem g0_1_23n11 : part cs0_1 p0_1 23 11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_1 : clear 11 s0_1 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs0_1.all p0_1 = true
  let go := @part_next St cs0_1 p0_1
  exact @go 0 7 g0_1_0n7 (@go 7 9 g0_1_7n9 (@go 16 7 g0_1_16n7 (@go 23 11 g0_1_23n11 (by decide +kernel))))

set_option maxRecDepth 100000 in
theorem g0_1n1 : ((cs0.drop 1).take 1).all p0 = true := by
  exact checkedPart cs0 p0 1 ((congrArg p0 link0_1).trans h0_1)

theorem g0_2n2 : part cs0 p0 2 2 := by decide +kernel

theorem g0_4n1 : part cs0 p0 4 1 := by decide +kernel

theorem g0_5n2 : part cs0 p0 5 2 := by decide +kernel

theorem g0_7n1 : part cs0 p0 7 1 := by decide +kernel

theorem g0_8n1 : part cs0 p0 8 1 := by decide +kernel

theorem g0_9n1 : part cs0 p0 9 1 := by decide +kernel

theorem g0_10n1 : part cs0 p0 10 1 := by decide +kernel

abbrev z0_11 : W := ⟨512,0x3ffff000000000000000000,0,0x3ffff000000000000000000,0x3ffff000000000000000000,0x41041040001041001000001040000000000041040041000040000040001001041041001001000001000000000000000,0,0x41041040001041001000001040000000000041040041000040000040001001041041001001000001000000000000000⟩
abbrev s0_11 : St := (512,0x228618618228a18218a18a28a1821861861861820821820861821861821860860820820860860861860861820820820820,[z0_11,w7,w0,w2,w3,w4,w5,w6,w8])
set_option maxRecDepth 100000 in
theorem link0_11 : cs0[11]! = s0_11 := by rfl

abbrev cs0_11 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s0_11
abbrev p0_11 := clear 10

theorem g0_11_0n1 : part cs0_11 p0_11 0 1 := by decide +kernel

theorem g0_11_1n5 : part cs0_11 p0_11 1 5 := by decide +kernel

theorem g0_11_6n1 : part cs0_11 p0_11 6 1 := by decide +kernel

abbrev z0_11_7 : W := ⟨9817068105,0xffffc0000ffffc000000000000000003ffff00003ffff00003ffff,0xb9882e620b9882e620b9882e620b9882e620b9882e620b9882e62,0xf46740000f4674000000000000000003d19d00003d19d00003d19d,0xf46742e62f46742e620b9882e620b98bd19d0b98bd19d0b98bd19d,0,0,0⟩
abbrev s0_11_7 : St := (9817068105,0x228618618228a18218a18a28a1821861861861820821820861821861821860860820820860860861860861820820820820,[z0_11_7,z0_11,w0,w2,w3,w4,w6,w8])
set_option maxRecDepth 100000 in
theorem link0_11_7 : cs0_11[7]! = s0_11_7 := by rfl

abbrev cs0_11_7 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 9 s0_11_7
abbrev p0_11_7 := clear 9

theorem g0_11_7_0n3 : part cs0_11_7 p0_11_7 0 3 := by decide +kernel

theorem g0_11_7_3n10 : part cs0_11_7 p0_11_7 3 10 := by decide +kernel

theorem g0_11_7_13n3 : part cs0_11_7 p0_11_7 13 3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_11_7 : clear 10 s0_11_7 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs0_11_7.all p0_11_7 = true
  let go := @part_next St cs0_11_7 p0_11_7
  exact @go 0 3 g0_11_7_0n3 (@go 3 10 g0_11_7_3n10 (@go 13 3 g0_11_7_13n3 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g0_11_7n1 : ((cs0_11.drop 7).take 1).all p0_11 = true := by
  exact checkedPart cs0_11 p0_11 7 ((congrArg p0_11 link0_11_7).trans h0_11_7)

theorem g0_11_8n2 : part cs0_11 p0_11 8 2 := by decide +kernel

theorem g0_11_10n5 : part cs0_11 p0_11 10 5 := by decide +kernel

theorem g0_11_15n2 : part cs0_11 p0_11 15 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_11 : clear 11 s0_11 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs0_11.all p0_11 = true
  let go := @part_next St cs0_11 p0_11
  exact @go 0 1 g0_11_0n1 (@go 1 5 g0_11_1n5 (@go 6 1 g0_11_6n1 (@go 7 1 g0_11_7n1 (@go 8 2 g0_11_8n2 (@go 10 5 g0_11_10n5 (@go 15 2 g0_11_15n2 (by decide +kernel)))))))

set_option maxRecDepth 100000 in
theorem g0_11n1 : ((cs0.drop 11).take 1).all p0 = true := by
  exact checkedPart cs0 p0 11 ((congrArg p0 link0_11).trans h0_11)

theorem g0_12n2 : part cs0 p0 12 2 := by decide +kernel

abbrev z0_14 : W := ⟨15708160,0x3fffffffffffffffffc0000000000000000000000,0x1f8007e001f8007e001f8007e001f8007e001f8007e001f8007e0,0x3f81ffe07ff81ffe07c0000000000000000000000,0x1f8007e001f83f81ffe07ff81ffe07c07e001f8007e001f8007e0,0,0,0⟩
abbrev s0_14 : St := (15708160,0x228a28a28a28a28a28a28a28628a1861861861861861861861861861861861861861861861861861861861820820820820,[z0_14,w3,w0,w1,w4,w5,w6,w7,w8])
set_option maxRecDepth 100000 in
theorem link0_14 : cs0[14]! = s0_14 := by rfl

abbrev cs0_14 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s0_14
abbrev p0_14 := clear 10

theorem g0_14_0n14 : part cs0_14 p0_14 0 14 := by decide +kernel

theorem g0_14_14n7 : part cs0_14 p0_14 14 7 := by decide +kernel

theorem g0_14_21n7 : part cs0_14 p0_14 21 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_14 : clear 11 s0_14 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs0_14.all p0_14 = true
  let go := @part_next St cs0_14 p0_14
  exact @go 0 14 g0_14_0n14 (@go 14 7 g0_14_14n7 (@go 21 7 g0_14_21n7 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g0_14n1 : ((cs0.drop 14).take 1).all p0 = true := by
  exact checkedPart cs0 p0 14 ((congrArg p0 link0_14).trans h0_14)

theorem g0_15n1 : part cs0 p0 15 1 := by decide +kernel

theorem g0_16n1 : part cs0 p0 16 1 := by decide +kernel

abbrev z0_17 : W := ⟨8726491656,0xffffc0000000000000000000000fffffffff00003ffff000000000,0x978025e00978025e00978025e00978025e00978025e00978025e0,0xf687c0000000000000000000000f687fda1f00003da1f000000000,0xf687c25e00978025e00978025e0f687fda1f09783da1f0978025e0,0x40000040000000000000000000000040000000000000000000000000001000000000000000000000000000000,0,0x40000040000000000000000000000040000000000000000000000000001000000000000000000000000000000⟩
abbrev s0_17 : St := (8726491656,0x228a28618628a28618a28a28a2861861861861820821861861861861861861861820860861861861861861820820820820,[z0_17,w7,w0,w1,w3,w4,w5,w6,w8])
set_option maxRecDepth 100000 in
theorem link0_17 : cs0[17]! = s0_17 := by rfl

abbrev cs0_17 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s0_17
abbrev p0_17 := clear 10

theorem g0_17_0n5 : part cs0_17 p0_17 0 5 := by decide +kernel

theorem g0_17_5n7 : part cs0_17 p0_17 5 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_17 : clear 11 s0_17 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs0_17.all p0_17 = true
  let go := @part_next St cs0_17 p0_17
  exact @go 0 5 g0_17_0n5 (@go 5 7 g0_17_5n7 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g0_17n1 : ((cs0.drop 17).take 1).all p0 = true := by
  exact checkedPart cs0 p0 17 ((congrArg p0 link0_17).trans h0_17)

theorem g0_18n2 : part cs0 p0 18 2 := by decide +kernel

theorem g0_20n1 : part cs0 p0 20 1 := by decide +kernel

theorem g0_21n1 : part cs0 p0 21 1 := by decide +kernel

theorem g0_22n3 : part cs0 p0 22 3 := by decide +kernel

abbrev z0_25 : W := ⟨9817068105,0xffffc0000ffffc000000000000000003ffff00003ffff00003ffff,0xb9882e620b9882e620b9882e620b9882e620b9882e620b9882e62,0xf46740000f4674000000000000000003d19d00003d19d00003d19d,0xf46742e62f46742e620b9882e620b98bd19d0b98bd19d0b98bd19d,0,0,0⟩
abbrev s0_25 : St := (9817068105,0x228a28618628a28618a28a28a2861861861861820821861861861861861861861820860861861861861861820820820820,[z0_25,w7,w0,w1,w2,w3,w4,w6,w8])
set_option maxRecDepth 100000 in
theorem link0_25 : cs0[25]! = s0_25 := by rfl

abbrev cs0_25 := kidsL 64356335355 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s0_25
abbrev p0_25 := clear 10

theorem g0_25_0n2 : part cs0_25 p0_25 0 2 := by decide +kernel

theorem g0_25_2n3 : part cs0_25 p0_25 2 3 := by decide +kernel

theorem g0_25_5n4 : part cs0_25 p0_25 5 4 := by decide +kernel

theorem g0_25_9n6 : part cs0_25 p0_25 9 6 := by decide +kernel

theorem g0_25_15n1 : part cs0_25 p0_25 15 1 := by decide +kernel

theorem g0_25_16n1 : part cs0_25 p0_25 16 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0_25 : clear 11 s0_25 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs0_25.all p0_25 = true
  let go := @part_next St cs0_25 p0_25
  exact @go 0 2 g0_25_0n2 (@go 2 3 g0_25_2n3 (@go 5 4 g0_25_5n4 (@go 9 6 g0_25_9n6 (@go 15 1 g0_25_15n1 (@go 16 1 g0_25_16n1 (by decide +kernel))))))

set_option maxRecDepth 100000 in
theorem g0_25n1 : ((cs0.drop 25).take 1).all p0 = true := by
  exact checkedPart cs0 p0 25 ((congrArg p0 link0_25).trans h0_25)

theorem g0_26n6 : part cs0 p0 26 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : clear 12 s0 = true := by
  apply clear_one (k := 9) (early := by decide +kernel)
  change cs0.all p0 = true
  let go := @part_next St cs0 p0
  exact @go 0 1 g0_0n1 (@go 1 1 g0_1n1 (@go 2 2 g0_2n2 (@go 4 1 g0_4n1 (@go 5 2 g0_5n2 (@go 7 1 g0_7n1 (@go 8 1 g0_8n1 (@go 9 1 g0_9n1 (@go 10 1 g0_10n1 (@go 11 1 g0_11n1 (@go 12 2 g0_12n2 (@go 14 1 g0_14n1 (@go 15 1 g0_15n1 (@go 16 1 g0_16n1 (@go 17 1 g0_17n1 (@go 18 2 g0_18n2 (@go 20 1 g0_20n1 (@go 21 1 g0_21n1 (@go 22 3 g0_22n3 (@go 25 1 g0_25n1 (@go 26 6 g0_26n6 (by decide +kernel)))))))))))))))))))))

end Region0

def row4 := baseLane 61218229824 6 35 [] (by decide +kernel)

def row5 := baseLane 52626197617 6 35 [] (by decide +kernel)

def row6 := baseLane 26850100825 6 35 [] (by decide +kernel)

def row7 := baseLane 14945913 6 36 [] (by decide +kernel)

def row8 := baseLane 61218226233 6 35 [] (by decide +kernel)

def row9 := baseLane 26850100800 5 20 [] (by decide +kernel)

def row10 := baseLane 10750569 5 20 [] (by decide +kernel)

def row11 := baseLane 14683704 5 20 [] (by decide +kernel)

def row12 := baseLane 52626194481 5 20 [] (by decide +kernel)

def row13 := baseLane 60144222264 5 20 [] (by decide +kernel)

def row14 := baseLane 44034165353 5 36 [] (by decide +kernel)

def row15 := baseLane 60144225848 5 36 [] (by decide +kernel)

def row16 := baseLane 12848241 4 20 [] (by decide +kernel)

def row17 := baseLane 26850099225 4 18 [] (by decide +kernel)

def row18 := baseLane 52613352561 3 18 [] (by decide +kernel)

def row19 := baseLane 61218229881 8 64 [row4,row5,row6,row7,row8,row0,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18] (by decide +kernel)

def row20 := baseLane 28998108864 6 36 [] (by decide +kernel)

def row21 := baseLane 46182173376 6 36 [] (by decide +kernel)

def row22 := baseLane 27924104832 5 20 [] (by decide +kernel)

def row23 := baseLane 62292233856 5 36 [] (by decide +kernel)

def row24 := baseLane 20406076608 4 20 [] (by decide +kernel)

def row25 := baseLane 54774205632 4 35 [] (by decide +kernel)

def row26 := baseLane 52626197568 3 18 [] (by decide +kernel)

def row27 := baseLane 60144225792 3 20 [] (by decide +kernel)

def row28 := baseLane 53700201600 1 20 [] (by decide +kernel)

def row29 := baseLane 63366237888 7 56 [row20,row21,row4,row9,row0,row22,row1,row23,row24,row2,row25,row3,row26,row27,row28] (by decide +kernel)

def row30 := baseLane 54774202419 6 32 [] (by decide +kernel)

def row31 := baseLane 37590141155 5 36 [] (by decide +kernel)

def row32 := baseLane 9177315 4 20 [] (by decide +kernel)

def row33 := baseLane 37590138915 4 18 [] (by decide +kernel)

def row34 := baseLane 20406076627 4 35 [] (by decide +kernel)

def row35 := baseLane 53700201650 4 36 [] (by decide +kernel)

def row36 := baseLane 13372659 4 36 [] (by decide +kernel)

def row37 := baseLane 53687094450 3 18 [] (by decide +kernel)

def row38 := baseLane 54774205683 7 64 [row5,row30,row12,row31,row2,row24,row32,row16,row33,row25,row34,row35,row36,row26,row37,row18] (by decide +kernel)

def row39 := baseLane 27924104858 6 32 [] (by decide +kernel)

def row40 := baseLane 6817434 4 18 [] (by decide +kernel)

def row41 := baseLane 11814044363 4 32 [] (by decide +kernel)

def row42 := baseLane 7079643 4 35 [] (by decide +kernel)

def row43 := baseLane 28998107163 4 27 [] (by decide +kernel)

def row44 := baseLane 2884299 3 20 [] (by decide +kernel)

def row45 := baseLane 27924103194 3 14 [] (by decide +kernel)

def row46 := baseLane 6555225 3 20 [] (by decide +kernel)

def row47 := baseLane 28998108891 7 60 [row20,row6,row39,row9,row22,row24,row40,row17,row41,row34,row42,row43,row3,row44,row45,row46] (by decide +kernel)

def row48 := baseLane 62292230202 6 32 [] (by decide +kernel)

def row49 := baseLane 11012778 5 20 [] (by decide +kernel)

def row50 := baseLane 45108169386 5 35 [] (by decide +kernel)

def row51 := baseLane 15208122 5 35 [] (by decide +kernel)

def row52 := baseLane 45108166698 4 18 [] (by decide +kernel)

def row53 := baseLane 62277029562 4 36 [] (by decide +kernel)

def row54 := baseLane 62292233914 7 63 [row39,row48,row1,row22,row49,row11,row13,row23,row50,row15,row51,row40,row52,row35,row53,row37] (by decide +kernel)

def row55 := baseLane 46182170667 4 32 [] (by decide +kernel)

def row56 := baseLane 20406075411 3 14 [] (by decide +kernel)

def row57 := baseLane 44034162729 3 20 [] (by decide +kernel)

def row58 := baseLane 53700198450 2 18 [] (by decide +kernel)

def row59 := baseLane 11814043659 1 14 [] (by decide +kernel)

def row60 := baseLane 63366234171 7 50 [row30,row48,row8,row12,row13,row33,row52,row17,row55,row43,row56,row45,row57,row58,row59] (by decide +kernel)

def row61 := baseLane 11274987 6 36 [] (by decide +kernel)

def row62 := baseLane 63366237947 9 99 [row19,row29,row38,row47,row54,row60,row21,row20,row4,row5,row6,row39,row61,row7,row48,row30] (by decide +kernel)

def row63 := atInputs2047 64356093691 10 154 [on2047 row62,on2047 row19,on2047 row60,on2047 row38,on2047 row54,on2047 row29,on2047 row4,on2047 row5,on2047 row21,on2047 row61] (by decide +kernel)

def row64 := baseLane 11184810 6 36 [] (by decide +kernel)

def row65 := baseLane 11184768 5 20 [] (by decide +kernel)

def row66 := baseLane 11451115 6 63 [] (by decide +kernel)

def row67 := baseLane 11451072 5 32 [] (by decide +kernel)

def row68 := baseLane 10918505 5 32 [] (by decide +kernel)

def row69 := baseLane 178923 5 35 [] (by decide +kernel)

def row70 := baseLane 9320675 5 35 [] (by decide +kernel)

def row71 := atInputs2031 732871403 9 91 [on2031 row61,on2031 row64,on2031 row65,on2031 row10,on2031 row49,on2031 row66,on2031 row67,on2031 row68,on2031 row69,on2031 row70] (by decide +kernel)

def row72 := baseLane 15445690 7 64 [] (by decide +kernel)

def row73 := baseLane 14913080 6 35 [] (by decide +kernel)

def row74 := atInputs2031 1005567739 10 144 [row71,on2031 row72,on2031 row61,on2031 row73,on2031 row7,on2031 row64,on2031 row65,on2031 row11,on2031 row10,on2031 row49] (by decide +kernel)

def row75 := baseLane 45108341376 6 36 [] (by decide +kernel)

def row76 := baseLane 44034333248 5 32 [] (by decide +kernel)

def row77 := baseLane 37590284480 5 35 [] (by decide +kernel)

def row78 := baseLane 46171077312 5 35 [] (by decide +kernel)

def row79 := atInputs2031 46903769792 9 91 [on2031 row75,on2031 row21,on2031 row65,on2031 row0,on2031 row1,on2031 row76,on2031 row67,on2031 row77,on2031 row78,on2031 row2] (by decide +kernel)

def row80 := atInputs2031 46903769835 10 140 [row71,row79,on2031 row75,on2031 row21,on2031 row61,on2031 row64,on2031 row65,on2031 row10,on2031 row0,on2031 row49] (by decide +kernel)

def row81 := atInputs2031 715655850 6 35 [on2031 row49] (by decide +kernel)

def row82 := atInputs2031 954207800 6 35 [on2031 row11] (by decide +kernel)

def row83 := atInputs2031 61083746360 6 35 [on2031 row13] (by decide +kernel)

def row84 := atInputs2031 45812812416 6 35 [on2031 row1] (by decide +kernel)

def row85 := baseLane 28360312448 6 35 [] (by decide +kernel)

def row86 := baseLane 28360310784 4 20 [] (by decide +kernel)

def row87 := baseLane 443025050 4 36 [] (by decide +kernel)

def row88 := baseLane 28353496730 4 36 [] (by decide +kernel)

def row89 := baseLane 28360310810 4 35 [] (by decide +kernel)

def row90 := baseLane 443025024 3 18 [] (by decide +kernel)

def row91 := baseLane 28353496704 3 18 [] (by decide +kernel)

def row92 := baseLane 27917289114 2 18 [] (by decide +kernel)

def row93 := baseLane 443023386 2 20 [] (by decide +kernel)

def row94 := baseLane 28353495066 2 20 [] (by decide +kernel)

def row95 := baseLane 436209306 1 20 [] (by decide +kernel)

def row96 := baseLane 28360312474 7 56 [row85,row39,row22,row40,row86,row87,row88,row89,row90,row91,row45,row92,row93,row94,row95] (by decide +kernel)

def row97 := atInputs2031 63265312442 9 99 [row81,row82,row83,row84,on2031 row54,on2031 row48,on2031 row85,on2031 row96,on2031 row13,on2031 row11] (by decide +kernel)

def row98 := baseLane 27924211328 6 36 [] (by decide +kernel)

def row99 := baseLane 6923904 5 20 [] (by decide +kernel)

def row100 := baseLane 443131520 5 32 [] (by decide +kernel)

def row101 := baseLane 28360417280 5 35 [] (by decide +kernel)

def row102 := baseLane 27917395584 4 20 [] (by decide +kernel)

def row103 := baseLane 28353603200 4 32 [] (by decide +kernel)

def row104 := baseLane 27924209664 3 20 [] (by decide +kernel)

def row105 := baseLane 28353601536 3 18 [] (by decide +kernel)

def row106 := baseLane 443129856 3 18 [] (by decide +kernel)

def row107 := baseLane 436315776 2 14 [] (by decide +kernel)

def row108 := baseLane 28360418944 7 54 [row98,row85,row99,row22,row100,row101,row102,row86,row103,row91,row90,row104,row105,row106,row107] (by decide +kernel)

def row109 := baseLane 6923930 6 35 [] (by decide +kernel)

def row110 := baseLane 27917395610 5 35 [] (by decide +kernel)

def row111 := baseLane 27924209690 4 32 [] (by decide +kernel)

def row112 := baseLane 108186 3 20 [] (by decide +kernel)

def row113 := baseLane 6922266 2 18 [] (by decide +kernel)

def row114 := baseLane 27917393946 2 18 [] (by decide +kernel)

def row115 := baseLane 27924211354 7 54 [row98,row109,row39,row99,row22,row110,row102,row40,row111,row112,row104,row45,row92,row113,row114] (by decide +kernel)

def row116 := baseLane 443129882 4 36 [] (by decide +kernel)

def row117 := baseLane 436315802 3 35 [] (by decide +kernel)

def row118 := baseLane 436314138 1 20 [] (by decide +kernel)

def row119 := baseLane 443131546 6 56 [row109,row99,row100,row40,row87,row116,row112,row90,row106,row117,row107,row113,row93,row95,row118] (by decide +kernel)

def row120 := baseLane 28353601562 4 36 [] (by decide +kernel)

def row121 := baseLane 28360417306 6 56 [row101,row86,row116,row111,row120,row89,row106,row104,row105,row45,row113,row114,row93,row94,row118] (by decide +kernel)

def row122 := baseLane 28360418970 8 81 [row108,row115,row96,row98,row109,row85,row39,row99,row22,row119,row121,row100,row110,row101,row40,row102] (by decide +kernel)

def row123 := baseLane 60144451640 6 35 [] (by decide +kernel)

def row124 := baseLane 15441978 5 35 [] (by decide +kernel)

def row125 := baseLane 14909496 4 20 [] (by decide +kernel)

def row126 := baseLane 62292467712 4 36 [] (by decide +kernel)

def row127 := baseLane 45108338730 4 35 [] (by decide +kernel)

def row128 := baseLane 62277263418 4 36 [] (by decide +kernel)

def row129 := baseLane 45108338688 3 20 [] (by decide +kernel)

def row130 := baseLane 11182122 3 20 [] (by decide +kernel)

def row131 := baseLane 60144451584 3 18 [] (by decide +kernel)

def row132 := baseLane 60129771576 3 18 [] (by decide +kernel)

def row133 := baseLane 62292467770 7 63 [row123,row48,row13,row124,row125,row52,row126,row127,row111,row128,row129,row104,row130,row131,row45,row132] (by decide +kernel)

def row134 := atInputs2031 63265550010 10 140 [row97,row81,row82,row83,row84,on2031 row122,on2031 row108,on2031 row72,on2031 row133,on2031 row75] (by decide +kernel)

def row135 := atInputs2031 62174531193 9 96 [on2031 row19,on2031 row4,on2031 row5,on2031 row8,on2031 row7,on2031 row13,on2031 row11,on2031 row10,on2031 row0,on2031 row12] (by decide +kernel)

def row136 := baseLane 52626395185 6 35 [] (by decide +kernel)

def row137 := baseLane 13578291 5 35 [] (by decide +kernel)

def row138 := baseLane 13045809 4 20 [] (by decide +kernel)

def row139 := baseLane 54774411264 4 36 [] (by decide +kernel)

def row140 := baseLane 37590282275 4 35 [] (by decide +kernel)

def row141 := baseLane 20406153235 4 32 [] (by decide +kernel)

def row142 := baseLane 54761041971 4 36 [] (by decide +kernel)

def row143 := baseLane 37590282240 3 20 [] (by decide +kernel)

def row144 := baseLane 20406153216 3 20 [] (by decide +kernel)

def row145 := baseLane 52626395136 3 18 [] (by decide +kernel)

def row146 := baseLane 9318435 3 20 [] (by decide +kernel)

def row147 := baseLane 52613550129 3 18 [] (by decide +kernel)

def row148 := baseLane 54774411315 7 63 [row136,row30,row12,row137,row138,row33,row139,row140,row141,row142,row143,row144,row145,row146,row56,row147] (by decide +kernel)

def row149 := baseLane 9320640 3 18 [] (by decide +kernel)

def row150 := baseLane 145635 3 18 [] (by decide +kernel)

def row151 := baseLane 37581109440 3 18 [] (by decide +kernel)

def row152 := baseLane 37581109475 3 35 [] (by decide +kernel)

def row153 := baseLane 37581107235 2 20 [] (by decide +kernel)

def row154 := baseLane 37580966115 1 20 [] (by decide +kernel)

def row155 := baseLane 37590284515 6 56 [row70,row77,row31,row32,row2,row33,row140,row149,row150,row151,row146,row143,row152,row153,row154] (by decide +kernel)

def row156 := baseLane 20406154432 5 35 [] (by decide +kernel)

def row157 := baseLane 5059795 4 36 [] (by decide +kernel)

def row158 := baseLane 20401173715 4 36 [] (by decide +kernel)

def row159 := baseLane 5059776 3 18 [] (by decide +kernel)

def row160 := baseLane 20401173696 3 18 [] (by decide +kernel)

def row161 := baseLane 4981971 2 20 [] (by decide +kernel)

def row162 := baseLane 20401095891 2 20 [] (by decide +kernel)

def row163 := baseLane 5058579 2 18 [] (by decide +kernel)

def row164 := baseLane 20401172499 2 18 [] (by decide +kernel)

def row165 := baseLane 79059 1 20 [] (by decide +kernel)

def row166 := baseLane 20406154451 6 56 [row156,row24,row157,row158,row34,row141,row159,row160,row144,row56,row161,row162,row163,row164,row165] (by decide +kernel)

def row167 := baseLane 13048945 4 32 [] (by decide +kernel)

def row168 := baseLane 52626398272 3 27 [] (by decide +kernel)

def row169 := baseLane 52613553265 3 27 [] (by decide +kernel)

def row170 := baseLane 13048896 1 14 [] (by decide +kernel)

def row171 := baseLane 203889 1 14 [] (by decide +kernel)

def row172 := baseLane 52613553216 0 8 [] (by decide +kernel)

def row173 := baseLane 52626398321 6 50 [row5,row136,row12,row16,row138,row167,row26,row18,row145,row147,row168,row169,row170,row171,row172] (by decide +kernel)

def row174 := baseLane 13581555 6 63 [] (by decide +kernel)

def row175 := baseLane 54774414579 8 99 [row38,row148,row5,row136,row30,row12,row155,row166,row173,row174,row77,row156,row70,row31,row137,row2] (by decide +kernel)

def row176 := baseLane 61218459648 4 32 [] (by decide +kernel)

def row177 := baseLane 44034330665 4 35 [] (by decide +kernel)

def row178 := baseLane 26850201625 4 36 [] (by decide +kernel)

def row179 := baseLane 15175737 4 35 [] (by decide +kernel)

def row180 := baseLane 44034330624 3 18 [] (by decide +kernel)

def row181 := baseLane 26850201600 3 18 [] (by decide +kernel)

def row182 := baseLane 61218459705 7 63 [row136,row123,row8,row12,row13,row138,row125,row17,row176,row177,row178,row179,row180,row145,row181,row57] (by decide +kernel)

def row183 := baseLane 63366475835 8 99 [row148,row182,row133,row60,row136,row123,row30,row8,row48,row12,row13,row137,row124,row138,row33,row52] (by decide +kernel)

def row184 := baseLane 61218463353 8 96 [row19,row182,row73,row4,row5,row6,row7,row136,row123,row8,row0,row9,row10,row11,row13,row12] (by decide +kernel)

def row185 := baseLane 62292471482 8 100 [row115,row72,row54,row133,row75,row98,row64,row109,row73,row39,row123,row48,row65,row99,row13,row11] (by decide +kernel)

def row186 := atInputs2047 63366479611 10 156 [on2047 row62,on2047 row19,on2047 row175,on2047 row183,on2047 row184,on2047 row185,on2047 row182,on2047 row72,on2047 row60,on2047 row148] (by decide +kernel)

def row187 := atInputs2031 715825194 6 35 [on2031 row130] (by decide +kernel)

def row188 := baseLane 174762 4 20 [] (by decide +kernel)

def row189 := atInputs2031 715827882 7 54 [row81,row187,on2031 row64,on2031 row65,on2031 row49,on2031 row188,on2031 row130] (by decide +kernel)

def row190 := atInputs2031 45812981760 6 35 [on2031 row129] (by decide +kernel)

def row191 := baseLane 45097331328 4 20 [] (by decide +kernel)

def row192 := atInputs2031 45812984448 7 54 [row84,row190,on2031 row75,on2031 row65,on2031 row1,on2031 row191,on2031 row129] (by decide +kernel)

def row193 := baseLane 45097159338 2 20 [] (by decide +kernel)

def row194 := atInputs2031 45812812458 7 56 [row81,row84,on2031 row49,on2031 row1,on2031 row50,on2031 row52,on2031 row193] (by decide +kernel)

def row195 := baseLane 45097328682 2 20 [] (by decide +kernel)

def row196 := atInputs2031 45812981802 7 56 [row187,row190,on2031 row52,on2031 row127,on2031 row130,on2031 row129,on2031 row195] (by decide +kernel)

def row197 := atInputs2031 45812984490 8 80 [row189,row192,row194,row196,row81,row84,row187,row190,on2031 row65,on2031 row75] (by decide +kernel)

def row198 := atInputs2031 53448278065 6 35 [on2031 row12] (by decide +kernel)

def row199 := baseLane 20724842496 4 20 [] (by decide +kernel)

def row200 := baseLane 20724842515 4 35 [] (by decide +kernel)

def row201 := baseLane 323747859 2 20 [] (by decide +kernel)

def row202 := baseLane 20719861779 2 20 [] (by decide +kernel)

def row203 := atInputs2031 55629840435 7 64 [row198,on2031 row30,on2031 row12,on2031 row33,on2031 row199,on2031 row200,on2031 row201,on2031 row58,on2031 row202,on2031 row56] (by decide +kernel)

def row204 := baseLane 27269529600 3 18 [] (by decide +kernel)

def row205 := baseLane 27269529625 4 36 [] (by decide +kernel)

def row206 := baseLane 27262976025 2 20 [] (by decide +kernel)

def row207 := atInputs2031 62174527545 7 63 [row198,row83,on2031 row8,on2031 row13,on2031 row12,on2031 row204,on2031 row57,on2031 row205,on2031 row206,on2031 row17] (by decide +kernel)

def row208 := atInputs2031 63265308730 7 64 [row83,on2031 row48,on2031 row13,on2031 row52,on2031 row86,on2031 row89,on2031 row58,on2031 row93,on2031 row94,on2031 row45] (by decide +kernel)

def row209 := atInputs2031 64356089915 8 100 [row203,row207,row208,row198,row83,on2031 row60,on2031 row48,on2031 row30,on2031 row8,on2031 row13] (by decide +kernel)

def row210 := atInputs2031 44034165312 6 20 [] (by decide +kernel)

def row211 := atInputs2031 46182173376 7 36 [row210,on2031 row1,on2031 row2,on2031 row3] (by decide +kernel)

def row212 := atInputs2031 10750569 6 20 [] (by decide +kernel)

def row213 := atInputs2031 11274987 7 36 [row212,on2031 row49,on2031 row32,on2031 row44] (by decide +kernel)

def row214 := atInputs2031 14945913 7 36 [row212,on2031 row11,on2031 row16,on2031 row46] (by decide +kernel)

def row215 := atInputs2031 596520995 6 35 [on2031 row146] (by decide +kernel)

def row216 := baseLane 10915881 3 18 [] (by decide +kernel)

def row217 := atInputs2031 732868651 7 60 [row215,row187,on2031 row216,on2031 row130,on2031 row146] (by decide +kernel)

def row218 := atInputs2031 698616425 6 32 [row212] (by decide +kernel)

def row219 := atInputs2031 44722031168 6 32 [row210] (by decide +kernel)

def row220 := baseLane 44023417449 2 20 [] (by decide +kernel)

def row221 := atInputs2031 44722031209 7 54 [row212,row210,row218,row219,on2031 row14,on2031 row57,on2031 row220] (by decide +kernel)

def row222 := atInputs4079 61083746360 6 35 [on4079 row13] (by decide +kernel)

def row223 := atInputs4079 63265308730 7 64 [row222,on4079 row48,on4079 row86,on4079 row13,on4079 row89,on4079 row52,on4079 row93,on4079 row94,on4079 row45,on4079 row58] (by decide +kernel)

def row224 := atInputs2031 38177484800 6 35 [on2031 row143] (by decide +kernel)

def row225 := atInputs2031 38177484835 7 56 [row215,row224,on2031 row33,on2031 row140,on2031 row146,on2031 row143,on2031 row153] (by decide +kernel)

def row226 := atInputs4079 53448278065 6 35 [on4079 row12] (by decide +kernel)

def row227 := atInputs4079 62174527545 7 63 [row226,row222,on4079 row8,on4079 row13,on4079 row12,on4079 row205,on4079 row204,on4079 row17,on4079 row57,on4079 row206] (by decide +kernel)

def row228 := atInputs4079 55629840435 7 64 [row226,on4079 row30,on4079 row199,on4079 row12,on4079 row33,on4079 row200,on4079 row201,on4079 row202,on4079 row56,on4079 row58] (by decide +kernel)

def row229 := baseLane 323825664 3 18 [] (by decide +kernel)

def row230 := baseLane 323825683 4 36 [] (by decide +kernel)

def row231 := baseLane 13312050 2 18 [] (by decide +kernel)

def row232 := baseLane 318844947 1 20 [] (by decide +kernel)

def row233 := atInputs2031 869216307 7 63 [row215,on2031 row137,on2031 row138,on2031 row229,on2031 row230,on2031 row146,on2031 row201,on2031 row231,on2031 row232,on2031 row163] (by decide +kernel)

def row234 := atInputs2031 988520506 7 63 [row187,on2031 row124,on2031 row125,on2031 row106,on2031 row116,on2031 row130,on2031 row93,on2031 row231,on2031 row118,on2031 row113] (by decide +kernel)

def row235 := baseLane 13110450 2 20 [] (by decide +kernel)

def row236 := atInputs2031 988286650 7 63 [row81,row82,on2031 row11,on2031 row49,on2031 row51,on2031 row90,on2031 row87,on2031 row93,on2031 row235,on2031 row40] (by decide +kernel)

def row237 := atInputs2031 46903767040 7 60 [row224,row190,on2031 row180,on2031 row129,on2031 row143] (by decide +kernel)

def row238 := baseLane 60129545784 1 20 [] (by decide +kernel)

def row239 := atInputs2031 61083749944 7 54 [row82,row83,on2031 row13,on2031 row11,on2031 row15,on2031 row27,on2031 row238] (by decide +kernel)

def row240 := atInputs4079 715825194 6 35 [on4079 row130] (by decide +kernel)

def row241 := atInputs2047 45812812416 6 35 [on2047 row1] (by decide +kernel)

def row242 := atInputs2047 61083746360 6 35 [on2047 row13] (by decide +kernel)

def row243 := atInputs2047 954207800 6 35 [on2047 row11] (by decide +kernel)

def row244 := atInputs4079 596520995 6 35 [on4079 row146] (by decide +kernel)

def row245 := baseLane 187433664 2 14 [] (by decide +kernel)

def row246 := baseLane 184550091 1 20 [] (by decide +kernel)

def row247 := atInputs2031 732695275 7 60 [row213,row212,row81,row218,on2031 row49,on2031 row32,on2031 row245,on2031 row44,on2031 row246] (by decide +kernel)

def row248 := baseLane 425985600 2 14 [] (by decide +kernel)

def row249 := baseLane 425984025 1 20 [] (by decide +kernel)

def row250 := baseLane 419432025 1 20 [] (by decide +kernel)

def row251 := atInputs2031 971247225 7 60 [row214,row212,row82,row218,on2031 row11,on2031 row16,on2031 row248,on2031 row46,on2031 row249,on2031 row250] (by decide +kernel)

def row252 := baseLane 11995710144 1 20 [] (by decide +kernel)

def row253 := atInputs2031 46903593664 7 60 [row211,row210,row84,row219,on2031 row1,on2031 row2,on2031 row245,on2031 row3,on2031 row252] (by decide +kernel)

def row254 := baseLane 64340868859 8 144 [] (by decide +kernel)

def row255 := baseLane 20719939584 3 18 [] (by decide +kernel)

def row256 := atInputs4079 20724920320 6 35 [on4079 row199,on4079 row255,on4079 row229,on4079 row144] (by decide +kernel)

def row257 := atInputs4079 28360417280 6 35 [on4079 row86,on4079 row105,on4079 row106,on4079 row104] (by decide +kernel)

namespace Region0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assembled : SubRefuteFrom 64356335355 (inpA 2031) 12 := by
  let g := on2031
  let r2047 := @moveLane 2031 2047 (by decide +kernel)
  let r4079 := @moveLane 2031 4079 (by decide +kernel)
  let facts : List (Lane (inpA 2031)) := [r2047 row63,row74,row80,row134,row71,row97,row135,row79,r2047 row186,row197,row209,row211,row213,row214,row217,row221,r4079 row223,row194,row225,r4079 row227,r4079 row228,row233,row234,row189,row196,row192,row236,row237,row239,row212,row210,r4079 row240,r2047 row241,row81,r2047 row242,row190,r2047 row243,row224,r4079 row244,r4079 row226,g row62,g row19,row247,row251,row253,row219,row218,g row175,g row183,g row254,g row184,g row108,g row182,g row72,g row148,g row38,g row133,g row29,g row4,g row5,g row136,r4079 row256,g row123,r4079 row257,g row73]
  apply prove_submatAS (target := 11824275995) (ngoal := 52532059360) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := bits3) (binit := bits0) (lanes := lanes) (by decide +kernel) (laneList facts (by rfl))
  rw [rootList]
  exact (Bool.and_eq_true_iff.mpr ⟨c0,rfl⟩)

end Region0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2031k13 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(64356335355,13)]) (guard := packedGuard 1) (binit := packedBInit 13 [(64356335355,13)])
    (by decide +kernel) (bc Region0.assembled ball_nil) (by decide +kernel)

def row258 := baseLane 9701733 5 20 [] (by decide +kernel)

def row259 := baseLane 11537196 5 20 [] (by decide +kernel)

def row260 := baseLane 3408717 5 20 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub2039 : SubRefuteFrom 11799405 (inpA 2039) 8 := fromTest 36 [inputLane 2039 (row258.property),inputLane 2039 (row10.property),inputLane 2039 (row259.property),inputLane 2039 (row260.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2039k13 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11799405,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11799405,9)])
    (by decide +kernel) (bc qsub2039 ball_nil) (by decide +kernel)

namespace Region1
abbrev lanes : List (Nat × Nat) := [(33294251999,12),(66588503998,11),(67662254079,11),(16777215,11),(63366237947,10),(8255455,10),(66588250046,10),(16510910,10),(65514246013,10),(24702186967,10),(32220243870,10),(12516335,10),(33294251968,10),(59070221815,10),(33294125023,10),(50478382016,10),(31146116957,9),(7989150,9),(56922213749,9),(32220120990,9),(24702092759,9),(61218229881,9),(11799405,8),(22554084693,8),(48330181440,8),(31146116928,8),(63366479611,10),(59070447095,10),(16244605,9),(33286125535,9),(31146235741,9),(16110121935,9),(64440487740,9),(54774414579,9),(63366475835,9),(66588503936,9),(50478189551,9),(61218463353,9),(62292471482,9),(66572251070,9),(48330365805,9),(8255424,8),(32220241950,8),(24702185495,8),(32220243840,8),(7722845,8),(16110121920,8),(12250030,8),(11983725,8),(48330181485,8),(33294124992,8),(22554170709,8),(41886157287,8),(31138633565,8),(6125015,8),(24696157655,8),(48330365760,8),(50466061248,8),(7518056903,8),(3994575,8),(61218459705,8),(15994749,8),(15445690,8),(15978300,8),(63366234171,8)]

abbrev clear (n : Nat) (s : St) : Bool := !noptF 67662512127 11825324827 55837187300 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 n s.ls s.pz s.ws

abbrev w0 : W := ⟨63,0xffffffffffffffff,0x30003000300030003000300030003000300030003000300030003,0xfffcfffcfffcfffc,0x3000300030003000300030003000300030003fffcfffcfffcfffc,bits25,0,bits25⟩

abbrev w1 : W := ⟨4032,0xffffffff0000000000000000,0x3c003c003c003c003c003c003c003c003c003c003c003c003c003c,0xffc3ffc30000000000000000,0x3c003c003c003c003c003c003c003cffc3ffc3003c003c003c003c,bits29,0,bits29⟩

abbrev w2 : W := ⟨258048,0xffff000000000000000000000000,0x7c007c007c007c007c007c007c007c007c007c007c007c007c007c0,0xf83f000000000000000000000000,0x7c007c007c007c007c007c007c0f83f07c007c007c007c007c007c0,bits16,0,bits16⟩

abbrev w3 : W := ⟨16515072,0xffffffffffffffff0000000000000000000000000000,0x18001800180018001800180018001800180018001800180018001800,0xe7ffe7ffe7ffe7ff0000000000000000000000000000,0x180018001800e7ffe7ffe7ffe7ff1800180018001800180018001800,bits31,0,bits31⟩

abbrev w4 : W := ⟨67645734912,0xffffffffffff00000000000000000000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000e000e000e000e000e000,0x1fff1fff1fff00000000000000000000000000000000000000000000,0x1fff1fff1fffe000e000e000e000e000e000e000e000e000e000e000,bits19,0,bits19⟩

abbrev w5 : W := ⟨1074008129,0xffff0000000000000000000000000000000000000000ffff,0x8440844084408440844084408440844084408440844084408440844,0xf7bb0000000000000000000000000000000000000000f7bb,0x8440844f7bb0844084408440844084408440844084408440844f7bb,bits23,0,bits23⟩

abbrev w6 : W := ⟨2148016258,0xffff0000000000000000ffffffff0000000000000000ffff0000,0x80008000800080008000800080008000800080008000800080008,0xfff70000000000000000fff7fff70000000000000000fff70000,0x8fff70008000800080008fff7fff70008000800080008fff70008,bits5,0,bits5⟩

abbrev w7 : W := ⟨4296032516,0xffff000000000000ffff0000000000000000,0x20812081208120812081208120812081208120812081208120812081,0xdf7e000000000000df7e0000000000000000,0x20812081208120812081df7e208120812081df7e2081208120812081,bits27,0,bits27⟩

abbrev w8 : W := ⟨8592065032,0xffff0000000000000000000000000000ffff00000000ffff00000000,0x11001100110011001100110011001100110011001100110011001100,0xeeff0000000000000000000000000000eeff00000000eeff00000000,0xeeff1100110011001100110011001100eeff11001100eeff11001100,bits11,0,bits11⟩

abbrev w9 : W := ⟨17184130064,0xffff00000000000000000000ffff000000000000,0x42104210421042104210421042104210421042104210421042104210,0xbdef00000000000000000000bdef000000000000,0x4210421042104210bdef42104210421042104210bdef421042104210,bits22,0,bits22⟩

abbrev s2 : St := (0,0x228618a18a28618a28a28a38a18628a28a28a18618628618618a28a18618a18a18628a1862822861821861821861821820,[w0,w1,w3,w4,w5,w6,w7,w8,w9])

abbrev s5 : St := (0,0x218618618a28618a28a18a28618628a28a28a18618618618618a28a1861860860821860861821821821860820860820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

abbrev cs2 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 11 s2

abbrev p2 := clear 11

theorem g2_0n1 : part cs2 p2 0 1 := by decide +kernel

abbrev z2_1 : W := ⟨16515135,0xffffffffffffffff000000000000ffffffffffffffff,0x18031803180318031803180318031803180318031803180318031803,0xe7fce7fce7fce7fc000000000000e7fce7fce7fce7fc,0x180318031803e7fce7fce7fce7fc180318031803e7fce7fce7fce7fc,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s2_1 : St := (16515135,0x228618a18a28218628628a38a18628a28a28a18218628618618a28618618a18a18628a1862822861821861821861821820,[z2_1,w3,w1,w4,w5,w6,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_1 : cs2[1]! = s2_1 := by rfl

abbrev cs2_1 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s2_1

abbrev p2_1 := clear 10

theorem g2_1_0n9 : part cs2_1 p2_1 0 9 := by decide +kernel

theorem g2_1_9n15 : part cs2_1 p2_1 9 15 := by decide +kernel

theorem g2_1_24n12 : part cs2_1 p2_1 24 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_1 : clear 11 s2_1 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs2_1.all p2_1 = true
  let go := @part_next St cs2_1 p2_1
  exact @go 0 9 g2_1_0n9 (@go 9 15 g2_1_9n15 (@go 24 12 g2_1_24n12 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g2_1n1 : ((cs2.drop 1).take 1).all p2 = true := by
  exact checkedPart cs2 p2 1 ((congrArg p2 link2_1).trans h2_1)

theorem g2_2n1 : part cs2 p2 2 1 := by decide +kernel

abbrev z2_3 : W := ⟨4296032575,0xffff000000000000ffffffffffffffffffff,0x20832083208320832083208320832083208320832083208320832083,0xdf7c000000000000df7cdf7cdf7cdf7cdf7c,0x20832083208320832083df7c208320832083df7cdf7cdf7cdf7cdf7c,0,0,0⟩

abbrev s2_3 : St := (4296032575,0x228618a18a28618a28a28a38a18628a28a28a18618628618618a28a18618a18a18628a1862822861821861821861821820,[z2_3,w1,w3,w4,w5,w6,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_3 : cs2[3]! = s2_3 := by rfl

abbrev cs2_3 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s2_3

abbrev p2_3 := clear 10

theorem g2_3_0n12 : part cs2_3 p2_3 0 12 := by decide +kernel

theorem g2_3_12n15 : part cs2_3 p2_3 12 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_3 : clear 11 s2_3 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs2_3.all p2_3 = true
  let go := @part_next St cs2_3 p2_3
  exact @go 0 12 g2_3_0n12 (@go 12 15 g2_3_12n15 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g2_3n1 : ((cs2.drop 3).take 1).all p2 = true := by
  exact checkedPart cs2 p2 3 ((congrArg p2 link2_3).trans h2_3)

theorem g2_4n2 : part cs2 p2 4 2 := by decide +kernel

theorem g2_6n1 : part cs2 p2 6 1 := by decide +kernel

theorem g2_7n2 : part cs2 p2 7 2 := by decide +kernel

abbrev z2_9 : W := ⟨1074012097,0xffff00000000000000000000ffffffff000000000000ffff,0x87c087c087c087c087c087c087c087c087c087c087c087c087c087c,0xf78300000000000000000000f783f783000000000000f783,0x87c087cf783087c087c087c087c087cf783f783087c087c087cf783,0x1000000000000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s2_9 : St := (1074012097,0x228618a18a28618a28a28a38a18628a28a28a18618628618618a28a18618a18a18628a1862822861821861821861821820,[z2_9,w0,w3,w4,w6,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_9 : cs2[9]! = s2_9 := by rfl

abbrev cs2_9 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s2_9

abbrev p2_9 := clear 10

theorem g2_9_0n2 : part cs2_9 p2_9 0 2 := by decide +kernel

theorem g2_9_2n1 : part cs2_9 p2_9 2 1 := by decide +kernel

theorem g2_9_3n5 : part cs2_9 p2_9 3 5 := by decide +kernel

theorem g2_9_8n2 : part cs2_9 p2_9 8 2 := by decide +kernel

theorem g2_9_10n2 : part cs2_9 p2_9 10 2 := by decide +kernel

abbrev z2_9_12 : W := ⟨2164007042,0xffff0000ffffffffffffffffffff0000000000000000ffff0000,0x18081808180818081808180818081808180818081808180818081808,0xe7f70000e7f7e7f7e7f7e7f7e7f70000000000000000e7f70000,0x1808e7f71808e7f7e7f7e7f7e7f7e7f71808180818081808e7f71808,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s2_9_12 : St := (2164007042,0x228618a18a28618a28a28a38a18628a28a28a18618628618618a28a18618a18a18628a1862822861821861821861821820,[z2_9_12,z2_9,w0,w4,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_9_12 : cs2_9[12]! = s2_9_12 := by rfl

abbrev cs2_9_12 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 9 s2_9_12

abbrev p2_9_12 := clear 9

theorem g2_9_12_0n11 : part cs2_9_12 p2_9_12 0 11 := by decide +kernel

theorem g2_9_12_11n2 : part cs2_9_12 p2_9_12 11 2 := by decide +kernel

theorem g2_9_12_13n14 : part cs2_9_12 p2_9_12 13 14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_9_12 : clear 10 s2_9_12 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs2_9_12.all p2_9_12 = true
  let go := @part_next St cs2_9_12 p2_9_12
  exact @go 0 11 g2_9_12_0n11 (@go 11 2 g2_9_12_11n2 (@go 13 14 g2_9_12_13n14 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g2_9_12n1 : ((cs2_9.drop 12).take 1).all p2_9 = true := by
  exact checkedPart cs2_9 p2_9 12 ((congrArg p2_9 link2_9_12).trans h2_9_12)

theorem g2_9_13n1 : part cs2_9 p2_9 13 1 := by decide +kernel

theorem g2_9_14n8 : part cs2_9 p2_9 14 8 := by decide +kernel

theorem g2_9_22n11 : part cs2_9 p2_9 22 11 := by decide +kernel

theorem g2_9_33n6 : part cs2_9 p2_9 33 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_9 : clear 11 s2_9 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs2_9.all p2_9 = true
  let go := @part_next St cs2_9 p2_9
  exact @go 0 2 g2_9_0n2 (@go 2 1 g2_9_2n1 (@go 3 5 g2_9_3n5 (@go 8 2 g2_9_8n2 (@go 10 2 g2_9_10n2 (@go 12 1 g2_9_12n1 (@go 13 1 g2_9_13n1 (@go 14 8 g2_9_14n8 (@go 22 11 g2_9_22n11 (@go 33 6 g2_9_33n6 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
theorem g2_9n1 : ((cs2.drop 9).take 1).all p2 = true := by
  exact checkedPart cs2 p2 9 ((congrArg p2 link2_9).trans h2_9)

abbrev z2_10 : W := ⟨1074012097,0xffff00000000000000000000ffffffff000000000000ffff,0x87c087c087c087c087c087c087c087c087c087c087c087c087c087c,0xf78300000000000000000000f783f783000000000000f783,0x87c087cf783087c087c087c087c087cf783f783087c087c087cf783,0x1000000000000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s2_10 : St := (1074012097,0x218618a08a28618a28a28a38a18628a28618a18618628608618a28a18618a18a18628a1862822861821861821861821820,[z2_10,w1,w0,w3,w4,w6,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_10 : cs2[10]! = s2_10 := by rfl

abbrev cs2_10 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s2_10

abbrev p2_10 := clear 10

theorem g2_10_0n8 : part cs2_10 p2_10 0 8 := by decide +kernel

theorem g2_10_8n2 : part cs2_10 p2_10 8 2 := by decide +kernel

theorem g2_10_10n1 : part cs2_10 p2_10 10 1 := by decide +kernel

theorem g2_10_11n12 : part cs2_10 p2_10 11 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_10 : clear 11 s2_10 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs2_10.all p2_10 = true
  let go := @part_next St cs2_10 p2_10
  exact @go 0 8 g2_10_0n8 (@go 8 2 g2_10_8n2 (@go 10 1 g2_10_10n1 (@go 11 12 g2_10_11n12 (by decide +kernel))))

set_option maxRecDepth 100000 in
theorem g2_10n1 : ((cs2.drop 10).take 1).all p2 = true := by
  exact checkedPart cs2 p2 10 ((congrArg p2 link2_10).trans h2_10)

theorem g2_11n1 : part cs2 p2 11 1 := by decide +kernel

theorem g2_12n2 : part cs2 p2 12 2 := by decide +kernel

theorem g2_14n3 : part cs2 p2 14 3 := by decide +kernel

abbrev z2_17 : W := ⟨2164007042,0xffff0000ffffffffffffffffffff0000000000000000ffff0000,0x18081808180818081808180818081808180818081808180818081808,0xe7f70000e7f7e7f7e7f7e7f7e7f70000000000000000e7f70000,0x1808e7f71808e7f7e7f7e7f7e7f7e7f71808180818081808e7f71808,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s2_17 : St := (2164007042,0x228618a18a28618a28a28a38a18628a28a28a18618628618618a28a18618a18a18628a1862822861821861821861821820,[z2_17,w0,w1,w4,w5,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link2_17 : cs2[17]! = s2_17 := by rfl

abbrev cs2_17 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 10 s2_17

abbrev p2_17 := clear 10

theorem g2_17_0n9 : part cs2_17 p2_17 0 9 := by decide +kernel

theorem g2_17_9n9 : part cs2_17 p2_17 9 9 := by decide +kernel

theorem g2_17_18n10 : part cs2_17 p2_17 18 10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2_17 : clear 11 s2_17 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs2_17.all p2_17 = true
  let go := @part_next St cs2_17 p2_17
  exact @go 0 9 g2_17_0n9 (@go 9 9 g2_17_9n9 (@go 18 10 g2_17_18n10 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g2_17n1 : ((cs2.drop 17).take 1).all p2 = true := by
  exact checkedPart cs2 p2 17 ((congrArg p2 link2_17).trans h2_17)

theorem g2_18n1 : part cs2 p2 18 1 := by decide +kernel

theorem g2_19n2 : part cs2 p2 19 2 := by decide +kernel

theorem g2_21n2 : part cs2 p2 21 2 := by decide +kernel

theorem g2_23n4 : part cs2 p2 23 4 := by decide +kernel

theorem g2_27n5 : part cs2 p2 27 5 := by decide +kernel

theorem g2_32n3 : part cs2 p2 32 3 := by decide +kernel

theorem g2_35n12 : part cs2 p2 35 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2 : clear 12 s2 = true := by
  apply clear_one (k := 9) (early := by decide +kernel)
  change cs2.all p2 = true
  let go := @part_next St cs2 p2
  exact @go 0 1 g2_0n1 (@go 1 1 g2_1n1 (@go 2 1 g2_2n1 (@go 3 1 g2_3n1 (@go 4 2 g2_4n2 (@go 6 1 g2_6n1 (@go 7 2 g2_7n2 (@go 9 1 g2_9n1 (@go 10 1 g2_10n1 (@go 11 1 g2_11n1 (@go 12 2 g2_12n2 (@go 14 3 g2_14n3 (@go 17 1 g2_17n1 (@go 18 1 g2_18n1 (@go 19 2 g2_19n2 (@go 21 2 g2_21n2 (@go 23 4 g2_23n4 (@go 27 5 g2_27n5 (@go 32 3 g2_32n3 (@go 35 12 g2_35n12 (by decide +kernel))))))))))))))))))))

abbrev cs5 := kidsL 67662512127 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff bits3 11 s5

abbrev p5 := clear 11

theorem g5_0n5 : part cs5 p5 0 5 := by decide +kernel

theorem g5_5n2 : part cs5 p5 5 2 := by decide +kernel

theorem g5_7n1 : part cs5 p5 7 1 := by decide +kernel

theorem g5_8n7 : part cs5 p5 8 7 := by decide +kernel

theorem g5_15n8 : part cs5 p5 15 8 := by decide +kernel

theorem g5_23n6 : part cs5 p5 23 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5 : clear 12 s5 = true := by
  apply clear_one (k := 9) (early := by decide +kernel)
  change cs5.all p5 = true
  let go := @part_next St cs5 p5
  exact @go 0 5 g5_0n5 (@go 5 2 g5_5n2 (@go 7 1 g5_7n1 (@go 8 7 g5_8n7 (@go 15 8 g5_15n8 (@go 23 6 g5_23n6 (by decide +kernel))))))
end Region1

namespace Block0
abbrev lanes : List (Nat × Nat) := [(33294251968,10),(24702186967,10),(32220243870,10),(8255455,10),(33294125023,10),(7989150,9),(24702092759,9),(31146116957,9),(32220120990,9),(31146116928,8),(22554084693,8),(16110121935,9),(31146235741,9),(33286125535,9),(8255424,8),(32220241950,8)]

abbrev clear (n : Nat) (s : St) : Bool := !noptF 33294251999 11816936219 21477315780 0xfffffffffffffffffffffffffffffffffffffff bits36 n s.ls s.pz s.ws

abbrev w0 : W := ⟨31,281474976710655,0x1001001001001001001001001001001001001,281406240452606,0x1001001001001001001001001ffeffeffeffe,0x1000000040000000000001,0,0x1000000040000000000001⟩

abbrev w1 : W := ⟨1984,0xffffff000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00e,0xff1ff1000000000000,0xe00e00e00e00e00e00eff1ff100e00e00e00e,0x40000000000000000000000,0,0x40000000000000000000000⟩

abbrev w2 : W := ⟨126976,0xfff000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f0,0xf0f000000000000000000,0xf00f00f00f00f00f0f0f0f00f00f00f00f00f0,1171221844875804672,0,1171221844875804672⟩

abbrev w3 : W := ⟨8126464,0xfffffffff000000000000000000000,0x300300300300300300300300300300300300300,0xcffcffcff000000000000000000000,0x300300300cffcffcff300300300300300300300,0x40000000000000000000,0,0x40000000000000000000⟩

abbrev w4 : W := ⟨33285996544,0xfffffffff000000000000000000000000000000,0xc00c00c00c00c00c00c00c00c00c00c00c00c00,0x3ff3ff3ff000000000000000000000000000000,0x3ff3ff3ffc00c00c00c00c00c00c00c00c00c00,0x1000000000000040040000,0,0x1000000000000040040000⟩

abbrev w5 : W := ⟨1074008129,0xfff000000000000000000000000000fff,0x112112112112112112112112112112112112112,0xeed000000000000000000000000000eed,0x112112eed112112112112112112112112112eed,0x40000000001000040001000,0,0x40000000001000040001000⟩

abbrev w6 : W := ⟨2148016258,0xfff000000000ffffff000000000000fff000,0x4004004004004004004004004004004004004,0xffb000000000ffbffb000000000000ffb000,0x4ffb004004004ffbffb004004004004ffb004,0x1001040040000000000,0,0x1001040040000000000⟩

abbrev w7 : W := ⟨4296032516,0xfff000000000fff000000000000,0x421421421421421421421421421421421421421,0xbde000000000bde000000000000,0x421421421421bde421421421bde421421421421,0,0,0⟩

abbrev w8 : W := ⟨8592065032,0xfff000000000000000000fff000000fff000000,0x240240240240240240240240240240240240240,0xdbf000000000000000000dbf000000dbf000000,0xdbf240240240240240240dbf240240dbf240240,1152921573326323776,0,1152921573326323776⟩

abbrev w9 : W := ⟨17184130064,0xfff000000000000000fff000000000,0x888888888888888888888888888888888888888,0x777000000000000000777000000000,0x888888888777888888888888888777888888888,0x40000000000000000,0,0x40000000000000000⟩

abbrev s26 : St := (0,0x8a1861861862861861821820,[w0,w1,w3,w4,w6,w7,w8,w9])

abbrev s32 : St := (0,0x861861861861861821820820,[w0,w1,w3,w4,w5,w6,w7,w8,w9])

abbrev s35 : St := (0,0x861861860820820820820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

abbrev cs26 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 10 s26

abbrev p26 := clear 10

theorem g26_0n1 : part cs26 p26 0 1 := by decide +kernel

theorem g26_1n1 : part cs26 p26 1 1 := by decide +kernel

abbrev z26_2 : W := ⟨2148016287,0xfff000000000ffffff000000ffffffffffff,0x5005005005005005005005005005005005005,0xffa000000000ffaffa000000ffaffaffaffa,0x5ffa005005005ffaffa005005ffaffaffaffa,18014398509481984,0,18014398509481984⟩

abbrev s26_2 : St := (2148016287,0x8a1861861862861861821820,[z26_2,w1,w3,w4,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link26_2 : cs26[2]! = s26_2 := by rfl

abbrev cs26_2 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 9 s26_2

abbrev p26_2 := clear 9

theorem g26_2_0n17 : part cs26_2 p26_2 0 17 := by decide +kernel

theorem g26_2_17n17 : part cs26_2 p26_2 17 17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26_2 : clear 10 s26_2 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs26_2.all p26_2 = true
  let go := @part_next St cs26_2 p26_2
  exact @go 0 17 g26_2_0n17 (@go 17 17 g26_2_17n17 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g26_2n1 : ((cs26.drop 2).take 1).all p26 = true := by
  exact checkedPart cs26 p26 2 ((congrArg p26 link26_2).trans h26_2)

theorem g26_3n1 : part cs26 p26 3 1 := by decide +kernel

abbrev z26_4 : W := ⟨4296032543,0xfff000000000fffffffffffffff,0x421421421421421421421421421421421421421,0xbde000000000bdebdebdebdebde,0x421421421421bde421421421bdebdebdebdebde,0,0,0⟩

abbrev s26_4 : St := (4296032543,0x8a1861861862861861821820,[z26_4,w7,w1,w3,w4,w6,w8,w9])

set_option maxRecDepth 100000 in
theorem link26_4 : cs26[4]! = s26_4 := by rfl

abbrev cs26_4 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 9 s26_4

abbrev p26_4 := clear 9

theorem g26_4_0n20 : part cs26_4 p26_4 0 20 := by decide +kernel

theorem g26_4_20n18 : part cs26_4 p26_4 20 18 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26_4 : clear 10 s26_4 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs26_4.all p26_4 = true
  let go := @part_next St cs26_4 p26_4
  exact @go 0 20 g26_4_0n20 (@go 20 18 g26_4_20n18 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g26_4n1 : ((cs26.drop 4).take 1).all p26 = true := by
  exact checkedPart cs26 p26 4 ((congrArg p26 link26_4).trans h26_4)

theorem g26_5n4 : part cs26 p26 5 4 := by decide +kernel

theorem g26_9n2 : part cs26 p26 9 2 := by decide +kernel

theorem g26_11n2 : part cs26 p26 11 2 := by decide +kernel

theorem g26_13n1 : part cs26 p26 13 1 := by decide +kernel

theorem g26_14n4 : part cs26 p26 14 4 := by decide +kernel

theorem g26_18n3 : part cs26 p26 18 3 := by decide +kernel

abbrev z26_21 : W := ⟨8598094344,0xfff000000fffffffff000fff000000fff000000,0x340340340340340340340340340340340340340,0xcbf000000cbfcbfcbf000cbf000000cbf000000,0xcbf340340cbfcbfcbf340cbf340340cbf340340,0,0,0⟩

abbrev s26_21 : St := (8598094344,0x8a1861861862861861821820,[z26_21,w0,w1,w4,w6,w7,w9])

set_option maxRecDepth 100000 in
theorem link26_21 : cs26[21]! = s26_21 := by rfl

abbrev cs26_21 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 9 s26_21

abbrev p26_21 := clear 9

theorem g26_21_0n10 : part cs26_21 p26_21 0 10 := by decide +kernel

theorem g26_21_10n20 : part cs26_21 p26_21 10 20 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26_21 : clear 10 s26_21 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs26_21.all p26_21 = true
  let go := @part_next St cs26_21 p26_21
  exact @go 0 10 g26_21_0n10 (@go 10 20 g26_21_10n20 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g26_21n1 : ((cs26.drop 21).take 1).all p26 = true := by
  exact checkedPart cs26 p26 21 ((congrArg p26 link26_21).trans h26_21)

theorem g26_22n4 : part cs26 p26 22 4 := by decide +kernel

theorem g26_26n4 : part cs26 p26 26 4 := by decide +kernel

theorem g26_30n6 : part cs26 p26 30 6 := by decide +kernel

theorem g26_36n11 : part cs26 p26 36 11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c26 : clear 11 s26 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs26.all p26 = true
  let go := @part_next St cs26 p26
  exact @go 0 1 g26_0n1 (@go 1 1 g26_1n1 (@go 2 1 g26_2n1 (@go 3 1 g26_3n1 (@go 4 1 g26_4n1 (@go 5 4 g26_5n4 (@go 9 2 g26_9n2 (@go 11 2 g26_11n2 (@go 13 1 g26_13n1 (@go 14 4 g26_14n4 (@go 18 3 g26_18n3 (@go 21 1 g26_21n1 (@go 22 4 g26_22n4 (@go 26 4 g26_26n4 (@go 30 6 g26_30n6 (@go 36 11 g26_36n11 (by decide +kernel))))))))))))))))

abbrev cs32 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 10 s32

abbrev p32 := clear 10

theorem g32_0n4 : part cs32 p32 0 4 := by decide +kernel

theorem g32_4n4 : part cs32 p32 4 4 := by decide +kernel

theorem g32_8n3 : part cs32 p32 8 3 := by decide +kernel

theorem g32_11n6 : part cs32 p32 11 6 := by decide +kernel

theorem g32_17n5 : part cs32 p32 17 5 := by decide +kernel

theorem g32_22n1 : part cs32 p32 22 1 := by decide +kernel

theorem g32_23n5 : part cs32 p32 23 5 := by decide +kernel

theorem g32_28n7 : part cs32 p32 28 7 := by decide +kernel

theorem g32_35n19 : part cs32 p32 35 19 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : clear 11 s32 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs32.all p32 = true
  let go := @part_next St cs32 p32
  exact @go 0 4 g32_0n4 (@go 4 4 g32_4n4 (@go 8 3 g32_8n3 (@go 11 6 g32_11n6 (@go 17 5 g32_17n5 (@go 22 1 g32_22n1 (@go 23 5 g32_23n5 (@go 28 7 g32_28n7 (@go 35 19 g32_35n19 (by decide +kernel)))))))))

abbrev cs35 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 10 s35

abbrev p35 := clear 10

theorem g35_0n3 : part cs35 p35 0 3 := by decide +kernel

theorem g35_3n5 : part cs35 p35 3 5 := by decide +kernel

theorem g35_8n2 : part cs35 p35 8 2 := by decide +kernel

abbrev z35_10 : W := ⟨2148018114,0xfff000000000ffffffffffff000000fff000,0xe00e00e00e00e00e00e00e00e00e00e00e00e,0xff1000000000ff1ff1ff1ff1000000ff1000,0xeff100e00e00eff1ff1ff1ff100e00eff100e,0,0,0⟩

abbrev s35_10 : St := (2148018114,0x861861860820820820820820,[z35_10,w0,w2,w3,w4,w5,w7,w8,w9])

set_option maxRecDepth 100000 in
theorem link35_10 : cs35[10]! = s35_10 := by rfl

abbrev cs35_10 := kidsL 33294251999 0xfffffffffffffffffffffffffffffffffffffff bits36 9 s35_10

abbrev p35_10 := clear 9

theorem g35_10_0n13 : part cs35_10 p35_10 0 13 := by decide +kernel

theorem g35_10_13n13 : part cs35_10 p35_10 13 13 := by decide +kernel

theorem g35_10_26n4 : part cs35_10 p35_10 26 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h35_10 : clear 10 s35_10 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs35_10.all p35_10 = true
  let go := @part_next St cs35_10 p35_10
  exact @go 0 13 g35_10_0n13 (@go 13 13 g35_10_13n13 (@go 26 4 g35_10_26n4 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g35_10n1 : ((cs35.drop 10).take 1).all p35 = true := by
  exact checkedPart cs35 p35 10 ((congrArg p35 link35_10).trans h35_10)

theorem g35_11n13 : part cs35 p35 11 13 := by decide +kernel

theorem g35_24n2 : part cs35 p35 24 2 := by decide +kernel

theorem g35_26n7 : part cs35 p35 26 7 := by decide +kernel

theorem g35_33n8 : part cs35 p35 33 8 := by decide +kernel

theorem g35_41n10 : part cs35 p35 41 10 := by decide +kernel

theorem g35_51n11 : part cs35 p35 51 11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c35 : clear 11 s35 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs35.all p35 = true
  let go := @part_next St cs35 p35
  exact @go 0 3 g35_0n3 (@go 3 5 g35_3n5 (@go 8 2 g35_8n2 (@go 10 1 g35_10n1 (@go 11 13 g35_11n13 (@go 24 2 g35_24n2 (@go 26 7 g35_26n7 (@go 33 8 g35_33n8 (@go 41 10 g35_41n10 (@go 51 11 g35_51n11 (by decide +kernel))))))))))
end Block0

def row261 := baseLane 13962052416 5 20 [] (by decide +kernel)

def row262 := baseLane 22554084672 5 20 [] (by decide +kernel)

def row263 := baseLane 30072112896 5 20 [] (by decide +kernel)

def row264 := baseLane 31146116928 7 36 [row261,row262,row9,row263] (by decide +kernel)

def row265 := baseLane 7518056896 6 36 [] (by decide +kernel)

def row266 := baseLane 13962105664 6 35 [] (by decide +kernel)

def row267 := baseLane 3994560 6 35 [] (by decide +kernel)

def row268 := baseLane 16106189760 6 36 [] (by decide +kernel)

def row269 := baseLane 15036113792 6 35 [] (by decide +kernel)

def row270 := baseLane 16110060480 6 35 [] (by decide +kernel)

def row271 := baseLane 7516221888 5 20 [] (by decide +kernel)

def row272 := baseLane 3728256 5 20 [] (by decide +kernel)

def row273 := baseLane 15032443776 5 20 [] (by decide +kernel)

def row274 := baseLane 7518028224 5 20 [] (by decide +kernel)

def row275 := baseLane 15036056448 5 18 [] (by decide +kernel)

def row276 := baseLane 1864128 4 20 [] (by decide +kernel)

def row277 := baseLane 13958697792 4 20 [] (by decide +kernel)

def row278 := baseLane 15036112896 3 20 [] (by decide +kernel)

def row279 := baseLane 13962104832 3 18 [] (by decide +kernel)

def row280 := baseLane 16110121920 7 64 [row265,row266,row267,row268,row269,row270,row271,row272,row273,row274,row261,row275,row276,row277,row278,row279] (by decide +kernel)

def row281 := baseLane 30072227584 6 35 [] (by decide +kernel)

def row282 := baseLane 22554170688 5 32 [] (by decide +kernel)

def row283 := baseLane 26850203200 5 32 [] (by decide +kernel)

def row284 := baseLane 7456512 4 20 [] (by decide +kernel)

def row285 := baseLane 7722816 4 32 [] (by decide +kernel)

def row286 := baseLane 31138633536 4 32 [] (by decide +kernel)

def row287 := baseLane 31146233856 4 32 [] (by decide +kernel)

def row288 := baseLane 5592384 3 18 [] (by decide +kernel)

def row289 := baseLane 31146235712 7 60 [row264,row266,row281,row261,row262,row9,row263,row282,row283,row277,row284,row285,row286,row287,row288,row279] (by decide +kernel)

def row290 := baseLane 7989120 6 36 [] (by decide +kernel)

def row291 := baseLane 6124992 5 35 [] (by decide +kernel)

def row292 := baseLane 7190208 5 32 [] (by decide +kernel)

def row293 := baseLane 2929344 3 18 [] (by decide +kernel)

def row294 := baseLane 3461952 3 18 [] (by decide +kernel)

def row295 := baseLane 5858688 3 20 [] (by decide +kernel)

def row296 := baseLane 6657600 2 14 [] (by decide +kernel)

def row297 := baseLane 8255424 7 54 [row267,row290,row272,row99,row291,row292,row276,row284,row285,row293,row159,row294,row288,row295,row296] (by decide +kernel)

def row298 := baseLane 32212379520 6 35 [] (by decide +kernel)

def row299 := baseLane 24696157632 5 32 [] (by decide +kernel)

def row300 := baseLane 28991141568 5 35 [] (by decide +kernel)

def row301 := baseLane 11811205824 3 20 [] (by decide +kernel)

def row302 := baseLane 26843649600 3 18 [] (by decide +kernel)

def row303 := baseLane 23622411648 3 18 [] (by decide +kernel)

def row304 := baseLane 30064887552 3 18 [] (by decide +kernel)

def row305 := baseLane 22548665664 2 14 [] (by decide +kernel)

def row306 := baseLane 33286125504 7 54 [row268,row298,row271,row273,row299,row300,row277,row102,row286,row301,row160,row302,row303,row304,row305] (by decide +kernel)

def row307 := baseLane 32220120960 6 35 [] (by decide +kernel)

def row308 := baseLane 32220241920 4 36 [] (by decide +kernel)

def row309 := baseLane 32220243840 7 64 [row269,row98,row290,row298,row281,row307,row272,row99,row273,row275,row22,row263,row102,row284,row308,row278] (by decide +kernel)

def row310 := baseLane 24702092736 6 36 [] (by decide +kernel)

def row311 := baseLane 23628088704 3 20 [] (by decide +kernel)

def row312 := baseLane 33294124992 7 56 [row264,row270,row310,row20,row307,row274,row261,row262,row9,row275,row22,row263,row24,row3,row311] (by decide +kernel)

def row313 := baseLane 33294251968 9 99 [row264,row280,row289,row297,row306,row309,row312,row265,row266,row267,row268,row269,row98,row281,row290,row298] (by decide +kernel)

def row314 := baseLane 5506389 5 20 [] (by decide +kernel)

def row315 := baseLane 22548579669 5 20 [] (by decide +kernel)

def row316 := baseLane 22554083349 5 20 [] (by decide +kernel)

def row317 := baseLane 22554084693 7 36 [row262,row314,row315,row316] (by decide +kernel)

def row318 := baseLane 7518028231 6 35 [] (by decide +kernel)

def row319 := baseLane 23628088726 6 35 [] (by decide +kernel)

def row320 := baseLane 24702091287 6 32 [] (by decide +kernel)

def row321 := baseLane 1835463 5 20 [] (by decide +kernel)

def row322 := baseLane 23622321558 5 20 [] (by decide +kernel)

def row323 := baseLane 6030807 5 35 [] (by decide +kernel)

def row324 := baseLane 24696063447 5 36 [] (by decide +kernel)

def row325 := baseLane 7518027783 4 18 [] (by decide +kernel)

def row326 := baseLane 24702092759 8 63 [row317,row310,row318,row319,row320,row274,row262,row321,row314,row315,row322,row316,row323,row324,row325,row24] (by decide +kernel)

def row327 := baseLane 1864135 6 36 [] (by decide +kernel)

def row328 := baseLane 29127 5 20 [] (by decide +kernel)

def row329 := baseLane 7516221895 5 36 [] (by decide +kernel)

def row330 := baseLane 7518056455 4 35 [] (by decide +kernel)

def row331 := baseLane 7516193223 3 20 [] (by decide +kernel)

def row332 := baseLane 7518056448 3 20 [] (by decide +kernel)

def row333 := baseLane 1863687 3 20 [] (by decide +kernel)

def row334 := baseLane 7516221447 2 20 [] (by decide +kernel)

def row335 := baseLane 7518056903 7 56 [row265,row327,row318,row271,row328,row274,row321,row329,row276,row325,row330,row331,row332,row333,row334] (by decide +kernel)

def row336 := baseLane 5592405 6 35 [] (by decide +kernel)

def row337 := baseLane 22554169365 6 35 [] (by decide +kernel)

def row338 := baseLane 22548665685 5 32 [] (by decide +kernel)

def row339 := baseLane 5591061 4 20 [] (by decide +kernel)

def row340 := baseLane 87381 3 18 [] (by decide +kernel)

def row341 := baseLane 22554169344 3 18 [] (by decide +kernel)

def row342 := baseLane 22548664341 3 18 [] (by decide +kernel)

def row343 := baseLane 22554170709 7 54 [row317,row336,row337,row262,row314,row315,row316,row282,row338,row339,row288,row340,row341,row342,row305] (by decide +kernel)

def row344 := baseLane 91542 5 20 [] (by decide +kernel)

def row345 := baseLane 95703 5 35 [] (by decide +kernel)

def row346 := baseLane 23622411670 5 35 [] (by decide +kernel)

def row347 := baseLane 24696156183 4 36 [] (by decide +kernel)

def row348 := baseLane 24696157655 7 63 [row271,row328,row344,row315,row322,row299,row329,row338,row345,row346,row324,row158,row347,row160,row303,row340] (by decide +kernel)

def row349 := baseLane 6125015 7 64 [] (by decide +kernel)

def row350 := baseLane 6123543 5 35 [] (by decide +kernel)

def row351 := baseLane 24702185472 4 36 [] (by decide +kernel)

def row352 := baseLane 24702185495 7 63 [row337,row320,row316,row350,row339,row325,row351,row330,row141,row347,row332,row144,row341,row333,row342,row56] (by decide +kernel)

def row353 := baseLane 5858710 6 35 [] (by decide +kernel)

def row354 := baseLane 24702186967 9 100 [row326,row317,row335,row343,row348,row349,row352,row265,row327,row336,row353,row310,row318,row319,row320,row337] (by decide +kernel)

def row355 := baseLane 3728270 6 35 [] (by decide +kernel)

def row356 := baseLane 124830 6 36 [] (by decide +kernel)

def row357 := baseLane 7456540 6 36 [] (by decide +kernel)

def row358 := baseLane 58254 5 20 [] (by decide +kernel)

def row359 := baseLane 3670926 5 18 [] (by decide +kernel)

def row360 := baseLane 7341852 5 18 [] (by decide +kernel)

def row361 := baseLane 7866270 5 32 [] (by decide +kernel)

def row362 := baseLane 7987230 5 35 [] (by decide +kernel)

def row363 := baseLane 7454748 4 20 [] (by decide +kernel)

def row364 := baseLane 7989150 8 63 [row290,row355,row353,row109,row356,row357,row272,row99,row358,row344,row359,row360,row361,row362,row363,row40] (by decide +kernel)

def row365 := baseLane 30072112924 6 35 [] (by decide +kernel)

def row366 := baseLane 32212256670 6 35 [] (by decide +kernel)

def row367 := baseLane 32220119070 6 32 [] (by decide +kernel)

def row368 := baseLane 30072111132 5 20 [] (by decide +kernel)

def row369 := baseLane 15036056462 5 32 [] (by decide +kernel)

def row370 := baseLane 32220120990 8 60 [row307,row319,row39,row365,row366,row367,row275,row22,row359,row263,row360,row322,row368,row369,row361,row40] (by decide +kernel)

def row371 := baseLane 30072225820 6 35 [] (by decide +kernel)

def row372 := baseLane 30064887580 5 35 [] (by decide +kernel)

def row373 := baseLane 116508 4 20 [] (by decide +kernel)

def row374 := baseLane 30064772892 3 20 [] (by decide +kernel)

def row375 := baseLane 30072225792 3 18 [] (by decide +kernel)

def row376 := baseLane 30064885788 3 18 [] (by decide +kernel)

def row377 := baseLane 30072227612 7 56 [row281,row357,row365,row371,row263,row360,row368,row372,row284,row373,row363,row304,row374,row375,row376] (by decide +kernel)

def row378 := baseLane 15032443790 5 35 [] (by decide +kernel)

def row379 := baseLane 15032386446 4 18 [] (by decide +kernel)

def row380 := baseLane 32212377630 4 36 [] (by decide +kernel)

def row381 := baseLane 32212379550 7 64 [row298,row356,row366,row273,row358,row344,row322,row378,row346,row110,row372,row102,row373,row379,row380,row376] (by decide +kernel)

def row382 := baseLane 15036055566 4 18 [] (by decide +kernel)

def row383 := baseLane 15036112910 4 35 [] (by decide +kernel)

def row384 := baseLane 3727374 3 20 [] (by decide +kernel)

def row385 := baseLane 32220241950 7 63 [row371,row367,row368,row362,row363,row382,row308,row383,row111,row380,row278,row104,row384,row375,row376,row45] (by decide +kernel)

def row386 := baseLane 32220243870 9 99 [row364,row370,row309,row115,row377,row381,row385,row269,row98,row281,row298,row290,row355,row353,row109,row371] (by decide +kernel)

def row387 := baseLane 3994575 7 64 [] (by decide +kernel)

def row388 := baseLane 7722845 7 63 [] (by decide +kernel)

def row389 := baseLane 3461965 6 35 [] (by decide +kernel)

def row390 := baseLane 62415 6 36 [] (by decide +kernel)

def row391 := baseLane 7604061 6 35 [] (by decide +kernel)

def row392 := baseLane 8255455 9 100 [row364,row297,row387,row349,row388,row267,row327,row389,row336,row390,row290,row355,row353,row109,row391,row357] (by decide +kernel)

def row393 := baseLane 13962052429 6 35 [] (by decide +kernel)

def row394 := baseLane 31138514781 6 35 [] (by decide +kernel)

def row395 := baseLane 31146115101 6 35 [] (by decide +kernel)

def row396 := baseLane 31146116957 8 63 [row264,row317,row393,row6,row365,row391,row394,row395,row261,row262,row9,row263,row260,row314,row368,row360] (by decide +kernel)

def row397 := baseLane 3933135 6 35 [] (by decide +kernel)

def row398 := baseLane 13958644557 4 18 [] (by decide +kernel)

def row399 := baseLane 16110059535 4 32 [] (by decide +kernel)

def row400 := baseLane 16110060495 7 60 [row270,row318,row393,row397,row274,row261,row321,row260,row275,row359,row369,row398,row379,row325,row382,row399] (by decide +kernel)

def row401 := baseLane 13962051597 3 20 [] (by decide +kernel)

def row402 := baseLane 23628087318 2 18 [] (by decide +kernel)

def row403 := baseLane 33294123039 7 50 [row320,row367,row395,row316,row368,row325,row382,row17,row399,row43,row56,row45,row401,row402,row59] (by decide +kernel)

def row404 := baseLane 33294125023 9 96 [row326,row396,row370,row264,row317,row312,row400,row47,row403,row270,row310,row318,row20,row393,row320,row394] (by decide +kernel)

def row405 := baseLane 13958697805 5 36 [] (by decide +kernel)

def row406 := baseLane 54093 4 20 [] (by decide +kernel)

def row407 := baseLane 13962104845 4 35 [] (by decide +kernel)

def row408 := baseLane 3461133 3 18 [] (by decide +kernel)

def row409 := baseLane 13958696973 1 20 [] (by decide +kernel)

def row410 := baseLane 13962105677 7 56 [row266,row389,row393,row261,row260,row405,row277,row406,row398,row407,row294,row279,row408,row401,row409] (by decide +kernel)

def row411 := baseLane 16110121935 8 99 [row280,row335,row410,row387,row400,row265,row266,row269,row268,row267,row327,row389,row355,row390,row318,row397] (by decide +kernel)

def row412 := baseLane 26843649625 4 36 [] (by decide +kernel)

def row413 := baseLane 120669 4 35 [] (by decide +kernel)

def row414 := baseLane 31138633565 7 63 [row394,row315,row405,row338,row372,row277,row406,row373,row398,row286,row412,row413,row302,row340,row376,row374] (by decide +kernel)

def row415 := baseLane 7720989 4 35 [] (by decide +kernel)

def row416 := baseLane 31146233885 7 63 [row337,row371,row395,row316,row368,row339,row363,row17,row287,row407,row178,row415,row279,row341,row401,row376] (by decide +kernel)

def row417 := baseLane 31146235741 8 99 [row396,row264,row317,row289,row410,row343,row377,row388,row414,row416,row266,row281,row389,row336,row394,row337] (by decide +kernel)

def row418 := baseLane 33286125535 8 100 [row306,row348,row414,row381,row268,row390,row298,row356,row394,row366,row271,row328,row273,row358,row322,row344] (by decide +kernel)

def row501 := baseLane 45771 3 20 [] (by decide +kernel)
def extraSmall := baseLane 5768598 4 18 [] (by decide +kernel)
namespace ReducedFace

abbrev masks : List Nat := [975, 999, 1003, 1005, 1006, 1007, 1487, 1511, 1515, 1517, 1518, 1519, 1743, 1767, 1771, 1773, 1774, 1775, 1871, 1895, 1899, 1901, 1902, 1903, 1935, 1959, 1963, 1965, 1966, 1967, 1999, 2023, 2027, 2029, 2030, 2031]
abbrev projected (a : Nat) := (inpA a).map (fun w => w &&& 33294251999)
abbrev P (a : Nat) := RootFree 33294251999 (inpA a) 11 (inpA a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wiresGood : masks.all (fun a => (projected a).all (fun w => w != 0 && w != 33294251999)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers : ((mkInpwA 33294251999 11816936219 [] INP_ALL).sublists.filter (fun l => reqIn 33294251999 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffff 0 0 11 l)).all (fun l => masks.any (fun a => l.map W.tt == projected a)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem combined (all : ∀ a ∈ masks, P a) : SubRefute 33294251999 11 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 33294251999 11816936219 21477315780 0xfffffffffffffffffffffffffffffffffffffff 0 0 11 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers l hl)
  have eq := beq_iff_eq.mp he
  rw [eq] at hp
  apply (all a ha) zs (projected a).toFinset hz _ _ hp
  · intro x hx
    have hx' := List.mem_toFinset.mp hx
    have good := List.all_eq_true.mp (List.all_eq_true.mp wiresGood a ha) x hx'
    have nontrivial : x ≠ 0 ∧ x ≠ 33294251999 := by simpa using good
    exact Finset.mem_filter.mpr ⟨hx, nontrivial⟩
  · intro v hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
end ReducedFace
namespace Block0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt975 := provedLane (inpA 975) 28998108864 8 36 [restrictLane 975 row22,restrictLane 975 row9,restrictLane 975 row24,restrictLane 975 row3] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt975 : ReducedFace.P 975 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(28998108864,9)]) (guard := packedGuard [(28998108864,9)].length) (binit := packedBInit 11 [(28998108864,9)]) (by decide +kernel) (bc boundAt975.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt999 := provedLane (inpA 999) 7341852 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt999 : ReducedFace.P 999 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7341852,8)]) (guard := packedGuard [(7341852,8)].length) (binit := packedBInit 11 [(7341852,8)]) (by decide +kernel) (bc boundAt999.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1003 := provedLane (inpA 1003) 7989150 9 63 [restrictLane 1003 row353,restrictLane 1003 row290,restrictLane 1003 row109,restrictLane 1003 row357,restrictLane 1003 row356,restrictLane 1003 row99,restrictLane 1003 row344,restrictLane 1003 row355,restrictLane 1003 row358,restrictLane 1003 row362,restrictLane 1003 row360,restrictLane 1003 row272,restrictLane 1003 row363,restrictLane 1003 row373,restrictLane 1003 row284,restrictLane 1003 row359,restrictLane 1003 row361,restrictLane 1003 row40] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1003 : ReducedFace.P 1003 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7989150,10)]) (guard := packedGuard [(7989150,10)].length) (binit := packedBInit 11 [(7989150,10)]) (by decide +kernel) (bc boundAt1003.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1005 := provedLane (inpA 1005) 22554084693 8 36 [restrictLane 1005 row314,restrictLane 1005 row262,restrictLane 1005 row315,restrictLane 1005 row316] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1005 : ReducedFace.P 1005 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(22554084693,9)]) (guard := packedGuard [(22554084693,9)].length) (binit := packedBInit 11 [(22554084693,9)]) (by decide +kernel) (bc boundAt1005.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1006 := provedLane (inpA 1006) 7341852 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1006 : ReducedFace.P 1006 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7341852,8)]) (guard := packedGuard [(7341852,8)].length) (binit := packedBInit 11 [(7341852,8)]) (by decide +kernel) (bc boundAt1006.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1007 := provedLane (inpA 1007) 31146116957 9 63 [restrictLane 1007 row317,restrictLane 1007 row264,restrictLane 1007 row394,restrictLane 1007 row391,restrictLane 1007 row6,restrictLane 1007 row365,restrictLane 1007 row395,restrictLane 1007 row368,restrictLane 1007 row314,restrictLane 1007 row262,restrictLane 1007 row360,restrictLane 1007 row315,restrictLane 1007 row263,restrictLane 1007 row9,restrictLane 1007 row316,restrictLane 1007 row393,restrictLane 1007 row260,restrictLane 1007 row261] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1007 : ReducedFace.P 1007 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(31146116957,10)]) (guard := packedGuard [(31146116957,10)].length) (binit := packedBInit 11 [(31146116957,10)]) (by decide +kernel) (bc boundAt1007.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1487 := provedLane (inpA 1487) 15036056448 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1487 : ReducedFace.P 1487 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(15036056448,8)]) (guard := packedGuard [(15036056448,8)].length) (binit := packedBInit 11 [(15036056448,8)]) (by decide +kernel) (bc boundAt1487.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1511 := provedLane (inpA 1511) 30072112924 8 35 [restrictLane 1511 row368,restrictLane 1511 row360,restrictLane 1511 row263,restrictLane 1511 row374] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1511 : ReducedFace.P 1511 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(30072112924,9)]) (guard := packedGuard [(30072112924,9)].length) (binit := packedBInit 11 [(30072112924,9)]) (by decide +kernel) (bc boundAt1511.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1515 := provedLane (inpA 1515) 7989150 9 63 [restrictLane 1515 row290,restrictLane 1515 row109,restrictLane 1515 row355,restrictLane 1515 row357,restrictLane 1515 row356,restrictLane 1515 row358,restrictLane 1515 row99,restrictLane 1515 row272,restrictLane 1515 row353,restrictLane 1515 row344,restrictLane 1515 row362,restrictLane 1515 row360,restrictLane 1515 row359,restrictLane 1515 row363,restrictLane 1515 row373,restrictLane 1515 row284,restrictLane 1515 row361,restrictLane 1515 row40] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1515 : ReducedFace.P 1515 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7989150,10)]) (guard := packedGuard [(7989150,10)].length) (binit := packedBInit 11 [(7989150,10)]) (by decide +kernel) (bc boundAt1515.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1517 := provedLane (inpA 1517) 3728270 8 35 [restrictLane 1517 row358,restrictLane 1517 row359,restrictLane 1517 row272,restrictLane 1517 row384] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1517 : ReducedFace.P 1517 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3728270,9)]) (guard := packedGuard [(3728270,9)].length) (binit := packedBInit 11 [(3728270,9)]) (by decide +kernel) (bc boundAt1517.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1518 := provedLane (inpA 1518) 3670926 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1518 : ReducedFace.P 1518 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3670926,8)]) (guard := packedGuard [(3670926,8)].length) (binit := packedBInit 11 [(3670926,8)]) (by decide +kernel) (bc boundAt1518.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1519 := provedLane (inpA 1519) 32220120990 9 60 [restrictLane 1519 row365,restrictLane 1519 row366,restrictLane 1519 row307,restrictLane 1519 row367,restrictLane 1519 row39,restrictLane 1519 row368,restrictLane 1519 row360,restrictLane 1519 row359,restrictLane 1519 row275,restrictLane 1519 row22,restrictLane 1519 row263,restrictLane 1519 row319,restrictLane 1519 row322,restrictLane 1519 row369,restrictLane 1519 row361,restrictLane 1519 row40,restrictLane 1519 row382,restrictLane 1519 row379] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1519 : ReducedFace.P 1519 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(32220120990,10)]) (guard := packedGuard [(32220120990,10)].length) (binit := packedBInit 11 [(32220120990,10)]) (by decide +kernel) (bc boundAt1519.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1743 := provedLane (inpA 1743) 31146116928 8 36 [restrictLane 1743 row262,restrictLane 1743 row263,restrictLane 1743 row261,restrictLane 1743 row9] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1743 : ReducedFace.P 1743 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(31146116928,9)]) (guard := packedGuard [(31146116928,9)].length) (binit := packedBInit 11 [(31146116928,9)]) (by decide +kernel) (bc boundAt1743.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1767 := provedLane (inpA 1767) 3933135 8 35 [restrictLane 1767 row321,restrictLane 1767 row260,restrictLane 1767 row359,restrictLane 1767 row44] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1767 : ReducedFace.P 1767 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3933135,9)]) (guard := packedGuard [(3933135,9)].length) (binit := packedBInit 11 [(3933135,9)]) (by decide +kernel) (bc boundAt1767.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1771 := provedLane (inpA 1771) 7989150 9 63 [restrictLane 1771 row353,restrictLane 1771 row290,restrictLane 1771 row355,restrictLane 1771 row357,restrictLane 1771 row356,restrictLane 1771 row358,restrictLane 1771 row344,restrictLane 1771 row272,restrictLane 1771 row109,restrictLane 1771 row99,restrictLane 1771 row362,restrictLane 1771 row360,restrictLane 1771 row359,restrictLane 1771 row363,restrictLane 1771 row373,restrictLane 1771 row284,restrictLane 1771 row361,restrictLane 1771 extraSmall] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1771 : ReducedFace.P 1771 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7989150,10)]) (guard := packedGuard [(7989150,10)].length) (binit := packedBInit 11 [(7989150,10)]) (by decide +kernel) (bc boundAt1771.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1773 := provedLane (inpA 1773) 16106189760 8 36 [restrictLane 1773 row271,restrictLane 1773 row273,restrictLane 1773 row277,restrictLane 1773 row301] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1773 : ReducedFace.P 1773 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(16106189760,9)]) (guard := packedGuard [(16106189760,9)].length) (binit := packedBInit 11 [(16106189760,9)]) (by decide +kernel) (bc boundAt1773.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1774 := provedLane (inpA 1774) 3933135 8 35 [restrictLane 1774 row321,restrictLane 1774 row260,restrictLane 1774 row359,restrictLane 1774 row44] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1774 : ReducedFace.P 1774 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3933135,9)]) (guard := packedGuard [(3933135,9)].length) (binit := packedBInit 11 [(3933135,9)]) (by decide +kernel) (bc boundAt1774.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1775 := provedLane (inpA 1775) 7604061 8 35 [restrictLane 1775 row260,restrictLane 1775 row314,restrictLane 1775 row360,restrictLane 1775 row46] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1775 : ReducedFace.P 1775 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(7604061,9)]) (guard := packedGuard [(7604061,9)].length) (binit := packedBInit 11 [(7604061,9)]) (by decide +kernel) (bc boundAt1775.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1871 := provedLane (inpA 1871) 16110060480 8 35 [restrictLane 1871 row275,restrictLane 1871 row274,restrictLane 1871 row261,restrictLane 1871 row3] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1871 : ReducedFace.P 1871 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(16110060480,9)]) (guard := packedGuard [(16110060480,9)].length) (binit := packedBInit 11 [(16110060480,9)]) (by decide +kernel) (bc boundAt1871.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1895 := provedLane (inpA 1895) 3670926 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1895 : ReducedFace.P 1895 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3670926,8)]) (guard := packedGuard [(3670926,8)].length) (binit := packedBInit 11 [(3670926,8)]) (by decide +kernel) (bc boundAt1895.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1899 := provedLane (inpA 1899) 62415 8 36 [restrictLane 1899 row358,restrictLane 1899 row328,restrictLane 1899 row406,restrictLane 1899 row501] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1899 : ReducedFace.P 1899 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(62415,9)]) (guard := packedGuard [(62415,9)].length) (binit := packedBInit 11 [(62415,9)]) (by decide +kernel) (bc boundAt1899.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1901 := provedLane (inpA 1901) 58254 7 20 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1901 : ReducedFace.P 1901 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(58254,8)]) (guard := packedGuard [(58254,8)].length) (binit := packedBInit 11 [(58254,8)]) (by decide +kernel) (bc boundAt1901.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1902 := provedLane (inpA 1902) 3670926 7 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1902 : ReducedFace.P 1902 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3670926,8)]) (guard := packedGuard [(3670926,8)].length) (binit := packedBInit 11 [(3670926,8)]) (by decide +kernel) (bc boundAt1902.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1903 := provedLane (inpA 1903) 15036113792 8 35 [restrictLane 1903 row272,restrictLane 1903 row275,restrictLane 1903 row273,restrictLane 1903 row278] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1903 : ReducedFace.P 1903 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(15036113792,9)]) (guard := packedGuard [(15036113792,9)].length) (binit := packedBInit 11 [(15036113792,9)]) (by decide +kernel) (bc boundAt1903.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1935 := provedLane (inpA 1935) 22554084693 8 36 [restrictLane 1935 row262,restrictLane 1935 row315,restrictLane 1935 row316,restrictLane 1935 row314] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1935 : ReducedFace.P 1935 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(22554084693,9)]) (guard := packedGuard [(22554084693,9)].length) (binit := packedBInit 11 [(22554084693,9)]) (by decide +kernel) (bc boundAt1935.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1959 := provedLane (inpA 1959) 22554084693 8 36 [restrictLane 1959 row314,restrictLane 1959 row262,restrictLane 1959 row316,restrictLane 1959 row315] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1959 : ReducedFace.P 1959 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(22554084693,9)]) (guard := packedGuard [(22554084693,9)].length) (binit := packedBInit 11 [(22554084693,9)]) (by decide +kernel) (bc boundAt1959.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1963 : ReducedFace.P 1963 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 11 lanes) (by decide +kernel) (bc (restrictLane 1963 row313).property (bc (restrictLane 1963 row354).property (bc (restrictLane 1963 row386).property (bc (restrictLane 1963 row392).property (bc (restrictLane 1963 row404).property (bc (restrictLane 1963 row364).property (bc (restrictLane 1963 row326).property (bc (restrictLane 1963 row396).property (bc (restrictLane 1963 row370).property (bc (restrictLane 1963 row264).property (bc (restrictLane 1963 row317).property (bc (restrictLane 1963 row411).property (bc (restrictLane 1963 row417).property (bc (restrictLane 1963 row418).property (bc (restrictLane 1963 row297).property (bc (restrictLane 1963 row385).property ball_nil)))))))))))))))) (Bool.or_eq_true_iff.mpr (Or.inr c26))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1965 := provedLane (inpA 1965) 24702092759 9 63 [restrictLane 1965 row317,restrictLane 1965 row318,restrictLane 1965 row310,restrictLane 1965 row321,restrictLane 1965 row314,restrictLane 1965 row262,restrictLane 1965 row315,restrictLane 1965 row274,restrictLane 1965 row320,restrictLane 1965 row319,restrictLane 1965 row324,restrictLane 1965 row322,restrictLane 1965 row323,restrictLane 1965 row316,restrictLane 1965 row24,restrictLane 1965 row34,restrictLane 1965 row325,restrictLane 1965 extraSmall] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1965 : ReducedFace.P 1965 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(24702092759,10)]) (guard := packedGuard [(24702092759,10)].length) (binit := packedBInit 11 [(24702092759,10)]) (by decide +kernel) (bc boundAt1965.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1966 := provedLane (inpA 1966) 3933135 8 35 [restrictLane 1966 row321,restrictLane 1966 row260,restrictLane 1966 row359,restrictLane 1966 row44] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1966 : ReducedFace.P 1966 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3933135,9)]) (guard := packedGuard [(3933135,9)].length) (binit := packedBInit 11 [(3933135,9)]) (by decide +kernel) (bc boundAt1966.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1967 := provedLane (inpA 1967) 31146116957 9 63 [restrictLane 1967 row317,restrictLane 1967 row264,restrictLane 1967 row394,restrictLane 1967 row391,restrictLane 1967 row6,restrictLane 1967 row395,restrictLane 1967 row393,restrictLane 1967 row260,restrictLane 1967 row314,restrictLane 1967 row262,restrictLane 1967 row315,restrictLane 1967 row9,restrictLane 1967 row316,restrictLane 1967 row261,restrictLane 1967 row365,restrictLane 1967 row368,restrictLane 1967 row360,restrictLane 1967 row263] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1967 : ReducedFace.P 1967 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(31146116957,10)]) (guard := packedGuard [(31146116957,10)].length) (binit := packedBInit 11 [(31146116957,10)]) (by decide +kernel) (bc boundAt1967.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1999 := provedLane (inpA 1999) 16110060480 8 35 [restrictLane 1999 row275,restrictLane 1999 row274,restrictLane 1999 row261,restrictLane 1999 row3] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1999 : ReducedFace.P 1999 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(16110060480,9)]) (guard := packedGuard [(16110060480,9)].length) (binit := packedBInit 11 [(16110060480,9)]) (by decide +kernel) (bc boundAt1999.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2023 := provedLane (inpA 2023) 31146116957 9 63 [restrictLane 2023 row317,restrictLane 2023 row264,restrictLane 2023 row391,restrictLane 2023 row6,restrictLane 2023 row365,restrictLane 2023 row395,restrictLane 2023 row393,restrictLane 2023 row368,restrictLane 2023 row260,restrictLane 2023 row314,restrictLane 2023 row262,restrictLane 2023 row360,restrictLane 2023 row263,restrictLane 2023 row9,restrictLane 2023 row316,restrictLane 2023 row261,restrictLane 2023 row394,restrictLane 2023 row315] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2023 : ReducedFace.P 2023 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(31146116957,10)]) (guard := packedGuard [(31146116957,10)].length) (binit := packedBInit 11 [(31146116957,10)]) (by decide +kernel) (bc boundAt2023.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2027 : ReducedFace.P 2027 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 11 lanes) (by decide +kernel) (bc (restrictLane 2027 row313).property (bc (restrictLane 2027 row354).property (bc (restrictLane 2027 row386).property (bc (restrictLane 2027 row392).property (bc (restrictLane 2027 row404).property (bc (restrictLane 2027 row364).property (bc (restrictLane 2027 row326).property (bc (restrictLane 2027 row396).property (bc (restrictLane 2027 row370).property (bc (restrictLane 2027 row264).property (bc (restrictLane 2027 row317).property (bc (restrictLane 2027 row411).property (bc (restrictLane 2027 row417).property (bc (restrictLane 2027 row418).property (bc (restrictLane 2027 row297).property (bc (restrictLane 2027 row385).property ball_nil)))))))))))))))) (Bool.or_eq_true_iff.mpr (Or.inr c32))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2029 := provedLane (inpA 2029) 3728270 8 35 [restrictLane 2029 row358,restrictLane 2029 row359,restrictLane 2029 row272,restrictLane 2029 row384] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2029 : ReducedFace.P 2029 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3728270,9)]) (guard := packedGuard [(3728270,9)].length) (binit := packedBInit 11 [(3728270,9)]) (by decide +kernel) (bc boundAt2029.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2030 := provedLane (inpA 2030) 3933135 8 35 [restrictLane 2030 row321,restrictLane 2030 row260,restrictLane 2030 row359,restrictLane 2030 row44] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2030 : ReducedFace.P 2030 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := [(3933135,9)]) (guard := packedGuard [(3933135,9)].length) (binit := packedBInit 11 [(3933135,9)]) (by decide +kernel) (bc boundAt2030.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2031 : ReducedFace.P 2031 := prove_rootFreeExact (target := 11816936219) (ngoal := 21477315780) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 11 lanes) (by decide +kernel) (bc (restrictLane 2031 row313).property (bc (restrictLane 2031 row354).property (bc (restrictLane 2031 row386).property (bc (restrictLane 2031 row392).property (bc (restrictLane 2031 row404).property (bc (restrictLane 2031 row364).property (bc (restrictLane 2031 row326).property (bc (restrictLane 2031 row396).property (bc (restrictLane 2031 row370).property (bc (restrictLane 2031 row264).property (bc (restrictLane 2031 row317).property (bc (restrictLane 2031 row411).property (bc (restrictLane 2031 row417).property (bc (restrictLane 2031 row418).property (bc (restrictLane 2031 row297).property (bc (restrictLane 2031 row385).property ball_nil)))))))))))))))) (Bool.or_eq_true_iff.mpr (Or.inr c35))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assembled : SubRefute 33294251999 11 := ReducedFace.combined (bc (P := ReducedFace.P) rebuilt975 (bc (P := ReducedFace.P) rebuilt999 (bc (P := ReducedFace.P) rebuilt1003 (bc (P := ReducedFace.P) rebuilt1005 (bc (P := ReducedFace.P) rebuilt1006 (bc (P := ReducedFace.P) rebuilt1007 (bc (P := ReducedFace.P) rebuilt1487 (bc (P := ReducedFace.P) rebuilt1511 (bc (P := ReducedFace.P) rebuilt1515 (bc (P := ReducedFace.P) rebuilt1517 (bc (P := ReducedFace.P) rebuilt1518 (bc (P := ReducedFace.P) rebuilt1519 (bc (P := ReducedFace.P) rebuilt1743 (bc (P := ReducedFace.P) rebuilt1767 (bc (P := ReducedFace.P) rebuilt1771 (bc (P := ReducedFace.P) rebuilt1773 (bc (P := ReducedFace.P) rebuilt1774 (bc (P := ReducedFace.P) rebuilt1775 (bc (P := ReducedFace.P) rebuilt1871 (bc (P := ReducedFace.P) rebuilt1895 (bc (P := ReducedFace.P) rebuilt1899 (bc (P := ReducedFace.P) rebuilt1901 (bc (P := ReducedFace.P) rebuilt1902 (bc (P := ReducedFace.P) rebuilt1903 (bc (P := ReducedFace.P) rebuilt1935 (bc (P := ReducedFace.P) rebuilt1959 (bc (P := ReducedFace.P) rebuilt1963 (bc (P := ReducedFace.P) rebuilt1965 (bc (P := ReducedFace.P) rebuilt1966 (bc (P := ReducedFace.P) rebuilt1967 (bc (P := ReducedFace.P) rebuilt1999 (bc (P := ReducedFace.P) rebuilt2023 (bc (P := ReducedFace.P) rebuilt2027 (bc (P := ReducedFace.P) rebuilt2029 (bc (P := ReducedFace.P) rebuilt2030 (bc (P := ReducedFace.P) rebuilt2031 ball_nil))))))))))))))))))))))))))))))))))))
end Block0


theorem face0 : SubRefute 33294251999 11 := Block0.assembled

def row419 := baseLane 12250030 7 64 [] (by decide +kernel)

def row420 := baseLane 191406 6 35 [] (by decide +kernel)

def row421 := baseLane 224694 5 32 [] (by decide +kernel)

def row422 := baseLane 241338 5 35 [] (by decide +kernel)

def row423 := baseLane 249660 4 32 [] (by decide +kernel)

def row424 := baseLane 158118 3 18 [] (by decide +kernel)

def row425 := baseLane 208050 3 18 [] (by decide +kernel)

def row426 := baseLane 183084 3 18 [] (by decide +kernel)

def row427 := baseLane 233016 3 18 [] (by decide +kernel)

def row428 := baseLane 216372 2 14 [] (by decide +kernel)

def row429 := baseLane 257982 7 54 [row420,row356,row358,row344,row421,row422,row188,row373,row423,row424,row425,row112,row426,row427,row428] (by decide +kernel)

def row430 := baseLane 15978300 7 63 [] (by decide +kernel)

def row431 := baseLane 12249984 6 36 [] (by decide +kernel)

def row432 := baseLane 11717420 6 35 [] (by decide +kernel)

def row433 := baseLane 15732540 6 35 [] (by decide +kernel)

def row434 := baseLane 16510910 9 100 [row364,row419,row72,row429,row430,row431,row290,row355,row353,row64,row109,row420,row356,row432,row433,row357] (by decide +kernel)

def row435 := baseLane 49404185472 6 35 [] (by decide +kernel)

def row436 := baseLane 47256177408 5 20 [] (by decide +kernel)

def row437 := baseLane 64440241920 5 36 [] (by decide +kernel)

def row438 := baseLane 40812153216 3 20 [] (by decide +kernel)

def row439 := baseLane 66588249984 7 56 [row307,row435,row275,row22,row1,row263,row436,row23,row437,row311,row438,row27,row28] (by decide +kernel)

def row440 := baseLane 47256177452 5 36 [] (by decide +kernel)

def row441 := baseLane 64440238140 5 36 [] (by decide +kernel)

def row442 := baseLane 13634868 3 20 [] (by decide +kernel)

def row443 := baseLane 64440241980 7 64 [row365,row433,row436,row263,row259,row11,row360,row13,row368,row437,row440,row15,row441,row27,row374,row442] (by decide +kernel)

def row444 := baseLane 12061614 6 35 [] (by decide +kernel)

def row445 := baseLane 66588250046 9 99 [row370,row439,row54,row443,row435,row307,row319,row39,row444,row365,row433,row366,row367,row48,row368,row13] (by decide +kernel)

def row446 := baseLane 49392315264 6 35 [] (by decide +kernel)

def row447 := baseLane 47256357632 6 35 [] (by decide +kernel)

def row448 := baseLane 11717376 4 20 [] (by decide +kernel)

def row449 := baseLane 49404373888 7 64 [row269,row75,row431,row446,row447,row435,row272,row65,row273,row275,row1,row436,row191,row448,row278,row438] (by decide +kernel)

def row450 := baseLane 66588503936 8 99 [row309,row449,row439,row269,row98,row75,row290,row431,row298,row446,row281,row447,row307,row435,row65,row99] (by decide +kernel)

def row451 := baseLane 64440487740 8 96 [row377,row430,row443,row447,row281,row432,row357,row73,row365,row433,row371,row123,row436,row263,row368,row13] (by decide +kernel)

def row452 := baseLane 62277267072 4 32 [] (by decide +kernel)

def row453 := baseLane 40802347392 3 18 [] (by decide +kernel)

def row454 := baseLane 47244823296 3 18 [] (by decide +kernel)

def row455 := baseLane 57982283136 3 27 [] (by decide +kernel)

def row456 := baseLane 64424759040 3 27 [] (by decide +kernel)

def row457 := baseLane 53687299200 1 14 [] (by decide +kernel)

def row458 := baseLane 60129775104 1 14 [] (by decide +kernel)

def row459 := baseLane 55834791168 0 8 [] (by decide +kernel)

def row460 := baseLane 66572251008 6 50 [row298,row446,row273,row102,row191,row452,row303,row453,row304,row454,row455,row456,row457,row458,row459] (by decide +kernel)

def row461 := baseLane 45097331370 4 36 [] (by decide +kernel)

def row462 := baseLane 49392126894 4 36 [] (by decide +kernel)

def row463 := baseLane 40802191782 3 18 [] (by decide +kernel)

def row464 := baseLane 49392315310 6 63 [row446,row420,row273,row358,row378,row191,row188,row379,row461,row462,row453,row424,row454,row426,row463,row195] (by decide +kernel)

def row465 := baseLane 62277267130 6 63 [row110,row422,row191,row102,row188,row452,row461,row53,row128,row425,row112,row427,row37,row132,row195,row114] (by decide +kernel)

def row466 := baseLane 66572251070 8 96 [row381,row429,row446,row298,row420,row356,row366,row273,row358,row344,row322,row460,row464,row465,row421,row372] (by decide +kernel)

def row467 := baseLane 66588503998 10 156 [row386,row434,row445,row364,row370,row450,row185,row451,row466,row449,row309,row115,row377,row381,row385,row419] (by decide +kernel)

def row468 := baseLane 39738149221 6 35 [] (by decide +kernel)

def row469 := baseLane 13897077 6 36 [] (by decide +kernel)

def row470 := baseLane 39738149184 5 20 [] (by decide +kernel)

def row471 := baseLane 56922213696 5 35 [] (by decide +kernel)

def row472 := baseLane 56908320117 5 32 [] (by decide +kernel)

def row473 := baseLane 56922210357 5 36 [] (by decide +kernel)

def row474 := baseLane 39728449893 3 18 [] (by decide +kernel)

def row475 := baseLane 56922213749 8 63 [row317,row468,row5,row469,row470,row262,row258,row314,row315,row316,row12,row471,row472,row473,row16,row474] (by decide +kernel)

def row476 := baseLane 41886157248 6 36 [] (by decide +kernel)

def row477 := baseLane 10226151 6 36 [] (by decide +kernel)

def row478 := baseLane 40812153254 4 36 [] (by decide +kernel)

def row479 := baseLane 41886157287 7 64 [row476,row318,row468,row477,row274,row470,row321,row258,row31,row2,row32,row325,row33,row478,row438,row474] (by decide +kernel)

def row480 := baseLane 59070221815 9 100 [row326,row475,row317,row479,row38,row476,row310,row318,row468,row5,row477,row469,row319,row320,row30,row321] (by decide +kernel)

def row481 := baseLane 48330181440 7 36 [row261,row470,row0,row436] (by decide +kernel)

def row482 := baseLane 11799405 7 36 [row258,row10,row260,row259] (by decide +kernel)

def row483 := baseLane 65514245952 7 56 [row264,row481,row4,row261,row262,row470,row9,row0,row263,row436,row471,row437,row26,row27] (by decide +kernel)

def row484 := baseLane 48330181485 7 64 [row481,row482,row468,row393,row470,row261,row0,row436,row258,row260,row10,row259,row14,row440,row398,row401] (by decide +kernel)

def row485 := baseLane 15994749 7 56 [row482,row469,row7,row391,row433,row258,row10,row260,row314,row259,row11,row360,row16,row46,row442] (by decide +kernel)

def row486 := baseLane 65514246013 9 100 [row475,row396,row19,row481,row264,row317,row482,row483,row484,row443,row485,row468,row393,row4,row5,row433] (by decide +kernel)

def row487 := baseLane 50478189504 7 56 [row481,row270,row476,row21,row435,row274,row261,row470,row0,row275,row1,row436,row2,row3,row438] (by decide +kernel)

def row488 := baseLane 9963942 3 20 [] (by decide +kernel)

def row489 := baseLane 12323823 7 56 [row482,row477,row397,row61,row444,row321,row359,row49,row258,row260,row10,row259,row32,row44,row488] (by decide +kernel)

def row490 := baseLane 50478189551 8 99 [row481,row482,row487,row479,row400,row484,row489,row476,row270,row318,row21,row468,row393,row477,row61,row397] (by decide +kernel)

def row491 := baseLane 67662254079 10 143 [row480,row404,row62,row486,row445,row326,row475,row396,row19,row370,row481,row264,row317,row482,row490,row484] (by decide +kernel)

def row492 := baseLane 10385856 5 35 [] (by decide +kernel)

def row493 := baseLane 11983680 4 32 [] (by decide +kernel)

def row494 := baseLane 9853248 3 18 [] (by decide +kernel)

def row495 := baseLane 10119552 3 20 [] (by decide +kernel)

def row496 := baseLane 10918464 2 14 [] (by decide +kernel)

def row497 := baseLane 12516288 7 54 [row267,row431,row272,row65,row492,row67,row276,row448,row493,row293,row149,row294,row494,row495,row496] (by decide +kernel)

def row498 := baseLane 11983725 7 60 [] (by decide +kernel)

def row499 := baseLane 162279 5 32 [] (by decide +kernel)

def row500 := baseLane 187245 4 32 [] (by decide +kernel)



def row502 := baseLane 170601 3 18 [] (by decide +kernel)

def row503 := baseLane 153957 2 14 [] (by decide +kernel)

def row504 := baseLane 195567 7 54 [row390,row420,row328,row358,row499,row69,row188,row406,row500,row150,row501,row424,row502,row426,row503] (by decide +kernel)

def row505 := baseLane 12516335 9 99 [row482,row497,row387,row498,row504,row419,row489,row267,row327,row389,row390,row431,row355,row64,row432,row477] (by decide +kernel)

def row506 := baseLane 16244605 8 96 [row482,row498,row388,row430,row485,row389,row336,row432,row357,row73,row469,row391,row7,row433,row260,row314] (by decide +kernel)

def row507 := baseLane 16777215 10 143 [row505,row392,row434,row364,row482,row506,row497,row297,row387,row349,row498,row388,row504,row419,row485,row72] (by decide +kernel)

def row508 := baseLane 39738300736 5 32 [] (by decide +kernel)

def row509 := baseLane 48318569280 4 32 [] (by decide +kernel)

def row510 := baseLane 48330362880 4 32 [] (by decide +kernel)

def row511 := baseLane 48330365760 7 60 [row481,row266,row447,row261,row470,row0,row436,row508,row76,row277,row448,row493,row509,row510,row279,row180] (by decide +kernel)

def row512 := baseLane 41876093376 5 32 [] (by decide +kernel)

def row513 := baseLane 44023585344 3 18 [] (by decide +kernel)

def row514 := baseLane 39728601408 2 14 [] (by decide +kernel)

def row515 := baseLane 50466061248 7 54 [row268,row446,row271,row273,row512,row78,row277,row191,row509,row301,row151,row513,row453,row454,row514] (by decide +kernel)

def row516 := baseLane 50478382016 9 99 [row481,row280,row511,row497,row515,row449,row487,row265,row266,row267,row268,row269,row75,row447,row21,row431] (by decide +kernel)

def row517 := baseLane 7190235 6 64 [] (by decide +kernel)

def row518 := baseLane 15179385 6 60 [] (by decide +kernel)

def row519 := baseLane 63366479611 9 156 [row72,row517,row66,row174,row518] (by decide +kernel)

def row520 := baseLane 10385895 6 63 [] (by decide +kernel)

def row521 := baseLane 14114165 6 60 [] (by decide +kernel)

def row522 := baseLane 14380470 6 64 [] (by decide +kernel)

def row523 := baseLane 59070447095 9 154 [row349,row520,row174,row521,row522] (by decide +kernel)

def row524 := baseLane 48330365805 8 96 [row481,row482,row511,row410,row498,row484,row266,row447,row389,row432,row468,row393,row470,row261,row260,row258] (by decide +kernel)


namespace Region1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factsOK : ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA 4095) (p.2 - 1) := by
  let g := on4095
  let facts : List (Lane (inpA 4095)) := [g (wholeLane face0),g row467,g row491,g row507,g row62,g row392,g row445,g row434,g row486,g row354,g row386,g row505,g row313,g row480,g row404,g row516,g row396,g row364,g row475,g row370,g row326,g row19,g row482,g row317,g row481,g row264,g row519,g row523,g row506,g row418,g row417,g row411,g row451,g row175,g row183,g row450,g row490,g row184,g row185,g row466,g row524,g row297,g row385,g row352,g row309,g row388,g row280,g row419,g row498,g row484,g row312,g row343,g row479,g row414,g row349,g row348,g row511,g row515,g row335,g row387,g row182,g row485,g row72,g row430,g row60]
  exact laneList facts (by rfl)

abbrev masks : List Nat := [1999, 2023, 2027, 2029, 2030, 2031]
abbrev projected (a : Nat) := (inpA a).map (fun w => w &&& 67662512127)
abbrev P (a : Nat) := RootFree 67662512127 (inpA a) 12 (inpA a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wiresGood : masks.all (fun a => (projected a).all (fun w => w != 0 && w != 67662512127)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers : ((mkInpwA 67662512127 11825324827 lanes (inpA 4095)).sublists.filter (fun l => reqIn 67662512127 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff (packedGuard lanes.length) (packedBInit 12 lanes) 12 l)).all (fun l => masks.any (fun a => l.map W.tt == projected a)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem combined (all : ∀ a ∈ masks, P a) : SubRefuteFrom 67662512127 (inpA 4095) 12 := by
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 67662512127 11825324827 55837187300 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff (packedGuard lanes.length) (packedBInit 12 lanes) 12 lanes = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := inpA 4095) chk) factsOK
  intro l hl zs hz hp
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers l hl)
  have eq := beq_iff_eq.mp he
  rw [eq] at hp
  apply (all a ha) zs (projected a).toFinset hz _ _ hp
  · intro x hx
    have hx' := List.mem_toFinset.mp hx
    have good := List.all_eq_true.mp (List.all_eq_true.mp wiresGood a ha) x hx'
    have nontrivial : x ≠ 0 ∧ x ≠ 67662512127 := by simpa using good
    exact Finset.mem_filter.mpr ⟨hx, nontrivial⟩
  · intro v hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1999 := provedLane (inpA 1999) 50478189504 9 56 [restrictLane 1999 row481,restrictLane 1999 row21,restrictLane 1999 row476,restrictLane 1999 row435,restrictLane 1999 row470,restrictLane 1999 row0,restrictLane 1999 row1,restrictLane 1999 row436,restrictLane 1999 row270,restrictLane 1999 row275,restrictLane 1999 row274,restrictLane 1999 row261,restrictLane 1999 row2,restrictLane 1999 row438,restrictLane 1999 row3] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1999 : P 1999 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := [(50478189504,10)]) (guard := packedGuard [(50478189504,10)].length) (binit := packedBInit 12 [(50478189504,10)]) (by decide +kernel) (bc boundAt1999.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2023 := provedLane (inpA 2023) 11799405 8 36 [restrictLane 2023 row258,restrictLane 2023 row10,restrictLane 2023 row259,restrictLane 2023 row260] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2023 : P 2023 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := [(11799405,9)]) (guard := packedGuard [(11799405,9)].length) (binit := packedBInit 12 [(11799405,9)]) (by decide +kernel) (bc boundAt2023.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2027 : P 2027 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 12 lanes) (by decide +kernel) (fun p hp => subRefuteFrom_mono (A := inpA 2027) (A' := inpA 4095) (by decide +kernel) (factsOK p hp)) (Bool.or_eq_true_iff.mpr (Or.inr c2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2029 := provedLane (inpA 2029) 11799405 8 36 [restrictLane 2029 row258,restrictLane 2029 row10,restrictLane 2029 row259,restrictLane 2029 row260] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2029 : P 2029 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := [(11799405,9)]) (guard := packedGuard [(11799405,9)].length) (binit := packedBInit 12 [(11799405,9)]) (by decide +kernel) (bc boundAt2029.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt2030 := provedLane (inpA 2030) 15994749 9 56 [restrictLane 2030 row482,restrictLane 2030 row433,restrictLane 2030 row7,restrictLane 2030 row469,restrictLane 2030 row258,restrictLane 2030 row11,restrictLane 2030 row10,restrictLane 2030 row259,restrictLane 2030 row391,restrictLane 2030 row260,restrictLane 2030 row314,restrictLane 2030 row360,restrictLane 2030 row16,restrictLane 2030 row442,restrictLane 2030 row46] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2030 : P 2030 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := [(15994749,10)]) (guard := packedGuard [(15994749,10)].length) (binit := packedBInit 12 [(15994749,10)]) (by decide +kernel) (bc boundAt2030.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt2031 : P 2031 := prove_rootFreeExact (target := 11825324827) (ngoal := 55837187300) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 12 lanes) (by decide +kernel) (fun p hp => subRefuteFrom_mono (A := inpA 2031) (A' := inpA 4095) (by decide +kernel) (factsOK p hp)) (Bool.or_eq_true_iff.mpr (Or.inr c5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assembled : SubRefuteFrom 67662512127 (inpA 4095) 12 := combined (bc (P := P) rebuilt1999 (bc (P := P) rebuilt2023 (bc (P := P) rebuilt2027 (bc (P := P) rebuilt2029 (bc (P := P) rebuilt2030 (bc (P := P) rebuilt2031 ball_nil))))))
end Region1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2043k13 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(67662512127,13)]) (guard := packedGuard 1) (binit := packedBInit 13 [(67662512127,13)])
    (by decide +kernel) (bc (subRefuteFrom_mono (A := inpA 2043) (A' := inpA 4095) (by decide +kernel) Region1.assembled) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice0 : SubRefuteFrom 11451115 (inpA 2045) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2045k13 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11451115,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11451115,10)])
    (by decide +kernel) (bc slice0 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub2046 : SubRefuteFrom 11274987 (inpA 2046) 8 := fromTest 36 [inputLane 2046 (row10.property),inputLane 2046 (row49.property),inputLane 2046 (row32.property),inputLane 2046 (row44.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2046k13 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11274987,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11274987,9)])
    (by decide +kernel) (bc qsub2046 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root2047k13 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(67662512127,13)]) (guard := packedGuard 1) (binit := packedBInit 13 [(67662512127,13)])
    (by decide +kernel) (bc (subRefuteFrom_mono (A := inpA 2047) (A' := inpA 4095) (by decide +kernel) Region1.assembled) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3039 : SubRefuteFrom 22554084693 (inpA 3039) 8 := fromTest 36 [inputLane 3039 (row262.property),inputLane 3039 (row315.property),inputLane 3039 (row316.property),inputLane 3039 (row314.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3039k13 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub3039 ball_nil) (by decide +kernel)

namespace Region2
abbrev lanes : List (Nat × Nat) := [(511305630,10),(32723437470,10),(32220243870,10),(32715696030,9),(32723560320,9),(32723558430,9),(28360418970,9),(28360418944,8),(32723435550,8),(15270994816,8),(32723437440,8),(32715573150,8),(28360312474,8),(30541874972,8),(238609294,8),(30541873180,7),(15270937472,7),(30534534940,7),(477103900,7),(15267324800,7),(30541874944,7),(238609280,7),(15270993920,7),(28360417280,7),(234939278,7),(28360312448,7),(238608398,7),(238551950,7),(7989150,9),(32220120990,9),(32220241950,8),(32220243840,8),(443131546,7),(5858710,7),(15036113792,7),(58254,6),(503441310,7),(511303710,7),(7989120,7),(6923930,7),(30072111132,6),(15267324814,7),(15267267470,6),(23622321558,6),(6923904,6),(238551054,5),(477102108,5),(91542,6),(32212379520,7),(3728270,7),(7341852,6),(30072225820,7),(23628088726,7),(3670926,6),(3728256,6),(15036056448,6),(30541987868,7),(15267267456,5),(27924211354,8),(27924104832,6),(30072227584,7),(32715696000,7),(469763868,5),(15270936590,6),(7456540,7)]

abbrev clear (n : Nat) (s : St) : Bool := !noptF 32723560350 10743194394 21980365956 0x7fffffffffffffffffffffffffffffffffff bits3 n s.ls s.pz s.ws

abbrev w0 : W := ⟨30,549755813887,0x400200100080040020010008004002001,549688696830,0x40020010008004002001000fffbffdffe,bits10,0,bits10⟩

abbrev w1 : W := ⟨1920,0x1ffffff8000000000,0x1800c006003001800c006003001800c006,0x1ff9ffc8000000000,0x1800c006003001800dff9ffc801800c006,bits7,0,bits7⟩

abbrev w2 : W := ⟨122880,0x3ffe0000000000000000,0xe007003801c00e007003801c00e0070038,0x3f8e0000000000000000,0xe007003801c00e3f8e03801c00e0070038,bits8,0,bits8⟩

abbrev w3 : W := ⟨7864320,0x1fffffffffc0000000000000000000,0x10008004002001000800400200100080040,0x1fbffdffefc0000000000000000000,0x100081fbffdffefc0800400200100080040,bits20,0,bits20⟩

abbrev w4 : W := ⟨32212254720,0x7fffffe00000000000000000000000000000,0x6003001800c006003001800c006003001800,0x1ffcffe00000000000000000000000000000,0x1ffcfff800c006003001800c006003001800,bits6,0,bits6⟩

abbrev w5 : W := ⟨2181570690,0x3ffe0000007fffffe0000000000001fff,0x20810408204102081040820410208104082,0x3efa0000007df7efa0000000000001f7d,0x20befa0820417df7efa0820410208105f7d,bits26,0,bits26⟩

abbrev w6 : W := ⟨4363141380,0xfff8000000000fff8000000000,0x2425212909484a425212909484a425212909,0xb7b0000000000b7b0000000000,0x2425212909b7b2425212909b7b2425212909,bits28,0,bits28⟩

abbrev w7 : W := ⟨8726282760,0x7ffc0000000000000001fff0000003ffe000,0x9404a025012809404a025012809404a0250,0x76bc0000000000000001daf0000003b5e000,0x76bc4a025012809404a1daf1280943b5e250,bits30,0,bits30⟩

abbrev w8 : W := ⟨17452565520,0x1fff00000000000000007ffc000000,0x5092849424a125092849424a125092849424,0xbdb00000000000000002f6c000000,0x5092848bdba125092849424a122f6e849424,bits4,0,bits4⟩

abbrev s4 : St := (0,0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2861861861861861861861861861861861861861861820,[w0,w1,w2,w3,w4,w5,w6,w7,w8])

abbrev cs4 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 10 s4

abbrev p4 := clear 10

theorem g4_0n2 : part cs4 p4 0 2 := by decide +kernel

theorem g4_2n2 : part cs4 p4 2 2 := by decide +kernel

theorem g4_4n3 : part cs4 p4 4 3 := by decide +kernel

abbrev z4_7 : W := ⟨4363141406,0xfff8000000000fffffffffffff,0x2425212909484a425212909484a425212909,0xb7b0000000000b7b5bdaded6f6,0x2425212909b7b2425212909b7b5bdaded6f6,0x40000000000000000000001000000000000000000000000000040040000000000000000000000040000000000,0,0x40000000000000000000001000000000000000000000000000040040000000000000000000000040000000000⟩

abbrev s4_7 : St := (4363141406,0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2861861861861861861861861861861861861861861820,[z4_7,w1,w2,w3,w4,w5,w7,w8])

set_option maxRecDepth 100000 in
theorem link4_7 : cs4[7]! = s4_7 := by rfl

abbrev cs4_7 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_7

abbrev p4_7 := clear 9

theorem g4_7_0n6 : part cs4_7 p4_7 0 6 := by decide +kernel

theorem g4_7_6n11 : part cs4_7 p4_7 6 11 := by decide +kernel

theorem g4_7_17n2 : part cs4_7 p4_7 17 2 := by decide +kernel

theorem g4_7_19n20 : part cs4_7 p4_7 19 20 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_7 : clear 10 s4_7 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_7.all p4_7 = true
  let go := @part_next St cs4_7 p4_7
  exact @go 0 6 g4_7_0n6 (@go 6 11 g4_7_6n11 (@go 17 2 g4_7_17n2 (@go 19 20 g4_7_19n20 (by decide +kernel))))

set_option maxRecDepth 100000 in
theorem g4_7n1 : ((cs4.drop 7).take 1).all p4 = true := by
  exact checkedPart cs4 p4 7 ((congrArg p4 link4_7).trans h4_7)

theorem g4_8n1 : part cs4 p4 8 1 := by decide +kernel

abbrev z4_9 : W := ⟨4363141406,0xfff8000000000fffffffffffff,0x2425212909484a425212909484a425212909,0xb7b0000000000b7b5bdaded6f6,0x2425212909b7b2425212909b7b5bdaded6f6,0x40000000000000000000001000000000000000000000000000040040000000000000000000000040000000000,0,0x40000000000000000000001000000000000000000000000000040040000000000000000000000040000000000⟩

abbrev s4_9 : St := (4363141406,0x228a28a28618a28a28a28a28a28a28a18a28a28628a28a28a18a2861861821821861861861861860861861820861861820,[z4_9,w6,w1,w2,w3,w4,w5,w7,w8])

set_option maxRecDepth 100000 in
theorem link4_9 : cs4[9]! = s4_9 := by rfl

abbrev cs4_9 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_9

abbrev p4_9 := clear 9

theorem g4_9_0n12 : part cs4_9 p4_9 0 12 := by decide +kernel

theorem g4_9_12n17 : part cs4_9 p4_9 12 17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_9 : clear 10 s4_9 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_9.all p4_9 = true
  let go := @part_next St cs4_9 p4_9
  exact @go 0 12 g4_9_0n12 (@go 12 17 g4_9_12n17 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g4_9n1 : ((cs4.drop 9).take 1).all p4 = true := by
  exact checkedPart cs4 p4 9 ((congrArg p4 link4_9).trans h4_9)

theorem g4_10n6 : part cs4 p4 10 6 := by decide +kernel

theorem g4_16n2 : part cs4 p4 16 2 := by decide +kernel

abbrev z4_18 : W := ⟨2181572482,0x3ffe0000007ffffffffffff8000001fff,0x21810c086043021810c086043021810c086,0x3ef20000007de7ef3f79fbc8000001f79,0x21bef20860437de7ef3f79fbc821810df79,0x1000000040000001000000001000000000000000000000000000000000000040000000000000000000000,0,0x1000000040000001000000001000000000000000000000000000000000000040000000000000000000000⟩

abbrev s4_18 : St := (2181572482,0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2861861861861861861861861861861861861861861820,[z4_18,w0,w2,w3,w4,w6,w7,w8])

set_option maxRecDepth 100000 in
theorem link4_18 : cs4[18]! = s4_18 := by rfl

abbrev cs4_18 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_18

abbrev p4_18 := clear 9

theorem g4_18_0n4 : part cs4_18 p4_18 0 4 := by decide +kernel

theorem g4_18_4n6 : part cs4_18 p4_18 4 6 := by decide +kernel

theorem g4_18_10n1 : part cs4_18 p4_18 10 1 := by decide +kernel

theorem g4_18_11n5 : part cs4_18 p4_18 11 5 := by decide +kernel

theorem g4_18_16n3 : part cs4_18 p4_18 16 3 := by decide +kernel

theorem g4_18_19n5 : part cs4_18 p4_18 19 5 := by decide +kernel

theorem g4_18_24n1 : part cs4_18 p4_18 24 1 := by decide +kernel

theorem g4_18_25n11 : part cs4_18 p4_18 25 11 := by decide +kernel

theorem g4_18_36n12 : part cs4_18 p4_18 36 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_18 : clear 10 s4_18 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_18.all p4_18 = true
  let go := @part_next St cs4_18 p4_18
  exact @go 0 4 g4_18_0n4 (@go 4 6 g4_18_4n6 (@go 10 1 g4_18_10n1 (@go 11 5 g4_18_11n5 (@go 16 3 g4_18_16n3 (@go 19 5 g4_18_19n5 (@go 24 1 g4_18_24n1 (@go 25 11 g4_18_25n11 (@go 36 12 g4_18_36n12 (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
theorem g4_18n1 : ((cs4.drop 18).take 1).all p4 = true := by
  exact checkedPart cs4 p4 18 ((congrArg p4 link4_18).trans h4_18)

theorem g4_19n1 : part cs4 p4 19 1 := by decide +kernel

abbrev z4_20 : W := ⟨2181572482,0x3ffe0000007ffffffffffff8000001fff,0x21810c086043021810c086043021810c086,0x3ef20000007de7ef3f79fbc8000001f79,0x21bef20860437de7ef3f79fbc821810df79,0x1000000040000001000000001000000000000000000000000000000000000040000000000000000000000,0,0x1000000040000001000000001000000000000000000000000000000000000040000000000000000000000⟩

abbrev s4_20 : St := (2181572482,0x218a18a18a28a18a28a28618a28a18a28a28a18a28a28a28a28a2861861861861860860821821821861861861861861820,[z4_20,w5,w0,w2,w3,w4,w6,w7,w8])

set_option maxRecDepth 100000 in
theorem link4_20 : cs4[20]! = s4_20 := by rfl

abbrev cs4_20 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_20

abbrev p4_20 := clear 9

theorem g4_20_0n6 : part cs4_20 p4_20 0 6 := by decide +kernel

theorem g4_20_6n2 : part cs4_20 p4_20 6 2 := by decide +kernel

theorem g4_20_8n6 : part cs4_20 p4_20 8 6 := by decide +kernel

theorem g4_20_14n13 : part cs4_20 p4_20 14 13 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_20 : clear 10 s4_20 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_20.all p4_20 = true
  let go := @part_next St cs4_20 p4_20
  exact @go 0 6 g4_20_0n6 (@go 6 2 g4_20_6n2 (@go 8 6 g4_20_8n6 (@go 14 13 g4_20_14n13 (by decide +kernel))))

set_option maxRecDepth 100000 in
theorem g4_20n1 : ((cs4.drop 20).take 1).all p4 = true := by
  exact checkedPart cs4 p4 20 ((congrArg p4 link4_20).trans h4_20)

theorem g4_21n5 : part cs4 p4 21 5 := by decide +kernel

theorem g4_26n1 : part cs4 p4 26 1 := by decide +kernel

theorem g4_27n1 : part cs4 p4 27 1 := by decide +kernel

theorem g4_28n1 : part cs4 p4 28 1 := by decide +kernel

theorem g4_29n1 : part cs4 p4 29 1 := by decide +kernel

theorem g4_30n1 : part cs4 p4 30 1 := by decide +kernel

abbrev z4_31 : W := ⟨8726372872,0x7ffc0000000000003ffffff0000003ffe000,0x9e04f027813c09e04f027813c09e04f0278,0x761c0000000000003b0fd870000003b0e000,0x761c4f027813c09e3b0fd8713c09e3b0e278,0x1000000000000040000000000000000000000000000000000000000000000000000000000000000,0,0x1000000000000040000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s4_31 : St := (8726372872,0x228a28a28a28a28a28a18a28a28628a28628a28a28a28a28628a2861861861861861861861861861861861861861861820,[z4_31,w7,w0,w1,w3,w4,w5,w6,w8])

set_option maxRecDepth 100000 in
theorem link4_31 : cs4[31]! = s4_31 := by rfl

abbrev cs4_31 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_31

abbrev p4_31 := clear 9

theorem g4_31_0n20 : part cs4_31 p4_31 0 20 := by decide +kernel

theorem g4_31_20n26 : part cs4_31 p4_31 20 26 := by decide +kernel

theorem g4_31_46n6 : part cs4_31 p4_31 46 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_31 : clear 10 s4_31 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_31.all p4_31 = true
  let go := @part_next St cs4_31 p4_31
  exact @go 0 20 g4_31_0n20 (@go 20 26 g4_31_20n26 (@go 46 6 g4_31_46n6 (by decide +kernel)))

set_option maxRecDepth 100000 in
theorem g4_31n1 : ((cs4.drop 31).take 1).all p4 = true := by
  exact checkedPart cs4 p4 31 ((congrArg p4 link4_31).trans h4_31)

theorem g4_32n5 : part cs4 p4 32 5 := by decide +kernel

theorem g4_37n1 : part cs4 p4 37 1 := by decide +kernel

abbrev z4_38 : W := ⟨8732049928,0x7ffc001fffffffffc001fff0000003ffe000,0x9404a025012809404a025012809404a0250,0x76bc001dafed7f6bc001daf0000003b5e000,0x76bc4a1dafed7f6bc4a1daf1280943b5e250,0x40000040000000000000000000000000000000000000000000000000000000000000000,0,0x40000040000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s4_38 : St := (8732049928,0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2861861861861861861861861861861861861861861820,[z4_38,w0,w1,w2,w4,w5,w6,w8])

set_option maxRecDepth 100000 in
theorem link4_38 : cs4[38]! = s4_38 := by rfl

abbrev cs4_38 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_38

abbrev p4_38 := clear 9

theorem g4_38_0n9 : part cs4_38 p4_38 0 9 := by decide +kernel

theorem g4_38_9n9 : part cs4_38 p4_38 9 9 := by decide +kernel

theorem g4_38_18n8 : part cs4_38 p4_38 18 8 := by decide +kernel

theorem g4_38_26n9 : part cs4_38 p4_38 26 9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_38 : clear 10 s4_38 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_38.all p4_38 = true
  let go := @part_next St cs4_38 p4_38
  exact @go 0 9 g4_38_0n9 (@go 9 9 g4_38_9n9 (@go 18 8 g4_38_18n8 (@go 26 9 g4_38_26n9 (by decide +kernel))))

set_option maxRecDepth 100000 in
theorem g4_38n1 : ((cs4.drop 38).take 1).all p4 = true := by
  exact checkedPart cs4 p4 38 ((congrArg p4 link4_38).trans h4_38)

theorem g4_39n1 : part cs4 p4 39 1 := by decide +kernel

abbrev z4_40 : W := ⟨8732049928,0x7ffc001fffffffffc001fff0000003ffe000,0x9404a025012809404a025012809404a0250,0x76bc001dafed7f6bc001daf0000003b5e000,0x76bc4a1dafed7f6bc4a1daf1280943b5e250,0x40000040000000000000000000000000000000000000000000000000000000000000000,0,0x40000040000000000000000000000000000000000000000000000000000000000000000⟩

abbrev s4_40 : St := (8732049928,0x228a28a28a28a28a28a18a28a28628a28628a28a28a28a28628a2861861861861861861861861861861861861861861820,[z4_40,w7,w0,w1,w2,w4,w5,w6,w8])

set_option maxRecDepth 100000 in
theorem link4_40 : cs4[40]! = s4_40 := by rfl

abbrev cs4_40 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_40

abbrev p4_40 := clear 9

theorem g4_40_0n24 : part cs4_40 p4_40 0 24 := by decide +kernel

theorem g4_40_24n16 : part cs4_40 p4_40 24 16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_40 : clear 10 s4_40 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_40.all p4_40 = true
  let go := @part_next St cs4_40 p4_40
  exact @go 0 24 g4_40_0n24 (@go 24 16 g4_40_24n16 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g4_40n1 : ((cs4.drop 40).take 1).all p4 = true := by
  exact checkedPart cs4 p4 40 ((congrArg p4 link4_40).trans h4_40)

theorem g4_41n2 : part cs4 p4 41 2 := by decide +kernel

abbrev z4_43 : W := ⟨32280428804,0x7fffffe000fff8000000000fff8000000000,0x6427213909c84e427213909c84e427213909,0x1bd8dec00037b000000000037b0000000000,0x1bd8ded90937b642721390937b6427213909,0x1000000040000000001000000000000000000000000000000000000000000000000,0,0x1000000040000000001000000000000000000000000000000000000000000000000⟩

abbrev s4_43 : St := (32280428804,0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2861861861861861861861861861861861861861861820,[z4_43,w0,w1,w2,w3,w5,w7,w8])

set_option maxRecDepth 100000 in
theorem link4_43 : cs4[43]! = s4_43 := by rfl

abbrev cs4_43 := kidsL 32723560350 0x7fffffffffffffffffffffffffffffffffff bits3 9 s4_43

abbrev p4_43 := clear 9

theorem g4_43_0n18 : part cs4_43 p4_43 0 18 := by decide +kernel

theorem g4_43_18n4 : part cs4_43 p4_43 18 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4_43 : clear 10 s4_43 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs4_43.all p4_43 = true
  let go := @part_next St cs4_43 p4_43
  exact @go 0 18 g4_43_0n18 (@go 18 4 g4_43_18n4 (by decide +kernel))

set_option maxRecDepth 100000 in
theorem g4_43n1 : ((cs4.drop 43).take 1).all p4 = true := by
  exact checkedPart cs4 p4 43 ((congrArg p4 link4_43).trans h4_43)

theorem g4_44n5 : part cs4 p4 44 5 := by decide +kernel

theorem g4_49n2 : part cs4 p4 49 2 := by decide +kernel

theorem g4_51n7 : part cs4 p4 51 7 := by decide +kernel

theorem g4_58n15 : part cs4 p4 58 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : clear 11 s4 = true := by
  apply clear_one (k := 8) (early := by decide +kernel)
  change cs4.all p4 = true
  let go := @part_next St cs4 p4
  exact @go 0 2 g4_0n2 (@go 2 2 g4_2n2 (@go 4 3 g4_4n3 (@go 7 1 g4_7n1 (@go 8 1 g4_8n1 (@go 9 1 g4_9n1 (@go 10 6 g4_10n6 (@go 16 2 g4_16n2 (@go 18 1 g4_18n1 (@go 19 1 g4_19n1 (@go 20 1 g4_20n1 (@go 21 5 g4_21n5 (@go 26 1 g4_26n1 (@go 27 1 g4_27n1 (@go 28 1 g4_28n1 (@go 29 1 g4_29n1 (@go 30 1 g4_30n1 (@go 31 1 g4_31n1 (@go 32 5 g4_32n5 (@go 37 1 g4_37n1 (@go 38 1 g4_38n1 (@go 39 1 g4_39n1 (@go 40 1 g4_40n1 (@go 41 2 g4_41n2 (@go 43 1 g4_43n1 (@go 44 5 g4_44n5 (@go 49 2 g4_49n2 (@go 51 7 g4_51n7 (@go 58 15 g4_58n15 (by decide +kernel)))))))))))))))))))))))))))))
end Region2

def row525 := baseLane 238609280 6 35 [] (by decide +kernel)

def row526 := baseLane 234939278 6 35 [] (by decide +kernel)

def row527 := baseLane 238551950 6 36 [] (by decide +kernel)

def row528 := baseLane 238608398 5 35 [] (by decide +kernel)

def row529 := baseLane 238551936 4 20 [] (by decide +kernel)

def row530 := baseLane 234881934 4 20 [] (by decide +kernel)

def row531 := baseLane 238551054 4 20 [] (by decide +kernel)

def row532 := baseLane 234939264 3 18 [] (by decide +kernel)

def row533 := baseLane 238608384 3 18 [] (by decide +kernel)

def row534 := baseLane 234938382 3 18 [] (by decide +kernel)

def row535 := baseLane 238609294 7 56 [row525,row526,row355,row527,row272,row358,row359,row528,row529,row530,row531,row532,row533,row534,row384] (by decide +kernel)

def row536 := baseLane 477103900 6 36 [] (by decide +kernel)

def row537 := baseLane 511305630 9 99 [row364,row535,row525,row526,row290,row355,row353,row109,row357,row356,row527,row536,row272,row99,row358,row344] (by decide +kernel)

def row538 := baseLane 15270937472 6 36 [] (by decide +kernel)

def row539 := baseLane 30541874944 6 35 [] (by decide +kernel)

def row540 := baseLane 477103872 4 20 [] (by decide +kernel)

def row541 := baseLane 15267267456 4 20 [] (by decide +kernel)

def row542 := baseLane 15270936576 4 20 [] (by decide +kernel)

def row543 := baseLane 511182720 4 35 [] (by decide +kernel)

def row544 := baseLane 32715573120 4 32 [] (by decide +kernel)

def row545 := baseLane 32723435520 4 35 [] (by decide +kernel)

def row546 := baseLane 32723437440 7 63 [row538,row85,row307,row539,row275,row22,row263,row529,row540,row541,row542,row86,row543,row544,row545,row90] (by decide +kernel)

def row547 := baseLane 30541873180 6 35 [] (by decide +kernel)

def row548 := baseLane 30534534940 5 35 [] (by decide +kernel)

def row549 := baseLane 469763868 4 20 [] (by decide +kernel)

def row550 := baseLane 477102108 4 20 [] (by decide +kernel)

def row551 := baseLane 30534534912 3 18 [] (by decide +kernel)

def row552 := baseLane 30541873152 3 18 [] (by decide +kernel)

def row553 := baseLane 30534533148 3 18 [] (by decide +kernel)

def row554 := baseLane 30541874972 7 56 [row539,row536,row365,row547,row263,row360,row368,row548,row540,row549,row550,row551,row374,row552,row553] (by decide +kernel)

def row555 := baseLane 15267267470 5 36 [] (by decide +kernel)

def row556 := baseLane 23991420310 5 32 [] (by decide +kernel)

def row557 := baseLane 503318430 4 35 [] (by decide +kernel)

def row558 := baseLane 369100182 3 18 [] (by decide +kernel)

def row559 := baseLane 32715573150 7 63 [row366,row322,row555,row556,row548,row541,row530,row549,row379,row544,row88,row557,row91,row558,row553,row374] (by decide +kernel)

def row560 := baseLane 15270936590 5 36 [] (by decide +kernel)

def row561 := baseLane 23997186070 4 36 [] (by decide +kernel)

def row562 := baseLane 511180830 4 36 [] (by decide +kernel)

def row563 := baseLane 32723435550 7 64 [row547,row367,row368,row560,row542,row86,row531,row550,row382,row545,row561,row89,row562,row552,row553,row45] (by decide +kernel)

def row564 := baseLane 32723437470 9 100 [row370,row546,row96,row554,row559,row563,row538,row85,row539,row307,row319,row39,row365,row527,row547,row536] (by decide +kernel)

def row565 := baseLane 15267324800 6 35 [] (by decide +kernel)

def row566 := baseLane 15267323904 3 18 [] (by decide +kernel)

def row567 := baseLane 23991510400 3 27 [] (by decide +kernel)

def row568 := baseLane 23991420288 2 14 [] (by decide +kernel)

def row569 := baseLane 32715696000 6 55 [row565,row298,row273,row102,row541,row103,row544,row532,row303,row304,row91,row551,row566,row105,row567,row568] (by decide +kernel)

def row570 := baseLane 15267323918 3 35 [] (by decide +kernel)

def row571 := baseLane 15032442894 2 20 [] (by decide +kernel)

def row572 := baseLane 15267266574 1 20 [] (by decide +kernel)

def row573 := baseLane 15267324814 6 56 [row565,row526,row273,row358,row378,row555,row541,row379,row530,row532,row566,row534,row570,row571,row572] (by decide +kernel)

def row574 := baseLane 369190294 5 32 [] (by decide +kernel)

def row575 := baseLane 369188886 3 18 [] (by decide +kernel)

def row576 := baseLane 23991418902 3 18 [] (by decide +kernel)

def row577 := baseLane 23991509014 3 32 [] (by decide +kernel)

def row578 := baseLane 369190272 2 14 [] (by decide +kernel)

def row579 := baseLane 23991508992 1 14 [] (by decide +kernel)

def row580 := baseLane 23622410262 1 20 [] (by decide +kernel)

def row581 := baseLane 23991510422 6 50 [row344,row322,row346,row574,row556,row303,row558,row575,row576,row567,row577,row578,row568,row579,row580] (by decide +kernel)

def row582 := baseLane 503441310 6 60 [] (by decide +kernel)

def row583 := baseLane 32715696030 8 96 [row381,row559,row565,row298,row526,row356,row366,row273,row358,row344,row322,row569,row573,row581,row582,row548] (by decide +kernel)

def row584 := baseLane 15270993920 5 35 [] (by decide +kernel)

def row585 := baseLane 15270994816 7 56 [row269,row565,row525,row538,row273,row272,row275,row584,row541,row529,row542,row532,row278,row566,row533] (by decide +kernel)

def row586 := baseLane 32723560320 8 96 [row585,row108,row309,row546,row269,row98,row281,row565,row298,row525,row290,row538,row85,row539,row307,row99] (by decide +kernel)

def row587 := baseLane 15270993934 6 56 [row584,row528,row560,row542,row382,row531,row383,row278,row533,row384,row566,row534,row570,row571,row572] (by decide +kernel)

def row588 := baseLane 477216796 4 32 [] (by decide +kernel)

def row589 := baseLane 30541987840 3 27 [] (by decide +kernel)

def row590 := baseLane 30534647836 3 27 [] (by decide +kernel)

def row591 := baseLane 477216768 1 14 [] (by decide +kernel)

def row592 := baseLane 469876764 1 14 [] (by decide +kernel)

def row593 := baseLane 30534647808 0 8 [] (by decide +kernel)

def row594 := baseLane 30541987868 6 50 [row371,row547,row368,row363,row550,row588,row375,row376,row552,row553,row589,row590,row591,row592,row593] (by decide +kernel)

def row595 := baseLane 511303710 6 63 [] (by decide +kernel)

def row596 := baseLane 32723558430 8 99 [row385,row563,row371,row547,row367,row368,row587,row121,row594,row595,row584,row101,row528,row362,row560,row363] (by decide +kernel)

def row597 := atInputs4079 30534534940 6 35 [on4079 row549,on4079 row553,on4079 row551,on4079 row374] (by decide +kernel)

def row598 := atInputs4079 15270993920 6 35 [on4079 row542,on4079 row566,on4079 row533,on4079 row278] (by decide +kernel)

def row599 := atInputs4079 238608398 6 35 [on4079 row531,on4079 row534,on4079 row533,on4079 row384] (by decide +kernel)


namespace Region2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factsOK : ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA 4079) (p.2 - 1) := by
  let g := on4079
  let facts : List (Lane (inpA 4079)) := [g row537,g row564,g row386,g row583,g row586,g row596,g row122,g row108,g row563,g row585,g row546,g row559,g row96,g row554,g row535,g row547,g row538,row597,g row536,g row565,g row539,g row525,row598,row257,g row526,g row85,row599,g row527,g row364,g row370,g row385,g row309,g row119,g row353,g row269,g row358,g row582,g row595,g row290,g row109,g row368,g row573,g row555,g row322,g row99,g row531,g row550,g row344,g row298,g row355,g row360,g row371,g row319,g row359,g row272,g row275,g row594,g row541,g row115,g row22,g row281,g row569,g row549,g row560,g row357]
  exact laneList facts (by rfl)

abbrev masks : List Nat := [943, 1455, 1711, 1839, 1967]
abbrev projected (a : Nat) := (inpA a).map (fun w => w &&& 32723560350)
abbrev P (a : Nat) := RootFree 32723560350 (inpA a) 11 (inpA a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wiresGood : masks.all (fun a => (projected a).all (fun w => w != 0 && w != 32723560350)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers : ((mkInpwA 32723560350 10743194394 lanes (inpA 4079)).sublists.filter (fun l => reqIn 32723560350 [] l && okRoot 0x7fffffffffffffffffffffffffffffffffff (packedGuard lanes.length) (packedBInit 11 lanes) 11 l)).all (fun l => masks.any (fun a => l.map W.tt == projected a)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem combined (all : ∀ a ∈ masks, P a) : SubRefuteFrom 32723560350 (inpA 4079) 11 := by
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 32723560350 10743194394 21980365956 0x7fffffffffffffffffffffffffffffffffff (packedGuard lanes.length) (packedBInit 11 lanes) 11 lanes = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := inpA 4079) chk) factsOK
  intro l hl zs hz hp
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers l hl)
  have eq := beq_iff_eq.mp he
  rw [eq] at hp
  apply (all a ha) zs (projected a).toFinset hz _ _ hp
  · intro x hx
    have hx' := List.mem_toFinset.mp hx
    have good := List.all_eq_true.mp (List.all_eq_true.mp wiresGood a ha) x hx'
    have nontrivial : x ≠ 0 ∧ x ≠ 32723560350 := by simpa using good
    exact Finset.mem_filter.mpr ⟨hx, nontrivial⟩
  · intro v hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt943 := provedLane (inpA 943) 30541874972 9 56 [restrictLane 943 row547,restrictLane 943 row536,restrictLane 943 row539,restrictLane 943 row365,restrictLane 943 row548,restrictLane 943 row368,restrictLane 943 row360,restrictLane 943 row263,restrictLane 943 row550,restrictLane 943 row549,restrictLane 943 row540,restrictLane 943 row553,restrictLane 943 row552,restrictLane 943 row551,restrictLane 943 row374] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt943 : P 943 := prove_rootFreeExact (target := 10743194394) (ngoal := 21980365956) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (lanes := [(30541874972,10)]) (guard := packedGuard [(30541874972,10)].length) (binit := packedBInit 11 [(30541874972,10)]) (by decide +kernel) (bc boundAt943.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1455 := provedLane (inpA 1455) 32723437440 9 63 [restrictLane 1455 row538,restrictLane 1455 row539,restrictLane 1455 row85,restrictLane 1455 row307,restrictLane 1455 row275,restrictLane 1455 row22,restrictLane 1455 row263,restrictLane 1455 row541,restrictLane 1455 row540,restrictLane 1455 row86,restrictLane 1455 row529,restrictLane 1455 row542,restrictLane 1455 row545,restrictLane 1455 row543,restrictLane 1455 row544,restrictLane 1455 row90,restrictLane 1455 row91,restrictLane 1455 row552] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1455 : P 1455 := prove_rootFreeExact (target := 10743194394) (ngoal := 21980365956) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (lanes := [(32723437440,10)]) (guard := packedGuard [(32723437440,10)].length) (binit := packedBInit 11 [(32723437440,10)]) (by decide +kernel) (bc boundAt1455.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1711 := provedLane (inpA 1711) 15270994816 9 56 [restrictLane 1711 row538,restrictLane 1711 row565,restrictLane 1711 row525,restrictLane 1711 row269,restrictLane 1711 row272,restrictLane 1711 row275,restrictLane 1711 row584,restrictLane 1711 row273,restrictLane 1711 row541,restrictLane 1711 row529,restrictLane 1711 row542,restrictLane 1711 row566,restrictLane 1711 row532,restrictLane 1711 row533,restrictLane 1711 row278] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1711 : P 1711 := prove_rootFreeExact (target := 10743194394) (ngoal := 21980365956) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (lanes := [(15270994816,10)]) (guard := packedGuard [(15270994816,10)].length) (binit := packedBInit 11 [(15270994816,10)]) (by decide +kernel) (bc boundAt1711.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boundAt1839 := provedLane (inpA 1839) 15270994816 9 56 [restrictLane 1839 row538,restrictLane 1839 row565,restrictLane 1839 row525,restrictLane 1839 row269,restrictLane 1839 row272,restrictLane 1839 row275,restrictLane 1839 row584,restrictLane 1839 row273,restrictLane 1839 row541,restrictLane 1839 row529,restrictLane 1839 row542,restrictLane 1839 row566,restrictLane 1839 row532,restrictLane 1839 row533,restrictLane 1839 row278] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1839 : P 1839 := prove_rootFreeExact (target := 10743194394) (ngoal := 21980365956) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (lanes := [(15270994816,10)]) (guard := packedGuard [(15270994816,10)].length) (binit := packedBInit 11 [(15270994816,10)]) (by decide +kernel) (bc boundAt1839.property ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rebuilt1967 : P 1967 := prove_rootFreeExact (target := 10743194394) (ngoal := 21980365956) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (lanes := lanes) (guard := packedGuard lanes.length) (binit := packedBInit 11 lanes) (by decide +kernel) (fun p hp => subRefuteFrom_mono (A := inpA 1967) (A' := inpA 4079) (by decide +kernel) (factsOK p hp)) (Bool.or_eq_true_iff.mpr (Or.inr c4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assembled : SubRefuteFrom 32723560350 (inpA 4079) 11 := combined (bc (P := P) rebuilt943 (bc (P := P) rebuilt1455 (bc (P := P) rebuilt1711 (bc (P := P) rebuilt1839 (bc (P := P) rebuilt1967 ball_nil)))))
end Region2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3055k13 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(32723560350,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(32723560350,12)])
    (by decide +kernel) (bc (subRefuteFrom_mono (A := inpA 3055) (A' := inpA 4079) (by decide +kernel) Region2.assembled) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3063 : SubRefuteFrom 22554084693 (inpA 3063) 8 := fromTest 36 [inputLane 3063 (row314.property),inputLane 3063 (row262.property),inputLane 3063 (row316.property),inputLane 3063 (row315.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3063k13 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub3063 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3067k13 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 3067 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3069 : SubRefuteFrom 22554084693 (inpA 3069) 8 := fromTest 36 [inputLane 3069 (row314.property),inputLane 3069 (row262.property),inputLane 3069 (row315.property),inputLane 3069 (row316.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3069k13 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub3069 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3070 : SubRefuteFrom 22554084693 (inpA 3070) 8 := fromTest 36 [inputLane 3070 (row314.property),inputLane 3070 (row315.property),inputLane 3070 (row316.property),inputLane 3070 (row262.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3070k13 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub3070 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3071k13 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 3071 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3551 : SubRefuteFrom 31146116957 (inpA 3551) 9 := fromTest 63 [inputLane 3551 (row264.property),inputLane 3551 (row317.property),inputLane 3551 (row394.property),inputLane 3551 (row6.property),inputLane 3551 (row365.property),inputLane 3551 (row395.property),inputLane 3551 (row393.property),inputLane 3551 (row368.property),inputLane 3551 (row263.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3551k13 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(31146116957,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(31146116957,10)])
    (by decide +kernel) (bc qsub3551 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3567k13 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(32723560350,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(32723560350,12)])
    (by decide +kernel) (bc (subRefuteFrom_mono (A := inpA 3567) (A' := inpA 4079) (by decide +kernel) Region2.assembled) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3575 : SubRefuteFrom 11799405 (inpA 3575) 8 := fromTest 36 [inputLane 3575 (row260.property),inputLane 3575 (row10.property),inputLane 3575 (row259.property),inputLane 3575 (row258.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3575k13 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11799405,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11799405,9)])
    (by decide +kernel) (bc qsub3575 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice1 : SubRefuteFrom 15978300 (inpA 3579) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3579k13 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(15978300,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(15978300,10)])
    (by decide +kernel) (bc slice1 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice2 : SubRefuteFrom 7989150 (inpA 3581) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3581k13 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(7989150,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(7989150,10)])
    (by decide +kernel) (bc slice2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice3 : SubRefuteFrom 7989150 (inpA 3582) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3582k13 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(7989150,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(7989150,10)])
    (by decide +kernel) (bc slice3 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3583k13 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 3583 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3807 : SubRefuteFrom 31146116928 (inpA 3807) 8 := fromTest 36 [inputLane 3807 (row262.property),inputLane 3807 (row263.property),inputLane 3807 (row261.property),inputLane 3807 (row9.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3807k13 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(31146116928,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(31146116928,9)])
    (by decide +kernel) (bc qsub3807 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice4 : SubRefuteFrom 255591375 (inpA 3823) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3823k13 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(255591375,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(255591375,10)])
    (by decide +kernel) (bc slice4 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice5 : SubRefuteFrom 7989150 (inpA 3831) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3831k13 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(7989150,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(7989150,10)])
    (by decide +kernel) (bc slice5 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice6 : SubRefuteFrom 7722845 (inpA 3835) 9 := fromTest 63 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3835k13 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(7722845,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(7722845,10)])
    (by decide +kernel) (bc slice6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slice7 : SubRefuteFrom 3994575 (inpA 3837) 9 := fromTest 64 [] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3837k13 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(3994575,10)]) (guard := packedGuard 1) (binit := packedBInit 13 [(3994575,10)])
    (by decide +kernel) (bc slice7 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3838 : SubRefuteFrom 11799405 (inpA 3838) 8 := fromTest 36 [inputLane 3838 (row260.property),inputLane 3838 (row258.property),inputLane 3838 (row259.property),inputLane 3838 (row10.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3838k13 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11799405,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11799405,9)])
    (by decide +kernel) (bc qsub3838 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3839k13 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 3839 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3935 : SubRefuteFrom 15036056448 (inpA 3935) 7 := fromTest 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3935k13 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(15036056448,8)]) (guard := packedGuard 1) (binit := packedBInit 13 [(15036056448,8)])
    (by decide +kernel) (bc qsub3935 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3951k13 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(32723560350,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(32723560350,12)])
    (by decide +kernel) (bc (subRefuteFrom_mono (A := inpA 3951) (A' := inpA 4079) (by decide +kernel) Region2.assembled) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3959 : SubRefuteFrom 3670926 (inpA 3959) 7 := fromTest 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3959k13 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(3670926,8)]) (guard := packedGuard 1) (binit := packedBInit 13 [(3670926,8)])
    (by decide +kernel) (bc qsub3959 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3963 : SubRefuteFrom 62415 (inpA 3963) 8 := fromTest 36 [inputLane 3963 (row358.property),inputLane 3963 (row328.property),inputLane 3963 (row406.property),inputLane 3963 (row501.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3963k13 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(62415,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(62415,9)])
    (by decide +kernel) (bc qsub3963 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3965 : SubRefuteFrom 58254 (inpA 3965) 7 := fromTest 20 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3965k13 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(58254,8)]) (guard := packedGuard 1) (binit := packedBInit 13 [(58254,8)])
    (by decide +kernel) (bc qsub3965 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3966 : SubRefuteFrom 3670926 (inpA 3966) 7 := fromTest 18 [] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3966k13 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(3670926,8)]) (guard := packedGuard 1) (binit := packedBInit 13 [(3670926,8)])
    (by decide +kernel) (bc qsub3966 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3967k13 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 3967 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub3999 : SubRefuteFrom 22554084693 (inpA 3999) 8 := fromTest 36 [inputLane 3999 (row262.property),inputLane 3999 (row315.property),inputLane 3999 (row316.property),inputLane 3999 (row314.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root3999k13 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub3999 ball_nil) (by decide +kernel)

namespace Region3

abbrev lanes : List (Nat × Nat) := [(31146116957,9),(22906404885,7),(31632656192,8),(22906406229,8),(31632654365,8),(494143325,8),(14180156224,7),(221512525,7),(22554084693,8),(14180156237,8),(31625054045,8),(357827925,7),(31146116928,8),(30541873180,7),(22906406208,6),(30534534940,7),(27269531200,6),(3408717,6)]
abbrev clear (n : Nat) (s : St) : Bool := !noptF 31632656221 9668920089 21963736132 0x7ffffffffffffffffffffffff bits34 n s.ls s.pz s.ws
abbrev w0 : W := ⟨29,8589934591,0x10020040080100200400801,8585738238,0x100200400801003ffbff7fe,0x1001001000000001000001000,0,0x1001001000000001000001000⟩
abbrev w1 : W := ⟨1856,36028788429029376,0x600c0180300600c01803006,35923183773155328,0x600c018037f9ff201803006,0x40000000000001000040,0,0x40000000000001000040⟩
abbrev w2 : W := ⟨7602176,0x1fffff80000000000000,0x180300600c0180300600c018,0x1f9ff380000000000000,0x18031f9ff38180300600c018,0x40000001000000000000000,0,0x40000001000000000000000⟩
abbrev w3 : W := ⟨31138512896,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,0x40000000040000040040000000,0,0x40000000040000040040000000⟩
abbrev w4 : W := ⟨4363124996,0x3ff800ffe00000000,0x24148290520a4148290520a41,0x2df000b7c00000000,0x241482906df241b7c90520a41,0x1000000000000000000000000,0,0x1000000000000000000000000⟩
abbrev w5 : W := ⟨8726249992,0x7ff000000007ff000003ff800,0x901202404809012024048090,0x76f0000000076f000003b7800,0x76f1202404876f120243b7890,0x1000040001000000040040,0,0x1000040001000000040040⟩
abbrev w6 : W := ⟨17452499984,0x1ffc00000001ffc00000,0x504a0941282504a0941282504,0xbec00000000bec00000,0x504a08bee82504a08bee82504,0x40000000000040041000000000,0,0x40000000000040041000000000⟩
abbrev s0 : St := (0,0x8a28a28a1861861861861861861,[w0,w1,w2,w3,w4,w5,w6])
abbrev roots : List St := [s0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootList : (((mkInpwA 31632656221 9668920089 lanes (inpA 4015)).sublists.filter (okRoot 0x7ffffffffffffffffffffffff bits34 bits33 10)).map (fun l => (⟨0,Nat.sub bits33 (sumC l),l⟩ : St))) = roots := by rfl

abbrev cs0 := kidsL 31632656221 0x7ffffffffffffffffffffffff bits34 9 s0
abbrev p0 := clear 9

theorem g0_0n3 : part cs0 p0 0 3 := by decide +kernel

theorem g0_3n6 : part cs0 p0 3 6 := by decide +kernel

theorem g0_9n1 : part cs0 p0 9 1 := by decide +kernel

theorem g0_10n10 : part cs0 p0 10 10 := by decide +kernel

theorem g0_20n3 : part cs0 p0 20 3 := by decide +kernel

theorem g0_23n6 : part cs0 p0 23 6 := by decide +kernel

theorem g0_29n1 : part cs0 p0 29 1 := by decide +kernel

theorem g0_30n10 : part cs0 p0 30 10 := by decide +kernel

theorem g0_40n15 : part cs0 p0 40 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : clear 10 s0 = true := by
  apply clear_one (k := 7) (early := by decide +kernel)
  change cs0.all p0 = true
  let go := @part_next St cs0 p0
  exact @go 0 3 g0_0n3 (@go 3 6 g0_3n6 (@go 9 1 g0_9n1 (@go 10 10 g0_10n10 (@go 20 3 g0_20n3 (@go 23 6 g0_23n6 (@go 29 1 g0_29n1 (@go 30 10 g0_30n10 (@go 40 15 g0_40n15 (by decide +kernel)))))))))

end Region3

def row600 := baseLane 22906404885 6 35 [] (by decide +kernel)

def row601 := baseLane 14180156224 6 35 [] (by decide +kernel)

def row602 := baseLane 22906406208 5 32 [] (by decide +kernel)

def row603 := baseLane 27269531200 5 32 [] (by decide +kernel)

def row604 := baseLane 14176748352 4 20 [] (by decide +kernel)

def row605 := baseLane 494143296 4 32 [] (by decide +kernel)

def row606 := baseLane 31625054016 4 32 [] (by decide +kernel)

def row607 := baseLane 31632654336 4 32 [] (by decide +kernel)

def row608 := baseLane 22906404864 3 18 [] (by decide +kernel)

def row609 := baseLane 31632656192 7 60 [row264,row601,row539,row261,row262,row9,row263,row602,row603,row540,row604,row605,row606,row607,row204,row608] (by decide +kernel)

def row610 := baseLane 357827925 6 35 [] (by decide +kernel)

def row611 := baseLane 22900901205 5 32 [] (by decide +kernel)

def row612 := baseLane 357826581 4 20 [] (by decide +kernel)

def row613 := baseLane 357827904 3 18 [] (by decide +kernel)

def row614 := baseLane 352322901 3 18 [] (by decide +kernel)

def row615 := baseLane 22900899861 3 18 [] (by decide +kernel)

def row616 := baseLane 22900901184 2 14 [] (by decide +kernel)

def row617 := baseLane 22906406229 7 54 [row317,row610,row600,row262,row314,row315,row316,row602,row611,row612,row613,row614,row608,row615,row616] (by decide +kernel)

def row618 := baseLane 14180155405 4 35 [] (by decide +kernel)

def row619 := baseLane 494141469 4 35 [] (by decide +kernel)

def row620 := baseLane 14180155392 3 18 [] (by decide +kernel)

def row621 := baseLane 31632654365 7 63 [row600,row547,row395,row316,row368,row612,row550,row17,row607,row618,row205,row619,row620,row608,row401,row204] (by decide +kernel)

def row622 := baseLane 494143325 7 63 [] (by decide +kernel)

def row623 := baseLane 221512525 6 35 [] (by decide +kernel)

def row624 := baseLane 14176748365 5 36 [] (by decide +kernel)

def row625 := baseLane 218104653 4 20 [] (by decide +kernel)

def row626 := baseLane 221512512 3 18 [] (by decide +kernel)

def row627 := baseLane 221511693 3 18 [] (by decide +kernel)

def row628 := baseLane 14176747533 1 20 [] (by decide +kernel)

def row629 := baseLane 14180156237 7 56 [row601,row623,row393,row261,row260,row624,row604,row625,row398,row618,row626,row620,row627,row401,row628] (by decide +kernel)

def row630 := baseLane 27262977625 4 36 [] (by decide +kernel)

def row631 := baseLane 486541149 4 35 [] (by decide +kernel)

def row632 := baseLane 27262977600 3 18 [] (by decide +kernel)

def row633 := baseLane 31625054045 7 63 [row394,row315,row624,row611,row548,row604,row625,row549,row398,row606,row630,row631,row632,row551,row553,row374] (by decide +kernel)

namespace Region3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assembled : SubRefuteFrom 31632656221 (inpA 4015) 10 := by
  let g := on4015
  let r4079 := @moveLane 4015 4079 (by decide +kernel)
  let facts : List (Lane (inpA 4015)) := [g row396,g row600,g row609,g row617,g row621,g row622,g row601,g row623,g row317,g row629,g row633,g row610,g row264,g row547,g row602,r4079 row597,g row603,g row260]
  apply prove_submatAS (target := 9668920089) (ngoal := 21963736132) (m60 := 0x7ffffffffffffffffffffffff) (guard := bits34) (binit := bits33) (lanes := lanes) (by decide +kernel) (laneList facts (by rfl))
  rw [rootList]
  exact (Bool.and_eq_true_iff.mpr ⟨c0,rfl⟩)

end Region3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4015k13 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(31632656221,11)]) (guard := packedGuard 1) (binit := packedBInit 13 [(31632656221,11)])
    (by decide +kernel) (bc Region3.assembled ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub4023 : SubRefuteFrom 22554084693 (inpA 4023) 8 := fromTest 36 [inputLane 4023 (row314.property),inputLane 4023 (row262.property),inputLane 4023 (row316.property),inputLane 4023 (row315.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4023k13 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(22554084693,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(22554084693,9)])
    (by decide +kernel) (bc qsub4023 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4027k13 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4027 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub4029 : SubRefuteFrom 11799405 (inpA 4029) 8 := fromTest 36 [inputLane 4029 (row260.property),inputLane 4029 (row258.property),inputLane 4029 (row10.property),inputLane 4029 (row259.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4029k13 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11799405,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11799405,9)])
    (by decide +kernel) (bc qsub4029 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsub4030 : SubRefuteFrom 11799405 (inpA 4030) 8 := fromTest 36 [inputLane 4030 (row260.property),inputLane 4030 (row258.property),inputLane 4030 (row10.property),inputLane 4030 (row259.property)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4030k13 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(11799405,9)]) (guard := packedGuard 1) (binit := packedBInit 13 [(11799405,9)])
    (by decide +kernel) (bc qsub4030 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4031k13 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4031 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4063k13 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4063 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4079k13 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF) (lanes := [(32723560350,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(32723560350,12)])
    (by decide +kernel) (bc Region2.assembled ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4087k13 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4087 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4091k13 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4091 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4093k13 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4093 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4094k13 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4094 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root4095k13 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) :=
  prove_rootFreeExact (target := TARGET_FULL) (ngoal := 56894151908) (m60 := MF)
    (lanes := [(33294251999,12)]) (guard := packedGuard 1) (binit := packedBInit 13 [(33294251999,12)])
    (by decide +kernel) (bc (subRefuteFrom_of_full 4095 face0) ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem noSmall : SubRefute CELL_FULL 13 := B13.fullRefute (bc root2015k13 (bc root2031k13 (bc root2039k13 (bc root2043k13 (bc root2045k13 (bc root2046k13 (bc root2047k13 (bc root3039k13 (bc root3055k13 (bc root3063k13 (bc root3067k13 (bc root3069k13 (bc root3070k13 (bc root3071k13 (bc root3551k13 (bc root3567k13 (bc root3575k13 (bc root3579k13 (bc root3581k13 (bc root3582k13 (bc root3583k13 (bc root3807k13 (bc root3823k13 (bc root3831k13 (bc root3835k13 (bc root3837k13 (bc root3838k13 (bc root3839k13 (bc root3935k13 (bc root3951k13 (bc root3959k13 (bc root3963k13 (bc root3965k13 (bc root3966k13 (bc root3967k13 (bc root3999k13 (bc root4015k13 (bc root4023k13 (bc root4027k13 (bc root4029k13 (bc root4030k13 (bc root4031k13 (bc root4063k13 (bc root4079k13 (bc root4087k13 (bc root4091k13 (bc root4093k13 (bc root4094k13 (bc root4095k13 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

end PEqualNP.Outside.V_meta_125405__k14_aux

theorem PEqualNP.Outside.V_meta_125405__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11825324827 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11825324827 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125405__k14_aux.upper, ?_⟩
  intro C hf _ hr
  exact PEqualNP.Outside.V_meta_125405__k14_aux.lowerFrom PEqualNP.Outside.V_meta_125405__k14_aux.noSmall C hf hr
