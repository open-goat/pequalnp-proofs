import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125286__k14
def mask0 : Nat := 0x20820820
def mask1 : Nat := 0xffffffff
def mask2 : Nat := 0x7ffffffff
def mask3 : Nat := 0xfffffffff
def mask4 : Nat := 0x820820820820
def mask5 : Nat := 0xffffffffffff
def mask6 : Nat := 0x3ffffffffffff
def mask7 : Nat := 0x3fffffffffffff
def mask8 : Nat := 0x7fffffffffffff
def mask9 : Nat := 0xffffffffffffff
def mask10 : Nat := 0xfffffffffffffff
def mask11 : Nat := 0x7fffffffffffffff
def mask12 : Nat := 0xffffffffffffffff
def mask13 : Nat := 0x820820820820820820
def mask14 : Nat := 0xfffffffffffffffffffff
def mask15 : Nat := 0x7ffffffffffffffffffffff
def mask16 : Nat := 0xffffffffffffffffffffffff
def mask17 : Nat := 0x7ffffffffffffffffffffffff
def mask18 : Nat := 0x7fffffffffffffffffffffffffffff
def mask19 : Nat := 0x3fffffffffffffffffffffffffffffffffffff
def mask20 : Nat := 0x3ffffffffffffffffffffffffffffffffffffff
def mask21 : Nat := 0x820820820820820820820820820820820820820
def mask22 : Nat := 0x8a28a28e38e38e3924924924925965962861862
def mask23 : Nat := 0x924924924924924924965965965965965961862
def mask24 : Nat := 0x9659659659659659658e18618618618628a28a2
def mask25 : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask26 : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
namespace Cert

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

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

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
def TARGET_FULL : ℕ := 3519317601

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (3519317601 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

def MinorBound (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : MinorBound M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : MinorBound M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem weakenMinor' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : MinorBound M A' k) : MinorBound M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem weakenMinor {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : MinorBound M A' k) : MinorBound M A k :=
  weakenMinor' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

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

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : MinorBound M (inpA am) k :=
  weakenMinor' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, MinorBound p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    MinorBound M A K := by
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    MinorBound M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : MinorBound M' A' k) : MinorBound M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def nodeOK (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (nodeOK M target ngoal m60 guard binit K lanes &&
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
    (h : nodeOK M target ngoal m60 guard binit K lanes = true) :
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
    (hchk : nodeOK M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : nodeOK M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    MinorBound M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : nodeOK M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : MinorBound M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : MinorBound M' A' k) : MinorBound M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : nodeOK M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

end CircP
end Cert
namespace Cert

theorem verifyBlocks {α : Type} (L : List α) (f : α → Bool) (count width : Nat)
    (hlen : L.length ≤ count * width)
    (h : ∀ i : Fin count, ((L.drop (i.val * width)).take width).all f = true) :
    L.all f = true := by
  induction count generalizing L with
  | zero =>
    have hz : L.length = 0 := by simpa using hlen
    simp [List.length_eq_zero_iff.mp hz]
  | succ n ih =>
    apply all_first L f width
    · simpa using h ⟨0, Nat.zero_lt_succ n⟩
    · apply ih (L := L.drop width)
      · simp only [List.length_drop]
        rw [Nat.succ_mul] at hlen
        omega
      · intro i
        have hn := h ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
        simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using hn

end Cert
namespace Cert
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n419534425 : MinorBound 419534425 INP_ALL 6 := prove_submatAS (show nodeOK 419534425 285247041 134287384 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n112347 : MinorBound 112347 INP_ALL 5 := prove_submatAS (show nodeOK 112347 34369 77978 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n453095451 : MinorBound 453095451 INP_ALL 5 := prove_submatAS (show nodeOK 453095451 285245441 167850010 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n453097152 : MinorBound 453097152 INP_ALL 5 := prove_submatAS (show nodeOK 453097152 285247040 167850112 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n419532825 : MinorBound 419532825 INP_ALL 5 := prove_submatAS (show nodeOK 419532825 285245441 134287384 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n453097179 : MinorBound 453097179 INP_ALL 7 := prove_submatAS (show nodeOK 453097179 285247041 167850138 mask11 mask0 0x21861860 7 [(419534425,7),(112347,6),(453095451,6),(453097152,6),(419532825,6)] = true by decide +kernel) (bc n419534425 (bc n112347 (bc n453095451 (bc n453097152 (bc n419532825 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n11995755200 : MinorBound 11995755200 INP_ALL 6 := prove_submatAS (show nodeOK 11995755200 3238036032 8757719168 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n27263080000 : MinorBound 27263080000 INP_ALL 6 := prove_submatAS (show nodeOK 27263080000 1358988864 25904091136 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n29444126400 : MinorBound 29444126400 INP_ALL 7 := prove_submatAS (show nodeOK 29444126400 3506472512 25937653888 mask12 0x820 0x820 7 [(11995755200,7),(27263080000,7)] = true by decide +kernel) (bc n11995755200 (bc n27263080000 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n29444124672 : MinorBound 29444124672 INP_ALL 6 := prove_submatAS (show nodeOK 29444124672 3506470912 25937653760 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n11811205131 : MinorBound 11811205131 INP_ALL 5 := prove_submatAS (show nodeOK 11811205131 3221258241 8589946890 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n29444124699 : MinorBound 29444124699 INP_ALL 7 := prove_submatAS (show nodeOK 29444124699 3506470913 25937653786 mask10 0x20820 0x21860 7 [(29444124672,7),(419532825,6),(11811205131,6)] = true by decide +kernel) (bc n29444124672 (bc n419532825 (bc n11811205131 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac29444126427a2805v11 : MinorBound 29444126427 (inpA 2805) 10 := by
  apply prove_submatAS (show nodeOK 29444126427 3506472513 25937653914 mask17 0x20820 0x228a2 10 [(453097179,8),(29444126400,8),(29444124699,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 2805)) (by decide +kernel) n453097179) (bc (weakenMinor (A := (inpA 2805)) (by decide +kernel) n29444126400) (bc (weakenMinor (A := (inpA 2805)) (by decide +kernel) n29444124699) ball_nil)))
  apply expand_refute 29444126427 3506472513 25937653914 mask17 0x20820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 37 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n178923 : MinorBound 178923 INP_ALL 6 := prove_submatAS (show nodeOK 178923 33377 145546 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n11811205835 : MinorBound 11811205835 INP_ALL 6 := prove_submatAS (show nodeOK 11811205835 3221258817 8589947018 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n44023585385 : MinorBound 44023585385 INP_ALL 6 := prove_submatAS (show nodeOK 44023585385 1073775201 42949810184 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n46171074603 : MinorBound 46171074603 INP_ALL 6 := prove_submatAS (show nodeOK 46171074603 3221258273 42949816330 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n46171077312 : MinorBound 46171077312 INP_ALL 6 := prove_submatAS (show nodeOK 46171077312 3221258816 42949818496 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ac46171077355a3311v10 : MinorBound 46171077355 (inpA 3311) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3311)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3311)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3311)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3311)) (by decide +kernel) n46171074603) (bc (weakenMinor (A := (inpA 3311)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 112 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac46171077355a3759v10 : MinorBound 46171077355 (inpA 3759) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3759)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3759)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3759)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3759)) (by decide +kernel) n46171074603) (bc (weakenMinor (A := (inpA 3759)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 119 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac46171077355a3791v10 : MinorBound 46171077355 (inpA 3791) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3791)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3791)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3791)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3791)) (by decide +kernel) n46171074603) (bc (weakenMinor (A := (inpA 3791)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 117 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac46171077355a3819v10 : MinorBound 46171077355 (inpA 3819) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3819)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3819)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3819)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3819)) (by decide +kernel) n46171074603) (bc (weakenMinor (A := (inpA 3819)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 112 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac46171077355a3821v10 : MinorBound 46171077355 (inpA 3821) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171077312,7),(46171074603,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3821)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3821)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3821)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3821)) (by decide +kernel) n46171077312) (bc (weakenMinor (A := (inpA 3821)) (by decide +kernel) n46171074603) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 126 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac46171077355a3822v10 : MinorBound 46171077355 (inpA 3822) 9 := by
  apply prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x228a28a2 9 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3822)) (by decide +kernel) n178923) (bc (weakenMinor (A := (inpA 3822)) (by decide +kernel) n11811205835) (bc (weakenMinor (A := (inpA 3822)) (by decide +kernel) n44023585385) (bc (weakenMinor (A := (inpA 3822)) (by decide +kernel) n46171074603) (bc (weakenMinor (A := (inpA 3822)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46171077355 3221258849 42949818506 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 117 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n11451072 : MinorBound 11451072 INP_ALL 6 := prove_submatAS (show nodeOK 11451072 8684096 2766976 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n11814089408 : MinorBound 11814089408 INP_ALL 6 := prove_submatAS (show nodeOK 11814089408 3221520960 8592568448 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n44034333248 : MinorBound 44034333248 INP_ALL 6 := prove_submatAS (show nodeOK 44034333248 1082425920 42951907328 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n46182346752 : MinorBound 46182346752 INP_ALL 6 := prove_submatAS (show nodeOK 46182346752 3229908992 42952437760 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac46182349504a3815v10 : MinorBound 46182349504 (inpA 3815) 9 := by
  apply prove_submatAS (show nodeOK 46182349504 3229909568 42952439936 mask11 mask0 0x228a28a2 9 [(11451072,7),(11814089408,7),(44034333248,7),(46182346752,7),(46171077312,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3815)) (by decide +kernel) n11451072) (bc (weakenMinor (A := (inpA 3815)) (by decide +kernel) n11814089408) (bc (weakenMinor (A := (inpA 3815)) (by decide +kernel) n44034333248) (bc (weakenMinor (A := (inpA 3815)) (by decide +kernel) n46182346752) (bc (weakenMinor (A := (inpA 3815)) (by decide +kernel) n46171077312) ball_nil)))))
  apply expand_refute 46182349504 3229909568 42952439936 mask11 mask0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 117 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac55616679987a3751v10 : MinorBound 55616679987 (inpA 3751) 9 := by
  apply prove_submatAS (show nodeOK 55616679987 3506438177 52110241810 mask10 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 55616679987 3506438177 52110241810 mask10 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 30 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac62277267130a1775v10 : MinorBound 62277267130 (inpA 1775) 9 := by
  apply prove_submatAS (show nodeOK 62277267130 2147517984 60129749146 mask8 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 62277267130 2147517984 60129749146 mask8 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 147 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac62277267130a3703v10 : MinorBound 62277267130 (inpA 3703) 9 := by
  apply prove_submatAS (show nodeOK 62277267130 2147517984 60129749146 mask8 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 62277267130 2147517984 60129749146 mask8 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 147 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n15208122 : MinorBound 15208122 INP_ALL 6 := prove_submatAS (show nodeOK 15208122 12584480 2623642 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n53700201650 : MinorBound 53700201650 INP_ALL 6 := prove_submatAS (show nodeOK 53700201650 2160067616 51540134034 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n60144225848 : MinorBound 60144225848 INP_ALL 6 := prove_submatAS (show nodeOK 60144225848 12584480 60131641368 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n62292233856 : MinorBound 62292233856 INP_ALL 6 := prove_submatAS (show nodeOK 62292233856 2160068096 60132165760 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n27924104858 : MinorBound 27924104858 INP_ALL 5 := prove_submatAS (show nodeOK 27924104858 2151679488 25772425370 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n62292233914 : MinorBound 62292233914 INP_ALL 8 := prove_submatAS (show nodeOK 62292233914 2160068128 60132165786 mask10 mask0 0x22861861 8 [(15208122,7),(53700201650,7),(60144225848,7),(62292233856,7),(27924104858,6)] = true by decide +kernel) (bc n15208122 (bc n53700201650 (bc n60144225848 (bc n62292233856 (bc n27924104858 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n15445632 : MinorBound 15445632 INP_ALL 6 := prove_submatAS (show nodeOK 15445632 12617216 2828416 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n27924211328 : MinorBound 27924211328 INP_ALL 6 := prove_submatAS (show nodeOK 27924211328 2151712256 25772499072 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n60144455168 : MinorBound 60144455168 INP_ALL 6 := prove_submatAS (show nodeOK 60144455168 12617216 60131837952 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n45108341376 : MinorBound 45108341376 INP_ALL 5 := prove_submatAS (show nodeOK 45108341376 2155905536 42952435840 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n62292471424 : MinorBound 62292471424 INP_ALL 8 := prove_submatAS (show nodeOK 62292471424 2160100864 60132370560 mask10 mask0 0x22861861 8 [(15445632,7),(27924211328,7),(60144455168,7),(62292233856,7),(45108341376,6)] = true by decide +kernel) (bc n15445632 (bc n27924211328 (bc n60144455168 (bc n62292233856 (bc n45108341376 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n233016 : MinorBound 233016 INP_ALL 5 := prove_submatAS (show nodeOK 233016 34336 198680 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n14683704 : MinorBound 14683704 INP_ALL 5 := prove_submatAS (show nodeOK 14683704 12584480 2099224 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n14909496 : MinorBound 14909496 INP_ALL 5 := prove_submatAS (show nodeOK 14909496 12615712 2293784 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n14913024 : MinorBound 14913024 INP_ALL 5 := prove_submatAS (show nodeOK 14913024 12617216 2295808 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n10652200 : MinorBound 10652200 INP_ALL 4 := prove_submatAS (show nodeOK 10652200 8421920 2230280 0xffff 0x0 0x0 4 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n14913080 : MinorBound 14913080 INP_ALL 7 := prove_submatAS (show nodeOK 14913080 12617248 2295832 mask3 mask0 0x22861861 7 [(233016,6),(14683704,6),(14909496,6),(14913024,6),(10652200,5)] = true by decide +kernel) (bc n233016 (bc n14683704 (bc n14909496 (bc n14913024 (bc n10652200 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n27917395584 : MinorBound 27917395584 INP_ALL 5 := prove_submatAS (show nodeOK 27917395584 2147517952 25769877632 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n45097331370 : MinorBound 45097331370 INP_ALL 5 := prove_submatAS (show nodeOK 45097331370 2147516960 42949814410 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n62277029562 : MinorBound 62277029562 INP_ALL 5 := prove_submatAS (show nodeOK 62277029562 2147485216 60129544346 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n241338 : MinorBound 241338 INP_ALL 5 := prove_submatAS (show nodeOK 241338 34336 207002 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n62277267130 : MinorBound 62277267130 INP_ALL 7 := prove_submatAS (show nodeOK 62277267130 2147517984 60129749146 mask8 mask0 0x21861861 7 [(233016,6),(27917395584,6),(45097331370,6),(62277029562,6),(241338,6)] = true by decide +kernel) (bc n233016 (bc n27917395584 (bc n45097331370 (bc n62277029562 (bc n241338 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n53700198450 : MinorBound 53700198450 INP_ALL 5 := prove_submatAS (show nodeOK 53700198450 2160066592 51540131858 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n45108338730 : MinorBound 45108338730 INP_ALL 5 := prove_submatAS (show nodeOK 45108338730 2155905056 42952433674 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n62292467712 : MinorBound 62292467712 INP_ALL 5 := prove_submatAS (show nodeOK 62292467712 2160099328 60132368384 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n15441978 : MinorBound 15441978 INP_ALL 5 := prove_submatAS (show nodeOK 15441978 12615712 2826266 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n62292467770 : MinorBound 62292467770 INP_ALL 7 := prove_submatAS (show nodeOK 62292467770 2160099360 60132368410 mask8 mask0 0x21861861 7 [(14909496,6),(53700198450,6),(45108338730,6),(62292467712,6),(15441978,6)] = true by decide +kernel) (bc n14909496 (bc n53700198450 (bc n45108338730 (bc n62292467712 (bc n15441978 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n60144455224 : MinorBound 60144455224 INP_ALL 7 := prove_submatAS (show nodeOK 60144455224 12617248 60131837976 mask7 0x20 0x1f 7 [(14913080,8)] = true by decide +kernel) (bc n14913080 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n15445690 : MinorBound 15445690 INP_ALL 7 := prove_submatAS (show nodeOK 15445690 12617248 2828442 mask10 0x20 0x1f 7 [(14913080,8)] = true by decide +kernel) (bc n14913080 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ac62292471482a2799v11 : MinorBound 62292471482 (inpA 2799) 10 := by
  apply prove_submatAS (show nodeOK 62292471482 2160100896 60132370586 mask15 0x20820820820 0x228a28a2861 10 [(62292233914,9),(62292471424,9),(14913080,8),(62277267130,8),(62292467770,8),(60144455224,8),(15445690,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n62292233914) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n62292471424) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n14913080) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n62277267130) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n62292467770) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n60144455224) (bc (weakenMinor (A := (inpA 2799)) (by decide +kernel) n15445690) ball_nil)))))))
  apply expand_refute 62292471482 2160100896 60132370586 mask15 0x20820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 92 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac63250341946a2807v10 : MinorBound 63250341946 (inpA 2807) 9 := by
  apply prove_submatAS (show nodeOK 63250341946 2415951904 60834390042 mask5 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 63250341946 2415951904 60834390042 mask5 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 151 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ac63250341946a3815v10 : MinorBound 63250341946 (inpA 3815) 9 := by
  apply prove_submatAS (show nodeOK 63250341946 2415951904 60834390042 mask5 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 63250341946 2415951904 60834390042 mask5 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 151 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n187245 : MinorBound 187245 INP_ALL 6 := prove_submatAS (show nodeOK 187245 33377 153868 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n237177 : MinorBound 237177 INP_ALL 6 := prove_submatAS (show nodeOK 237177 34401 202776 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n253821 : MinorBound 253821 INP_ALL 7 := prove_submatAS (show nodeOK 253821 34401 219420 mask7 0x820 0x820 7 [(187245,7),(237177,7)] = true by decide +kernel) (bc n187245 (bc n237177 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n120669 : MinorBound 120669 INP_ALL 5 := prove_submatAS (show nodeOK 120669 34369 86300 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n486658077 : MinorBound 486658077 INP_ALL 5 := prove_submatAS (show nodeOK 486658077 285245441 201412636 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n486659904 : MinorBound 486659904 INP_ALL 5 := prove_submatAS (show nodeOK 486659904 285247040 201412864 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n486659933 : MinorBound 486659933 INP_ALL 7 := prove_submatAS (show nodeOK 486659933 285247041 201412892 mask11 mask0 0x21861860 7 [(419534425,7),(120669,6),(486658077,6),(486659904,6),(419532825,6)] = true by decide +kernel) (bc n419534425 (bc n120669 (bc n486658077 (bc n486659904 (bc n419532825 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n956305017 : MinorBound 956305017 INP_ALL 6 := prove_submatAS (show nodeOK 956305017 285214305 671090712 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n956538489 : MinorBound 956538489 INP_ALL 7 := prove_submatAS (show nodeOK 956538489 285247073 671291416 mask12 0x820 0x820 7 [(237177,7),(956305017,7)] = true by decide +kernel) (bc n237177 (bc n956305017 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut1023663997a3838v11 : MinorBound 1023663997 (inpA 3838) 10 := by
  apply prove_submatAS (show nodeOK 1023663997 285247073 738416924 mask16 0x20820 0x228a2 10 [(253821,8),(486659933,8),(956538489,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3838)) (by decide +kernel) n253821) (bc (weakenMinor (A := (inpA 3838)) (by decide +kernel) n486659933) (bc (weakenMinor (A := (inpA 3838)) (by decide +kernel) n956538489) ball_nil)))
  apply expand_refute 1023663997 285247073 738416924 mask16 0x20820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 18 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n954433592 : MinorBound 954433592 INP_ALL 6 := prove_submatAS (show nodeOK 954433592 281051168 673382424 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n956534841 : MinorBound 956534841 INP_ALL 6 := prove_submatAS (show nodeOK 956534841 285245473 671289368 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n6656025 : MinorBound 6656025 INP_ALL 5 := prove_submatAS (show nodeOK 6656025 4489217 2166808 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n971477049 : MinorBound 971477049 INP_ALL 7 := prove_submatAS (show nodeOK 971477049 298090529 673386520 mask12 0x20820 0x21820 7 [(954433592,7),(956534841,7),(6656025,6)] = true by decide +kernel) (bc n954433592 (bc n956534841 (bc n6656025 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut1039650877a3835v11 : MinorBound 1039650877 (inpA 3835) 10 := by
  apply prove_submatAS (show nodeOK 1039650877 298090529 741560348 mask16 0x20 0x22 10 [(971477049,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3835)) (by decide +kernel) n971477049) ball_nil)
  apply expand_refute 1039650877 298090529 741560348 mask16 0x20 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 19 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n6657625 : MinorBound 6657625 INP_ALL 6 := prove_submatAS (show nodeOK 6657625 4490817 2166808 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n10918505 : MinorBound 10918505 INP_ALL 6 := prove_submatAS (show nodeOK 10918505 8684129 2234376 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n14945913 : MinorBound 14945913 INP_ALL 6 := prove_submatAS (show nodeOK 14945913 12846689 2099224 mask1 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n15179385 : MinorBound 15179385 INP_ALL 8 := prove_submatAS (show nodeOK 15179385 12879457 2299928 mask11 mask0 0x21861860 8 [(14913080,8),(237177,7),(6657625,7),(10918505,7),(14945913,7)] = true by decide +kernel) (bc n14913080 (bc n237177 (bc n6657625 (bc n10918505 (bc n14945913 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n245499 : MinorBound 245499 INP_ALL 7 := prove_submatAS (show nodeOK 245499 34401 211098 mask7 0x820 0x820 7 [(178923,7),(237177,7)] = true by decide +kernel) (bc n178923 (bc n237177 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n15470331 : MinorBound 15470331 INP_ALL 7 := prove_submatAS (show nodeOK 15470331 12846689 2623642 mask9 0x820 0x820 7 [(14945913,7),(15208122,7)] = true by decide +kernel) (bc n14945913 (bc n15208122 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n7188507 : MinorBound 7188507 INP_ALL 5 := prove_submatAS (show nodeOK 7188507 4489217 2699290 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n7190208 : MinorBound 7190208 INP_ALL 5 := prove_submatAS (show nodeOK 7190208 4490816 2699392 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n7190235 : MinorBound 7190235 INP_ALL 7 := prove_submatAS (show nodeOK 7190235 4490817 2699418 mask11 mask0 0x21861860 7 [(6657625,7),(112347,6),(7188507,6),(7190208,6),(6656025,6)] = true by decide +kernel) (bc n6657625 (bc n112347 (bc n7188507 (bc n7190208 (bc n6656025 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n170601 : MinorBound 170601 INP_ALL 5 := prove_submatAS (show nodeOK 170601 33377 137224 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n10918464 : MinorBound 10918464 INP_ALL 5 := prove_submatAS (show nodeOK 10918464 8684096 2234368 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n11451115 : MinorBound 11451115 INP_ALL 7 := prove_submatAS (show nodeOK 11451115 8684129 2766986 mask11 mask0 0x21860820 7 [(10918505,7),(178923,7),(11451072,7),(170601,6),(10918464,6)] = true by decide +kernel) (bc n10918505 (bc n178923 (bc n11451072 (bc n170601 (bc n10918464 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n15708219 : MinorBound 15708219 INP_ALL 6 := prove_submatAS (show nodeOK 15708219 12877857 2830362 mask7 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut15711995a4095v10 : MinorBound 15711995 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 15711995 12879457 2832538 mask17 mask4 0x8a1861861860 9 [(15179385,9),(245499,8),(15470331,8),(7190235,8),(11451115,8),(15445690,8),(14913080,8),(15708219,7)] = true by decide +kernel) (bc n15179385 (bc n245499 (bc n15470331 (bc n7190235 (bc n11451115 (bc n15445690 (bc n14913080 (bc n15708219 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n15732540 : MinorBound 15732540 INP_ALL 6 := prove_submatAS (show nodeOK 15732540 12584480 3148060 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n15994749 : MinorBound 15994749 INP_ALL 7 := prove_submatAS (show nodeOK 15994749 12846689 3148060 mask9 0x820 0x820 7 [(14945913,7),(15732540,7)] = true by decide +kernel) (bc n14945913 (bc n15732540 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n7720989 : MinorBound 7720989 INP_ALL 5 := prove_submatAS (show nodeOK 7720989 4489217 3231772 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n7722816 : MinorBound 7722816 INP_ALL 5 := prove_submatAS (show nodeOK 7722816 4490816 3232000 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n7722845 : MinorBound 7722845 INP_ALL 7 := prove_submatAS (show nodeOK 7722845 4490817 3232028 mask11 mask0 0x21861860 7 [(6657625,7),(120669,6),(7720989,6),(7722816,6),(6656025,6)] = true by decide +kernel) (bc n6657625 (bc n120669 (bc n7720989 (bc n7722816 (bc n6656025 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n11983680 : MinorBound 11983680 INP_ALL 6 := prove_submatAS (show nodeOK 11983680 8684096 3299584 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n11983725 : MinorBound 11983725 INP_ALL 7 := prove_submatAS (show nodeOK 11983725 8684129 3299596 mask11 mask0 0x21860820 7 [(10918505,7),(187245,7),(11983680,7),(170601,6),(10918464,6)] = true by decide +kernel) (bc n10918505 (bc n187245 (bc n11983680 (bc n170601 (bc n10918464 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n15978300 : MinorBound 15978300 INP_ALL 7 := prove_submatAS (show nodeOK 15978300 12617248 3361052 mask10 0x20 0x1f 7 [(14913080,8)] = true by decide +kernel) (bc n14913080 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut16244605a3831v11 : MinorBound 16244605 (inpA 3831) 10 := by
  apply prove_submatAS (show nodeOK 16244605 12879457 3365148 mask17 0x20820820820 0x228a28a28a1 10 [(15179385,9),(14913080,8),(15994749,8),(7722845,8),(11983725,8),(253821,8),(15978300,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n15179385) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n14913080) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n15994749) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n7722845) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n11983725) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n253821) (bc (weakenMinor (A := (inpA 3831)) (by decide +kernel) n15978300) ball_nil)))))))
  apply expand_refute 16244605 12879457 3365148 mask17 0x20820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 16 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cut16244605a3837v11 : MinorBound 16244605 (inpA 3837) 10 := by
  apply prove_submatAS (show nodeOK 16244605 12879457 3365148 mask17 0x20820820820 0x228a28a28a1 10 [(15179385,9),(14913080,8),(253821,8),(15994749,8),(7722845,8),(11983725,8),(15978300,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n15179385) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n14913080) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n253821) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n15994749) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n7722845) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n11983725) (bc (weakenMinor (A := (inpA 3837)) (by decide +kernel) n15978300) ball_nil)))))))
  apply expand_refute 16244605 12879457 3365148 mask17 0x20820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 16 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n16106189760 : MinorBound 16106189760 INP_ALL 6 := prove_submatAS (show nodeOK 16106189760 3221258816 12884930944 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n28991141568 : MinorBound 28991141568 INP_ALL 6 := prove_submatAS (show nodeOK 28991141568 3221259840 25769881728 mask3 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n33286125504 : MinorBound 33286125504 INP_ALL 7 := prove_submatAS (show nodeOK 33286125504 3221259840 30064865664 mask7 0x820 0x820 7 [(16106189760,7),(28991141568,7)] = true by decide +kernel) (bc n16106189760 (bc n28991141568 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n26850203200 : MinorBound 26850203200 INP_ALL 6 := prove_submatAS (show nodeOK 26850203200 1078232640 25771970560 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n31138633536 : MinorBound 31138633536 INP_ALL 5 := prove_submatAS (show nodeOK 31138633536 1073776192 30064857344 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n31146233856 : MinorBound 31146233856 INP_ALL 5 := prove_submatAS (show nodeOK 31146233856 1078231040 30068002816 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n26850201600 : MinorBound 26850201600 INP_ALL 5 := prove_submatAS (show nodeOK 26850201600 1078231040 25771970560 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n31146235712 : MinorBound 31146235712 INP_ALL 7 := prove_submatAS (show nodeOK 31146235712 1078232640 30068003072 mask11 mask0 0x21861860 7 [(26850203200,7),(7722816,6),(31138633536,6),(31146233856,6),(26850201600,6)] = true by decide +kernel) (bc n26850203200 (bc n7722816 (bc n31138633536 (bc n31146233856 (bc n26850201600 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n28998219456 : MinorBound 28998219456 INP_ALL 7 := prove_submatAS (show nodeOK 28998219456 3225716288 25772503168 mask12 0x820 0x820 7 [(11814089408,7),(26850203200,7)] = true by decide +kernel) (bc n11814089408 (bc n26850203200 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut33294251968a3807v11 : MinorBound 33294251968 (inpA 3807) 10 := by
  apply prove_submatAS (show nodeOK 33294251968 3225716288 30068535680 mask16 0x20820 0x228a2 10 [(33286125504,8),(31146235712,8),(28998219456,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3807)) (by decide +kernel) n33286125504) (bc (weakenMinor (A := (inpA 3807)) (by decide +kernel) n31146235712) (bc (weakenMinor (A := (inpA 3807)) (by decide +kernel) n28998219456) ball_nil)))
  apply expand_refute 33294251968 3225716288 30068535680 mask16 0x20820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 18 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n46171077355 : MinorBound 46171077355 INP_ALL 8 := prove_submatAS (show nodeOK 46171077355 3221258849 42949818506 mask11 mask0 0x21861861 8 [(178923,7),(11811205835,7),(44023585385,7),(46171074603,7),(46171077312,7)] = true by decide +kernel) (bc n178923 (bc n11811205835 (bc n44023585385 (bc n46171074603 (bc n46171077312 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n46182349504 : MinorBound 46182349504 INP_ALL 8 := prove_submatAS (show nodeOK 46182349504 3229909568 42952439936 mask11 mask0 0x21861861 8 [(11451072,7),(11814089408,7),(44034333248,7),(46171077312,7),(46182346752,7)] = true by decide +kernel) (bc n11451072 (bc n11814089408 (bc n44034333248 (bc n46171077312 (bc n46182346752 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n44034333289 : MinorBound 44034333289 INP_ALL 7 := prove_submatAS (show nodeOK 44034333289 1082425953 42951907336 mask9 0x820 0x820 7 [(10918505,7),(44023585385,7)] = true by decide +kernel) (bc n10918505 (bc n44023585385 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n37590284515 : MinorBound 37590284515 INP_ALL 6 := prove_submatAS (show nodeOK 37590284515 3229876321 34360408194 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n46182173419 : MinorBound 46182173419 INP_ALL 6 := prove_submatAS (show nodeOK 46182173419 3229876833 42952296586 mask12 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut11814089419a4095v7 : MinorBound 11814089419 INP_ALL 6 := prove_submatAS (show nodeOK 11814089419 3221520961 8592568458 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma cut45108341418a4095v7 : MinorBound 45108341418 INP_ALL 6 := prove_submatAS (show nodeOK 45108341418 2155905568 42952435850 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut46182349547a4095v10 : MinorBound 46182349547 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 46182349547 3229909601 42952439946 mask17 mask4 0x8a28a2861820 9 [(46171077355,9),(46182349504,9),(44034333289,8),(11451115,8),(37590284515,7),(46182173419,7),(11814089419,7),(45108341418,7)] = true by decide +kernel) (bc n46171077355 (bc n46182349504 (bc n44034333289 (bc n11451115 (bc n37590284515 (bc n46182173419 (bc cut11814089419a4095v7 (bc cut45108341418a4095v7 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n20401173715 : MinorBound 20401173715 INP_ALL 5 := prove_submatAS (show nodeOK 20401173715 3221226561 17179947154 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n37581109475 : MinorBound 37581109475 INP_ALL 5 := prove_submatAS (show nodeOK 37581109475 3221225569 34359883906 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n52613553265 : MinorBound 52613553265 INP_ALL 5 := prove_submatAS (show nodeOK 52613553265 1073742945 51539810320 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n54760836339 : MinorBound 54760836339 INP_ALL 5 := prove_submatAS (show nodeOK 54760836339 3221226593 51539609746 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n212211 : MinorBound 212211 INP_ALL 4 := prove_submatAS (show nodeOK 212211 1121 211090 mask1 0x0 0x0 4 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n54761045235 : MinorBound 54761045235 INP_ALL 7 := prove_submatAS (show nodeOK 54761045235 3221226593 51539818642 mask10 mask0 0x22861861 7 [(20401173715,6),(37581109475,6),(52613553265,6),(54760836339,6),(212211,5)] = true by decide +kernel) (bc n20401173715 (bc n37581109475 (bc n52613553265 (bc n54760836339 (bc n212211 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n54774202419 : MinorBound 54774202419 INP_ALL 6 := prove_submatAS (show nodeOK 54774202419 3234070561 51540131858 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n54774205632 : MinorBound 54774205632 INP_ALL 6 := prove_submatAS (show nodeOK 54774205632 3234071616 51540134016 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n54774205683 : MinorBound 54774205683 INP_ALL 7 := prove_submatAS (show nodeOK 54774205683 3234071649 51540134034 mask11 0x20820 0x20820 7 [(53700201650,7),(54774202419,7),(54774205632,7)] = true by decide +kernel) (bc n53700201650 (bc n54774202419 (bc n54774205632 ball_nil))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n20406153235 : MinorBound 20406153235 INP_ALL 5 := prove_submatAS (show nodeOK 20406153235 3225681921 17180471314 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n37590282275 : MinorBound 37590282275 INP_ALL 5 := prove_submatAS (show nodeOK 37590282275 3229876257 34360406018 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n53700403250 : MinorBound 53700403250 INP_ALL 5 := prove_submatAS (show nodeOK 53700403250 2160066592 51540336658 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n54774411315 : MinorBound 54774411315 INP_ALL 7 := prove_submatAS (show nodeOK 54774411315 3234070561 51540340754 mask11 mask0 0x21861860 7 [(54774202419,7),(20406153235,6),(37590282275,6),(53700403250,6),(53700198450,6)] = true by decide +kernel) (bc n54774202419 (bc n20406153235 (bc n37590282275 (bc n53700403250 (bc n53700198450 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n20406154432 : MinorBound 20406154432 INP_ALL 5 := prove_submatAS (show nodeOK 20406154432 3225683008 17180471424 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n37590284480 : MinorBound 37590284480 INP_ALL 5 := prove_submatAS (show nodeOK 37590284480 3229876288 34360408192 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n53700406400 : MinorBound 53700406400 INP_ALL 5 := prove_submatAS (show nodeOK 53700406400 2160067584 51540338816 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n53700201600 : MinorBound 53700201600 INP_ALL 5 := prove_submatAS (show nodeOK 53700201600 2160067584 51540134016 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n54774414528 : MinorBound 54774414528 INP_ALL 7 := prove_submatAS (show nodeOK 54774414528 3234071616 51540342912 mask11 mask0 0x21861860 7 [(54774205632,7),(20406154432,6),(37590284480,6),(53700406400,6),(53700201600,6)] = true by decide +kernel) (bc n54774205632 (bc n20406154432 (bc n37590284480 (bc n53700406400 (bc n53700201600 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n20406154451 : MinorBound 20406154451 INP_ALL 6 := prove_submatAS (show nodeOK 20406154451 3225683009 17180471442 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n52626398321 : MinorBound 52626398321 INP_ALL 6 := prove_submatAS (show nodeOK 52626398321 1086588001 51539810320 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n53700406450 : MinorBound 53700406450 INP_ALL 6 := prove_submatAS (show nodeOK 53700406450 2160067616 51540338834 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut54774414579a4095v10 : MinorBound 54774414579 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 54774414579 3234071649 51540342930 mask17 mask4 0x8a28a2861861 9 [(54761045235,8),(54774205683,8),(54774411315,8),(54774414528,8),(20406154451,7),(37590284515,7),(52626398321,7),(53700406450,7)] = true by decide +kernel) (bc n54761045235 (bc n54774205683 (bc n54774411315 (bc n54774414528 (bc n20406154451 (bc n37590284515 (bc n52626398321 (bc n53700406450 ball_nil))))))))
  apply verifyBlocks _ _ 15 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n61218229824 : MinorBound 61218229824 INP_ALL 5 := prove_submatAS (show nodeOK 61218229824 1086588480 60131641344 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n44034165353 : MinorBound 44034165353 INP_ALL 4 := prove_submatAS (show nodeOK 44034165353 1082393185 42951772168 mask2 0x0 0x0 4 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n61218229881 : MinorBound 61218229881 INP_ALL 7 := prove_submatAS (show nodeOK 61218229881 1086588513 60131641368 mask11 mask0 0x22861820 7 [(14945913,7),(60144225848,7),(61218229824,6),(14683704,6),(44034165353,5)] = true by decide +kernel) (bc n14945913 (bc n60144225848 (bc n61218229824 (bc n14683704 (bc n44034165353 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n44023582761 : MinorBound 44023582761 INP_ALL 5 := prove_submatAS (show nodeOK 44023582761 1073774625 42949808136 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n61218459705 : MinorBound 61218459705 INP_ALL 7 := prove_submatAS (show nodeOK 61218459705 1086619681 60131840024 mask11 0x820820 0x861861 7 [(6656025,6),(44023582761,6),(14909496,6),(26850201600,6)] = true by decide +kernel) (bc n6656025 (bc n44023582761 (bc n14909496 (bc n26850201600 ball_nil)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n61218463296 : MinorBound 61218463296 INP_ALL 7 := prove_submatAS (show nodeOK 61218463296 1086621248 60131842048 mask12 0x820 0x820 7 [(26850203200,7),(44034333248,7)] = true by decide +kernel) (bc n26850203200 (bc n44034333248 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n26850203225 : MinorBound 26850203225 INP_ALL 6 := prove_submatAS (show nodeOK 26850203225 1078232641 25771970584 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma cut61218463353a4095v10 : MinorBound 61218463353 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 61218463353 1086621281 60131842072 0xfffffffffffffffffffffffff mask4 0x8a1861861860 9 [(15179385,9),(44034333289,8),(60144455224,8),(61218229881,8),(61218459705,8),(61218463296,8),(14913080,8),(26850203225,7)] = true by decide +kernel) (bc n15179385 (bc n44034333289 (bc n60144455224 (bc n61218229881 (bc n61218459705 (bc n61218463296 (bc n14913080 (bc n26850203225 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cut62292471482a4095v10 : MinorBound 62292471482 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 62292471482 2160100896 60132370586 mask15 0x820 0x820 9 [(62292233914,9),(62292471424,9)] = true by decide +kernel) (bc n62292233914 (bc n62292471424 ball_nil))
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n63351013056 : MinorBound 63351013056 INP_ALL 7 := prove_submatAS (show nodeOK 63351013056 3221259840 60129753216 mask7 0x820 0x820 7 [(28991141568,7),(46171077312,7)] = true by decide +kernel) (bc n28991141568 (bc n46171077312 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n63350771451 : MinorBound 63350771451 INP_ALL 6 := prove_submatAS (show nodeOK 63350771451 3221227105 60129544346 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n63351009339 : MinorBound 63351009339 INP_ALL 6 := prove_submatAS (show nodeOK 63351009339 3221258273 60129751066 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n28991141595 : MinorBound 28991141595 INP_ALL 6 := prove_submatAS (show nodeOK 28991141595 3221259841 25769881754 mask11 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma cut63351013115a4095v10 : MinorBound 63351013115 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 63351013115 3221259873 60129753242 mask16 mask4 0x8a28a1861860 9 [(46171077355,9),(245499,8),(63351013056,8),(54761045235,8),(62277267130,8),(63350771451,7),(63351009339,7),(28991141595,7)] = true by decide +kernel) (bc n46171077355 (bc n245499 (bc n63351013056 (bc n54761045235 (bc n62277267130 (bc n63350771451 (bc n63351009339 (bc n28991141595 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n28998108864 : MinorBound 28998108864 INP_ALL 6 := prove_submatAS (show nodeOK 28998108864 3225683520 25772425344 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n63366237888 : MinorBound 63366237888 INP_ALL 7 := prove_submatAS (show nodeOK 63366237888 3234072128 60132165760 mask9 0x820 0x820 7 [(28998108864,7),(54774205632,7)] = true by decide +kernel) (bc n28998108864 (bc n54774205632 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n63366234171 : MinorBound 63366234171 INP_ALL 6 := prove_submatAS (show nodeOK 63366234171 3234070561 60132163610 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n28998108891 : MinorBound 28998108891 INP_ALL 6 := prove_submatAS (show nodeOK 28998108891 3225683521 25772425370 mask12 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma cut63366237947a4095v10 : MinorBound 63366237947 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 63366237947 3234072161 60132165786 0xfffffffffffffffffffffffff mask4 0x8a28a1861860 9 [(62292233914,9),(15470331,8),(63366237888,8),(54774205683,8),(61218229881,8),(63350771451,7),(63366234171,7),(28998108891,7)] = true by decide +kernel) (bc n62292233914 (bc n15470331 (bc n63366237888 (bc n54774205683 (bc n61218229881 (bc n63350771451 (bc n63366234171 (bc n28998108891 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cut63366479552a4095v10 : MinorBound 63366479552 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 63366479552 3234104896 60132374656 mask17 0x820 0x820 9 [(46182349504,9),(62292471424,9)] = true by decide +kernel) (bc n46182349504 (bc n62292471424 ball_nil))
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n688033833 : MinorBound 688033833 INP_ALL 5 := prove_submatAS (show nodeOK 688033833 16810017 671223816 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n11995754496 : MinorBound 11995754496 INP_ALL 5 := prove_submatAS (show nodeOK 11995754496 3238035456 8757719040 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n46892494891 : MinorBound 46892494891 INP_ALL 7 := prove_submatAS (show nodeOK 46892494891 3238035489 43654459402 mask10 0x20820 0x21860 7 [(46171074603,7),(688033833,6),(11995754496,6)] = true by decide +kernel) (bc n46171074603 (bc n688033833 (bc n11995754496 ball_nil))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n20719939603 : MinorBound 20719939603 INP_ALL 5 := prove_submatAS (show nodeOK 20719939603 3506438145 17213501458 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n38168309795 : MinorBound 38168309795 INP_ALL 5 := prove_submatAS (show nodeOK 38168309795 3238002721 34930307074 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n53435633713 : MinorBound 53435633713 INP_ALL 5 := prove_submatAS (show nodeOK 53435633713 1358954529 52076679184 mask2 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n55616471091 : MinorBound 55616471091 INP_ALL 5 := prove_submatAS (show nodeOK 55616471091 3506438177 52110032914 mask3 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n855846963 : MinorBound 855846963 INP_ALL 4 := prove_submatAS (show nodeOK 855846963 285212705 570634258 mask1 0x0 0x0 4 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n55616679987 : MinorBound 55616679987 INP_ALL 7 := prove_submatAS (show nodeOK 55616679987 3506438177 52110241810 mask10 mask0 0x22861861 7 [(20719939603,6),(38168309795,6),(53435633713,6),(55616471091,6),(855846963,5)] = true by decide +kernel) (bc n20719939603 (bc n38168309795 (bc n53435633713 (bc n55616471091 (bc n855846963 ball_nil))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n27263078400 : MinorBound 27263078400 INP_ALL 5 := prove_submatAS (show nodeOK 27263078400 1358987264 25904091136 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n62159818809 : MinorBound 62159818809 INP_ALL 7 := prove_submatAS (show nodeOK 62159818809 1358987297 60800831512 mask10 0x20820 0x21860 7 [(956534841,7),(27263078400,6),(44023582761,6)] = true by decide +kernel) (bc n956534841 (bc n27263078400 (bc n44023582761 ball_nil))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n990097467 : MinorBound 990097467 INP_ALL 6 := prove_submatAS (show nodeOK 990097467 285245473 704851994 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n64340865024 : MinorBound 64340865024 INP_ALL 6 := prove_submatAS (show nodeOK 64340865024 3506470912 60834394112 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n63250341946 : MinorBound 63250341946 INP_ALL 6 := prove_submatAS (show nodeOK 63250341946 2415951904 60834390042 mask5 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma cut64340865083a4095v10 : MinorBound 64340865083 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 64340865083 3506470945 60834394138 mask15 mask4 0x8a28a2861861 9 [(29444124699,8),(46892494891,8),(55616679987,8),(62159818809,8),(990097467,7),(63351009339,7),(64340865024,7),(63250341946,7)] = true by decide +kernel) (bc n29444124699 (bc n46892494891 (bc n55616679987 (bc n62159818809 (bc n990097467 (bc n63351009339 (bc n64340865024 (bc n63250341946 ball_nil))))))))
  apply verifyBlocks _ _ 15 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex755159085a4095v6 : MinorBound 755159085 INP_ALL 5 := by
  apply prove_submatAS (show nodeOK 755159085 16810017 738349068 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil
  apply verifyBlocks _ _ 1 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex1023660093a3823v9 : MinorBound 1023660093 (inpA 3823) 8 := by
  apply prove_submatAS (show nodeOK 1023660093 285245473 738414620 mask6 mask0 0x228a28a1 8 [(956534841,7),(419532825,6),(688033833,6),(486658077,6),(755159085,6)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n956534841) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n419532825) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n688033833) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n486658077) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) ex755159085a4095v6) ball_nil)))))
  apply verifyBlocks _ _ 1 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n16240701 : MinorBound 16240701 INP_ALL 6 := prove_submatAS (show nodeOK 16240701 12877857 3362844 mask7 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ex16244605a4095v10 : MinorBound 16244605 INP_ALL 9 := by
  apply prove_submatAS (show nodeOK 16244605 12879457 3365148 mask17 mask4 0x8a1861861860 9 [(15179385,9),(253821,8),(15994749,8),(7722845,8),(11983725,8),(15978300,8),(14913080,8),(16240701,7)] = true by decide +kernel) (bc n15179385 (bc n253821 (bc n15994749 (bc n7722845 (bc n11983725 (bc n15978300 (bc n14913080 (bc n16240701 ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n31625170944 : MinorBound 31625170944 INP_ALL 5 := prove_submatAS (show nodeOK 31625170944 1358987264 30266183680 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ex16357847040a4095v6 : MinorBound 16357847040 INP_ALL 5 := by
  apply prove_submatAS (show nodeOK 16357847040 3238035456 13119811584 mask1 0x0 0x0 5 [] = true by decide +kernel) ball_nil
  apply verifyBlocks _ _ 1 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex33806217216a3823v9 : MinorBound 33806217216 (inpA 3823) 8 := by
  apply prove_submatAS (show nodeOK 33806217216 3506470912 30299746304 mask6 mask0 0x228a28a1 8 [(29444124672,7),(11995754496,6),(27263078400,6),(31625170944,6),(16357847040,6)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n29444124672) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n11995754496) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n27263078400) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n31625170944) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) ex16357847040a4095v6) ball_nil)))))
  apply verifyBlocks _ _ 1 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex33806217216a4095v7 : MinorBound 33806217216 INP_ALL 6 := by
  apply prove_submatAS (show nodeOK 33806217216 3506470912 30299746304 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil
  apply verifyBlocks _ _ 1 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex33806217247a3823v10 : MinorBound 33806217247 (inpA 3823) 9 := by
  apply prove_submatAS (show nodeOK 33806217247 3506470913 30299746334 mask14 0x20820 0x228a1 9 [(29444124699,8),(29444124672,7),(33806217216,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n29444124699) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n29444124672) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) ex33806217216a4095v7) ball_nil)))
  apply expand_refute 33806217247 3506470913 30299746334 mask14 0x20820 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 12 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex50466061295a3838v11 : MinorBound 50466061295 (inpA 3838) 10 := by
  apply prove_submatAS (show nodeOK 50466061295 3221258849 47244802446 mask15 0x20 0x21 10 [(46171077355,9)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3838)) (by decide +kernel) n46171077355) ball_nil)
  apply expand_refute 50466061295 3221258849 47244802446 mask15 0x20 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 21 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex59978772535a3823v10 : MinorBound 59978772535 (inpA 3823) 9 := by
  apply prove_submatAS (show nodeOK 59978772535 3506438177 56472334358 mask14 0x20 0x21 9 [(55616679987,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n55616679987) ball_nil)
  apply expand_refute 59978772535 3506438177 56472334358 mask14 0x20 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 12 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex63250341946a3823v10 : MinorBound 63250341946 (inpA 3823) 9 := by
  apply prove_submatAS (show nodeOK 63250341946 2415951904 60834390042 mask5 0x0 0x0 9 [] = true by decide +kernel) ball_nil
  apply expand_refute 63250341946 2415951904 60834390042 mask5 0x0 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 151 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex65514495808a3835v11 : MinorBound 65514495808 (inpA 3835) 10 := by
  apply prove_submatAS (show nodeOK 65514495808 1086621248 64427874560 mask16 0x820 0x8a2 10 [(31146235712,8),(61218463296,8)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3835)) (by decide +kernel) n31146235712) (bc (weakenMinor (A := (inpA 3835)) (by decide +kernel) n61218463296) ball_nil))
  apply expand_refute 65514495808 1086621248 64427874560 mask16 0x820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 19 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex15978240a4095v7 : MinorBound 15978240 INP_ALL 6 := by
  apply prove_submatAS (show nodeOK 15978240 12617216 3361024 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil
  apply verifyBlocks _ _ 7 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n16244544 : MinorBound 16244544 INP_ALL 6 := prove_submatAS (show nodeOK 16244544 12879424 3365120 mask9 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n65514491904 : MinorBound 65514491904 INP_ALL 6 := prove_submatAS (show nodeOK 65514491904 1086619648 64427872256 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma ex65514495808a3839v10 : MinorBound 65514495808 (inpA 3839) 9 := by
  apply prove_submatAS (show nodeOK 65514495808 1086621248 64427874560 mask16 mask4 0x8a28a28a2861 9 [(31146235712,8),(61218463296,8),(11983680,7),(15978240,7),(44034333248,7),(60144455168,7),(16244544,7),(65514491904,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n31146235712) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n61218463296) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n11983680) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) ex15978240a4095v7) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n44034333248) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n60144455168) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n16244544) (bc (weakenMinor (A := (inpA 3839)) (by decide +kernel) n65514491904) ball_nil))))))))
  apply verifyBlocks _ _ 3 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n48330362925 : MinorBound 48330362925 INP_ALL 6 := prove_submatAS (show nodeOK 48330362925 1082425377 47247937548 mask10 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n65514491965 : MinorBound 65514491965 INP_ALL 8 := prove_submatAS (show nodeOK 65514491965 1086619681 64427872284 mask15 mask0 0x22861860 8 [(61218459705,8),(16240701,7),(65514491904,7),(48330362925,7),(6656025,6)] = true by decide +kernel) (bc n61218459705 (bc n16240701 (bc n65514491904 (bc n48330362925 (bc n6656025 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n65514495808 : MinorBound 65514495808 INP_ALL 8 := prove_submatAS (show nodeOK 65514495808 1086621248 64427874560 mask16 0x820 0x820 8 [(31146235712,8),(61218463296,8)] = true by decide +kernel) (bc n31146235712 (bc n61218463296 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n31146235741 : MinorBound 31146235741 INP_ALL 7 := prove_submatAS (show nodeOK 31146235741 1078232641 30068003100 mask16 0x20 0x1f 7 [(7722845,8)] = true by decide +kernel) (bc n7722845 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n48330365805 : MinorBound 48330365805 INP_ALL 7 := prove_submatAS (show nodeOK 48330365805 1082425953 47247939852 mask16 0x20 0x1f 7 [(44034333289,8)] = true by decide +kernel) (bc n44034333289 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n13634868 : MinorBound 13634868 INP_ALL 4 := prove_submatAS (show nodeOK 13634868 12583968 1050900 0xfffff 0x0 0x0 4 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n14114165 : MinorBound 14114165 INP_ALL 5 := prove_submatAS (show nodeOK 14114165 12846177 1267988 mask11 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n56908537205 : MinorBound 56908537205 INP_ALL 5 := prove_submatAS (show nodeOK 56908537205 1073742945 55834794260 mask8 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n56922213749 : MinorBound 56922213749 INP_ALL 5 := prove_submatAS (show nodeOK 56922213749 1086588001 55835625748 mask12 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n56922430837 : MinorBound 56922430837 INP_ALL 7 := prove_submatAS (show nodeOK 56922430837 1086588001 55835842836 mask16 mask0 0x218618a0 7 [(52626398321,7),(13634868,5),(14114165,6),(56908537205,6),(56922213749,6)] = true by decide +kernel) (bc n52626398321 (bc n13634868 (bc n14114165 (bc n56908537205 (bc n56922213749 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n64440487740 : MinorBound 64440487740 INP_ALL 7 := prove_submatAS (show nodeOK 64440487740 12617248 64427870492 mask14 0x20 0x1f 7 [(14913080,8)] = true by decide +kernel) (bc n14913080 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n65498505085 : MinorBound 65498505085 INP_ALL 7 := prove_submatAS (show nodeOK 65498505085 1073776225 64424728860 mask15 0x20 0x1f 7 [(253821,8)] = true by decide +kernel) (bc n253821 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma ex65514246013a4095v8 : MinorBound 65514246013 INP_ALL 7 := by
  apply prove_submatAS (show nodeOK 65514246013 1086588513 64427657500 mask17 0x20 0x1f 7 [(15994749,8)] = true by decide +kernel) (bc n15994749 ball_nil)
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex65514495869a4095v11 : MinorBound 65514495869 INP_ALL 10 := by
  apply prove_submatAS (show nodeOK 65514495869 1086621281 64427874588 mask19 0x820820820820820820820820820820 0x8a28a28a28a28a28a28a28a1861820 10 [(61218463353,10),(16244605,10),(65514491965,9),(65514495808,9),(15179385,9),(31146235741,8),(48330365805,8),(56922430837,8),(64440487740,8),(65498505085,8),(65514246013,8),(14913080,8),(253821,8),(15994749,8),(44034333289,8),(60144455224,8),(7722845,8),(11983725,8),(15978300,8),(31146235712,8)] = true by decide +kernel) (bc cut61218463353a4095v10 (bc ex16244605a4095v10 (bc n65514491965 (bc n65514495808 (bc n15179385 (bc n31146235741 (bc n48330365805 (bc n56922430837 (bc n64440487740 (bc n65498505085 (bc ex65514246013a4095v8 (bc n14913080 (bc n253821 (bc n15994749 (bc n44034333289 (bc n60144455224 (bc n7722845 (bc n11983725 (bc n15978300 (bc n31146235712 ball_nil))))))))))))))))))))
  apply expand_refute 65514495869 1086621281 64427874588 mask19 0x820820820820820820820820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 11 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n1023660093 : MinorBound 1023660093 INP_ALL 6 := prove_submatAS (show nodeOK 1023660093 285245473 738414620 mask6 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ex66521911357a3823v10 : MinorBound 66521911357 (inpA 3823) 9 := by
  apply prove_submatAS (show nodeOK 66521911357 1358987297 65162924060 mask14 0x20820 0x228a1 9 [(62159818809,8),(956534841,7),(1023660093,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n62159818809) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n956534841) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n1023660093) ball_nil)))
  apply expand_refute 66521911357 1358987297 65162924060 mask14 0x20820 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 12 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex67612434494a3823v10 : MinorBound 67612434494 (inpA 3823) 9 := by
  apply prove_submatAS (show nodeOK 67612434494 2415951904 65196482590 mask12 0x20 0x22 9 [(63250341946,7)] = true by decide +kernel) (bc (weakenMinor (A := (inpA 3823)) (by decide +kernel) n63250341946) ball_nil)
  apply expand_refute 67612434494 2415951904 65196482590 mask12 0x20 6 _ (by decide +kernel)
  apply verifyBlocks _ _ 13 4 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n50466061295 : MinorBound 50466061295 INP_ALL 8 := prove_submatAS (show nodeOK 50466061295 3221258849 47244802446 mask15 0x20 0x1f 8 [(46171077355,9)] = true by decide +kernel) (bc n46171077355 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n59056029175 : MinorBound 59056029175 INP_ALL 7 := prove_submatAS (show nodeOK 59056029175 3221226593 55834802582 mask14 0x20 0x1f 7 [(54761045235,8)] = true by decide +kernel) (bc n54761045235 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n66572251070 : MinorBound 66572251070 INP_ALL 7 := prove_submatAS (show nodeOK 66572251070 2147517984 64424733086 0x7ffffffffffffffffff 0x20 0x1f 7 [(62277267130,8)] = true by decide +kernel) (bc n62277267130 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ex33286125535a4095v8 : MinorBound 33286125535 INP_ALL 7 := by
  apply prove_submatAS (show nodeOK 33286125535 3221259841 30064865694 mask15 0x20 0x1f 7 [(33286125504,8)] = true by decide +kernel) (bc n33286125504 ball_nil)
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ex67645997055a4095v11 : MinorBound 67645997055 INP_ALL 10 := by
  apply prove_submatAS (show nodeOK 67645997055 3221259873 64424737182 0xffffffffffffffffffffffffffffffff 0x20820820820820820820 0x228a28a28a28a28a1860 10 [(63351013115,10),(50466061295,9),(46171077355,9),(253821,8),(33286125504,8),(59056029175,8),(66572251070,8),(245499,8),(63351013056,8),(54761045235,8),(62277267130,8),(65498505085,8),(33286125535,8)] = true by decide +kernel) (bc cut63351013115a4095v10 (bc n50466061295 (bc n46171077355 (bc n253821 (bc n33286125504 (bc n59056029175 (bc n66572251070 (bc n245499 (bc n63351013056 (bc n54761045235 (bc n62277267130 (bc n65498505085 (bc ex33286125535a4095v8 ball_nil)))))))))))))
  apply expand_refute 67645997055 3221259873 64424737182 0xffffffffffffffffffffffffffffffff 0x20820820820820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 81 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n33294251968 : MinorBound 33294251968 INP_ALL 8 := prove_submatAS (show nodeOK 33294251968 3225716288 30068535680 mask16 0x820 0x820 8 [(28998219456,8),(31146235712,8)] = true by decide +kernel) (bc n28998219456 (bc n31146235712 ball_nil)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n50478382016 : MinorBound 50478382016 INP_ALL 8 := prove_submatAS (show nodeOK 50478382016 3229909568 47248472448 mask15 0x20 0x1f 8 [(46182349504,9)] = true by decide +kernel) (bc n46182349504 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n66588503936 : MinorBound 66588503936 INP_ALL 8 := prove_submatAS (show nodeOK 66588503936 2160100864 64428403072 mask14 0x20 0x1f 8 [(62292471424,9)] = true by decide +kernel) (bc n62292471424 ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n59070447040 : MinorBound 59070447040 INP_ALL 7 := prove_submatAS (show nodeOK 59070447040 3234071616 55836375424 mask15 0x20 0x1f 7 [(54774414528,8)] = true by decide +kernel) (bc n54774414528 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex67662512064a4095v11 : MinorBound 67662512064 INP_ALL 10 := by
  apply prove_submatAS (show nodeOK 67662512064 3234104896 64428407168 0x7fffffffffffffffffffffffffffffffff 0x20820820820820820820820 0x228a28a28a28a1861861860 10 [(63366479552,10),(33294251968,9),(50478382016,9),(65514495808,9),(66588503936,9),(46182349504,9),(62292471424,9),(59070447040,8),(33286125504,8),(63351013056,8),(63366237888,8),(28998219456,8),(31146235712,8),(54774414528,8),(61218463296,8)] = true by decide +kernel) (bc cut63366479552a4095v10 (bc n33294251968 (bc n50478382016 (bc n65514495808 (bc n66588503936 (bc n46182349504 (bc n62292471424 (bc n59070447040 (bc n33286125504 (bc n63351013056 (bc n63366237888 (bc n28998219456 (bc n31146235712 (bc n54774414528 (bc n61218463296 ball_nil)))))))))))))))
  apply expand_refute 67662512064 3234104896 64428407168 0x7fffffffffffffffffffffffffffffffff 0x20820820820820820820820 7 _ (by decide +kernel)
  apply verifyBlocks _ _ 66 2 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma n28353496704 : MinorBound 28353496704 INP_ALL 5 := prove_submatAS (show nodeOK 28353496704 2415920640 25937576064 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n28353603200 : MinorBound 28353603200 INP_ALL 6 := prove_submatAS (show nodeOK 28353603200 2415953408 25937649792 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n29444015808 : MinorBound 29444015808 INP_ALL 6 := prove_submatAS (show nodeOK 29444015808 3506439744 25937576064 mask2 0x0 0x0 6 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxHeartbeats 0 in
lemma n44034330624 : MinorBound 44034330624 INP_ALL 5 := prove_submatAS (show nodeOK 44034330624 1082425344 42951905280 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
lemma n939527736 : MinorBound 939527736 INP_ALL 5 := prove_submatAS (show nodeOK 939527736 268437024 671090712 0xfffff 0x0 0x0 5 [] = true by decide +kernel) ball_nil (by decide +kernel)
end Cert
namespace Cert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem presentZeroColumn (hU : MinorBound 63366479611 INP_ALL 11) (hV : MinorBound 64340868859 INP_ALL 11) : RootFree 68719476735 INP_ALL 13 [4363141380] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x820 0x861 13 [(63366479611,12),(64340868859,12)] = true by decide +kernel) (bc hU (bc hV ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem absentRow0 (h : MinorBound 1023663997 (inpA 3838) 10) : RootFree 68719476735 (inpA 3838) 13 [] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x20 0x22 13 [(1023663997,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem absentRow1 (h : MinorBound 16244605 (inpA 3837) 10) : RootFree 68719476735 (inpA 3837) 13 [63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x20 0x22 13 [(16244605,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem absentRow2 (h : MinorBound 1039650877 (inpA 3835) 10) : RootFree 68719476735 (inpA 3835) 13 [4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x20 0x22 13 [(1039650877,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem absentRow3 (h : MinorBound 16244605 (inpA 3831) 10) : RootFree 68719476735 (inpA 3831) 13 [258048,4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x20 0x22 13 [(16244605,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem absentRow5 (h : MinorBound 33294251968 (inpA 3807) 10) : RootFree 68719476735 (inpA 3807) 13 [16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 0x20 0x22 13 [(33294251968,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem targetViaSeven (hU : MinorBound 63366479611 INP_ALL 11) (hV : MinorBound 64340868859 INP_ALL 11) (h0 : MinorBound 1023663997 (inpA 3838) 10) (h1 : MinorBound 16244605 (inpA 3837) 10) (h2 : MinorBound 1039650877 (inpA 3835) 10) (h3 : MinorBound 16244605 (inpA 3831) 10) (h5 : MinorBound 33294251968 (inpA 3807) 10) (hard : RootFree 68719476735 (inpA 3839) 13 [67645734912,16515072,258048,4032,63]) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply rootFree_split 4363141380 (A' := inpA 3839) (by decide +kernel)
  ·
    apply rootFree_split 63 (A' := inpA 3838) (by decide +kernel) (absentRow0 h0)
    apply rootFree_split 4032 (A' := inpA 3837) (by decide +kernel) (absentRow1 h1)
    apply rootFree_split 258048 (A' := inpA 3835) (by decide +kernel) (absentRow2 h2)
    apply rootFree_split 16515072 (A' := inpA 3831) (by decide +kernel) (absentRow3 h3)
    apply rootFree_split 67645734912 (A' := inpA 3807) (by decide +kernel) (absentRow5 h5)
    exact hard
  · exact presentZeroColumn hU hV
end Cert
namespace Cert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem omittedLast (h : MinorBound 68702961663 (inpA 3823) 12) : RootFree 68719476735 (inpA 3823) 13 [67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 32 32 13 [(68702961663,13)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem presentLast (h : MinorBound 67662512127 (inpA 3839) 12) : RootFree 68719476735 (inpA 3839) 13 [1056964608,67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 32 32 13 [(67662512127,13)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem lastTwo (hM : MinorBound 68702961663 (inpA 3823) 12) (hP : MinorBound 67662512127 (inpA 3839) 12) : RootFree 68719476735 (inpA 3839) 13 [67645734912,16515072,258048,4032,63] := rootFree_split 1056964608 (A' := inpA 3823) (by decide +kernel) (omittedLast hM) (presentLast hP)
end Cert
namespace Cert
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem subRow0 (h : MinorBound 50466061295 (inpA 3838) 10) : RootFree 67662512127 (inpA 3838) 12 [] := prove_rootFreeS (show nodeOK 67662512127 3234104929 64428407198 mask25 32 33 12 [(50466061295,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem subRow1 (h : MinorBound 16244605 (inpA 3837) 10) : RootFree 67662512127 (inpA 3837) 12 [63] := prove_rootFreeS (show nodeOK 67662512127 3234104929 64428407198 mask25 32 33 12 [(16244605,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subRow2 (h : MinorBound 65514495808 (inpA 3835) 10) : RootFree 67662512127 (inpA 3835) 12 [4032,63] := prove_rootFreeS (show nodeOK 67662512127 3234104929 64428407198 mask25 32 33 12 [(65514495808,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem subRow3 (h : MinorBound 16244605 (inpA 3831) 10) : RootFree 67662512127 (inpA 3831) 12 [258048,4032,63] := prove_rootFreeS (show nodeOK 67662512127 3234104929 64428407198 mask25 32 33 12 [(16244605,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subRow5 (h : MinorBound 33294251968 (inpA 3807) 10) : RootFree 67662512127 (inpA 3807) 12 [16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 67662512127 3234104929 64428407198 mask25 32 33 12 [(33294251968,11)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sparseParent (h0 : MinorBound 50466061295 (inpA 3838) 10) (h1 : MinorBound 16244605 (inpA 3837) 10) (h2 : MinorBound 65514495808 (inpA 3835) 10) (h3 : MinorBound 16244605 (inpA 3831) 10) (h5 : MinorBound 33294251968 (inpA 3807) 10) (rest : RootFree 67662512127 (inpA 3839) 12 [67645734912,16515072,258048,4032,63]) : MinorBound 67662512127 (inpA 3839) 12 := by
  apply subRefuteFrom_of_rootFree
  apply rootFree_split 63 (A' := inpA 3838) (by decide +kernel) (subRow0 h0)
  apply rootFree_split 4032 (A' := inpA 3837) (by decide +kernel) (subRow1 h1)
  apply rootFree_split 258048 (A' := inpA 3835) (by decide +kernel) (subRow2 h2)
  apply rootFree_split 16515072 (A' := inpA 3831) (by decide +kernel) (subRow3 h3)
  apply rootFree_split 67645734912 (A' := inpA 3807) (by decide +kernel) (subRow5 h5)
  exact rest
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem omittedLastSmall (h : MinorBound 68702957631 (inpA 3823) 11) : RootFree 68719476735 (inpA 3823) 13 [67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 68719476735 3519317601 65200159134 mask26 32 33 13 [(68702957631,12)] = true by decide +kernel) (bc h ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem lastSmallPair (hM : MinorBound 68702957631 (inpA 3823) 11) (hP : MinorBound 67662512127 (inpA 3839) 12) : RootFree 68719476735 (inpA 3839) 13 [67645734912,16515072,258048,4032,63] := rootFree_split 1056964608 (A' := inpA 3823) (by decide +kernel) (omittedLastSmall hM) (presentLast hP)
end Cert
namespace Cert
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem liftAvail {M k : Nat} {a b : List Nat} (hs : avMA M a ⊆ avMA M b) (h : MinorBound M b k) : MinorBound M a k := fun z => h (build_subset z hs)
set_option maxHeartbeats 0 in
lemma tree63366479611n3 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 63366479611 (inpA 3758) 11 [] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n5 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 63366479611 (inpA 3694) 11 [1090785345] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n7 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 63366479611 (inpA 3310) 11 [2181570690,1090785345] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n9 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2798) 11 [8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n11 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 63366479611 (inpA 1774) 11 [17452565520,8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n12 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 63366479611 (inpA 3822) 11 [34905131040,17452565520,8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n15 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 63366479611 (inpA 3757) 11 [63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n17 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 63366479611 (inpA 3693) 11 [1090785345,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n19 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 63366479611 (inpA 3309) 11 [2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n21 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2797) 11 [8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n23 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 63366479611 (inpA 1773) 11 [17452565520,8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n24 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 63366479611 (inpA 3821) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n27 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 63366479611 (inpA 3755) 11 [4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n29 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 63366479611 (inpA 3691) 11 [1090785345,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n31 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 63366479611 (inpA 3307) 11 [2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n33 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2795) 11 [8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n35 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 63366479611 (inpA 1771) 11 [17452565520,8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n36 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 63366479611 (inpA 3819) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n39 (input : MinorBound 46182349504 (inpA 3815) 9) : RootFree 63366479611 (inpA 3751) 11 [258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46182349504,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n41 (input : MinorBound 46182349504 (inpA 3815) 9) : RootFree 63366479611 (inpA 3687) 11 [1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46182349504,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n43 (input : MinorBound 46182349504 (inpA 3815) 9) : RootFree 63366479611 (inpA 3303) 11 [2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46182349504,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n45 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2791) 11 [8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n47 (input : MinorBound 46182349504 (inpA 3815) 9) : RootFree 63366479611 (inpA 1767) 11 [17452565520,8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46182349504,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n48 (input : MinorBound 46182349504 (inpA 3815) 9) : RootFree 63366479611 (inpA 3815) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46182349504,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n51 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 63366479611 (inpA 3727) 11 [16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n53 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 63366479611 (inpA 3663) 11 [1090785345,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n55 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 63366479611 (inpA 3279) 11 [2181570690,1090785345,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n57 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2767) 11 [8726282760,2181570690,1090785345,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n59 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 63366479611 (inpA 1743) 11 [17452565520,8726282760,2181570690,1090785345,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n60 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 63366479611 (inpA 3791) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n62 (input : MinorBound 46171077355 (inpA 3759) 9) : RootFree 63366479611 (inpA 3759) 11 [67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n64 (input : MinorBound 62277267130 (inpA 3703) 9) : RootFree 63366479611 (inpA 3695) 11 [1090785345,67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(62277267130,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n66 (input : MinorBound 46171077355 (inpA 3311) 9) : RootFree 63366479611 (inpA 3311) 11 [2181570690,1090785345,67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree63366479611n68 (input : MinorBound 62292471482 (inpA 2799) 10) : RootFree 63366479611 (inpA 2799) 11 [8726282760,2181570690,1090785345,67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 32 11 [(62292471482,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree63366479611n70 (input : MinorBound 62277267130 (inpA 1775) 9) : RootFree 63366479611 (inpA 1775) 11 [17452565520,8726282760,2181570690,1090785345,67645734912,16515072,258048,4032,63] := prove_rootFreeS (show nodeOK 63366479611 3234104929 60132374682 mask20 32 33 11 [(62277267130,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem treeFull63366479611 (a2 : MinorBound 46171077355 (inpA 3822) 9) (a7 : MinorBound 62292471482 (inpA 2799) 10) (a3 : MinorBound 46171077355 (inpA 3821) 9) (a0 : MinorBound 46171077355 (inpA 3819) 9) (a4 : MinorBound 46182349504 (inpA 3815) 9) (a1 : MinorBound 46171077355 (inpA 3791) 9) (a9 : MinorBound 46171077355 (inpA 3759) 9) (a11 : MinorBound 62277267130 (inpA 3703) 9) (a8 : MinorBound 46171077355 (inpA 3311) 9) (a10 : MinorBound 62277267130 (inpA 1775) 9) (res63366479611a3823 : RootFree 63366479611 (inpA 3823) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,16515072,258048,4032,63]) : MinorBound 63366479611 INP_ALL 11 := by
  apply liftAvail (b := inpA 3823) (by decide +kernel)
  apply subRefuteFrom_of_rootFree
  exact (rootFree_split 63 (A' := inpA 3822) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3758) (by decide +kernel) (tree63366479611n3 a2) (rootFree_split 2181570690 (A' := inpA 3694) (by decide +kernel) (tree63366479611n5 a2) (rootFree_split 8726282760 (A' := inpA 3310) (by decide +kernel) (tree63366479611n7 a2) (rootFree_split 17452565520 (A' := inpA 2798) (by decide +kernel) (tree63366479611n9 a7) (rootFree_split 34905131040 (A' := inpA 1774) (by decide +kernel) (tree63366479611n11 a2) (tree63366479611n12 a2)))))) (rootFree_split 4032 (A' := inpA 3821) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3757) (by decide +kernel) (tree63366479611n15 a3) (rootFree_split 2181570690 (A' := inpA 3693) (by decide +kernel) (tree63366479611n17 a3) (rootFree_split 8726282760 (A' := inpA 3309) (by decide +kernel) (tree63366479611n19 a3) (rootFree_split 17452565520 (A' := inpA 2797) (by decide +kernel) (tree63366479611n21 a7) (rootFree_split 34905131040 (A' := inpA 1773) (by decide +kernel) (tree63366479611n23 a3) (tree63366479611n24 a3)))))) (rootFree_split 258048 (A' := inpA 3819) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3755) (by decide +kernel) (tree63366479611n27 a0) (rootFree_split 2181570690 (A' := inpA 3691) (by decide +kernel) (tree63366479611n29 a0) (rootFree_split 8726282760 (A' := inpA 3307) (by decide +kernel) (tree63366479611n31 a0) (rootFree_split 17452565520 (A' := inpA 2795) (by decide +kernel) (tree63366479611n33 a7) (rootFree_split 34905131040 (A' := inpA 1771) (by decide +kernel) (tree63366479611n35 a0) (tree63366479611n36 a0)))))) (rootFree_split 16515072 (A' := inpA 3815) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3751) (by decide +kernel) (tree63366479611n39 a4) (rootFree_split 2181570690 (A' := inpA 3687) (by decide +kernel) (tree63366479611n41 a4) (rootFree_split 8726282760 (A' := inpA 3303) (by decide +kernel) (tree63366479611n43 a4) (rootFree_split 17452565520 (A' := inpA 2791) (by decide +kernel) (tree63366479611n45 a7) (rootFree_split 34905131040 (A' := inpA 1767) (by decide +kernel) (tree63366479611n47 a4) (tree63366479611n48 a4)))))) (rootFree_split 67645734912 (A' := inpA 3791) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3727) (by decide +kernel) (tree63366479611n51 a1) (rootFree_split 2181570690 (A' := inpA 3663) (by decide +kernel) (tree63366479611n53 a1) (rootFree_split 8726282760 (A' := inpA 3279) (by decide +kernel) (tree63366479611n55 a1) (rootFree_split 17452565520 (A' := inpA 2767) (by decide +kernel) (tree63366479611n57 a7) (rootFree_split 34905131040 (A' := inpA 1743) (by decide +kernel) (tree63366479611n59 a1) (tree63366479611n60 a1)))))) (rootFree_split 1090785345 (A' := inpA 3759) (by decide +kernel) (tree63366479611n62 a9) (rootFree_split 2181570690 (A' := inpA 3695) (by decide +kernel) (tree63366479611n64 a11) (rootFree_split 8726282760 (A' := inpA 3311) (by decide +kernel) (tree63366479611n66 a8) (rootFree_split 17452565520 (A' := inpA 2799) (by decide +kernel) (tree63366479611n68 a7) (rootFree_split 34905131040 (A' := inpA 1775) (by decide +kernel) (tree63366479611n70 a10) res63366479611a3823))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma tree64340868859n3 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 64340868859 (inpA 3766) 11 [] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n5 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 64340868859 (inpA 3702) 11 [1090785345] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n7 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 64340868859 (inpA 3318) 11 [2181570690,1090785345] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n9 (input : MinorBound 63250341946 (inpA 2807) 9) : RootFree 64340868859 (inpA 2806) 11 [8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n11 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 64340868859 (inpA 1782) 11 [17452565520,8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n12 (input : MinorBound 46171077355 (inpA 3822) 9) : RootFree 64340868859 (inpA 3830) 11 [34905131040,17452565520,8726282760,2181570690,1090785345] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n15 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 64340868859 (inpA 3765) 11 [63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n17 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 64340868859 (inpA 3701) 11 [1090785345,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n19 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 64340868859 (inpA 3317) 11 [2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n21 (input : MinorBound 29444126427 (inpA 2805) 10) : RootFree 64340868859 (inpA 2805) 11 [8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 32 11 [(29444126427,11)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n23 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 64340868859 (inpA 1781) 11 [17452565520,8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n24 (input : MinorBound 46171077355 (inpA 3821) 9) : RootFree 64340868859 (inpA 3829) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n27 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 64340868859 (inpA 3763) 11 [4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n29 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 64340868859 (inpA 3699) 11 [1090785345,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n31 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 64340868859 (inpA 3315) 11 [2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n33 (input : MinorBound 63250341946 (inpA 2807) 9) : RootFree 64340868859 (inpA 2803) 11 [8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n35 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 64340868859 (inpA 1779) 11 [17452565520,8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n36 (input : MinorBound 46171077355 (inpA 3819) 9) : RootFree 64340868859 (inpA 3827) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n39 (input : MinorBound 55616679987 (inpA 3751) 9) : RootFree 64340868859 (inpA 3751) 11 [258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(55616679987,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n41 (input : MinorBound 63250341946 (inpA 3815) 9) : RootFree 64340868859 (inpA 3687) 11 [1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n43 (input : MinorBound 63250341946 (inpA 3815) 9) : RootFree 64340868859 (inpA 3303) 11 [2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n45 (input : MinorBound 63250341946 (inpA 2807) 9) : RootFree 64340868859 (inpA 2791) 11 [8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n47 (input : MinorBound 63250341946 (inpA 3815) 9) : RootFree 64340868859 (inpA 1767) 11 [17452565520,8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n48 (input : MinorBound 63250341946 (inpA 3815) 9) : RootFree 64340868859 (inpA 3815) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n51 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 64340868859 (inpA 3735) 11 [1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n53 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 64340868859 (inpA 3671) 11 [1090785345,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n55 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 64340868859 (inpA 3287) 11 [2181570690,1090785345,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n57 (input : MinorBound 63250341946 (inpA 2807) 9) : RootFree 64340868859 (inpA 2775) 11 [8726282760,2181570690,1090785345,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n59 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 64340868859 (inpA 1751) 11 [17452565520,8726282760,2181570690,1090785345,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n60 (input : MinorBound 46171077355 (inpA 3791) 9) : RootFree 64340868859 (inpA 3799) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n62 (input : MinorBound 46171077355 (inpA 3759) 9) : RootFree 64340868859 (inpA 3767) 11 [67645734912,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n64 (input : MinorBound 62277267130 (inpA 3703) 9) : RootFree 64340868859 (inpA 3703) 11 [1090785345,67645734912,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(62277267130,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n66 (input : MinorBound 46171077355 (inpA 3311) 9) : RootFree 64340868859 (inpA 3319) 11 [2181570690,1090785345,67645734912,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(46171077355,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma tree64340868859n68 (input : MinorBound 63250341946 (inpA 2807) 9) : RootFree 64340868859 (inpA 2807) 11 [8726282760,2181570690,1090785345,67645734912,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(63250341946,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma tree64340868859n70 (input : MinorBound 62277267130 (inpA 1775) 9) : RootFree 64340868859 (inpA 1783) 11 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,258048,4032,63] := prove_rootFreeS (show nodeOK 64340868859 3506472545 60834396314 mask19 32 33 11 [(62277267130,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) input) ball_nil) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem treeFull64340868859 (a2 : MinorBound 46171077355 (inpA 3822) 9) (a5 : MinorBound 63250341946 (inpA 2807) 9) (a3 : MinorBound 46171077355 (inpA 3821) 9) (a13 : MinorBound 29444126427 (inpA 2805) 10) (a0 : MinorBound 46171077355 (inpA 3819) 9) (a12 : MinorBound 55616679987 (inpA 3751) 9) (a6 : MinorBound 63250341946 (inpA 3815) 9) (a1 : MinorBound 46171077355 (inpA 3791) 9) (a9 : MinorBound 46171077355 (inpA 3759) 9) (a11 : MinorBound 62277267130 (inpA 3703) 9) (a8 : MinorBound 46171077355 (inpA 3311) 9) (a10 : MinorBound 62277267130 (inpA 1775) 9) (res64340868859a3831 : RootFree 64340868859 (inpA 3831) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,258048,4032,63]) : MinorBound 64340868859 INP_ALL 11 := by
  apply liftAvail (b := inpA 3831) (by decide +kernel)
  apply subRefuteFrom_of_rootFree
  exact (rootFree_split 63 (A' := inpA 3830) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3766) (by decide +kernel) (tree64340868859n3 a2) (rootFree_split 2181570690 (A' := inpA 3702) (by decide +kernel) (tree64340868859n5 a2) (rootFree_split 8726282760 (A' := inpA 3318) (by decide +kernel) (tree64340868859n7 a2) (rootFree_split 17452565520 (A' := inpA 2806) (by decide +kernel) (tree64340868859n9 a5) (rootFree_split 34905131040 (A' := inpA 1782) (by decide +kernel) (tree64340868859n11 a2) (tree64340868859n12 a2)))))) (rootFree_split 4032 (A' := inpA 3829) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3765) (by decide +kernel) (tree64340868859n15 a3) (rootFree_split 2181570690 (A' := inpA 3701) (by decide +kernel) (tree64340868859n17 a3) (rootFree_split 8726282760 (A' := inpA 3317) (by decide +kernel) (tree64340868859n19 a3) (rootFree_split 17452565520 (A' := inpA 2805) (by decide +kernel) (tree64340868859n21 a13) (rootFree_split 34905131040 (A' := inpA 1781) (by decide +kernel) (tree64340868859n23 a3) (tree64340868859n24 a3)))))) (rootFree_split 258048 (A' := inpA 3827) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3763) (by decide +kernel) (tree64340868859n27 a0) (rootFree_split 2181570690 (A' := inpA 3699) (by decide +kernel) (tree64340868859n29 a0) (rootFree_split 8726282760 (A' := inpA 3315) (by decide +kernel) (tree64340868859n31 a0) (rootFree_split 17452565520 (A' := inpA 2803) (by decide +kernel) (tree64340868859n33 a5) (rootFree_split 34905131040 (A' := inpA 1779) (by decide +kernel) (tree64340868859n35 a0) (tree64340868859n36 a0)))))) (rootFree_split 1056964608 (A' := inpA 3815) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3751) (by decide +kernel) (tree64340868859n39 a12) (rootFree_split 2181570690 (A' := inpA 3687) (by decide +kernel) (tree64340868859n41 a6) (rootFree_split 8726282760 (A' := inpA 3303) (by decide +kernel) (tree64340868859n43 a6) (rootFree_split 17452565520 (A' := inpA 2791) (by decide +kernel) (tree64340868859n45 a5) (rootFree_split 34905131040 (A' := inpA 1767) (by decide +kernel) (tree64340868859n47 a6) (tree64340868859n48 a6)))))) (rootFree_split 67645734912 (A' := inpA 3799) (by decide +kernel) (rootFree_split 1090785345 (A' := inpA 3735) (by decide +kernel) (tree64340868859n51 a1) (rootFree_split 2181570690 (A' := inpA 3671) (by decide +kernel) (tree64340868859n53 a1) (rootFree_split 8726282760 (A' := inpA 3287) (by decide +kernel) (tree64340868859n55 a1) (rootFree_split 17452565520 (A' := inpA 2775) (by decide +kernel) (tree64340868859n57 a5) (rootFree_split 34905131040 (A' := inpA 1751) (by decide +kernel) (tree64340868859n59 a1) (tree64340868859n60 a1)))))) (rootFree_split 1090785345 (A' := inpA 3767) (by decide +kernel) (tree64340868859n62 a9) (rootFree_split 2181570690 (A' := inpA 3703) (by decide +kernel) (tree64340868859n64 a11) (rootFree_split 8726282760 (A' := inpA 3319) (by decide +kernel) (tree64340868859n66 a8) (rootFree_split 17452565520 (A' := inpA 2807) (by decide +kernel) (tree64340868859n68 a5) (rootFree_split 34905131040 (A' := inpA 1783) (by decide +kernel) (tree64340868859n70 a10) res64340868859a3831))))))))))
end Cert
namespace Cert

inductive RTree
  | leaf (w : Nat)
  | gate (isOr : Bool) (left right : RTree)

def RTree.value : RTree → Nat
  | .leaf w => w
  | .gate o x y => if o then x.value ||| y.value else x.value &&& y.value

def RTree.vars : RTree → Finset Nat
  | .leaf w => {w}
  | .gate _ x y => x.vars ∪ y.vars

def RTree.linear : RTree → Prop
  | .leaf _ => True
  | .gate _ x y => x.linear ∧ y.linear ∧ Disjoint x.vars y.vars

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tightTreeFrom {M goal : Nat} {orig : Finset Nat} : ∀ {zs : List Nat} {s : Finset Nat},
    liveTrace (bopM M) (uopM M) goal zs s → s.card = zs.length + 1 →
    ∀ (f : Nat → RTree), (∀ w ∈ s, (f w).value = w ∧ (f w).linear ∧ (f w).vars ⊆ orig) →
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a).vars (f b).vars) →
    ∃ e : RTree, e.value = goal ∧ e.linear ∧ e.vars ⊆ orig := by
  intro zs; induction zs with
  | nil =>
    intro s ht _ f hf _; change s = {goal} at ht; subst s
    exact ⟨f goal, hf goal (by simp)⟩
  | cons z zs ih =>
    intro s ht hc f hf hd
    rcases ht with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    simp only [List.length_cons] at hc
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,_⟩
    · have hp : ({a,b} : Finset Nat).card = 2 := by simp [hab]
      have hnext : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; omega
      have hdis : Disjoint ({a,b} : Finset Nat) rest := by
        apply Finset.card_union_eq_card_add_card.mp; omega
      have ha : a ∈ ({a,b} : Finset Nat) ∪ rest := by simp
      have hb : b ∈ ({a,b} : Finset Nat) ∪ rest := by simp
      have hfa := hf a ha; have hfb := hf b hb
      obtain ⟨o, ho⟩ : ∃ o : Bool, (RTree.gate o (f a) (f b)).value = z := by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with h | h
        · exact ⟨false, by simp [RTree.value, hfa.1, hfb.1, h]⟩
        · have hh := Finset.mem_singleton.mp h
          exact ⟨true, by simp [RTree.value, hfa.1, hfb.1, hh]⟩
      let tree := RTree.gate o (f a) (f b)
      let g := fun w => if w = z then tree else f w
      have htree : tree.value = z ∧ tree.linear ∧ tree.vars ⊆ orig :=
        ⟨ho, ⟨hfa.2.1,hfb.2.1,hd _ ha _ hb hab⟩, Finset.union_subset hfa.2.2 hfb.2.2⟩
      have hsep : ∀ w ∈ rest, Disjoint tree.vars (f w).vars := by
        intro w hw
        have hw' : w ∈ ({a,b} : Finset Nat) ∪ rest := Finset.mem_union_right _ hw
        have hwa : a ≠ w := fun he => Finset.disjoint_left.mp hdis (by simp : a ∈ ({a,b} : Finset Nat)) (he ▸ hw)
        have hwb : b ≠ w := fun he => Finset.disjoint_left.mp hdis (by simp : b ∈ ({a,b} : Finset Nat)) (he ▸ hw)
        exact Finset.disjoint_union_left.mpr ⟨hd _ ha _ hw' hwa, hd _ hb _ hw' hwb⟩
      apply ih htl hnext g
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | wh
        · simpa [g] using htree
        · simpa [g, ne_of_mem_of_not_mem wh hzr] using hf w (Finset.mem_union_right _ wh)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | uh <;> rcases Finset.mem_insert.mp hv with rfl | vh
        · exact (huv rfl).elim
        · simpa [g, ne_of_mem_of_not_mem vh hzr] using hsep v vh
        · simpa [g, ne_of_mem_of_not_mem uh hzr] using (hsep u uh).symm
        · simpa [g, ne_of_mem_of_not_mem uh hzr, ne_of_mem_of_not_mem vh hzr] using hd u (Finset.mem_union_right _ uh) v (Finset.mem_union_right _ vh) huv
    · simp only [Finset.card_singleton] at hu; omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tightTree {M goal : Nat} {zs : List Nat} {s : Finset Nat}
    (ht : liveTrace (bopM M) (uopM M) goal zs s) (hc : s.card = zs.length + 1) :
    ∃ e : RTree, e.value = goal ∧ e.linear ∧ e.vars ⊆ s := by
  apply tightTreeFrom ht hc RTree.leaf
  · intro w hw; exact ⟨rfl, trivial, by simpa [RTree.vars] using hw⟩
  · intro a _ b _ hab; simpa [RTree.vars] using hab

def RTree.pick : RTree → Nat → Finset Nat
  | .leaf w, _ => {w}
  | .gate o x y, i => if x.value.testBit i = o then x.pick i else if y.value.testBit i = o then y.pick i else x.pick i ∪ y.pick i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem RTree.pickSubset (e : RTree) (i : Nat) : e.pick i ⊆ e.vars := by
  induction e with
  | leaf w => rfl
  | gate o x y ihx ihy =>
    simp only [RTree.pick, RTree.vars]; split
    · exact fun a h => Finset.mem_union_left _ (ihx h)
    · split
      · exact fun a h => Finset.mem_union_right _ (ihy h)
      · exact Finset.union_subset_union ihx ihy

def RSeparates (X : Finset Nat) (p q : Nat) (u v : Bool) :=
  ∃ w ∈ X, w.testBit p = u ∧ w.testBit q = v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rsepLeft {X Y : Finset Nat} {p q u v} (h : RSeparates X p q u v) : RSeparates (X ∪ Y) p q u v := by
  obtain ⟨w,hw,hp,hq⟩ := h; exact ⟨w,Finset.mem_union_left _ hw,hp,hq⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rsepRight {X Y : Finset Nat} {p q u v} (h : RSeparates Y p q u v) : RSeparates (X ∪ Y) p q u v := by
  obtain ⟨w,hw,hp,hq⟩ := h; exact ⟨w,Finset.mem_union_right _ hw,hp,hq⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem RTree.pickSep (e : RTree) (p q : Nat) (hd : e.value.testBit p ≠ e.value.testBit q) :
    RSeparates (e.pick p) p q (e.value.testBit p) (e.value.testBit q) := by
  induction e with
  | leaf w => exact ⟨w,by simp [RTree.pick],rfl,rfl⟩
  | gate o x y ihx ihy =>
    cases o <;> cases xp : x.value.testBit p <;> cases xq : x.value.testBit q <;>
      cases yp : y.value.testBit p <;> cases yq : y.value.testBit q <;>
      simp [RTree.value, RTree.pick, Nat.testBit_lor, Nat.testBit_land, xp,xq,yp,yq] at hd ihx ihy ⊢ <;>
      first | exact ihx | exact ihy | exact rsepLeft ihx | exact rsepRight ihy

def OneShared (X Y : Finset Nat) := ∀ a ∈ X, a ∈ Y → ∀ b ∈ X, b ∈ Y → a = b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oneFlip {X Y : Finset Nat} (h : OneShared X Y) : OneShared Y X := by
  exact fun a ha hb b hc hd => h a hb ha b hd hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oneUnionR {X Y Z : Finset Nat} (h : OneShared X Y) (d : Disjoint X Z) : OneShared X (Y ∪ Z) := by
  intro a ha haux b hb hbux
  have inY : ∀ t ∈ X, t ∈ Y ∪ Z → t ∈ Y := fun t ht hu => (Finset.mem_union.mp hu).resolve_right (Finset.disjoint_left.mp d ht)
  exact h a ha (inY a ha haux) b hb (inY b hb hbux)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oneUnionL {X Y Z : Finset Nat} (h : OneShared X Z) (d : Disjoint X Y) : OneShared X (Y ∪ Z) := by
  simpa [Finset.union_comm] using oneUnionR h d

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem RTree.pickOne {e : RTree} (hl : e.linear) (p q : Nat) (hd : e.value.testBit p ≠ e.value.testBit q) :
    OneShared (e.pick p) (e.pick q) := by
  induction e with
  | leaf w => simp [RTree.pick,OneShared]
  | gate o x y ihx ihy =>
    have d1 : Disjoint (x.pick p) (y.pick q) := hl.2.2.mono (x.pickSubset p) (y.pickSubset q)
    have d2 : Disjoint (y.pick p) (x.pick q) := hl.2.2.symm.mono (y.pickSubset p) (x.pickSubset q)
    have hx := ihx hl.1; have hy := ihy hl.2.1
    cases o <;> cases xp : x.value.testBit p <;> cases xq : x.value.testBit q <;>
      cases yp : y.value.testBit p <;> cases yq : y.value.testBit q <;>
      simp [RTree.value, RTree.pick, Nat.testBit_lor, Nat.testBit_land, xp,xq,yp,yq] at hd hx hy ⊢ <;>
      first | exact oneUnionR hx d1 | exact oneUnionL hy d2 | exact oneFlip (oneUnionR (oneFlip hx) d2.symm) | exact oneFlip (oneUnionL (oneFlip hy) d1.symm)

def uniqueList (pre : Nat) : List W → List (W × Nat)
  | [] => []
  | w :: t => (w, w.s0 ^^^ (w.s0 &&& (pre ||| ncuts false t))) :: uniqueList (pre ||| w.s0) t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem uniqueList_spec {pre : Nat} {ws : List W} {w : W} {u : Nat} (h : (w,u) ∈ uniqueList pre ws) :
    w ∈ ws ∧ ∀ i, u.testBit i = true → w.s0.testBit i = true ∧ pre.testBit i = false ∧
      ∀ v ∈ ws, v.s0.testBit i = true → v = w := by
  induction ws generalizing pre with
  | nil => simp [uniqueList] at h
  | cons v t ih =>
    rcases List.mem_cons.mp h with eq | later
    · simp only [Prod.mk.injEq] at eq; obtain ⟨rfl,rfl⟩ := eq
      refine ⟨List.mem_cons_self,?_⟩; intro i hi
      simp only [Nat.testBit_xor,Nat.testBit_land,Nat.testBit_lor] at hi
      have hv : w.s0.testBit i = true := by cases h : w.s0.testBit i <;> simp [h] at *
      have hp : pre.testBit i = false := by cases h : pre.testBit i <;> simp [h,hv] at *
      have ht : (ncuts false t).testBit i = false := by cases h : (ncuts false t).testBit i <;> simp [h,hv,hp] at *
      refine ⟨hv,hp,?_⟩; intro x hx hxi
      rcases List.mem_cons.mp hx with rfl | xt
      · rfl
      · rw [testBit_ncuts] at ht
        have hany : t.any (fun w => (wsep false w).testBit i) = true := List.any_eq_true.mpr ⟨x,xt,hxi⟩
        simp [hany] at ht
    · obtain ⟨hm,hu⟩ := ih later
      refine ⟨List.mem_cons_of_mem _ hm,?_⟩; intro i hi
      obtain ⟨hw,hp,ht⟩ := hu i hi
      rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hp
      refine ⟨hw,hp.1,?_⟩; intro x hx hxi; rcases List.mem_cons.mp hx with rfl | xt
      · simp [hp.2] at hxi
      · exact ht x xt hxi

def axisBits (blocks : List Nat) (u : Nat) := enc (blocks.map (fun b => !(Nat.beq (u &&& b) 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem axisHit {blocks : List Nat} {a b : Nat} (hh : axisBits blocks a &&& axisBits blocks b ≠ 0) :
    ∃ m ∈ blocks, a &&& m ≠ 0 ∧ b &&& m ≠ 0 := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hh
  rw [Nat.testBit_land, Bool.and_eq_true] at hi
  obtain ⟨ha,hb⟩ := hi
  simp only [axisBits,testBit_enc,getD_map_bool] at ha hb
  by_cases h : i < blocks.length
  · refine ⟨blocks[i], List.getElem_mem h, ?_, ?_⟩
    · intro bad; simp [h,bad] at ha
    · intro bad; simp [h,bad] at hb
  · simp [h] at ha

def axisBlock (axis : Nat × Nat → Nat) (pairs : List (Nat × Nat)) (c : Nat) :=
  enc (pairs.map (fun pq => Nat.beq (axis pq) c))

def axesOK (axis : Nat × Nat → Nat) (pairs : List (Nat × Nat)) (blocks : List Nat) :=
  ∀ m ∈ blocks, ∃ c, ∀ i, ∀ h : i < pairs.length, m.testBit i = true → axis pairs[i] = c

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem axesOK_map (axis : Nat × Nat → Nat) (pairs : List (Nat × Nat)) (cells : List Nat) :
    axesOK axis pairs (cells.map (axisBlock axis pairs)) := by
  intro m hm; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
  refine ⟨c,?_⟩; intro i h hi
  simpa [axisBlock,testBit_enc,getD_map_bool,h] using hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem forcedAt {M target : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W} {w : W} {u i : Nat}
    (hentry : (w,u) ∈ uniqueList 0 ws) (hi : u.testBit i = true)
    (hwf : ∀ t ∈ ws, WWF M pairs lanes t)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧ M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {e : RTree} (he : e.value = target) (hvars : e.vars ⊆ (ws.map W.tt).toFinset) :
    ∃ h : i < pairs.length, (w.tt ∈ e.pick pairs[i].1 ∧ target.testBit pairs[i].1 = true) ∧
      (w.tt ∈ e.pick pairs[i].2 ∧ target.testBit pairs[i].2 = false) := by
  obtain ⟨hm,hs⟩ := uniqueList_spec hentry
  obtain ⟨hc,_,hu⟩ := hs i hi
  have hbound : i < pairs.length := by
    by_contra h; rw [WWF_testBit_s0 (hwf _ hm), dif_neg h] at hc; contradiction
  refine ⟨hbound,?_⟩
  have ⟨_,hpos,_,hneg⟩ := hp _ (List.getElem_mem hbound)
  have hdec : ∀ t, t ∈ e.vars → t.testBit pairs[i].1 = true → t.testBit pairs[i].2 = false → t = w.tt := by
    intro t ht h1 h2; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hvars ht))
    have hvw := hu v hv (by rw [WWF_testBit_s0 (hwf _ hv), dif_pos hbound]; simp [h1,h2]); rw [hvw]
  have psep := e.pickSep pairs[i].1 pairs[i].2 (by simp [he,hpos,hneg])
  obtain ⟨x,hx,hxp,hxn⟩ := psep
  have nsep := e.pickSep pairs[i].2 pairs[i].1 (by simp [he,hpos,hneg])
  obtain ⟨y,hy,hyn,hyp⟩ := nsep
  simp [he,hpos,hneg] at hxp hxn hyn hyp
  have hxw := hdec x (e.pickSubset _ hx) hxp hxn
  have hyw := hdec y (e.pickSubset _ hy) hyp hyn
  exact ⟨⟨hxw ▸ hx,hpos⟩,⟨hyw ▸ hy,hneg⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem axisForces {axis : Nat × Nat → Nat} {pairs : List (Nat × Nat)} {blocks : List Nat}
    {u v a b target : Nat} {sign : Bool} {e : RTree} (hc : axesOK axis pairs blocks)
    (h : axisBits blocks u &&& axisBits blocks v ≠ 0)
    (hu : ∀ i, u.testBit i = true → ∃ h : i < pairs.length, a ∈ e.pick (axis pairs[i]) ∧ target.testBit (axis pairs[i]) = sign)
    (hv : ∀ i, v.testBit i = true → ∃ h : i < pairs.length, b ∈ e.pick (axis pairs[i]) ∧ target.testBit (axis pairs[i]) = sign) :
    ∃ c, a ∈ e.pick c ∧ b ∈ e.pick c ∧ target.testBit c = sign := by
  obtain ⟨m,hm,um,vm⟩ := axisHit h
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero um
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero vm
  rw [Nat.testBit_land, Bool.and_eq_true] at hi hj
  obtain ⟨ib,ai,ti⟩ := hu i hi.1; obtain ⟨jb,bj,_⟩ := hv j hj.1
  obtain ⟨c,ok⟩ := hc m hm
  have ei := ok i ib hi.2; have ej := ok j jb hj.2
  exact ⟨c,ei ▸ ai, ej ▸ bj, ei ▸ ti⟩

def rfeature (rows cols : List Nat) (t : W × Nat) : Nat × Nat × Nat :=
  (t.1.tt, axisBits rows t.2, axisBits cols t.2)

def tightBad (rows cols : List Nat) (ws : List W) : Bool :=
  let l := (uniqueList 0 ws).map (rfeature rows cols)
  l.any fun a => l.any fun b => decide (a.1 ≠ b.1) && decide (a.2.1 &&& b.2.1 ≠ 0) && decide (a.2.2 &&& b.2.2 ≠ 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tightBad_false {M target : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W} {rows cols : List Nat} {zs : List Nat}
    (hr : axesOK Prod.fst pairs rows) (hc : axesOK Prod.snd pairs cols)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧ M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hwf : ∀ t ∈ ws, WWF M pairs lanes t) (ht : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hlen : (ws.map W.tt).toFinset.card = zs.length + 1) : tightBad rows cols ws = false := by
  cases hb : tightBad rows cols ws with
  | false => rfl
  | true =>
    obtain ⟨e,he,hl,hvar⟩ := tightTree ht hlen
    simp only [tightBad,List.any_eq_true,List.mem_map,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨_,⟨⟨a,u⟩,hau,rfl⟩,_,⟨⟨b,v⟩,hbv,rfl⟩,⟨hne,hrow⟩,hcol⟩ := hb
    have fa := fun i (h : u.testBit i = true) => forcedAt hau h hwf hp he hvar
    have fb := fun i (h : v.testBit i = true) => forcedAt hbv h hwf hp he hvar
    obtain ⟨p,ap,bp,tp⟩ := axisForces (e := e) (a := a.tt) (b := b.tt) (target := target) (sign := true) hr hrow
      (fun i h => let ⟨j,hp,_⟩ := fa i h; ⟨j,hp⟩) (fun i h => let ⟨j,hp,_⟩ := fb i h; ⟨j,hp⟩)
    obtain ⟨q,aq,bq,tq⟩ := axisForces (e := e) (a := a.tt) (b := b.tt) (target := target) (sign := false) hc hcol
      (fun i h => let ⟨j,_,hq⟩ := fa i h; ⟨j,hq⟩) (fun i h => let ⟨j,_,hq⟩ := fb i h; ⟨j,hq⟩)
    exact (hne (RTree.pickOne hl p q (by simp [he,tp,tq]) _ ap aq _ bp bq)).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem axisMeet {l : List Nat} {m u v : Nat} (hm : m ∈ l) (hu : u &&& m ≠ 0) (hv : v &&& m ≠ 0) :
    axisBits l u &&& axisBits l v ≠ 0 := by
  obtain ⟨i,h,hi⟩ := List.mem_iff_getElem.mp hm
  intro he
  have hb := congrArg (fun n : Nat => n.testBit i) he
  simp only [Nat.testBit_land,axisBits,testBit_enc,getD_map_bool,dif_pos h,hi,Nat.zero_testBit] at hb
  have h1 : Nat.beq (u &&& m) 0 = false := by cases hh : Nat.beq (u &&& m) 0 <;> simp_all [Nat.beq_eq]
  have h2 : Nat.beq (v &&& m) 0 = false := by cases hh : Nat.beq (v &&& m) 0 <;> simp_all [Nat.beq_eq]
  simp [h1,h2] at hb

def hitTwice {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: l => if f a then l.any f else hitTwice f l

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hitTwice_spec {α : Type} {f : α → Bool} {val : α → Nat} {l : List α}
    (hd : (l.map val).Nodup) (ht : hitTwice f l = true) :
    ∃ a ∈ l, ∃ b ∈ l, val a ≠ val b ∧ f a = true ∧ f b = true := by
  induction l with
  | nil => simp [hitTwice] at ht
  | cons x l ih =>
    have hh := List.nodup_cons.mp hd
    by_cases h : f x = true
    · have ht' : l.any f = true := by simpa [hitTwice,h] using ht
      obtain ⟨b,hb,fb⟩ := List.any_eq_true.mp ht'
      exact ⟨x,List.mem_cons_self,b,List.mem_cons_of_mem _ hb,fun he => hh.1 (List.mem_map.mpr ⟨b,hb,he.symm⟩),h,fb⟩
    · have ht' : hitTwice f l = true := by simpa [hitTwice,h] using ht
      obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := ih hh.2 ht'
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,fa,fb⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem uniqueList_map (ws : List W) (pre : Nat) :
    (uniqueList pre ws).map (fun t => t.1.tt) = ws.map W.tt := by
  induction ws generalizing pre with
  | nil => rfl
  | cons w l ih => simp [uniqueList,ih]

def hotBad (rows cols : List Nat) (ws : List W) : Bool :=
  let u := uniqueList 0 ws
  (rows.zip cols).any (fun rc => hitTwice (fun t => decide (t.2 &&& rc.1 ≠ 0) && decide (t.2 &&& rc.2 ≠ 0)) u)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hotBad_false {M target : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W} {rows cols : List Nat} {zs : List Nat}
    (hr : axesOK Prod.fst pairs rows) (hc : axesOK Prod.snd pairs cols)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧ M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hwf : ∀ t ∈ ws, WWF M pairs lanes t) (ht : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hlen : (ws.map W.tt).toFinset.card = zs.length + 1) (hnd : (ws.map W.tt).Nodup) : hotBad rows cols ws = false := by
  cases h : hotBad rows cols ws with
  | false => rfl
  | true =>
    have htw : tightBad rows cols ws = false := tightBad_false hr hc hp hwf ht hlen
    obtain ⟨⟨r,c⟩,hmem,hh⟩ := List.any_eq_true.mp h
    obtain ⟨hrm,hcm⟩ := List.of_mem_zip hmem
    have hnd' : ((uniqueList 0 ws).map (fun t => t.1.tt)).Nodup := by rw [uniqueList_map]; exact hnd
    obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := hitTwice_spec hnd' hh
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fa fb
    have hbad : tightBad rows cols ws = true := by
      apply List.any_eq_true.mpr; refine ⟨rfeature rows cols a, List.mem_map.mpr ⟨a,ha,rfl⟩, ?_⟩
      apply List.any_eq_true.mpr; refine ⟨rfeature rows cols b, List.mem_map.mpr ⟨b,hb,rfl⟩, ?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨hab,axisMeet hrm fa.1 fb.1⟩,axisMeet hcm fa.2 fb.2⟩
    simp [hbad] at htw

def pruned (rows cols : List Nat) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws =>
              if Nat.beq (lenW ws) (k2+4) && hotBad rows cols ws then false
              else stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
            k1)
        k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pruned_complete {rows cols : List Nat} {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hr : axesOK Prod.fst pairs rows) (hc : axesOK Prod.snd pairs cols)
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
      pruned rows cols M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [pruned, isGoalW_eq, hx]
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
        have hskip : (Nat.beq (lenW ws) (k+4) && hotBad rows cols ws) = false := by
          by_cases heq : ws.length = k+4
          · have hbound := liveTrace_card (livePor_to_trace hpor)
            have hs : (ws.map W.tt).toFinset.card = zs.length + 1 := by
              rw [List.toFinset_card_of_nodup hnd,List.length_map] at hbound ⊢; omega
            simp [hotBad_false hr hc hp hwf (livePor_to_trace hpor) hs hnd]
          · have neg : Nat.beq (lenW ws) (k+4) = false := by
              rw [lenW_eq]; cases hh : Nat.beq ws.length (k+4)
              · rfl
              · exact (heq (Nat.beq_eq.mp hh)).elim
            simp [neg]
        change (if Nat.beq (lenW ws) (k+4) && hotBad rows cols ws then false else _) = true
        rw [hskip]; simp only [Bool.false_eq_true, ↓reduceIte]
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (pruned rows cols M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (pruned rows cols M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prunedExpand (rows cols : List Nat) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !pruned rows cols cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !pruned rows cols cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(if Nat.beq (lenW s.ws) (k+4) && hotBad rows cols s.ws then false else _) = true
  split
  · rfl
  · change !stepF cell target m60 guard (k + 2) (pruned rows cols cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
    rw [stepF_eq]
    have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
    rw [hng, Bool.false_or, Bool.not_eq_true']
    cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => pruned rows cols cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp h2 c hm
      simp [hnc] at this

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prunedRoot {rows cols : List Nat} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hr : axesOK Prod.fst (mkPairs M target (List.range NM)) rows) (hc : axesOK Prod.snd (mkPairs M target (List.range NM)) cols)
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !pruned rows cols M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  have h1 := pruned_complete (avM_fn := fun M' => avMA M' A) hr hc ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !pruned rows cols M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prunedRootS {rows cols : List Nat} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hr : axesOK Prod.fst (mkPairs M target (List.range NM)) rows) (hc : axesOK Prod.snd (mkPairs M target (List.range NM)) cols)
    (hchk : nodeOK M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, MinorBound p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !pruned rows cols M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prunedRoot hr hc (checkNodeA_mk hchk) hL hRoots

def hr67662512127 : List Nat := [0x7ffff00000000000000000000000000000000000000,0xffffe000000000000000000000000000000000,0x3ffff8000000000000000000000000000000000000000000,0xffffe00000000000000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hr67662512127OK : axesOK Prod.fst (mkPairs 67662512127 3234104929 (List.range NM)) hr67662512127 := by
  rw [show hr67662512127 = ([23,22,30,9] : List Nat).map (axisBlock Prod.fst (mkPairs 67662512127 3234104929 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def hc67662512127 : List Nat := [0x2000040000800010000200004000080001000020000400008,0x10000200004000080001000020000400008000100002000040,0x400008000100002000040000800010000200004000080001000,0x100002000040000800010000200004000080001000020000400]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hc67662512127OK : axesOK Prod.snd (mkPairs 67662512127 3234104929 (List.range NM)) hc67662512127 := by
  rw [show hc67662512127 = ([4,11,19,16] : List Nat).map (axisBlock Prod.snd (mkPairs 67662512127 3234104929 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def largeRun (s : St) := !pruned hr67662512127 hc67662512127 67662512127 3234104929 64428407198 mask25 mask21 11 s.ls s.pz s.ws
def largeNext (s : St) := !pruned hr67662512127 hc67662512127 67662512127 3234104929 64428407198 mask25 mask21 10 s.ls s.pz s.ws
def hr63366479611 : List Nat := [0xfffc0000000000000000000000000000000,0x3fff0000000000000000000000000000,0xfffc0000000000,0xfffc000000000000000000000000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hr63366479611OK : axesOK Prod.fst (mkPairs 63366479611 3234104929 (List.range NM)) hr63366479611 := by
  rw [show hr63366479611 = ([30,23,9,22] : List Nat).map (axisBlock Prod.fst (mkPairs 63366479611 3234104929 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def hc63366479611 : List Nat := [0x800200080020008002000800200080020008,0x400100040010004001000400100040010004,0x8002000800200080020008002000800200080,0x1000400100040010004001000400100040010]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hc63366479611OK : axesOK Prod.snd (mkPairs 63366479611 3234104929 (List.range NM)) hc63366479611 := by
  rw [show hc63366479611 = ([7,4,16,11] : List Nat).map (axisBlock Prod.snd (mkPairs 63366479611 3234104929 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def fiveARun (s : St) := !pruned hr63366479611 hc63366479611 63366479611 3234104929 60132374682 mask20 mask21 10 s.ls s.pz s.ws
def fiveANext (s : St) := !pruned hr63366479611 hc63366479611 63366479611 3234104929 60132374682 mask20 mask21 9 s.ls s.pz s.ws
def hr64340868859 : List Nat := [0x7fff000000000000000,0x1fffc0000000000000000000000,0xfffe00000000000,0x7fff000000000000000000000000000000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hr64340868859OK : axesOK Prod.fst (mkPairs 64340868859 3506472545 (List.range NM)) hr64340868859 := by
  rw [show hr64340868859 = ([10,24,9,30] : List Nat).map (axisBlock Prod.fst (mkPairs 64340868859 3506472545 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def hc64340868859 : List Nat := [0x2000400080010002000400080010002000400,0x20004000800100020004000800100020004,0x100020004000800100020004000800100020,0x40008001000200040008001000200040008]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hc64340868859OK : axesOK Prod.snd (mkPairs 64340868859 3506472545 (List.range NM)) hc64340868859 := by
  rw [show hc64340868859 = ([27,4,12,7] : List Nat).map (axisBlock Prod.snd (mkPairs 64340868859 3506472545 (List.range NM))) by decide +kernel]
  exact axesOK_map _ _ _
def fiveBRun (s : St) := !pruned hr64340868859 hc64340868859 64340868859 3506472545 60834396314 mask19 mask21 10 s.ls s.pz s.ws
def fiveBNext (s : St) := !pruned hr64340868859 hc64340868859 64340868859 3506472545 60834396314 mask19 mask21 9 s.ls s.pz s.ws
end Cert
namespace Cert
theorem cachedFlat {α β : Type} {u v : List α} {k : α → List β} {f g : β → Bool}
    (h : u = v) (he : ∀ w, f w = g w) (hg : (v.flatMap k).all f = true) : (u.flatMap k).all g = true := by
  subst v; rw [← funext he]; exact hg
def largeDepth0 : List St := ((mkInpwA 67662512127 3234104929 [(16244605,10),(67645997055,11),(67662512064,11),(65514495869,11),(65514495808,10),(187245,7),(11983680,7),(15732540,7),(16106189760,7),(14913080,8),(253821,8),(15994749,8),(33286125504,8),(7722845,8),(11983725,8),(31146235712,8),(46171077355,9),(46182349504,9),(62292233914,9),(62292471424,9),(33294251968,9),(65514491965,9),(15711995,10),(46182349547,10),(54774414579,10),(62292471482,10)] (inpA 3839)).sublists.filter (fun l => reqIn 67662512127 [67645734912,16515072,258048,4032,63] l && okRoot mask25 mask21 mask22 12 l)).map (fun l => ⟨0,Nat.sub mask22 (sumC l),l⟩)
def largeStored : List St := [⟨0,0x861861861861861861861861861861860820820,[⟨63,274877906943,0x3c00078000f0001e0003c00078000f0001e0003c00078000f,274870042608,0x3c00078000f0001e0003c00078000f0001e0003ffff87fff0,0x1040040040001000001001001001000,0,0x1040040040001000001001001001000⟩,⟨4032,0x7fffffffffffffc000000000,0x1c0003800070000e0001c0003800070000e0001c0003800070,0x7ff8ffff1fffe3c000000000,0x1c0003800070000e0001c000387ff8ffff1fffe3c003800070,0x40000000000000000000000000000000,0,0x40000000000000000000000000000000⟩,⟨258048,0x3ffff800000000000000000000000,0x3e0007c000f8001f0003e0007c000f8001f0003e0007c000f80,0x3f83f800000000000000000000000,0x3e0007c000f8001f0003e03f83f80f8001f0003e0007c000f80,0x1000000000040000040000000000,0,0x1000000000040000040000000000⟩,⟨16515072,0x7fffffffffffffc0000000000000000000000000000,0x1c0003800070000e0001c0003800070000e0001c000380007000,0x78ffff1fffe3ffc0000000000000000000000000000,0x1c000380078ffff1fffe3ffc3800070000e0001c000380007000,0x1000001001001000040000040,0,0x1000001001001000040000040⟩,⟨67645734912,0x1fffffffff8000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1fffc3fff8000000000000000000000000000000000000000000,0x1fffc3ffff8000f0001e0003c00078000f0001e0003c00078000,0x1000000000001040041040041040000001,0,0x1000000000001040041040041040000001⟩,⟨1074008129,0x3ffff8000000001ffffc00000000000001ffffc00007ffff,0x20000400008000100002000040000800010000200004000080,0x3ffbf8000000001ffdfc00000000000001ffdfc00007ff7f,0x203ffbf8008000101ffdfc00400008000101ffdfc00407ff7f,0x40000000041000000000000040040000000000,0,0x40000000041000000000000040040000000000⟩,⟨2148016258,0x1ffffc00000000000000000000000000000000000000000000000,0x444408888111102222044440888811110222204444088881111,0x1fbbb800000000000000000000000000000000000000000000000,0x1fbbb808888111102222044440888811110222204444088881111,0x40000000041040041040041041040001,0,0x40000000041040041040041041040001⟩,⟨8592065032,0x3ffff80000ffffe00000000000000,0x50010a002140042800850010a002140042800850010a00214004,0x35ffd80000d7ff600000000000000,0x50010a0021400428008500135ffd94004d7ff650010a00214004,0x1000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000⟩,⟨17184130064,0xffffe0000000007ffff0000000000000000000,0x8102102042040840810810210204204084081081021020420408,0xbf7ee0000000005fbf70000000000000000000,0x81021020420408bf7ee8102102045fbf74081081021020420408,0x40000000041001000000001001040000000,0,0x40000000041001000000001001040000000⟩,⟨34368260128,0x7ffff00000000000000000000000000003ffff80000,0x10210204204084081081021020420408408108102102042040840,0x3f7bf00000000000000000000000000001fbdf80000,0x10210204203f7bf81081021020420408408108102101fbdfc0840,0x1000000040041000001000000000000,0,0x1000000040041000001000000000000⟩]⟩]
set_option maxHeartbeats 0 in
lemma largeStoredOK : largeDepth0 = largeStored := by decide +kernel
def largeDepth1 := largeStored.flatMap (kidsL 67662512127 mask25 mask21 11)
def largeF1 (s : St) := !noptF 67662512127 3234104929 64428407198 mask25 mask21 11 s.ls s.pz s.ws
def largeF2 (s : St) := !noptF 67662512127 3234104929 64428407198 mask25 mask21 10 s.ls s.pz s.ws
def narrowDepth0 : List St := ((mkInpwA 68702957631 3506470945 [(33806217247,10),(59978772535,10),(66521911357,10),(1023660093,9),(33806217216,9),(67612434494,10),(63250341946,10),(419532825,6),(688033833,6),(11995754496,6),(27263078400,6),(46892494891,8)] (inpA 3823)).sublists.filter (okRoot mask18 mask13 0x8e59659618628a1861 11)).map (fun l => ⟨0,Nat.sub 0x8e59659618628a1861 (sumC l),l⟩)
def narrowStored : List St := [⟨0,0x8a28a28a0820820820,[⟨63,17179869183,0x3c001e000f00078003c001e000f,17177903088,0x3c001e000f00078003fffe1fff0,0x1040000001000000,0,0x1040000001000000⟩,⟨258048,0x7fffc00000000,0x7c003e001f000f8007c003e001f0,0x7f83c00000000,0x7c003e001f000f87f83c03e001f0,0,0,0⟩,⟨67645734912,0x7fffffffe000000000000000000000,0x78003c001e000f00078003c001e000,0x7ffc3ffe000000000000000000000,0x7ffc3fffe000f00078003c001e000,285873023483904,0,285873023483904⟩,⟨1090523137,0x3fffe0000ffff800000001ffff,0x400020001000080004000200010,0x3ffde0000fff7800000001ffef,0x43ffde0010fff7800400021ffef,69793218560,0,69793218560⟩,⟨2181046274,0x7fffc0000000000000000000000000,0x8840442022101108088404420221,0x7f7780000000000000000000000000,0x7f7780442022101108088404420221,0x1001040000041000,0,0x1001040000041000⟩,⟨8724185096,0x7fffc00000000,0x120109008480424021201090084804,0x6dfec00000000,0x120109008480424026dfec90084804,64,0,64⟩,⟨17448370192,0x1ffff00000000000000000,0x202210110808840442022101108088,0x17f7700000000000000000,0x2022101117f7740442022101108088,0x40041000000000000,0,0x40041000000000000⟩,⟨34896740384,17179738112,0x444022201110088804440222011100,8019378176,0x4440222011100888044401ddff1100,0x1040040001000001,0,0x1040040001000001⟩]⟩]
set_option maxHeartbeats 0 in
lemma narrowStoredOK : narrowDepth0 = narrowStored := by decide +kernel
def narrowDepth1 := narrowStored.flatMap (kidsL 68702957631 mask18 mask13 10)
def narrowF1 (s : St) := !noptF 68702957631 3506470945 65196486686 mask18 mask13 10 s.ls s.pz s.ws
def narrowF2 (s : St) := !noptF 68702957631 3506470945 65196486686 mask18 mask13 9 s.ls s.pz s.ws
end Cert
namespace Cert
def largeSlice (i : Nat) := (largeDepth1.drop i).take 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem largeSolveSlice (i n : Nat) (hgoal : (largeSlice i).all (fun s => !isGoalW 3234104929 s.ws) = true) (hlen : ((largeSlice i).flatMap (kidsL 67662512127 mask25 mask21 10)).length ≤ n * 2)
    (h : ∀ j : Fin n, ((((largeSlice i).flatMap (kidsL 67662512127 mask25 mask21 10)).drop (j.val * 2)).take 2).all largeNext = true) : (largeSlice i).all largeRun = true :=
  prunedExpand hr67662512127 hc67662512127 67662512127 3234104929 64428407198 mask25 mask21 8 _ hgoal (verifyBlocks _ _ n 2 hlen h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart0 : (largeSlice 0).all largeRun = true := by
  apply largeSolveSlice 0 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart1 : (largeSlice 1).all largeRun = true := by
  apply largeSolveSlice 1 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart2 : (largeSlice 2).all largeRun = true := by
  apply largeSolveSlice 2 16 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart3 : (largeSlice 3).all largeRun = true := by
  apply largeSolveSlice 3 28 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart4 : (largeSlice 4).all largeRun = true := by
  apply largeSolveSlice 4 26 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart5 : (largeSlice 5).all largeRun = true := by
  apply largeSolveSlice 5 26 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart6 : (largeSlice 6).all largeRun = true := by
  apply largeSolveSlice 6 20 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart7 : (largeSlice 7).all largeRun = true := by
  apply largeSolveSlice 7 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart8 : (largeSlice 8).all largeRun = true := by
  apply largeSolveSlice 8 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart9 : (largeSlice 9).all largeRun = true := by
  apply largeSolveSlice 9 28 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart10 : (largeSlice 10).all largeRun = true := by
  apply largeSolveSlice 10 19 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart11 : (largeSlice 11).all largeRun = true := by
  apply largeSolveSlice 11 18 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart12 : (largeSlice 12).all largeRun = true := by
  apply largeSolveSlice 12 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart13 : (largeSlice 13).all largeRun = true := by
  apply largeSolveSlice 13 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart14 : (largeSlice 14).all largeRun = true := by
  apply largeSolveSlice 14 16 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart15 : (largeSlice 15).all largeRun = true := by
  apply largeSolveSlice 15 19 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart16 : (largeSlice 16).all largeRun = true := by
  apply largeSolveSlice 16 30 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart17 : (largeSlice 17).all largeRun = true := by
  apply largeSolveSlice 17 25 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart18 : (largeSlice 18).all largeRun = true := by
  apply largeSolveSlice 18 17 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart19 : (largeSlice 19).all largeRun = true := by
  apply largeSolveSlice 19 15 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart20 : (largeSlice 20).all largeRun = true := by
  apply largeSolveSlice 20 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart21 : (largeSlice 21).all largeRun = true := by
  apply largeSolveSlice 21 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart22 : (largeSlice 22).all largeRun = true := by
  apply largeSolveSlice 22 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart23 : (largeSlice 23).all largeRun = true := by
  apply largeSolveSlice 23 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart24 : (largeSlice 24).all largeRun = true := by
  apply largeSolveSlice 24 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart25 : (largeSlice 25).all largeRun = true := by
  apply largeSolveSlice 25 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart26 : (largeSlice 26).all largeRun = true := by
  apply largeSolveSlice 26 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart27 : (largeSlice 27).all largeRun = true := by
  apply largeSolveSlice 27 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart28 : (largeSlice 28).all largeRun = true := by
  apply largeSolveSlice 28 24 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart29 : (largeSlice 29).all largeRun = true := by
  apply largeSolveSlice 29 21 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart30 : (largeSlice 30).all largeRun = true := by
  apply largeSolveSlice 30 20 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart31 : (largeSlice 31).all largeRun = true := by
  apply largeSolveSlice 31 30 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart32 : (largeSlice 32).all largeRun = true := by
  apply largeSolveSlice 32 20 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart33 : (largeSlice 33).all largeRun = true := by
  apply largeSolveSlice 33 16 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart34 : (largeSlice 34).all largeRun = true := by
  apply largeSolveSlice 34 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart35 : (largeSlice 35).all largeRun = true := by
  apply largeSolveSlice 35 18 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart36 : (largeSlice 36).all largeRun = true := by
  apply largeSolveSlice 36 15 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart37 : (largeSlice 37).all largeRun = true := by
  apply largeSolveSlice 37 14 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart38 : (largeSlice 38).all largeRun = true := by
  apply largeSolveSlice 38 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart39 : (largeSlice 39).all largeRun = true := by
  apply largeSolveSlice 39 13 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart40 : (largeSlice 40).all largeRun = true := by
  apply largeSolveSlice 40 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart41 : (largeSlice 41).all largeRun = true := by
  apply largeSolveSlice 41 13 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart42 : (largeSlice 42).all largeRun = true := by
  apply largeSolveSlice 42 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart43 : (largeSlice 43).all largeRun = true := by
  apply largeSolveSlice 43 18 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart44 : (largeSlice 44).all largeRun = true := by
  apply largeSolveSlice 44 33 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart45 : (largeSlice 45).all largeRun = true := by
  apply largeSolveSlice 45 26 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart46 : (largeSlice 46).all largeRun = true := by
  apply largeSolveSlice 46 23 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart47 : (largeSlice 47).all largeRun = true := by
  apply largeSolveSlice 47 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart48 : (largeSlice 48).all largeRun = true := by
  apply largeSolveSlice 48 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart49 : (largeSlice 49).all largeRun = true := by
  apply largeSolveSlice 49 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart50 : (largeSlice 50).all largeRun = true := by
  apply largeSolveSlice 50 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart51 : (largeSlice 51).all largeRun = true := by
  apply largeSolveSlice 51 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart52 : (largeSlice 52).all largeRun = true := by
  apply largeSolveSlice 52 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart53 : (largeSlice 53).all largeRun = true := by
  apply largeSolveSlice 53 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart54 : (largeSlice 54).all largeRun = true := by
  apply largeSolveSlice 54 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart55 : (largeSlice 55).all largeRun = true := by
  apply largeSolveSlice 55 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart56 : (largeSlice 56).all largeRun = true := by
  apply largeSolveSlice 56 23 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart57 : (largeSlice 57).all largeRun = true := by
  apply largeSolveSlice 57 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart58 : (largeSlice 58).all largeRun = true := by
  apply largeSolveSlice 58 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart59 : (largeSlice 59).all largeRun = true := by
  apply largeSolveSlice 59 13 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart60 : (largeSlice 60).all largeRun = true := by
  apply largeSolveSlice 60 15 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart61 : (largeSlice 61).all largeRun = true := by
  apply largeSolveSlice 61 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart62 : (largeSlice 62).all largeRun = true := by
  apply largeSolveSlice 62 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart63 : (largeSlice 63).all largeRun = true := by
  apply largeSolveSlice 63 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart64 : (largeSlice 64).all largeRun = true := by
  apply largeSolveSlice 64 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart65 : (largeSlice 65).all largeRun = true := by
  apply largeSolveSlice 65 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart66 : (largeSlice 66).all largeRun = true := by
  apply largeSolveSlice 66 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart67 : (largeSlice 67).all largeRun = true := by
  apply largeSolveSlice 67 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart68 : (largeSlice 68).all largeRun = true := by
  apply largeSolveSlice 68 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart69 : (largeSlice 69).all largeRun = true := by
  apply largeSolveSlice 69 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart70 : (largeSlice 70).all largeRun = true := by
  apply largeSolveSlice 70 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart71 : (largeSlice 71).all largeRun = true := by
  apply largeSolveSlice 71 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart72 : (largeSlice 72).all largeRun = true := by
  apply largeSolveSlice 72 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart73 : (largeSlice 73).all largeRun = true := by
  apply largeSolveSlice 73 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart74 : (largeSlice 74).all largeRun = true := by
  apply largeSolveSlice 74 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart75 : (largeSlice 75).all largeRun = true := by
  apply largeSolveSlice 75 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart76 : (largeSlice 76).all largeRun = true := by
  apply largeSolveSlice 76 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart77 : (largeSlice 77).all largeRun = true := by
  apply largeSolveSlice 77 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart78 : (largeSlice 78).all largeRun = true := by
  apply largeSolveSlice 78 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart79 : (largeSlice 79).all largeRun = true := by
  apply largeSolveSlice 79 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart80 : (largeSlice 80).all largeRun = true := by
  apply largeSolveSlice 80 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart81 : (largeSlice 81).all largeRun = true := by
  apply largeSolveSlice 81 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma largePart82 : (largeSlice 82).all largeRun = true := by
  apply largeSolveSlice 82 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag67662512127first : largeDepth1.all largeRun = true := by
  apply verifyBlocks _ _ 83 1 (by decide +kernel)
  intro i
  fin_cases i
  · exact largePart0
  · exact largePart1
  · exact largePart2
  · exact largePart3
  · exact largePart4
  · exact largePart5
  · exact largePart6
  · exact largePart7
  · exact largePart8
  · exact largePart9
  · exact largePart10
  · exact largePart11
  · exact largePart12
  · exact largePart13
  · exact largePart14
  · exact largePart15
  · exact largePart16
  · exact largePart17
  · exact largePart18
  · exact largePart19
  · exact largePart20
  · exact largePart21
  · exact largePart22
  · exact largePart23
  · exact largePart24
  · exact largePart25
  · exact largePart26
  · exact largePart27
  · exact largePart28
  · exact largePart29
  · exact largePart30
  · exact largePart31
  · exact largePart32
  · exact largePart33
  · exact largePart34
  · exact largePart35
  · exact largePart36
  · exact largePart37
  · exact largePart38
  · exact largePart39
  · exact largePart40
  · exact largePart41
  · exact largePart42
  · exact largePart43
  · exact largePart44
  · exact largePart45
  · exact largePart46
  · exact largePart47
  · exact largePart48
  · exact largePart49
  · exact largePart50
  · exact largePart51
  · exact largePart52
  · exact largePart53
  · exact largePart54
  · exact largePart55
  · exact largePart56
  · exact largePart57
  · exact largePart58
  · exact largePart59
  · exact largePart60
  · exact largePart61
  · exact largePart62
  · exact largePart63
  · exact largePart64
  · exact largePart65
  · exact largePart66
  · exact largePart67
  · exact largePart68
  · exact largePart69
  · exact largePart70
  · exact largePart71
  · exact largePart72
  · exact largePart73
  · exact largePart74
  · exact largePart75
  · exact largePart76
  · exact largePart77
  · exact largePart78
  · exact largePart79
  · exact largePart80
  · exact largePart81
  · exact largePart82
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag67662512127root : largeDepth0.all (fun s => !pruned hr67662512127 hc67662512127 67662512127 3234104929 64428407198 mask25 mask21 12 s.ls s.pz s.ws) = true := prunedExpand hr67662512127 hc67662512127 67662512127 3234104929 64428407198 mask25 mask21 9 largeDepth0 (by decide +kernel) (cachedFlat (f := largeRun) largeStoredOK (fun _ => rfl) ag67662512127first)
set_option maxHeartbeats 0 in
theorem numeric67662512127 (h0 : MinorBound 16244605 INP_ALL 9) (h1 : MinorBound 67645997055 INP_ALL 10) (h2 : MinorBound 67662512064 INP_ALL 10) (h3 : MinorBound 65514495869 INP_ALL 10) (h4 : MinorBound 65514495808 (inpA 3839) 9) (h5 : MinorBound 187245 INP_ALL 6) (h6 : MinorBound 11983680 INP_ALL 6) (h7 : MinorBound 15732540 INP_ALL 6) (h8 : MinorBound 16106189760 INP_ALL 6) (h9 : MinorBound 14913080 INP_ALL 7) (h10 : MinorBound 253821 INP_ALL 7) (h11 : MinorBound 15994749 INP_ALL 7) (h12 : MinorBound 33286125504 INP_ALL 7) (h13 : MinorBound 7722845 INP_ALL 7) (h14 : MinorBound 11983725 INP_ALL 7) (h15 : MinorBound 31146235712 INP_ALL 7) (h16 : MinorBound 46171077355 INP_ALL 8) (h17 : MinorBound 46182349504 INP_ALL 8) (h18 : MinorBound 62292233914 INP_ALL 8) (h19 : MinorBound 62292471424 INP_ALL 8) (h20 : MinorBound 33294251968 INP_ALL 8) (h21 : MinorBound 65514491965 INP_ALL 8) (h22 : MinorBound 15711995 INP_ALL 9) (h23 : MinorBound 46182349547 INP_ALL 9) (h24 : MinorBound 54774414579 INP_ALL 9) (h25 : MinorBound 62292471482 INP_ALL 9) : RootFree 67662512127 (inpA 3839) 12 [67645734912,16515072,258048,4032,63] := prunedRootS hr67662512127OK hc67662512127OK (show nodeOK 67662512127 3234104929 64428407198 mask25 mask21 mask22 12 [(16244605,10),(67645997055,11),(67662512064,11),(65514495869,11),(65514495808,10),(187245,7),(11983680,7),(15732540,7),(16106189760,7),(14913080,8),(253821,8),(15994749,8),(33286125504,8),(7722845,8),(11983725,8),(31146235712,8),(46171077355,9),(46182349504,9),(62292233914,9),(62292471424,9),(33294251968,9),(65514491965,9),(15711995,10),(46182349547,10),(54774414579,10),(62292471482,10)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) h0) (bc (liftAvail (by decide +kernel) h1) (bc (liftAvail (by decide +kernel) h2) (bc (liftAvail (by decide +kernel) h3) (bc (liftAvail (by decide +kernel) h4) (bc (liftAvail (by decide +kernel) h5) (bc (liftAvail (by decide +kernel) h6) (bc (liftAvail (by decide +kernel) h7) (bc (liftAvail (by decide +kernel) h8) (bc (liftAvail (by decide +kernel) h9) (bc (liftAvail (by decide +kernel) h10) (bc (liftAvail (by decide +kernel) h11) (bc (liftAvail (by decide +kernel) h12) (bc (liftAvail (by decide +kernel) h13) (bc (liftAvail (by decide +kernel) h14) (bc (liftAvail (by decide +kernel) h15) (bc (liftAvail (by decide +kernel) h16) (bc (liftAvail (by decide +kernel) h17) (bc (liftAvail (by decide +kernel) h18) (bc (liftAvail (by decide +kernel) h19) (bc (liftAvail (by decide +kernel) h20) (bc (liftAvail (by decide +kernel) h21) (bc (liftAvail (by decide +kernel) h22) (bc (liftAvail (by decide +kernel) h23) (bc (liftAvail (by decide +kernel) h24) (bc (liftAvail (by decide +kernel) h25) ball_nil)))))))))))))))))))))))))) ag67662512127root
def narrowSlice (i : Nat) := (narrowDepth1.drop i).take 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem narrowSolveSlice (i n : Nat) (hgoal : (narrowSlice i).all (fun s => !isGoalW 3506470945 s.ws) = true) (hlen : ((narrowSlice i).flatMap (kidsL 68702957631 mask18 mask13 9)).length ≤ n * 2)
    (h : ∀ j : Fin n, ((((narrowSlice i).flatMap (kidsL 68702957631 mask18 mask13 9)).drop (j.val * 2)).take 2).all narrowF2 = true) : (narrowSlice i).all narrowF1 = true :=
  expand_refute 68702957631 3506470945 65196486686 mask18 mask13 7 _ hgoal (verifyBlocks _ _ n 2 hlen h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart0 : (narrowSlice 0).all narrowF1 = true := by
  apply narrowSolveSlice 0 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart1 : (narrowSlice 1).all narrowF1 = true := by
  apply narrowSolveSlice 1 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart2 : (narrowSlice 2).all narrowF1 = true := by
  apply narrowSolveSlice 2 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart3 : (narrowSlice 3).all narrowF1 = true := by
  apply narrowSolveSlice 3 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart4 : (narrowSlice 4).all narrowF1 = true := by
  apply narrowSolveSlice 4 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart5 : (narrowSlice 5).all narrowF1 = true := by
  apply narrowSolveSlice 5 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart6 : (narrowSlice 6).all narrowF1 = true := by
  apply narrowSolveSlice 6 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart7 : (narrowSlice 7).all narrowF1 = true := by
  apply narrowSolveSlice 7 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart8 : (narrowSlice 8).all narrowF1 = true := by
  apply narrowSolveSlice 8 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart9 : (narrowSlice 9).all narrowF1 = true := by
  apply narrowSolveSlice 9 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart10 : (narrowSlice 10).all narrowF1 = true := by
  apply narrowSolveSlice 10 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart11 : (narrowSlice 11).all narrowF1 = true := by
  apply narrowSolveSlice 11 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart12 : (narrowSlice 12).all narrowF1 = true := by
  apply narrowSolveSlice 12 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart13 : (narrowSlice 13).all narrowF1 = true := by
  apply narrowSolveSlice 13 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart14 : (narrowSlice 14).all narrowF1 = true := by
  apply narrowSolveSlice 14 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart15 : (narrowSlice 15).all narrowF1 = true := by
  apply narrowSolveSlice 15 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart16 : (narrowSlice 16).all narrowF1 = true := by
  apply narrowSolveSlice 16 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart17 : (narrowSlice 17).all narrowF1 = true := by
  apply narrowSolveSlice 17 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart18 : (narrowSlice 18).all narrowF1 = true := by
  apply narrowSolveSlice 18 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart19 : (narrowSlice 19).all narrowF1 = true := by
  apply narrowSolveSlice 19 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart20 : (narrowSlice 20).all narrowF1 = true := by
  apply narrowSolveSlice 20 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma narrowPart21 : (narrowSlice 21).all narrowF1 = true := by
  apply narrowSolveSlice 21 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag68702957631first : narrowDepth1.all narrowF1 = true := by
  apply verifyBlocks _ _ 22 1 (by decide +kernel)
  intro i
  fin_cases i
  · exact narrowPart0
  · exact narrowPart1
  · exact narrowPart2
  · exact narrowPart3
  · exact narrowPart4
  · exact narrowPart5
  · exact narrowPart6
  · exact narrowPart7
  · exact narrowPart8
  · exact narrowPart9
  · exact narrowPart10
  · exact narrowPart11
  · exact narrowPart12
  · exact narrowPart13
  · exact narrowPart14
  · exact narrowPart15
  · exact narrowPart16
  · exact narrowPart17
  · exact narrowPart18
  · exact narrowPart19
  · exact narrowPart20
  · exact narrowPart21
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag68702957631root : narrowDepth0.all (fun s => !noptF 68702957631 3506470945 65196486686 mask18 mask13 11 s.ls s.pz s.ws) = true := expand_refute 68702957631 3506470945 65196486686 mask18 mask13 8 narrowDepth0 (by decide +kernel) (cachedFlat (f := narrowF1) narrowStoredOK (fun _ => rfl) ag68702957631first)
set_option maxHeartbeats 0 in
theorem numeric68702957631 (h0 : MinorBound 33806217247 (inpA 3823) 9) (h1 : MinorBound 59978772535 (inpA 3823) 9) (h2 : MinorBound 66521911357 (inpA 3823) 9) (h3 : MinorBound 1023660093 (inpA 3823) 8) (h4 : MinorBound 33806217216 (inpA 3823) 8) (h5 : MinorBound 67612434494 (inpA 3823) 9) (h6 : MinorBound 63250341946 (inpA 3823) 9) (h7 : MinorBound 419532825 INP_ALL 5) (h8 : MinorBound 688033833 INP_ALL 5) (h9 : MinorBound 11995754496 INP_ALL 5) (h10 : MinorBound 27263078400 INP_ALL 5) (h11 : MinorBound 46892494891 INP_ALL 7) : MinorBound 68702957631 (inpA 3823) 11 := prove_submatAS (show nodeOK 68702957631 3506470945 65196486686 mask18 mask13 0x8e59659618628a1861 11 [(33806217247,10),(59978772535,10),(66521911357,10),(1023660093,9),(33806217216,9),(67612434494,10),(63250341946,10),(419532825,6),(688033833,6),(11995754496,6),(27263078400,6),(46892494891,8)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) h0) (bc (liftAvail (by decide +kernel) h1) (bc (liftAvail (by decide +kernel) h2) (bc (liftAvail (by decide +kernel) h3) (bc (liftAvail (by decide +kernel) h4) (bc (liftAvail (by decide +kernel) h5) (bc (liftAvail (by decide +kernel) h6) (bc (liftAvail (by decide +kernel) h7) (bc (liftAvail (by decide +kernel) h8) (bc (liftAvail (by decide +kernel) h9) (bc (liftAvail (by decide +kernel) h10) (bc (liftAvail (by decide +kernel) h11) ball_nil)))))))))))) ag68702957631root
end Cert
namespace Cert
def fiveADepth0 : List St := ((mkInpwA 63366479611 3234104929 [(15179385,9),(46171077355,9),(46182349504,9),(62292233914,9),(62292471424,9),(15711995,10),(46182349547,10),(54774414579,10),(61218463353,10),(62292471482,10),(63351013115,10),(63366237947,10),(63366479552,10),(14913080,8),(170601,6),(233016,6),(6656025,6),(10918464,6),(14683704,6),(14909496,6),(14913024,6),(11811205131,6),(26850201600,6),(27917395584,6),(44023582761,6),(44034330624,6)] (inpA 3823)).sublists.filter (fun l => reqIn 63366479611 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,16515072,258048,4032,63] l && okRoot mask20 mask21 mask24 11 l)).map (fun l => ⟨0,Nat.sub mask24 (sumC l),l⟩)
def fiveAStored : List St := [⟨0,0x861861861861861861820820820820820820820,[⟨59,268435455,0x7001c007001c007001c007001c007001c007,268320760,0x7001c007001c007001c007001c007ffe3ff8,0x40041001000040000001000000000001001000,0,0x40041001000040000001000000000001001000⟩,⟨3776,0x3ffffffffff0000000,0x1800600180060018006001800600180060018,0x3fe7ff9ffe70000000,0x18006001800600180063fe7ff9ffe70060018,0x41001040040001000000000000000000000000,0,0x41001040040001000000000000000000000000⟩,⟨241664,0xfffc00000000000000000,0x1e007801e007801e007801e007801e007801e0,0xf87c00000000000000000,0x1e007801e007801e0f87c1e007801e007801e0,0x1000000000040000000000040000,0,0x1000000000040000000000040000⟩,⟨15466496,0x3ffffffffff000000000000000000000,0x60018006001800600180060018006001800600,0x39ffe7ff9ff000000000000000000000,0x60018039ffe7ff9ff180060018006001800600,0x1040040000000041000001000000000000040,0,0x1040040000000041000001000000000000040⟩,⟨63350767616,0x3ffffffc0000000000000000000000000000000,0x3800e003800e003800e003800e003800e003800,0x7ff1ffc0000000000000000000000000000000,0x7ff1fff800e003800e003800e003800e003800,0x1041041041040000000000040000001,0,0x1041041041040000000000040000001⟩,⟨1074008129,0xfffc0000003fff00000000003fff0003fff,0x2000800200080020008002000800200080020,0xff7c0000003fdf00000000003fdf0003fdf,0x20ff7c0200083fdf00800200083fdf0083fdf,0x40001041000040040000040000001040000,0,0x40001041000040040000040000001040000⟩,⟨2148016258,0x3fff00000000000000000000000000000000000,0x24909242490924249092424909242490924249,0x3db600000000000000000000000000000000000,0x3db609242490924249092424909242490924249,0x41001001041041041040000001000000000001,0,0x41001001041041041040000001000000000001⟩,⟨8592065032,0xfffc000fffc0000000000,0xc023008c023008c023008c023008c023008c02,0xcff4000cff40000000000,0xc023008c023008c02cff4c02cff4c023008c02,4398046511104,0,4398046511104⟩,⟨17184130064,0xfffc0000003fff00000000000000,0x108442110844211084421108442110844211084,0xbdec0000002f7b00000000000000,0x10844211084bded0844212f7b42110844211084,0x41000040000040001000000000001000001040,0,0x41000040000040001000000000001000001040⟩,⟨34368260128,0x3fff000000000000000000000fffc000,0x211084421108442110844211084421108442110,0x1eef0000000000000000000007bbc000,0x21108441eef8442110844211084421107bbe110,0x41040000001000000000000000000000000,0,0x41040000001000000000000000000000000⟩]⟩]
set_option maxHeartbeats 0 in
lemma fiveAStoredOK : fiveADepth0 = fiveAStored := by decide +kernel
def fiveADepth1 := fiveAStored.flatMap (kidsL 63366479611 mask20 mask21 10)
def fiveAF1 (s : St) := !noptF 63366479611 3234104929 60132374682 mask20 mask21 10 s.ls s.pz s.ws
def fiveAF2 (s : St) := !noptF 63366479611 3234104929 60132374682 mask20 mask21 9 s.ls s.pz s.ws
def fiveBDepth0 : List St := ((mkInpwA 64340868859 3506472545 [(46171077355,9),(63351013115,10),(64340865083,10),(170601,6),(233016,6),(419532825,6),(688033833,6),(939527736,6),(11811205131,6),(11995754496,6),(27263078400,6),(27917395584,6),(28353496704,6),(44023582761,6),(178923,7),(237177,7),(419534425,7),(956305017,7),(956534841,7),(11811205835,7),(11995755200,7),(27263080000,7),(28353603200,7),(28991141568,7),(29444015808,7),(29444124672,7)] (inpA 3831)).sublists.filter (fun l => reqIn 64340868859 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,258048,4032,63] l && okRoot mask19 mask21 mask23 11 l)).map (fun l => ⟨0,Nat.sub mask23 (sumC l),l⟩)
def fiveBStored : List St := [⟨0,0x861861861861861861861861861861861860820,[⟨59,1073741823,0x38007000e001c0038007000e001c0038007,1073512440,0x38007000e001c0038007000e001fffc7ff8,0x41041041000000000001041040000000000000,0,0x41041041000000000001041040000000000000⟩,⟨3776,0x7ffffffffffc0000000,0xc00180030006000c00180030006000c0018,0x7fe7ffcfff9c0000000,0xc00180030006000c7fe7ffcfff9c00c0018,0x40000000001000000040001041001040001000,0,0x40000000001000000040001041001040001000⟩,⟨241664,0x3fff8000000000000000000,0xf001e003c007800f001e003c007800f001e0,0x3f0f8000000000000000000,0xf001e003c00783f0f81e003c007800f001e0,0x1000000000040000001000000040000000000,0,0x1000000000040000001000000040000000000⟩,⟨989855744,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,0x40000040000041040040001000001040041,0,0x40000040000041040040001000001040041⟩,⟨63350767616,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0x1041041000000000041041040000,0,0x1041041000000000041041040000⟩,⟨1090523201,0x7fff0001fffc00000000001fffc0007fff,0x100020004000800100020004000800100020,0x7fdf0001ff7c00000000001ff7c0007fdf,0x107fdf0041ff7c01000200041ff7c0107fdf,0x1000000000000001040000040001000000,0,0x1000000000000001040000040001000000⟩,⟨2181046402,0x3fff8000000000000000000000000000000000,0x1248249049209241248249049209241248249,0x3edb0000000000000000000000000000000000,0x3edb0249049209241248249049209241248249,0x40001041040040001000041041040000,0,0x40001041040040001000041041040000⟩,⟨8724185608,0x3fff8000fffe00000000000,0xa01140228045008a01140228045008a011402,0x35fe8000d7fa00000000000,0xa0114022804500b5fe9402d7fa5008a011402,0,0,0⟩,⟨17448371216,0xfffe00000007fff000000000000000,0x10422084410882110422084410882110422084,0xbef600000005f7b000000000000000,0x10422084bef682110425f7b410882110422084,0x1040000001040000041001000040001,0,0x1040000001040000041001000040001⟩,⟨34896742432,1073709056,0x24884910922124424884910922124424884910,460816384,0x2488491092212442488491092212441b77c910,0x41041041040001000001041041000040000000,0,0x41041041040001000001041041000040000000⟩]⟩]
set_option maxHeartbeats 0 in
lemma fiveBStoredOK : fiveBDepth0 = fiveBStored := by decide +kernel
def fiveBDepth1 := fiveBStored.flatMap (kidsL 64340868859 mask19 mask21 10)
def fiveBF1 (s : St) := !noptF 64340868859 3506472545 60834396314 mask19 mask21 10 s.ls s.pz s.ws
def fiveBF2 (s : St) := !noptF 64340868859 3506472545 60834396314 mask19 mask21 9 s.ls s.pz s.ws
end Cert
namespace Cert
def fiveASlice (i : Nat) := (fiveADepth1.drop i).take 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fiveASolveSlice (i n : Nat) (hgoal : (fiveASlice i).all (fun s => !isGoalW 3234104929 s.ws) = true) (hlen : ((fiveASlice i).flatMap (kidsL 63366479611 mask20 mask21 9)).length ≤ n * 2)
    (h : ∀ j : Fin n, ((((fiveASlice i).flatMap (kidsL 63366479611 mask20 mask21 9)).drop (j.val * 2)).take 2).all fiveANext = true) : (fiveASlice i).all fiveARun = true :=
  prunedExpand hr63366479611 hc63366479611 63366479611 3234104929 60132374682 mask20 mask21 7 _ hgoal (verifyBlocks _ _ n 2 hlen h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart0 : (fiveASlice 0).all fiveARun = true := by
  apply fiveASolveSlice 0 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart1 : (fiveASlice 1).all fiveARun = true := by
  apply fiveASolveSlice 1 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart2 : (fiveASlice 2).all fiveARun = true := by
  apply fiveASolveSlice 2 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart3 : (fiveASlice 3).all fiveARun = true := by
  apply fiveASolveSlice 3 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart4 : (fiveASlice 4).all fiveARun = true := by
  apply fiveASolveSlice 4 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart5 : (fiveASlice 5).all fiveARun = true := by
  apply fiveASolveSlice 5 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart6 : (fiveASlice 6).all fiveARun = true := by
  apply fiveASolveSlice 6 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart7 : (fiveASlice 7).all fiveARun = true := by
  apply fiveASolveSlice 7 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart8 : (fiveASlice 8).all fiveARun = true := by
  apply fiveASolveSlice 8 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart9 : (fiveASlice 9).all fiveARun = true := by
  apply fiveASolveSlice 9 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart10 : (fiveASlice 10).all fiveARun = true := by
  apply fiveASolveSlice 10 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart11 : (fiveASlice 11).all fiveARun = true := by
  apply fiveASolveSlice 11 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart12 : (fiveASlice 12).all fiveARun = true := by
  apply fiveASolveSlice 12 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart13 : (fiveASlice 13).all fiveARun = true := by
  apply fiveASolveSlice 13 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart14 : (fiveASlice 14).all fiveARun = true := by
  apply fiveASolveSlice 14 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart15 : (fiveASlice 15).all fiveARun = true := by
  apply fiveASolveSlice 15 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart16 : (fiveASlice 16).all fiveARun = true := by
  apply fiveASolveSlice 16 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart17 : (fiveASlice 17).all fiveARun = true := by
  apply fiveASolveSlice 17 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart18 : (fiveASlice 18).all fiveARun = true := by
  apply fiveASolveSlice 18 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart19 : (fiveASlice 19).all fiveARun = true := by
  apply fiveASolveSlice 19 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart20 : (fiveASlice 20).all fiveARun = true := by
  apply fiveASolveSlice 20 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart21 : (fiveASlice 21).all fiveARun = true := by
  apply fiveASolveSlice 21 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart22 : (fiveASlice 22).all fiveARun = true := by
  apply fiveASolveSlice 22 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart23 : (fiveASlice 23).all fiveARun = true := by
  apply fiveASolveSlice 23 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart24 : (fiveASlice 24).all fiveARun = true := by
  apply fiveASolveSlice 24 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart25 : (fiveASlice 25).all fiveARun = true := by
  apply fiveASolveSlice 25 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart26 : (fiveASlice 26).all fiveARun = true := by
  apply fiveASolveSlice 26 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart27 : (fiveASlice 27).all fiveARun = true := by
  apply fiveASolveSlice 27 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart28 : (fiveASlice 28).all fiveARun = true := by
  apply fiveASolveSlice 28 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart29 : (fiveASlice 29).all fiveARun = true := by
  apply fiveASolveSlice 29 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart30 : (fiveASlice 30).all fiveARun = true := by
  apply fiveASolveSlice 30 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart31 : (fiveASlice 31).all fiveARun = true := by
  apply fiveASolveSlice 31 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart32 : (fiveASlice 32).all fiveARun = true := by
  apply fiveASolveSlice 32 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart33 : (fiveASlice 33).all fiveARun = true := by
  apply fiveASolveSlice 33 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart34 : (fiveASlice 34).all fiveARun = true := by
  apply fiveASolveSlice 34 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart35 : (fiveASlice 35).all fiveARun = true := by
  apply fiveASolveSlice 35 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart36 : (fiveASlice 36).all fiveARun = true := by
  apply fiveASolveSlice 36 0 (by decide +kernel) (by decide +kernel)
  intro j; exact Fin.elim0 j
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart37 : (fiveASlice 37).all fiveARun = true := by
  apply fiveASolveSlice 37 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart38 : (fiveASlice 38).all fiveARun = true := by
  apply fiveASolveSlice 38 0 (by decide +kernel) (by decide +kernel)
  intro j; exact Fin.elim0 j
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveAPart39 : (fiveASlice 39).all fiveARun = true := by
  apply fiveASolveSlice 39 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag63366479611first : fiveADepth1.all fiveARun = true := by
  apply verifyBlocks _ _ 40 1 (by decide +kernel)
  intro i
  fin_cases i
  · exact fiveAPart0
  · exact fiveAPart1
  · exact fiveAPart2
  · exact fiveAPart3
  · exact fiveAPart4
  · exact fiveAPart5
  · exact fiveAPart6
  · exact fiveAPart7
  · exact fiveAPart8
  · exact fiveAPart9
  · exact fiveAPart10
  · exact fiveAPart11
  · exact fiveAPart12
  · exact fiveAPart13
  · exact fiveAPart14
  · exact fiveAPart15
  · exact fiveAPart16
  · exact fiveAPart17
  · exact fiveAPart18
  · exact fiveAPart19
  · exact fiveAPart20
  · exact fiveAPart21
  · exact fiveAPart22
  · exact fiveAPart23
  · exact fiveAPart24
  · exact fiveAPart25
  · exact fiveAPart26
  · exact fiveAPart27
  · exact fiveAPart28
  · exact fiveAPart29
  · exact fiveAPart30
  · exact fiveAPart31
  · exact fiveAPart32
  · exact fiveAPart33
  · exact fiveAPart34
  · exact fiveAPart35
  · exact fiveAPart36
  · exact fiveAPart37
  · exact fiveAPart38
  · exact fiveAPart39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag63366479611root : fiveADepth0.all (fun s => !pruned hr63366479611 hc63366479611 63366479611 3234104929 60132374682 mask20 mask21 11 s.ls s.pz s.ws) = true := prunedExpand hr63366479611 hc63366479611 63366479611 3234104929 60132374682 mask20 mask21 8 fiveADepth0 (by decide +kernel) (cachedFlat (f := fiveARun) fiveAStoredOK (fun _ => rfl) ag63366479611first)
set_option maxHeartbeats 0 in
theorem numeric63366479611 (h0 : MinorBound 15179385 INP_ALL 8) (h1 : MinorBound 46171077355 INP_ALL 8) (h2 : MinorBound 46182349504 INP_ALL 8) (h3 : MinorBound 62292233914 INP_ALL 8) (h4 : MinorBound 62292471424 INP_ALL 8) (h5 : MinorBound 15711995 INP_ALL 9) (h6 : MinorBound 46182349547 INP_ALL 9) (h7 : MinorBound 54774414579 INP_ALL 9) (h8 : MinorBound 61218463353 INP_ALL 9) (h9 : MinorBound 62292471482 INP_ALL 9) (h10 : MinorBound 63351013115 INP_ALL 9) (h11 : MinorBound 63366237947 INP_ALL 9) (h12 : MinorBound 63366479552 INP_ALL 9) (h13 : MinorBound 14913080 INP_ALL 7) (h14 : MinorBound 170601 INP_ALL 5) (h15 : MinorBound 233016 INP_ALL 5) (h16 : MinorBound 6656025 INP_ALL 5) (h17 : MinorBound 10918464 INP_ALL 5) (h18 : MinorBound 14683704 INP_ALL 5) (h19 : MinorBound 14909496 INP_ALL 5) (h20 : MinorBound 14913024 INP_ALL 5) (h21 : MinorBound 11811205131 INP_ALL 5) (h22 : MinorBound 26850201600 INP_ALL 5) (h23 : MinorBound 27917395584 INP_ALL 5) (h24 : MinorBound 44023582761 INP_ALL 5) (h25 : MinorBound 44034330624 INP_ALL 5) : RootFree 63366479611 (inpA 3823) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,16515072,258048,4032,63] := prunedRootS hr63366479611OK hc63366479611OK (show nodeOK 63366479611 3234104929 60132374682 mask20 mask21 mask24 11 [(15179385,9),(46171077355,9),(46182349504,9),(62292233914,9),(62292471424,9),(15711995,10),(46182349547,10),(54774414579,10),(61218463353,10),(62292471482,10),(63351013115,10),(63366237947,10),(63366479552,10),(14913080,8),(170601,6),(233016,6),(6656025,6),(10918464,6),(14683704,6),(14909496,6),(14913024,6),(11811205131,6),(26850201600,6),(27917395584,6),(44023582761,6),(44034330624,6)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) h0) (bc (liftAvail (by decide +kernel) h1) (bc (liftAvail (by decide +kernel) h2) (bc (liftAvail (by decide +kernel) h3) (bc (liftAvail (by decide +kernel) h4) (bc (liftAvail (by decide +kernel) h5) (bc (liftAvail (by decide +kernel) h6) (bc (liftAvail (by decide +kernel) h7) (bc (liftAvail (by decide +kernel) h8) (bc (liftAvail (by decide +kernel) h9) (bc (liftAvail (by decide +kernel) h10) (bc (liftAvail (by decide +kernel) h11) (bc (liftAvail (by decide +kernel) h12) (bc (liftAvail (by decide +kernel) h13) (bc (liftAvail (by decide +kernel) h14) (bc (liftAvail (by decide +kernel) h15) (bc (liftAvail (by decide +kernel) h16) (bc (liftAvail (by decide +kernel) h17) (bc (liftAvail (by decide +kernel) h18) (bc (liftAvail (by decide +kernel) h19) (bc (liftAvail (by decide +kernel) h20) (bc (liftAvail (by decide +kernel) h21) (bc (liftAvail (by decide +kernel) h22) (bc (liftAvail (by decide +kernel) h23) (bc (liftAvail (by decide +kernel) h24) (bc (liftAvail (by decide +kernel) h25) ball_nil)))))))))))))))))))))))))) ag63366479611root
def fiveBSlice (i : Nat) := (fiveBDepth1.drop i).take 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fiveBSolveSlice (i n : Nat) (hgoal : (fiveBSlice i).all (fun s => !isGoalW 3506472545 s.ws) = true) (hlen : ((fiveBSlice i).flatMap (kidsL 64340868859 mask19 mask21 9)).length ≤ n * 2)
    (h : ∀ j : Fin n, ((((fiveBSlice i).flatMap (kidsL 64340868859 mask19 mask21 9)).drop (j.val * 2)).take 2).all fiveBNext = true) : (fiveBSlice i).all fiveBRun = true :=
  prunedExpand hr64340868859 hc64340868859 64340868859 3506472545 60834396314 mask19 mask21 7 _ hgoal (verifyBlocks _ _ n 2 hlen h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart0 : (fiveBSlice 0).all fiveBRun = true := by
  apply fiveBSolveSlice 0 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart1 : (fiveBSlice 1).all fiveBRun = true := by
  apply fiveBSolveSlice 1 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart2 : (fiveBSlice 2).all fiveBRun = true := by
  apply fiveBSolveSlice 2 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart3 : (fiveBSlice 3).all fiveBRun = true := by
  apply fiveBSolveSlice 3 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart4 : (fiveBSlice 4).all fiveBRun = true := by
  apply fiveBSolveSlice 4 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart5 : (fiveBSlice 5).all fiveBRun = true := by
  apply fiveBSolveSlice 5 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart6 : (fiveBSlice 6).all fiveBRun = true := by
  apply fiveBSolveSlice 6 19 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart7 : (fiveBSlice 7).all fiveBRun = true := by
  apply fiveBSolveSlice 7 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart8 : (fiveBSlice 8).all fiveBRun = true := by
  apply fiveBSolveSlice 8 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart9 : (fiveBSlice 9).all fiveBRun = true := by
  apply fiveBSolveSlice 9 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart10 : (fiveBSlice 10).all fiveBRun = true := by
  apply fiveBSolveSlice 10 15 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart11 : (fiveBSlice 11).all fiveBRun = true := by
  apply fiveBSolveSlice 11 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart12 : (fiveBSlice 12).all fiveBRun = true := by
  apply fiveBSolveSlice 12 14 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart13 : (fiveBSlice 13).all fiveBRun = true := by
  apply fiveBSolveSlice 13 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart14 : (fiveBSlice 14).all fiveBRun = true := by
  apply fiveBSolveSlice 14 15 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart15 : (fiveBSlice 15).all fiveBRun = true := by
  apply fiveBSolveSlice 15 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart16 : (fiveBSlice 16).all fiveBRun = true := by
  apply fiveBSolveSlice 16 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart17 : (fiveBSlice 17).all fiveBRun = true := by
  apply fiveBSolveSlice 17 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart18 : (fiveBSlice 18).all fiveBRun = true := by
  apply fiveBSolveSlice 18 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart19 : (fiveBSlice 19).all fiveBRun = true := by
  apply fiveBSolveSlice 19 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart20 : (fiveBSlice 20).all fiveBRun = true := by
  apply fiveBSolveSlice 20 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart21 : (fiveBSlice 21).all fiveBRun = true := by
  apply fiveBSolveSlice 21 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart22 : (fiveBSlice 22).all fiveBRun = true := by
  apply fiveBSolveSlice 22 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart23 : (fiveBSlice 23).all fiveBRun = true := by
  apply fiveBSolveSlice 23 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart24 : (fiveBSlice 24).all fiveBRun = true := by
  apply fiveBSolveSlice 24 21 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart25 : (fiveBSlice 25).all fiveBRun = true := by
  apply fiveBSolveSlice 25 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart26 : (fiveBSlice 26).all fiveBRun = true := by
  apply fiveBSolveSlice 26 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart27 : (fiveBSlice 27).all fiveBRun = true := by
  apply fiveBSolveSlice 27 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart28 : (fiveBSlice 28).all fiveBRun = true := by
  apply fiveBSolveSlice 28 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart29 : (fiveBSlice 29).all fiveBRun = true := by
  apply fiveBSolveSlice 29 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart30 : (fiveBSlice 30).all fiveBRun = true := by
  apply fiveBSolveSlice 30 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart31 : (fiveBSlice 31).all fiveBRun = true := by
  apply fiveBSolveSlice 31 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart32 : (fiveBSlice 32).all fiveBRun = true := by
  apply fiveBSolveSlice 32 19 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart33 : (fiveBSlice 33).all fiveBRun = true := by
  apply fiveBSolveSlice 33 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart34 : (fiveBSlice 34).all fiveBRun = true := by
  apply fiveBSolveSlice 34 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart35 : (fiveBSlice 35).all fiveBRun = true := by
  apply fiveBSolveSlice 35 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart36 : (fiveBSlice 36).all fiveBRun = true := by
  apply fiveBSolveSlice 36 19 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart37 : (fiveBSlice 37).all fiveBRun = true := by
  apply fiveBSolveSlice 37 8 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart38 : (fiveBSlice 38).all fiveBRun = true := by
  apply fiveBSolveSlice 38 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart39 : (fiveBSlice 39).all fiveBRun = true := by
  apply fiveBSolveSlice 39 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart40 : (fiveBSlice 40).all fiveBRun = true := by
  apply fiveBSolveSlice 40 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart41 : (fiveBSlice 41).all fiveBRun = true := by
  apply fiveBSolveSlice 41 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart42 : (fiveBSlice 42).all fiveBRun = true := by
  apply fiveBSolveSlice 42 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart43 : (fiveBSlice 43).all fiveBRun = true := by
  apply fiveBSolveSlice 43 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart44 : (fiveBSlice 44).all fiveBRun = true := by
  apply fiveBSolveSlice 44 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart45 : (fiveBSlice 45).all fiveBRun = true := by
  apply fiveBSolveSlice 45 17 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart46 : (fiveBSlice 46).all fiveBRun = true := by
  apply fiveBSolveSlice 46 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart47 : (fiveBSlice 47).all fiveBRun = true := by
  apply fiveBSolveSlice 47 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart48 : (fiveBSlice 48).all fiveBRun = true := by
  apply fiveBSolveSlice 48 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart49 : (fiveBSlice 49).all fiveBRun = true := by
  apply fiveBSolveSlice 49 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart50 : (fiveBSlice 50).all fiveBRun = true := by
  apply fiveBSolveSlice 50 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart51 : (fiveBSlice 51).all fiveBRun = true := by
  apply fiveBSolveSlice 51 11 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart52 : (fiveBSlice 52).all fiveBRun = true := by
  apply fiveBSolveSlice 52 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart53 : (fiveBSlice 53).all fiveBRun = true := by
  apply fiveBSolveSlice 53 21 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart54 : (fiveBSlice 54).all fiveBRun = true := by
  apply fiveBSolveSlice 54 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart55 : (fiveBSlice 55).all fiveBRun = true := by
  apply fiveBSolveSlice 55 16 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart56 : (fiveBSlice 56).all fiveBRun = true := by
  apply fiveBSolveSlice 56 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart57 : (fiveBSlice 57).all fiveBRun = true := by
  apply fiveBSolveSlice 57 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart58 : (fiveBSlice 58).all fiveBRun = true := by
  apply fiveBSolveSlice 58 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart59 : (fiveBSlice 59).all fiveBRun = true := by
  apply fiveBSolveSlice 59 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart60 : (fiveBSlice 60).all fiveBRun = true := by
  apply fiveBSolveSlice 60 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart61 : (fiveBSlice 61).all fiveBRun = true := by
  apply fiveBSolveSlice 61 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart62 : (fiveBSlice 62).all fiveBRun = true := by
  apply fiveBSolveSlice 62 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart63 : (fiveBSlice 63).all fiveBRun = true := by
  apply fiveBSolveSlice 63 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart64 : (fiveBSlice 64).all fiveBRun = true := by
  apply fiveBSolveSlice 64 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart65 : (fiveBSlice 65).all fiveBRun = true := by
  apply fiveBSolveSlice 65 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart66 : (fiveBSlice 66).all fiveBRun = true := by
  apply fiveBSolveSlice 66 0 (by decide +kernel) (by decide +kernel)
  intro j; exact Fin.elim0 j
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart67 : (fiveBSlice 67).all fiveBRun = true := by
  apply fiveBSolveSlice 67 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart68 : (fiveBSlice 68).all fiveBRun = true := by
  apply fiveBSolveSlice 68 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart69 : (fiveBSlice 69).all fiveBRun = true := by
  apply fiveBSolveSlice 69 6 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart70 : (fiveBSlice 70).all fiveBRun = true := by
  apply fiveBSolveSlice 70 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart71 : (fiveBSlice 71).all fiveBRun = true := by
  apply fiveBSolveSlice 71 2 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart72 : (fiveBSlice 72).all fiveBRun = true := by
  apply fiveBSolveSlice 72 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart73 : (fiveBSlice 73).all fiveBRun = true := by
  apply fiveBSolveSlice 73 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart74 : (fiveBSlice 74).all fiveBRun = true := by
  apply fiveBSolveSlice 74 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart75 : (fiveBSlice 75).all fiveBRun = true := by
  apply fiveBSolveSlice 75 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart76 : (fiveBSlice 76).all fiveBRun = true := by
  apply fiveBSolveSlice 76 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart77 : (fiveBSlice 77).all fiveBRun = true := by
  apply fiveBSolveSlice 77 0 (by decide +kernel) (by decide +kernel)
  intro j; exact Fin.elim0 j
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart78 : (fiveBSlice 78).all fiveBRun = true := by
  apply fiveBSolveSlice 78 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart79 : (fiveBSlice 79).all fiveBRun = true := by
  apply fiveBSolveSlice 79 12 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart80 : (fiveBSlice 80).all fiveBRun = true := by
  apply fiveBSolveSlice 80 9 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart81 : (fiveBSlice 81).all fiveBRun = true := by
  apply fiveBSolveSlice 81 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart82 : (fiveBSlice 82).all fiveBRun = true := by
  apply fiveBSolveSlice 82 7 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart83 : (fiveBSlice 83).all fiveBRun = true := by
  apply fiveBSolveSlice 83 4 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart84 : (fiveBSlice 84).all fiveBRun = true := by
  apply fiveBSolveSlice 84 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart85 : (fiveBSlice 85).all fiveBRun = true := by
  apply fiveBSolveSlice 85 5 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart86 : (fiveBSlice 86).all fiveBRun = true := by
  apply fiveBSolveSlice 86 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart87 : (fiveBSlice 87).all fiveBRun = true := by
  apply fiveBSolveSlice 87 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart88 : (fiveBSlice 88).all fiveBRun = true := by
  apply fiveBSolveSlice 88 1 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart89 : (fiveBSlice 89).all fiveBRun = true := by
  apply fiveBSolveSlice 89 10 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart90 : (fiveBSlice 90).all fiveBRun = true := by
  apply fiveBSolveSlice 90 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart91 : (fiveBSlice 91).all fiveBRun = true := by
  apply fiveBSolveSlice 91 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart92 : (fiveBSlice 92).all fiveBRun = true := by
  apply fiveBSolveSlice 92 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart93 : (fiveBSlice 93).all fiveBRun = true := by
  apply fiveBSolveSlice 93 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma fiveBPart94 : (fiveBSlice 94).all fiveBRun = true := by
  apply fiveBSolveSlice 94 3 (by decide +kernel) (by decide +kernel)
  intro j; fin_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag64340868859first : fiveBDepth1.all fiveBRun = true := by
  apply verifyBlocks _ _ 95 1 (by decide +kernel)
  intro i
  fin_cases i
  · exact fiveBPart0
  · exact fiveBPart1
  · exact fiveBPart2
  · exact fiveBPart3
  · exact fiveBPart4
  · exact fiveBPart5
  · exact fiveBPart6
  · exact fiveBPart7
  · exact fiveBPart8
  · exact fiveBPart9
  · exact fiveBPart10
  · exact fiveBPart11
  · exact fiveBPart12
  · exact fiveBPart13
  · exact fiveBPart14
  · exact fiveBPart15
  · exact fiveBPart16
  · exact fiveBPart17
  · exact fiveBPart18
  · exact fiveBPart19
  · exact fiveBPart20
  · exact fiveBPart21
  · exact fiveBPart22
  · exact fiveBPart23
  · exact fiveBPart24
  · exact fiveBPart25
  · exact fiveBPart26
  · exact fiveBPart27
  · exact fiveBPart28
  · exact fiveBPart29
  · exact fiveBPart30
  · exact fiveBPart31
  · exact fiveBPart32
  · exact fiveBPart33
  · exact fiveBPart34
  · exact fiveBPart35
  · exact fiveBPart36
  · exact fiveBPart37
  · exact fiveBPart38
  · exact fiveBPart39
  · exact fiveBPart40
  · exact fiveBPart41
  · exact fiveBPart42
  · exact fiveBPart43
  · exact fiveBPart44
  · exact fiveBPart45
  · exact fiveBPart46
  · exact fiveBPart47
  · exact fiveBPart48
  · exact fiveBPart49
  · exact fiveBPart50
  · exact fiveBPart51
  · exact fiveBPart52
  · exact fiveBPart53
  · exact fiveBPart54
  · exact fiveBPart55
  · exact fiveBPart56
  · exact fiveBPart57
  · exact fiveBPart58
  · exact fiveBPart59
  · exact fiveBPart60
  · exact fiveBPart61
  · exact fiveBPart62
  · exact fiveBPart63
  · exact fiveBPart64
  · exact fiveBPart65
  · exact fiveBPart66
  · exact fiveBPart67
  · exact fiveBPart68
  · exact fiveBPart69
  · exact fiveBPart70
  · exact fiveBPart71
  · exact fiveBPart72
  · exact fiveBPart73
  · exact fiveBPart74
  · exact fiveBPart75
  · exact fiveBPart76
  · exact fiveBPart77
  · exact fiveBPart78
  · exact fiveBPart79
  · exact fiveBPart80
  · exact fiveBPart81
  · exact fiveBPart82
  · exact fiveBPart83
  · exact fiveBPart84
  · exact fiveBPart85
  · exact fiveBPart86
  · exact fiveBPart87
  · exact fiveBPart88
  · exact fiveBPart89
  · exact fiveBPart90
  · exact fiveBPart91
  · exact fiveBPart92
  · exact fiveBPart93
  · exact fiveBPart94
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ag64340868859root : fiveBDepth0.all (fun s => !pruned hr64340868859 hc64340868859 64340868859 3506472545 60834396314 mask19 mask21 11 s.ls s.pz s.ws) = true := prunedExpand hr64340868859 hc64340868859 64340868859 3506472545 60834396314 mask19 mask21 8 fiveBDepth0 (by decide +kernel) (cachedFlat (f := fiveBRun) fiveBStoredOK (fun _ => rfl) ag64340868859first)
set_option maxHeartbeats 0 in
theorem numeric64340868859 (h0 : MinorBound 46171077355 INP_ALL 8) (h1 : MinorBound 63351013115 INP_ALL 9) (h2 : MinorBound 64340865083 INP_ALL 9) (h3 : MinorBound 170601 INP_ALL 5) (h4 : MinorBound 233016 INP_ALL 5) (h5 : MinorBound 419532825 INP_ALL 5) (h6 : MinorBound 688033833 INP_ALL 5) (h7 : MinorBound 939527736 INP_ALL 5) (h8 : MinorBound 11811205131 INP_ALL 5) (h9 : MinorBound 11995754496 INP_ALL 5) (h10 : MinorBound 27263078400 INP_ALL 5) (h11 : MinorBound 27917395584 INP_ALL 5) (h12 : MinorBound 28353496704 INP_ALL 5) (h13 : MinorBound 44023582761 INP_ALL 5) (h14 : MinorBound 178923 INP_ALL 6) (h15 : MinorBound 237177 INP_ALL 6) (h16 : MinorBound 419534425 INP_ALL 6) (h17 : MinorBound 956305017 INP_ALL 6) (h18 : MinorBound 956534841 INP_ALL 6) (h19 : MinorBound 11811205835 INP_ALL 6) (h20 : MinorBound 11995755200 INP_ALL 6) (h21 : MinorBound 27263080000 INP_ALL 6) (h22 : MinorBound 28353603200 INP_ALL 6) (h23 : MinorBound 28991141568 INP_ALL 6) (h24 : MinorBound 29444015808 INP_ALL 6) (h25 : MinorBound 29444124672 INP_ALL 6) : RootFree 64340868859 (inpA 3831) 11 [34905131040,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,258048,4032,63] := prunedRootS hr64340868859OK hc64340868859OK (show nodeOK 64340868859 3506472545 60834396314 mask19 mask21 mask23 11 [(46171077355,9),(63351013115,10),(64340865083,10),(170601,6),(233016,6),(419532825,6),(688033833,6),(939527736,6),(11811205131,6),(11995754496,6),(27263078400,6),(27917395584,6),(28353496704,6),(44023582761,6),(178923,7),(237177,7),(419534425,7),(956305017,7),(956534841,7),(11811205835,7),(11995755200,7),(27263080000,7),(28353603200,7),(28991141568,7),(29444015808,7),(29444124672,7)] = true by decide +kernel) (bc (liftAvail (by decide +kernel) h0) (bc (liftAvail (by decide +kernel) h1) (bc (liftAvail (by decide +kernel) h2) (bc (liftAvail (by decide +kernel) h3) (bc (liftAvail (by decide +kernel) h4) (bc (liftAvail (by decide +kernel) h5) (bc (liftAvail (by decide +kernel) h6) (bc (liftAvail (by decide +kernel) h7) (bc (liftAvail (by decide +kernel) h8) (bc (liftAvail (by decide +kernel) h9) (bc (liftAvail (by decide +kernel) h10) (bc (liftAvail (by decide +kernel) h11) (bc (liftAvail (by decide +kernel) h12) (bc (liftAvail (by decide +kernel) h13) (bc (liftAvail (by decide +kernel) h14) (bc (liftAvail (by decide +kernel) h15) (bc (liftAvail (by decide +kernel) h16) (bc (liftAvail (by decide +kernel) h17) (bc (liftAvail (by decide +kernel) h18) (bc (liftAvail (by decide +kernel) h19) (bc (liftAvail (by decide +kernel) h20) (bc (liftAvail (by decide +kernel) h21) (bc (liftAvail (by decide +kernel) h22) (bc (liftAvail (by decide +kernel) h23) (bc (liftAvail (by decide +kernel) h24) (bc (liftAvail (by decide +kernel) h25) ball_nil)))))))))))))))))))))))))) ag64340868859root
end Cert
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def C : Circuit := ⟨[⟨.or, [6, 11]⟩,⟨.or, [1, 4]⟩,⟨.or, [2, 6]⟩,⟨.or, [1, 12]⟩,⟨.or, [10, 14]⟩,⟨.or, [3, 9]⟩,⟨.or, [13, 17]⟩,⟨.or, [0, 17]⟩,⟨.or, [6, 7]⟩,⟨.and, [16, 18]⟩,⟨.and, [15, 19]⟩,⟨.and, [5, 20]⟩,⟨.or, [21, 22]⟩,⟨.or, [24, 23]⟩], 25⟩
def G (i j : Fin 6) := (Nat.testBit 3519317601 (6 * i.val + j.val))
theorem upper : FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧ C.size = 14 ∧ PEqualNP.Represents.Represents G C := by
  refine ⟨?_,?_,rfl,?_⟩
  · intro g hg
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · show ∀ j, j < C.gates.length → ∀ i ∈ (NestedCover.gateAt C j).inputs, i < 12+j
    have h : ∀ j : Fin C.gates.length, (NestedCover.gateAt C j.val).inputs.all (fun i => decide (i < 12+j.val)) := by decide +kernel
    intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)
  · unfold PEqualNP.Represents.Represents
    decide +kernel
end Witness
namespace Cert
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem generalFiveA : MinorBound 63366479611 INP_ALL 11 := treeFull63366479611 (a2 := (liftAvail (by decide +kernel) ac46171077355a3822v10)) (a7 := (liftAvail (by decide +kernel) ac62292471482a2799v11)) (a3 := (liftAvail (by decide +kernel) ac46171077355a3821v10)) (a0 := (liftAvail (by decide +kernel) ac46171077355a3819v10)) (a4 := (liftAvail (by decide +kernel) ac46182349504a3815v10)) (a1 := (liftAvail (by decide +kernel) ac46171077355a3791v10)) (a9 := (liftAvail (by decide +kernel) ac46171077355a3759v10)) (a11 := (liftAvail (by decide +kernel) ac62277267130a3703v10)) (a8 := (liftAvail (by decide +kernel) ac46171077355a3311v10)) (a10 := (liftAvail (by decide +kernel) ac62277267130a1775v10)) (res63366479611a3823 := (numeric63366479611 n15179385 n46171077355 n46182349504 n62292233914 n62292471424 cut15711995a4095v10 cut46182349547a4095v10 cut54774414579a4095v10 cut61218463353a4095v10 cut62292471482a4095v10 cut63351013115a4095v10 cut63366237947a4095v10 cut63366479552a4095v10 n14913080 n170601 n233016 n6656025 n10918464 n14683704 n14909496 n14913024 n11811205131 n26850201600 n27917395584 n44023582761 n44034330624))
set_option maxHeartbeats 0 in
theorem generalFiveB : MinorBound 64340868859 INP_ALL 11 := treeFull64340868859 (a2 := (liftAvail (by decide +kernel) ac46171077355a3822v10)) (a5 := (liftAvail (by decide +kernel) ac63250341946a2807v10)) (a3 := (liftAvail (by decide +kernel) ac46171077355a3821v10)) (a13 := (liftAvail (by decide +kernel) ac29444126427a2805v11)) (a0 := (liftAvail (by decide +kernel) ac46171077355a3819v10)) (a12 := (liftAvail (by decide +kernel) ac55616679987a3751v10)) (a6 := (liftAvail (by decide +kernel) ac63250341946a3815v10)) (a1 := (liftAvail (by decide +kernel) ac46171077355a3791v10)) (a9 := (liftAvail (by decide +kernel) ac46171077355a3759v10)) (a11 := (liftAvail (by decide +kernel) ac62277267130a3703v10)) (a8 := (liftAvail (by decide +kernel) ac46171077355a3311v10)) (a10 := (liftAvail (by decide +kernel) ac62277267130a1775v10)) (res64340868859a3831 := (numeric64340868859 n46171077355 cut63351013115a4095v10 cut64340865083a4095v10 n170601 n233016 n419532825 n688033833 n939527736 n11811205131 n11995754496 n27263078400 n27917395584 n28353496704 n44023582761 n178923 n237177 n419534425 n956305017 n956534841 n11811205835 n11995755200 n27263080000 n28353603200 n28991141568 n29444015808 n29444124672))
set_option maxRecDepth 100000 in
theorem allMasks : SubRefute 68719476735 13 := targetViaSeven generalFiveA generalFiveB cut1023663997a3838v11 cut16244605a3837v11 cut1039650877a3835v11 cut16244605a3831v11 cut33294251968a3807v11 (lastSmallPair (numeric68702957631 ex33806217247a3823v10 ex59978772535a3823v10 ex66521911357a3823v10 ex1023660093a3823v9 ex33806217216a3823v9 ex67612434494a3823v10 ex63250341946a3823v10 n419532825 n688033833 n11995754496 n27263078400 n46892494891) (sparseParent ex50466061295a3838v11 cut16244605a3837v11 ex65514495808a3835v11 cut16244605a3831v11 cut33294251968a3807v11 (numeric67662512127 ex16244605a4095v10 ex67645997055a4095v11 ex67662512064a4095v11 ex65514495869a4095v11 ex65514495808a3839v10 n187245 n11983680 n15732540 n16106189760 n14913080 n253821 n15994749 n33286125504 n7722845 n11983725 n31146235712 n46171077355 n46182349504 n62292233914 n62292471424 n33294251968 n65514491965 cut15711995a4095v10 cut46182349547a4095v10 cut54774414579a4095v10 cut62292471482a4095v10)))
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3519317601 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  exact allMasks hb

end Cert
end PEqualNP.Outside.V_meta_125286__k14

theorem PEqualNP.Outside.V_meta_125286__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3519317601 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3519317601 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  obtain ⟨hb, he, hs, hf⟩ := PEqualNP.Outside.V_meta_125286__k14.Witness.upper
  refine ⟨⟨PEqualNP.Outside.V_meta_125286__k14.Witness.C, hb, he, le_of_eq hs, hf⟩, ?_⟩
  intro C hfan _ hrep
  by_contra h
  exact PEqualNP.Outside.V_meta_125286__k14.Cert.refute_core C (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2⟩) (by omega) hrep
