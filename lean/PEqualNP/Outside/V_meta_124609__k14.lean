import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124609__k14.Search

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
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
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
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
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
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
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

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

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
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

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

namespace ReadOnce605
structure Witness where
  a : Nat
  b : Nat
  p : Nat
  n : Nat
  m1 : Nat
  q1 : Nat
  m2 : Nat
  q2 : Nat

def onlyWire (ws : List W) (a p n : Nat) : Bool :=
  ws.all fun w => Nat.beq w.tt a || !(w.tt.testBit p && !w.tt.testBit n)

def validate (t : Nat) (ws : List W) (w : Witness) : Bool :=
  !(Nat.beq w.a w.b) && t.testBit w.p && !t.testBit w.n &&
  !t.testBit w.m1 && t.testBit w.q1 && !t.testBit w.m2 && t.testBit w.q2 &&
  onlyWire ws w.a w.p w.m1 && onlyWire ws w.a w.q1 w.n &&
  onlyWire ws w.b w.p w.m2 && onlyWire ws w.b w.q2 w.n

structure Layout where
  width : Nat
  low : Nat
  high : Nat
  col : Nat
  rowLut : Nat
  colLut : Nat
  height : Nat

def atlas (m : Nat) : Layout :=
  if m == 68719476735 then ⟨0x16,0x3fffff,0x80000200000800002000008000020000080000200000800002000008000020000080000200000,0x400001000004000010000040000100000400001000004000010000040000100000400001,0x7195d65134913cc2c9142,0x8e28607de75b69855038d2881c6103040,0xe⟩ else
  if m == 66537906045 then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x7175944913cc2c9142,0x8e286079d6da61540e2881840c0,0xc⟩ else
  if m == 51266911215 then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x6575134913cc2c9142,0x8e181f79d6da61538d207183040,0xc⟩ else
  if m == 1073741823 then ⟨0x10,0xffff,0x80008000800080008000800080008000800080008000800080008000,0x10001000100010001000100010001000100010001000100010001,0x7195d65134913cc2c9142,0x75b69855038d2881c6103040,0xe⟩ else
  if m == 1039654781 then ⟨0xd,0x1fff,0x800400200100080040020010008004002001000,0x800400200100080040020010008004002001,0x7175944913cc2c9142,0x1d6da61540e2881840c0,0xc⟩ else
  if m == 801045487 then ⟨0xd,0x1fff,0x800400200100080040020010008004002001000,0x800400200100080040020010008004002001,0x6575134913cc2c9142,0x1d6da61538d207183040,0xc⟩ else
  if m == 494262109 then ⟨0xc,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x7165123cc242,0x6da61540e2881840c0,0x8⟩ else
  if m == 62174764665 then ⟨0xe,0x3fff,0x80020008002000800200080020008002000,0x40010004001000400100040010004001,0x71759244f30b245,0x8e285e75b61540a1840c0,0xa⟩ else
  if m == 68719472703 then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x7195d65134913cc142,0x8e28607de75b69855038d103040,0xc⟩ else
  if m == 64356335355 then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x7195d64d244f30b245,0x8e285f79d6d855034a1c6103040,0xc⟩ else
  if m == 654471207 then ⟨0x7,0x7f,0x408102040,0x10204081,0x1944c142,0x1d69838d040,0x5⟩ else
  if m == 12247086 then ⟨0x5,0x1f,0x421084210,0x42108421,0x1751344f142,0x1538d0c1,0x7⟩ else
  if m == 11799405 then ⟨0x5,0x1f,0x421084210,0x42108421,0x175122c9142,0x152060c0,0x7⟩ else
  if m == 187245 then ⟨0x5,0x1f,0x421084210,0x42108421,0x113cc2c9142,0xe2060c0,0x7⟩ else
  if m == 835129393 then ⟨0x5,0x1f,0x421084210,0x42108421,0x1c5d6491305,0x1d610100,0x7⟩ else
  if m == 3461965 then ⟨0x6,0x3f,0x820820820,0x41041041,0x5123cc242,0x54e2060c0,0x6⟩ else
  if m == 426088000 then ⟨0x6,0x3f,0x820820820,0x41041041,0x71648f309,0x6d8550286,0x6⟩ else
  if m == 477103900 then ⟨0x7,0x7f,0x408102040,0x10204081,0x1c594242,0x1b695288103,0x5⟩ else
  if m == 255651855 then ⟨0x9,0x1ff,0x4020100804020100,0x40201008040201,0x1951348f302,0x1b69854e343040,0x7⟩ else
  if m == 596520995 then ⟨0x5,0x1f,0x421084210,0x42108421,0x195d3491305,0x1d60d040,0x7⟩ else
  if m == 187478720 then ⟨0x6,0x3f,0x820820820,0x41041041,0x65348f309,0x6d854d1c6,0x6⟩ else
  if m == 238608398 then ⟨0x7,0x7f,0x408102040,0x10204081,0x195133c2,0x1b69538d0c1,0x5⟩ else
  if m == 238551950 then ⟨0x7,0x7f,0x408102040,0x10204081,0x19513242,0x1b6952070c1,0x5⟩ else
  ⟨0,0,0,0,0,0,0⟩

structure Mark where
  tt : Nat
  mask : Nat
  rows : Nat
  cols : Nat

def rowCol (c : Layout) (q : Nat) : Nat :=
  stT (Nat.lor q (q >>> c.width)) fun a =>
  stT (Nat.lor a (a >>> (2*c.width))) fun b =>
  stT (Nat.lor b (b >>> (4*c.width))) fun d =>
  Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low

def cellAt (lut i : Nat) : Nat := (lut >>> (6*i)) &&& 63

def witnessBetween (c : Layout) (a b : Mark) : Option Witness :=
  stT (Nat.land a.rows b.rows) fun r =>
  if r == 0 then none else
    stT (Nat.land a.cols b.cols) fun col =>
    if col == 0 then none else
      stT (r.log2 / c.width) fun i =>
      stT col.log2 fun j =>
      stT (c.col <<< j) fun lone =>
      let cm := c.low
      let fromP := fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
      let fromN := fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
      some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩

def clashes (c : Layout) (a : Mark) : List Mark → Option Witness
  | [] => none
  | b::rest => match witnessBetween c a b with
    | some v => some v
    | none => clashes c a rest

def scan (c : Layout) (once : Nat) : List W → List Mark → Option Witness
  | [], _ => none
  | w::ws, seen =>
    stT (Nat.land w.s0 once) fun v =>
    if v == 0 then scan c once ws seen else
      let low := c.high-c.col
      stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
      stT (rowCol c v) fun cs =>
      let a : Mark := ⟨w.tt,v,rows,cs⟩
      match clashes c a seen with
      | some hit => some hit
      | none => scan c once ws (a::seen)

def singles (ws : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
    (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws

def hint (m : Nat) (ws : List W) : Option Witness :=
  let c := atlas m
  if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []

def block (m t k : Nat) (ws : List W) : Bool :=
  Nat.ble 5 k && Nat.beq (lenW ws) (Nat.succ k) &&
    (match hint m ws with | none => false | some v => validate t ws v)

structure Fall where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def falls (m t : Nat) (ws : List W) (v : Fall) : Bool :=
  (m.testBit v.a && m.testBit v.b && m.testBit v.c && m.testBit v.d) &&
  (t.testBit v.a && !t.testBit v.b && t.testBit v.c && !t.testBit v.d) &&
  ws.all (fun w => !(w.tt.testBit v.a && !w.tt.testBit v.b) &&
    !(w.tt.testBit v.b && !w.tt.testBit v.c) && !(w.tt.testBit v.c && !w.tt.testBit v.d))
def backwards (ws : List W) : Nat :=
  ws.foldr (fun w n => (w.hi &&& w.s1) ||| n) 0
def inspect (m t pairs : Nat) (ws : List W) : Bool :=
  st (pairs ^^^ ncuts false ws) fun f =>
  if f == 0 then false else
  let c := atlas m
  let rows := (c.high &&& (f ||| ((f &&& (c.high-c.col)) + (c.high-c.col)))) >>> (c.width-1)
  let cols := rowCol c f
  st ((pairs ^^^ backwards ws) &&& (rows*c.low) &&& (cols*c.col)) fun middle =>
  if middle == 0 then false else
  let i := middle.log2 / c.width
  let j := middle.log2 % c.width
  falls m t ws ⟨cellAt c.rowLut ((f &&& (c.col <<< j)).log2 / c.width),
    cellAt c.colLut j,cellAt c.rowLut i,cellAt c.colLut (((f >>> (i*c.width)) &&& c.low).log2)⟩
def boundary (m t nu k pairs : Nat) (ws : List W) : Bool :=
  nu == 1 && 6 ≤ k && (atlas m).width != 0 && inspect m t pairs ws
end ReadOnce605
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if (ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.boundary cell target nu (k2 + 3) m60 ws) then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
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

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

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

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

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
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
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
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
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
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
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
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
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
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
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
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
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
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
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
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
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
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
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
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

namespace Chain
def ordered (i j w : Nat) : Prop := ¬ (w.testBit i = true ∧ w.testBit j = false)
private theorem ordered_gate {M i j a b z : Nat} (ha : ordered i j a) (hb : ordered i j b)
    (hz : z ∈ bopM M a b) : ordered i j z := by
  intro h
  exact (bopM_mon M i j a b z hz h).elim ha hb
private theorem extend {P : Nat → Prop} {av : Finset Nat} {z : Nat}
    (ha : ∀ w ∈ av, P w) (hz : P z) : ∀ w ∈ insert z av, P w := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact ha w hw
private theorem no_not {M target i j : Nat} (fall : ¬ ordered i j target)
    (k : Nat) (av : Finset Nat) (bank : ∀ w ∈ av, ordered i j w) :
    ¬ build (bopM M) (uopM M) target k 0 av := by
  induction k generalizing av with
  | zero => intro h; exact fall (bank _ h)
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,_⟩
    · exact ih _ bank skip
    · exact ih _ (extend bank (ordered_gate (bank _ ha) (bank _ hb) hz)) tail
    · omega
private theorem flipped {M i j r s a z : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (h₁ : ordered i j a) (h₂ : ordered j r a) (h₃ : ordered r s a)
    (hz : z ∈ uopM M a) : ordered i j z ∨ ordered r s z := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  unfold ordered at *
  simp only [Nat.testBit_xor, mi, mj, mr, ms]
  cases e₁ : a.testBit i <;> cases e₂ : a.testBit j <;> cases e₃ : a.testBit r <;> cases e₄ : a.testBit s <;> simp_all
theorem two_falls_exclude_one_not {M target i j r s : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (fa : ¬ ordered i j target) (fb : ¬ ordered r s target)
    (k : Nat) (av : Finset Nat)
    (bank : ∀ w ∈ av, ordered i j w ∧ ordered j r w ∧ ordered r s w) :
    ¬ build (bopM M) (uopM M) target k 1 av := by
  induction k generalizing av with
  | zero => intro h; exact fa (bank _ h).1
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,a,ha,z,hz,tail⟩
    · exact ih _ bank skip
    · obtain ⟨a1,a2,a3⟩ := bank _ ha
      obtain ⟨b1,b2,b3⟩ := bank _ hb
      exact ih _ (extend bank ⟨ordered_gate a1 b1 hz,ordered_gate a2 b2 hz,ordered_gate a3 b3 hz⟩) tail
    · have hzero : nu = 0 := by omega
      subst nu
      obtain ⟨h₁,h₂,h₃⟩ := bank _ ha
      rcases flipped mi mj mr ms h₁ h₂ h₃ hz with h | h
      · exact no_not fa _ _ (extend (fun w hw => (bank w hw).1) h) tail
      · exact no_not fb _ _ (extend (fun w hw => (bank w hw).2.2) h) tail

end Chain
namespace ReadOnce605
abbrev Pos (t : Nat) := {p : Nat // t.testBit p = true}
abbrev Neg (t : Nat) := {n : Nat // t.testBit n = false}
structure Coloring (t : Nat) (s : Finset Nat) where
  f : Pos t → Neg t → Nat
  inside : ∀ p n, f p n ∈ s
  pos : ∀ p n, (f p n).testBit p.val = true
  neg : ∀ p n, (f p n).testBit n.val = false
  rect : ∀ p n q m, f p n = f q m → f p m = f p n

theorem splitColor {s : Finset Nat} {t a b z : Nat} {rest : Finset Nat}
    (hs : s = insert a (insert b rest)) (ha : a ∉ rest) (hb : b ∉ rest)
    (c : Coloring t (insert z rest))
    (κ : Pos t → Neg t → Nat) (choice : ∀ p n, κ p n = a ∨ κ p n = b)
    (rectangle : ∀ p n q m, κ p n = κ q m → κ p m = κ p n)
    (bits : ∀ p n, c.f p n = z → (κ p n).testBit p.val = true ∧ (κ p n).testBit n.val = false) :
    Nonempty (Coloring t s) := by
  let g (p : Pos t) (n : Neg t) := if c.f p n = z then κ p n else c.f p n
  have hg (p : Pos t) (n : Neg t) (hz : c.f p n ≠ z) : c.f p n ∈ rest :=
    (Finset.mem_insert.mp (c.inside p n)).resolve_left hz
  have hnot (p : Pos t) (n : Neg t) : κ p n ∉ rest := by
    rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · intro p n; rw [hs]; dsimp [g]; split_ifs with h
    · rcases choice p n with v | v <;> simp [v]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hg p n h))
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).1
    · exact c.pos p n
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).2
    · exact c.neg p n
  · intro p n q m eq
    by_cases u : c.f p n = z <;> by_cases v : c.f q m = z
    · have same := c.rect p n q m (u.trans v.symm)
      simpa only [g, u, same, ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
    · have h : κ p n = c.f q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot p n (h ▸ hg q m v))
    · have h : c.f p n = κ q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot q m (h ▸ hg p n u))
    · have h : c.f p n = c.f q m := by simpa only [g,u,v,ite_false] using eq
      have cross := c.rect p n q m h
      simp only [g, cross, u, ite_false]

theorem tightColor {M t nu : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hc : s.card = zs.length+1) :
    Nonempty (Coloring t s) := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h
    exact ⟨⟨fun _ _ => t, fun _ _ => by simp [h], fun p _ => p.property, fun _ n => n.property, fun _ _ _ _ _ => rfl⟩⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, hout, hs, rfl⟩, tail⟩
    have hz : z ∉ rest := fun h => hout (hs ▸ Finset.mem_union_right _ h)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a,b,hab,rfl,op⟩
      have ht := liveTrace_card tail; rw [Finset.card_insert_of_notMem hz] at ht
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      have hup := Finset.card_insert_le a ({b} : Finset Nat)
      simp only [Finset.card_singleton] at hup
      have hc' : (insert z rest).card = zs.length+1 := by
        rw [Finset.card_insert_of_notMem hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      have hsize : s.card = rest.card+2 := by rw [Finset.card_insert_of_notMem hz] at hc'; simp only [List.length_cons] at hc; omega
      have ha : a ∉ rest := by
        intro hh; have h : a ∈ insert b rest := Finset.mem_insert_of_mem hh
        rw [hs',Finset.insert_eq_of_mem h] at hsize
        have := Finset.card_insert_le b rest; omega
      have hb : b ∉ rest := by
        intro hh; rw [hs',Finset.insert_eq_of_mem hh] at hsize
        have := Finset.card_insert_le a rest; omega
      obtain ⟨c⟩ := ih tail hc'
      have hop := (Finset.mem_filter.mp op).1
      rcases Finset.mem_insert.mp hop with e | e
      · subst z
        apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
        · intro p n; cases a.testBit n.val <;> simp
        · intro p n q m e; exact e.symm
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_and] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
      · have ee := Finset.mem_singleton.mp e; subst z
        apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
        · intro p n; cases a.testBit p.val <;> simp
        · intro p n q m e; rfl
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_or] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a,rfl,_⟩
      rcases tail with ⟨_,_,tail'⟩
      have ht := liveTrace_card tail'; rw [Finset.card_insert_of_notMem hz] at ht
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
theorem noWitness {t : Nat} {ws : List W} {v : Witness} (h : validate t ws v = true)
    (c : Coloring t (ws.map W.tt).toFinset) : False := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩ := h
  have owner {a : Nat} (p : Pos t) (n : Neg t) (one : onlyWire ws a p.val n.val = true) : c.f p n = a := by
    obtain ⟨w,hw,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp (c.inside p n))
    have hv := List.all_eq_true.mp one w hw
    rw [hh] at hv
    simpa only [c.pos, c.neg, Bool.not_false, Bool.true_and, Bool.not_true, Bool.or_false, Nat.beq_eq] using hv
  let p : Pos t := ⟨v.p,hp⟩
  let n : Neg t := ⟨v.n,hn⟩
  let m1 : Neg t := ⟨v.m1,hm1⟩
  let q1 : Pos t := ⟨v.q1,hq1⟩
  let m2 : Neg t := ⟨v.m2,hm2⟩
  let q2 : Pos t := ⟨v.q2,hq2⟩
  have A := (c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
  have B := (c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
  have ne : v.a ≠ v.b := by intro e; simp [e] at hab
  exact ne (A.symm.trans B)

theorem block_sound {M t k nu ls : Nat} {ws : List W} {zs : List Nat}
    (hn : (ws.map W.tt).Nodup) (hl : zs.length ≤ k)
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M t k ws = true := by
  intro h
  simp only [block,Bool.and_eq_true] at h
  obtain ⟨⟨_,hsize⟩,hbad⟩ := h
  have hcard : (ws.map W.tt).toFinset.card = k+1 := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    simpa only [lenW_eq,Nat.beq_eq] using hsize
  have trace := livePor_to_trace tr
  have hc := liveTrace_card trace
  have hlen : (ws.map W.tt).toFinset.card = zs.length+1 := by omega
  obtain ⟨c⟩ := tightColor trace hlen
  cases e : hint M ws with
  | none => simp [e] at hbad
  | some v => exact noWitness (by simpa [e] using hbad) c

theorem falls_sound {M t : Nat} {ws : List W} {ls : Nat} {zs : List Nat} {v : Fall}
    (h : falls M t ws v = true)
    (tr : livePor (bopM M) (uopM M) t 1 ls zs (ws.map W.tt).toFinset) : False := by
  simp only [falls,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,⟨⟨⟨ta,tb⟩,tc⟩,td⟩⟩,hw⟩ := h
  apply Chain.two_falls_exclude_one_not ma mb mc md (fun h => h ⟨ta,tb⟩) (fun h => h ⟨tc,td⟩)
    zs.length (ws.map W.tt).toFinset _ (liveTrace_to_build (livePor_to_trace tr))
  intro w mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have hh := hw a ha
  unfold Chain.ordered
  rcases hh with ⟨⟨h1,h2⟩,h3⟩
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h1
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h2
  · rintro ⟨x,y⟩; simp [x,y] at h3
theorem boundary_sound {M t nu k pairs ls : Nat} {ws : List W} {zs : List Nat}
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ boundary M t nu k pairs ws = true := by
  intro h
  simp only [boundary,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,_⟩,_⟩,bad⟩ := h
  subst nu
  simp only [inspect,st_eq] at bad
  split at bad
  · contradiction
  split at bad
  · contradiction
  · exact falls_sound bad tr
end ReadOnce605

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
def CELL_FULL : ℕ := 0xfffffffff
def TARGET_FULL : ℕ := 316578340

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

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
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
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
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (316578340 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP
end PEqualNP.Outside.V_meta_124609__k14.Search

namespace PEqualNP.Outside.V_meta_124609__k14.Search

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section OneRoot

def maskList1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList1 xs (am / 2) else maskList1 xs (am / 2)

def inpA1 (am : ℕ) : List ℕ := maskList1 INP_ALL am

def avMA1 (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute1From (M : ℕ) (A : List ℕ) (k nu : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avMA1 M A)

theorem subRefute_of_from_all {M k nu : ℕ} (h : SubRefute1From M INP_ALL k nu) : SubRefute M k nu := h

theorem samePool1 {m k nu : ℕ} {a b : List ℕ} (h : avMA1 m a = avMA1 m b)
    (v : SubRefute1From m b k nu) : SubRefute1From m a k nu := by
  unfold SubRefute1From at *
  rw [h]
  exact v

def RootFree1 (M : ℕ) (A : List ℕ) (K nu : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA1 M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) nu 0 zs S

theorem subRefute1From_of_rootFree1 {M K nu : ℕ} {A : List ℕ} (h : RootFree1 M A K nu []) :
    SubRefute1From M A K nu := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

def reqIn1 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA1 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode1A (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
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
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

abbrev RF1 (m a k r : ℕ) := RootFree1 m (inpA1 a) k 1 (inpA1 r)
abbrev BankLB1 (m a k : ℕ) := SubRefute1From m (inpA1 a) k 1

theorem cutExact1 {m n a b k q r : ℕ}
    (sub : n &&& m = n)
    (ne0 : TARGET_FULL &&& n ≠ 0) (ne1 : TARGET_FULL &&& n ≠ n)
    (pool : avMA1 n (inpA1 a) = avMA1 n (inpA1 b))
    (loss : k ≤ q + (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w = true)).card)
    (child : BankLB1 n b q) : RF1 m a k r := by
  intro zs s len avail required live
  have ht : (TARGET_FULL &&& m) &&& n = TARGET_FULL &&& n := by
    rw [Nat.and_assoc, Nat.and_comm m n, sub]
  have hproj (w) (hw : w ∈ s) : inAvailM n (avMA1 n (inpA1 a)) (w &&& n) := by
    have hm := avail hw
    simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨⟨v, hv, rfl⟩, _, _⟩ := hm
    rw [Nat.and_assoc, Nat.and_comm m n, sub]
    by_cases h0 : v &&& n = 0
    · exact Or.inl h0
    by_cases h1 : v &&& n = n
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩), h0, h1⟩))
  have inc : (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w = true)) ⊆
      s.filter (fun w => isFlatOn n w = true) := by
    intro x hx
    obtain ⟨hr, flat⟩ := Finset.mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact Finset.mem_filter.mpr ⟨required v hv, flat⟩
  obtain ⟨k', nu', hgate, hnu, hbuild⟩ :=
    liveTrace_proj_submat sub (ht ▸ ne0) (ht ▸ ne1) zs s _ (livePor_to_trace live) hproj
  have hcard := Finset.card_le_card inc
  rw [ht, pool] at hbuild
  exact child (build_mono_u (build_mono hbuild (by omega)) hnu)

end OneRoot

end PEqualNP.Outside.V_meta_124609__k14.Search
namespace PEqualNP.Outside.V_meta_124609__k14.Search

def roots1C (m a k r p g bi : Nat) (L : List (Nat × Nat)) : List St :=
  (((mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)).sublists.filter
    (fun l => reqIn1 m (inpA1 r) l && okRoot p g bi k l)).map
    (fun l => ⟨0, bi-sumC l,l⟩))
def reject1C (m p g k nu : Nat) (s : St) : Bool :=
  !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu s.ls s.pz s.ws
theorem oneTrue {α : Type} {f : α → Bool} {x : α} (h : f x = true) : [x].all f = true := by simp [h]
end PEqualNP.Outside.V_meta_124609__k14.Search
namespace PEqualNP.Outside.V_meta_124609__k14.Search
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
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
    Nat.ble 1 p.2 && Nat.ble p.2 31)

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNode1A M target ngoal m60 guard binit K lanes inpw A =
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
    (mkInpwA1 M target lanes A).map W.tt =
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
    (hw : w ∈ mkInpwA1 M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA1, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNode1A M target ngoal m60 guard binit K lanes (mkInpwA1 M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA1 M target lanes A).map W.tt).contains (Nat.land x M)) = true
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

end PEqualNP.Outside.V_meta_124609__k14.Search
namespace PEqualNP.Outside.V_meta_124609__k14.Search
namespace Sym
def idx (i j r : Nat) := if r = i then j else if r = j then i else r
def sw (i j a : Nat) := if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
theorem bit_sw (i j a r : Nat) : (sw i j a).testBit r = a.testBit (idx i j r) := by
  by_cases h : i = j
  · subst j
    simp [sw,idx]; split <;> simp_all
  by_cases hi : r = i
  · subst r
    simp only [sw,idx,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  by_cases hj : r = j
  · subst r
    simp only [sw,idx,if_neg hi,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  simp [sw,idx,hi,hj]
  split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,Ne.symm]
def applySw : List (Nat × Nat) → Nat → Nat
  | [],a => a
  | (i,j)::ps,a => applySw ps (sw i j a)
def loc : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
theorem bit_apply (ps : List (Nat × Nat)) (a r : Nat) :
    (applySw ps a).testBit r = a.testBit (loc ps r) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
theorem sw_inj (i j : Nat) : Function.Injective (sw i j) := by
  intro a b eq
  apply Nat.eq_of_testBit_eq
  intro r
  have ht := congrArg (fun z : Nat => z.testBit (idx i j r)) eq
  simp only [bit_sw] at ht
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
theorem inj (ps : List (Nat × Nat)) : Function.Injective (applySw ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
theorem zero (ps) : applySw ps 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
theorem andW (ps) (a b : Nat) : applySw ps (a &&& b) = applySw ps a &&& applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_land]
set_option maxHeartbeats 1000000 in
theorem orW (ps) (a b : Nat) : applySw ps (a ||| b) = applySw ps a ||| applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_lor]
set_option maxHeartbeats 1000000 in
theorem xorW (ps) (a b : Nat) : applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_xor]
set_option maxHeartbeats 1000000 in
theorem bmap (ps) {M a b z : Nat} (hz : z ∈ bopM M a b) :
    applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
    fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem umap (ps) {M a z : Nat} (hz : z ∈ uopM M a) :
    applySw ps z ∈ uopM (applySw ps M) (applySw ps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1 ▸ xorW ps M a, fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem mapBuild (ps) {M t k nu : Nat} {av : Finset Nat}
    (hb : build (bopM M) (uopM M) t k nu av) :
    build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ hb
  | succ k ih =>
    rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
        fun e => hab (inj ps e),_,bmap ps hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨_,hn,_,Finset.mem_image_of_mem _ ha,_,umap ps hz,
        by simpa only [Finset.image_insert] using ih tail⟩)
end Sym

theorem moveBank {m n a b k : Nat} (sw : List (Nat × Nat))
  (ok : (Sym.applySw sw m = n ∧ Sym.applySw sw (TARGET_FULL &&& m) = (TARGET_FULL &&& n)) ∧
    (avMA1 m (inpA1 a)).image (Sym.applySw sw) ⊆ avMA1 n (inpA1 b))
  (dst : BankLB1 n b k) : BankLB1 m a k := by
  intro hb
  have h := Sym.mapBuild sw hb
  rw [ok.1.1,ok.1.2] at h
  exact dst (build_subset h ok.2)
end PEqualNP.Outside.V_meta_124609__k14.Search

namespace PEqualNP.Outside.V_meta_124609__k14.Witness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1,2]⟩, ⟨.or, [9,11]⟩, ⟨.and, [12,13]⟩, ⟨.or, [0,3]⟩, ⟨.or, [8,11]⟩, ⟨.and, [15,16]⟩, ⟨.or, [2,3]⟩, ⟨.and, [6,18]⟩, ⟨.or, [3,4]⟩, ⟨.or, [7,10]⟩, ⟨.and, [20,21]⟩, ⟨.or, [14,17]⟩, ⟨.or, [19,22]⟩, ⟨.or, [23,24]⟩], 25⟩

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

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

theorem existsCircuit : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124609__k14.Witness

namespace PEqualNP.Outside.V_meta_124609__k14.Search
namespace Projection

structure Sample where
  mask : Nat
  sources : List Nat
  gates : Nat
  nots : Nat

def valid (M target : Nat) (c : Sample) : Prop :=
  c.mask &&& M = c.mask ∧ target &&& c.mask = TARGET_FULL &&& c.mask ∧
  target &&& c.mask ≠ 0 ∧ target &&& c.mask ≠ c.mask ∧
  SubRefute1From c.mask c.sources c.gates c.nots

def acceptable (c : Sample) (w : Nat) : Bool :=
  let z := w &&& c.mask
  z == 0 || z == c.mask || c.sources.contains z

def withinSample (c : Sample) (k nu : Nat) (ws : List W) : Bool :=
  nu ≤ c.nots && k ≤ c.gates+(ws.filter (fun w => isFlatOn c.mask w.tt)).length &&
  ws.all (fun w => acceptable c w.tt)

theorem flat_count {ws : List W} (m : Nat) (nd : (ws.map W.tt).Nodup) :
    (ws.filter (fun w => isFlatOn m w.tt)).length =
      ((ws.map W.tt).toFinset.filter (fun w => isFlatOn m w = true)).card := by
  have eq : (ws.filter (fun w => isFlatOn m w.tt)).map W.tt = (ws.map W.tt).filter (isFlatOn m) := by
    induction ws with
    | nil => rfl
    | cons a rest ih => by_cases h : isFlatOn m a.tt = true <;> simp_all
  rw [←List.length_map W.tt, eq]
  rw [←List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext x
  simp

theorem sample_sound {M target : Nat} {c : Sample} (good : valid M target c)
    {k nu last : Nat} {zs : List Nat} {ws : List W} (nd : (ws.map W.tt).Nodup)
    (live : livePor (bopM M) (uopM M) target nu last zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : withinSample c k nu ws ≠ true := by
  intro hh
  obtain ⟨sub,et,ne0,ne1,lower⟩ := good
  simp only [withinSample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have avail (w : Nat) (hw : w ∈ (ws.map W.tt).toFinset) : inAvailM c.mask (avMA1 c.mask c.sources) (w &&& c.mask) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have h := hh.2 z hz
    simp only [acceptable,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : z.tt &&& c.mask = 0
      · exact Or.inl h0
      by_cases hc : z.tt &&& c.mask = c.mask
      · exact Or.inr (Or.inl hc)
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,by simp [Nat.and_assoc]⟩),h0,hc⟩))
  obtain ⟨steps,unaries,hs,hu,program⟩ := liveTrace_proj_submat sub ne0 ne1 zs _ _ (livePor_to_trace live) avail
  rw [et] at program
  have budget := hh.1.2
  rw [flat_count _ nd] at budget
  exact lower (build_mono_u (build_mono program (by omega)) (le_trans hu hh.1.1))

end Projection
end PEqualNP.Outside.V_meta_124609__k14.Search

namespace PEqualNP.Outside.V_meta_124609__k14.Search
namespace Projection
def safe (M target : Nat) (extra : Nat → Nat → List W → Bool) : Prop :=
  ∀ {k nu last : Nat} {zs : List Nat} {ws : List W}, (ws.map W.tt).Nodup →
    livePor (bopM M) (uopM M) target nu last zs (ws.map W.tt).toFinset →
    zs.length ≤ k → extra k nu ws ≠ true
def noptG (extra : Nat → Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if (extra (k2+3) nu ws || (ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.boundary cell target nu (k2 + 3) m60 ws)) then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quadG (extra : Nat → Nat → List W → Bool) (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptG extra cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if (extra (k+3) nu ws || (ReadOnce605.block cell target (k + 3) ws || ReadOnce605.boundary cell target nu (k + 3) m60 ws)) then false else
      Bool.rec (motive := fun _ => Bool)
        (stepF cell target m60 guard (k + 2) (noptG extra cell target ngoal m60 guard (k + 2) nu) (noptG extra cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) ls pz ws)
        (stepF0 cell target m60 guard (k + 2) (noptG extra cell target ngoal m60 guard (k + 2) 0) ls pz ws)
        (Nat.beq nu 0)) := rfl

theorem noptG_complete (extra : Nat → Nat → List W → Bool) {M target : ℕ} (admissible : safe M target extra) {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptG, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        rw [quadG]
        have both : (ReadOnce605.block M target (k+3) ws || ReadOnce605.boundary M target nu (k+3) (2^pairs.length-1) ws) ≠ true := by
          intro h; simp only [Bool.or_eq_true] at h; exact h.elim (ReadOnce605.block_sound hnd hle hpor) (ReadOnce605.boundary_sound hpor)
        have allowed : (extra (k+3) nu ws || (ReadOnce605.block M target (k+3) ws || ReadOnce605.boundary M target nu (k+3) (2^pairs.length-1) ws)) ≠ true := by
          intro hit
          by_cases active : extra (k+3) nu ws = true
          · exact admissible hnd hpor hle active
          · have off := Bool.eq_false_iff.mpr active
            simp only [off,Bool.false_or] at hit
            exact both hit
        rw [if_neg allowed]
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptG extra M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

theorem prove_rootG (extra : Nat → Nat → List W → Bool) {M target ngoal m60 guard binit K nu : ℕ} (admissible : safe M target extra) {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNode1A M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefute1From p.1 A (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (fun l => reqIn1 M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptG extra M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    RootFree1 M A K nu req := by
  unfold checkNode1A at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avMA1 p.1 A) := by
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
      simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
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
  have hinv_l : LaneInv (fun M' => avMA1 M' A) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA1 (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn1 M req l = true := by
    simp only [reqIn1, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn1 M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptG_complete extra admissible (avM_fn := fun M' => avMA1 M' A) ht0 ht1 hpairs hL_props K nu 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptG extra M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def rejectsG (extra : Nat → Nat → List W → Bool) (m p g k nu : Nat) (st : St) : Bool :=
  !noptG extra m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu st.ls st.pz st.ws

theorem quickWith {m a k rq : Nat} (extra : Nat → Nat → List W → Bool)
    (admissible : safe m (TARGET_FULL &&& m) extra) (p g bi : Nat) (L : List (Nat × Nat))
    (h : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L &&
      (roots1C m a k rq p g bi L).all (rejectsG extra m p g k 1)) = true)
    (hs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1)) : RF1 m a k rq := by
  simp only [Bool.and_eq_true] at h
  exact prove_rootG extra admissible (checkNodeA_mk h.1) hs h.2

def arbitraryRoots (m : Nat) (A : List Nat) (k p : Nat) : List St :=
  (((mkInpwA1 m (TARGET_FULL &&& m) [] A).sublists.filter
    (fun l => reqIn1 m [] l && okRoot p 0 0 k l)).map (fun l => ⟨0, 0-sumC l,l⟩))

theorem noExtra {m : Nat} : safe m (TARGET_FULL &&& m) (fun _ _ _ => false) := by
  intro k nu ls zs ws nd live len; exact Bool.false_ne_true

theorem smallBank {m p k nu : Nat} {A : List Nat}
    (chk : checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p 0 0 k [] = true)
    (h : (arbitraryRoots m A k p).all (reject1C m p 0 k nu) = true) : SubRefute1From m A k nu :=
  subRefute1From_of_rootFree1 (prove_rootG (fun _ _ _ => false) noExtra (checkNodeA_mk chk) ball_nil h)

theorem plainCert {m a k r : Nat} (p g bi : Nat) (L : List (Nat × Nat))
    (h : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L &&
      (roots1C m a k r p g bi L).all (reject1C m p g k 1)) = true)
    (hs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1)) : RF1 m a k r :=
  quickWith (fun _ _ _ => false) noExtra p g bi L h hs

end Projection
end PEqualNP.Outside.V_meta_124609__k14.Search

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection

theorem certifiedSample {M t : Nat} {z : Sample} (p : Nat)
    (sub : z.mask &&& M = z.mask := by decide)
    (valn : t &&& z.mask = TARGET_FULL &&& z.mask := by decide)
    (ne0 : t &&& z.mask ≠ 0 := by decide) (ne1 : t &&& z.mask ≠ z.mask := by decide)
    (shape : checkNodeS z.mask (TARGET_FULL &&& z.mask) (z.mask ^^^ (TARGET_FULL &&& z.mask)) p 0 0 z.gates [] = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (reject : (arbitraryRoots z.mask z.sources z.gates p).all (reject1C z.mask p 0 z.gates z.nots) = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : valid M t z :=
  ⟨sub,valn,ne0,ne1,smallBank shape reject⟩

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
theorem expandG (extra : Nat → Nat → List W → Bool) (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptG extra cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptG extra cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptG extra cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [quadG]
  by_cases hcut : (extra (k+3) nu s.ws || (ReadOnce605.block cell target (k + 3) s.ws || ReadOnce605.boundary cell target nu (k + 3) m60 s.ws)) = true
  · simp [hcut]
  rw [if_neg hcut]
  cases hnu : Nat.beq nu 0
  · simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptG extra cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptG extra cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptG extra cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptG extra cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

theorem fromKidsG (extra : Nat → Nat → List W → Bool) {m p g k nu : Nat} (s : St) (bs us : List St)
    (ng : isGoalW (TARGET_FULL &&& m) s.ws = false)
    (beq : (if Nat.beq nu 0 then kidsL0 m p g (k+2) s else kidsLB m p g (k+2) s) = bs)
    (ueq : (if Nat.beq nu 0 then [] else kidsLU m p g (k+2) s) = us)
    (vb : bs.all (rejectsG extra m p g (k+2) nu) = true)
    (vu : us.all (rejectsG extra m p g (k+2) (nu-1)) = true) : rejectsG extra m p g (k+3) nu s = true := by
  subst bs
  subst us
  have v := expandG extra m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu [s]
    (by simp [ng]) (by
      cases h : Nat.beq nu 0 <;> simpa [h,rejectsG] using vb) (by
      cases h : Nat.beq nu 0
      · simpa [h,rejectsG] using vu
      · simp)
  simpa [rejectsG] using v

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection

def countFits (c : Sample) : List W → Nat → Bool
  | [], n => n == 0
  | x::xs, n =>
    let z := x.tt &&& c.mask
    if z == 0 || z == c.mask then countFits c xs (n-1)
    else c.sources.contains z && countFits c xs n

theorem countFits_spec {c : Sample} (xs : List W) (n : Nat) (h : countFits c xs n = true) :
    n ≤ (xs.filter (fun w => isFlatOn c.mask w.tt)).length ∧
      ∀ w ∈ xs, acceptable c w.tt = true := by
  induction xs generalizing n with
  | nil => simpa [countFits] using h
  | cons x xs ih =>
    by_cases hf : x.tt &&& c.mask = 0 ∨ x.tt &&& c.mask = c.mask
    · have flat : isFlatOn c.mask x.tt = true := by simpa [isFlatOn] using hf
      have disj : (x.tt &&& c.mask == 0 || x.tt &&& c.mask == c.mask) = true := by simpa using hf
      simp only [countFits,disj,↓reduceIte] at h
      obtain ⟨left,right⟩ := ih (n-1) h
      refine ⟨?_, fun w hw => ?_⟩
      · simp only [List.filter_cons,flat,↓reduceIte,List.length_cons]; omega
      · rcases List.mem_cons.mp hw with rfl|mem
        · simp [acceptable,disj]
        · exact right w mem
    · have flat : isFlatOn c.mask x.tt = false := by simpa [isFlatOn] using hf
      have disj : (x.tt &&& c.mask == 0 || x.tt &&& c.mask == c.mask) = false := by simpa using hf
      simp only [countFits,disj,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
      obtain ⟨left,right⟩ := ih n h.2
      refine ⟨?_, fun w hw => ?_⟩
      · simpa [List.filter_cons,flat] using left
      · rcases List.mem_cons.mp hw with rfl|mem
        · simpa only [acceptable,disj,Bool.false_or] using h.1
        · exact right w mem

def quickSample (c : Sample) (k nu : Nat) (ws : List W) : Bool :=
  Nat.ble nu c.nots && countFits c ws (k-c.gates)

theorem quickSample_true {c : Sample} {k nu : Nat} {ws : List W}
    (h : quickSample c k nu ws = true) : withinSample c k nu ws = true := by
  simp only [quickSample,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨hn,ha⟩ := countFits_spec ws (k-c.gates) h.2
  simp only [withinSample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨h.1,by omega⟩,ha⟩

def slots (cs : List Sample) (k nu : Nat) (ws : List W) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, w =>
    let id := w &&& 127
    if id == 0 then false else
      (match cs[id-1]? with | none => false | some c => quickSample c k nu ws) ||
      slots cs k nu ws n (w >>> 7)

theorem slots_true {cs : List Sample} {k nu : Nat} {ws : List W} (n w : Nat)
    (h : slots cs k nu ws n w = true) : ∃ c ∈ cs, withinSample c k nu ws = true := by
  induction n generalizing w with
  | zero => simp [slots] at h
  | succ n ih =>
    by_cases bz : (w &&& 127) == 0
    · simp [slots,bz] at h
    rw [slots,if_neg bz] at h
    cases eq : cs[(w &&& 127)-1]? with
    | none => exact ih (w >>> 7) (by simpa [eq] using h)
    | some c =>
      by_cases yes : quickSample c k nu ws = true
      · exact ⟨c,List.mem_of_getElem? eq,quickSample_true yes⟩
      · have no := Bool.eq_false_iff.mpr yes
        exact ih (w >>> 7) (by simpa [eq,no] using h)

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
theorem oneRootD {m a k r : Nat} (extra : Nat → Nat → List W → Bool)
    (good : safe m (TARGET_FULL &&& m) extra) (p g bi : Nat) (L : List (Nat × Nat))
    (s : St) (shape : checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L = true)
    (root : roots1C m a k r p g bi L = [s]) (done : rejectsG extra m p g k 1 s = true)
    (hs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1)) : RF1 m a k r := by
  apply quickWith extra good p g bi L _ hs
  simp only [shape,Bool.true_and,root,List.all_cons,List.all_nil,Bool.and_true,done]

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection

theorem restart {M t nu ls : Nat} {zs : List Nat} {s : Finset Nat}
    (h : livePor (bopM M) (uopM M) t nu ls zs s) :
      livePor (bopM M) (uopM M) t nu 0 zs s := by
  cases zs with
  | nil => exact h
  | cons z zs =>
    obtain ⟨s',u,⟨a,b,ok,_,fresh,hs,ht⟩,tail⟩ := h
    exact ⟨s',u,⟨a,b,ok,Or.inl rfl,fresh,hs,ht⟩,tail⟩

def fitted (m r : Nat) (ws : List W) : Bool :=
  reqIn1 m (inpA1 r) ws && decide ((ws.map W.tt).toFinset ⊆ avMA1 m (inpA1 r))

def hasCover (m K : Nat) (codes : List Nat) (k nu : Nat) (ws : List W) : Bool :=
  nu == 1 && k ≤ K && codes.any (fun r => fitted m r ws)

theorem hasCover_safe {m K : Nat} {codes : List Nat}
    (bounds : ∀ r ∈ codes, RF1 m r K r) : safe m (TARGET_FULL &&& m) (hasCover m K codes) := by
  intro k nu ls zs ws _ live len hit
  simp only [hasCover,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true] at hit
  obtain ⟨⟨rfl,le⟩,r,hr,pass⟩ := hit
  simp only [fitted,Bool.and_eq_true,decide_eq_true_eq] at pass
  apply bounds r hr zs (ws.map W.tt).toFinset (le_trans len le) pass.2 _ (restart live)
  intro x hx
  have allw := List.all_eq_true.mp pass.1 x hx
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp allw)

theorem rootReached {m p g k nu : Nat} {extra : Nat → Nat → List W → Bool} {s : St}
    (large : 3 ≤ k) (ok : extra k nu s.ws = true) : rejectsG extra m p g k nu s = true := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  simp only [rejectsG,quadG,ok,Bool.true_or,↓reduceIte,Bool.not_false]

theorem tabulate {m a k : Nat} (pairCount : Nat) (codes : List Nat)
    (bounds : ∀ r ∈ codes, RF1 m r k r)
    (ok : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (2^pairCount-1) 0 0 k [] &&
      (roots1C m a k 0 (2^pairCount-1) 0 0 []).all (fun x => hasCover m k codes k 1 x.ws)) = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (large : 3 ≤ k := by decide) : BankLB1 m a k := by
  have both := Bool.and_eq_true_iff.mp ok
  apply subRefute1From_of_rootFree1
  apply quickWith (m := m) (a := a) (k := k) (rq := 0) (hasCover m k codes) (hasCover_safe bounds) (2^pairCount-1) 0 0 [] _ ball_nil
  rw [Bool.and_eq_true_iff]; refine ⟨both.1,?_⟩
  apply List.all_eq_true.mpr; intro s hs
  exact rootReached large (List.all_eq_true.mp both.2 s hs)

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search
section CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core (numeric : SubRefute 68719476735 13 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (316578340 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact numeric hb

end CircP

theorem solvedOf (numeric : SubRefute 68719476735 13 1) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124609__k14.Witness.existsCircuit, ?_⟩
  intro C hf _ hnot hr
  have huc : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
  by_contra hlt
  exact refute_core numeric C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr

end PEqualNP.Outside.V_meta_124609__k14.Search

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
def dispatchedPlus (cs : List Sample) (table size floor count mode : Nat) (k nu : Nat) (ws : List W) : Bool :=
  if k < floor then false else
    match ws with
    | [] => false
    | w::rest =>
      let x := if mode == 0 then w.tt else match rest with
        | [] => w.tt
        | z::_ => w.tt ^^^ (z.tt <<< 5) ^^^ (lenW ws <<< 7)
      let b := ((x ^^^ (x >>> 13) ^^^ (x >>> 23)) + k*37) % size
      slots cs k nu ws count (table >>> (b*count*7))

theorem plus_safe {m target : Nat} {cs : List Sample} (good : ∀ c ∈ cs, valid m target c)
    (table size floor count mode : Nat) : safe m target (dispatchedPlus cs table size floor count mode) := by
  intro k nu ls zs ws nd live len hit
  by_cases hk : k < floor
  · simp [dispatchedPlus,hk] at hit
  cases ws with
  | nil => simp [dispatchedPlus,hk] at hit
  | cons w ws =>
    simp only [dispatchedPlus,hk,↓reduceIte] at hit
    obtain ⟨s,hs,known⟩ := slots_true _ _ hit
    exact sample_sound (good s hs) nd live len known

theorem eachAppend {α : Type} {P : α → Prop} {x y : List α}
    (left : ∀ z ∈ x, P z) (right : ∀ z ∈ y, P z) : ∀ z ∈ x++y, P z := by
  intro z hz; rcases List.mem_append.mp hz with h|h
  · exact left z h
  · exact right z h

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
structure Job where
  m : Nat
  a : Nat
  k : Nat
  p : Nat
  guard : Nat
  initial : Nat
  lanes : List (Nat × Nat)

def Job.roots (j : Job) := roots1C j.m j.a j.k j.a j.p j.guard j.initial j.lanes
def Job.seed (j : Job) : St := j.roots.getD 0 ⟨0,0,[]⟩
def Job.binary (j : Job) := kidsLB j.m j.p j.guard (j.k-1) j.seed
def Job.unary (j : Job) := kidsLU j.m j.p j.guard (j.k-1) j.seed
def Job.allCases (j : Job) : List (Nat × St) :=
  j.binary.map (fun x => (1,x)) ++ j.unary.map (fun x => (0,x))
def Job.checkCase (j : Job) (extra : Nat → Nat → List W → Bool) (v : Nat × St) :=
  rejectsG extra j.m j.p j.guard (j.k-1) v.1 v.2
abbrev Job.part (j : Job) (f : Nat → Nat → List W → Bool) (offset take : Nat) : Prop :=
  ((j.allCases.drop offset).take take).all (j.checkCase f) = true
abbrev Job.rest (j : Job) (f : Nat → Nat → List W → Bool) (offset : Nat) : Prop :=
  (j.allCases.drop offset).all (j.checkCase f) = true
theorem combine {j : Job} {f : Nat → Nat → List W → Bool} {off n : Nat}
    (a : j.part f off n) (b : j.rest f (off+n)) : j.rest f off :=
  all_next j.allCases (j.checkCase f) off n a b

theorem Job.conclude (j : Job) (f : Nat → Nat → List W → Bool) (safeF : safe j.m (TARGET_FULL &&& j.m) f)
    (pass : j.rest f 0) (subs : ∀ x ∈ j.lanes, BankLB1 x.1 j.a (x.2-1))
    (shape : checkNodeS j.m (TARGET_FULL &&& j.m) (j.m ^^^ (TARGET_FULL &&& j.m))
      j.p j.guard j.initial j.k j.lanes = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (solo : j.roots = [j.seed] := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (large : 3 ≤ j.k := by decide)
    (ng : isGoalW (TARGET_FULL &&& j.m) j.seed.ws = false := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) :
    RF1 j.m j.a j.k j.a := by
  have ok : j.allCases.all (j.checkCase f) = true := pass
  have bOK : j.binary.all (rejectsG f j.m j.p j.guard (j.k-1) 1) = true := by
    apply List.all_eq_true.mpr; intro x hx
    have mem : (1,x) ∈ j.allCases := List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact List.all_eq_true.mp ok (1,x) mem
  have uOK : j.unary.all (rejectsG f j.m j.p j.guard (j.k-1) 0) = true := by
    apply List.all_eq_true.mpr; intro x hx
    have mem : (0,x) ∈ j.allCases := List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact List.all_eq_true.mp ok (0,x) mem
  apply oneRootD f safeF j.p j.guard j.initial j.lanes j.seed shape solo _ subs
  let e := j.k-3
  have hK : e+3 = j.k := by dsimp [e]; omega
  have hNK : e+2 = j.k-1 := by dsimp [e]; omega
  rw [←hK]
  apply fromKidsG f (k := e) (nu := 1) j.seed j.binary j.unary ng
  · simp only [hNK]; rfl
  · simp only [hNK]; rfl
  · rwa [hNK]
  · rwa [hNK]

def quickAny (cs : List Sample) (floor k nu : Nat) (ws : List W) := floor ≤ k && cs.any (fun c => quickSample c k nu ws)

theorem quickAny_safe {m t : Nat} {cs : List Sample} (good : ∀ c ∈ cs, valid m t c) (floor : Nat) :
    safe m t (quickAny cs floor) := by
  intro k nu ls zs ws nd live len hit
  simp only [quickAny,Bool.and_eq_true,List.any_eq_true] at hit
  obtain ⟨c,mem,yes⟩ := hit.2
  exact sample_sound (good c mem) nd live len (quickSample_true yes)

def onAxes (mask bank gates nots : Nat) (additional : List Nat) : Sample :=
  ⟨mask,additional ++ (inpA1 bank).map (· &&& mask),gates,nots⟩

theorem certifiedCount {M t : Nat} {z : Sample} (n : Nat)
    (sub : z.mask &&& M = z.mask := by decide)
    (valn : t &&& z.mask = TARGET_FULL &&& z.mask := by decide)
    (ne0 : t &&& z.mask ≠ 0 := by decide) (ne1 : t &&& z.mask ≠ z.mask := by decide)
    (shape : checkNodeS z.mask (TARGET_FULL &&& z.mask) (z.mask ^^^ (TARGET_FULL &&& z.mask)) (2^n-1) 0 0 z.gates [] = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (reject : (arbitraryRoots z.mask z.sources z.gates (2^n-1)).all (reject1C z.mask (2^n-1) 0 z.gates z.nots) = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : valid M t z :=
  certifiedSample (2^n-1) sub valn ne0 ne1 shape reject

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection

def Job.child (j : Job) (i : Nat) : Nat × St := j.allCases.getD i (0,⟨0,0,[]⟩)
def Job.grand (j : Job) (i : Nat) : List (Nat × St) :=
  let v := j.child i
  if Nat.beq v.1 0 then (kidsL0 j.m j.p j.guard (j.k-2) v.2).map (fun s => (0,s))
  else (kidsLB j.m j.p j.guard (j.k-2) v.2).map (fun s => (v.1,s)) ++
    (kidsLU j.m j.p j.guard (j.k-2) v.2).map (fun s => (v.1-1,s))
def Job.subCheck (j : Job) (f : Nat → Nat → List W → Bool) (v : Nat × St) : Bool :=
  rejectsG f j.m j.p j.guard (j.k-2) v.1 v.2
abbrev Job.deepPart (j : Job) (f : Nat → Nat → List W → Bool) (i off n : Nat) : Prop :=
  (((j.grand i).drop off).take n).all (j.subCheck f) = true
abbrev Job.deepRest (j : Job) (f : Nat → Nat → List W → Bool) (i off : Nat) : Prop :=
  ((j.grand i).drop off).all (j.subCheck f) = true
theorem joinDeep {j : Job} {f : Nat → Nat → List W → Bool} {i off n : Nat}
    (a : j.deepPart f i off n) (b : j.deepRest f i (off+n)) : j.deepRest f i off :=
  all_next (j.grand i) (j.subCheck f) off n a b

set_option maxHeartbeats 2000000 in
theorem Job.deepOne (j : Job) (f : Nat → Nat → List W → Bool) (i : Nat)
    (ok : j.deepRest f i 0) (large : 4 ≤ j.k := by decide)
    (single : (j.allCases.drop i).take 1 = [j.child i] := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (ng : isGoalW (TARGET_FULL &&& j.m) (j.child i).2.ws = false := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : j.part f i 1 := by
  have pass : (j.grand i).all (j.subCheck f) = true := by simpa only [Job.deepRest,List.drop_zero] using ok
  change ((j.allCases.drop i).take 1).all (j.checkCase f) = true
  rw [single]; apply oneTrue
  let e := j.k-4
  have hk : e+3 = j.k-1 := by dsimp [e]; omega
  have hk2 : e+2 = j.k-2 := by dsimp [e]; omega
  change rejectsG f j.m j.p j.guard (j.k-1) (j.child i).1 (j.child i).2 = true
  rw [←hk]
  cases hz : Nat.beq (j.child i).1 0 with
  | false =>
    apply fromKidsG f (k := e) (j.child i).2 (kidsLB j.m j.p j.guard (j.k-2) (j.child i).2)
      (kidsLU j.m j.p j.guard (j.k-2) (j.child i).2) ng
    · simp [hz,hk2]
    · simp [hz,hk2]
    · rw [hk2]; apply List.all_eq_true.mpr; intro s hs
      have mem : ((j.child i).1,s) ∈ j.grand i := by
        simp only [Job.grand,hz,Bool.false_eq_true,↓reduceIte]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      exact List.all_eq_true.mp pass _ mem
    · rw [hk2]; apply List.all_eq_true.mpr; intro s hs
      have mem : ((j.child i).1-1,s) ∈ j.grand i := by
        simp only [Job.grand,hz,Bool.false_eq_true,↓reduceIte]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      exact List.all_eq_true.mp pass _ mem
  | true =>
    have hn := Nat.beq_eq.mp hz
    rw [hn]
    apply fromKidsG f (k := e) (j.child i).2 (kidsL0 j.m j.p j.guard (j.k-2) (j.child i).2) [] ng
    · simp [hk2]
    · rfl
    · rw [hk2]; apply List.all_eq_true.mpr; intro s hs
      have mem : (0,s) ∈ j.grand i := by
        simp only [Job.grand,hz,↓reduceIte]
        exact List.mem_map.mpr ⟨s,hs,rfl⟩
      exact List.all_eq_true.mp pass _ mem
    · rfl

end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
theorem closeBool {b : Bool} (h : b = true := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      decide +kernel) : b = true := h
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace Fast681B

def cutBits := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
def guard := 0x820820820820
def init := 0x8e38e38e1861
def lower : List (Nat × Nat) := [(62174531193,11),(62174761017,11),(62174764608,11),(29451204288,9),(46182349547,9),(62159822457,9),(63265546298,9),(63265549952,9)]
def set0 : List Sample := [⟨55616683200,[208896,855638016,855641280,1090523200,34896742400],7,1⟩,⟨63265546240,[15204352,15441920,973078528,8726282240,34905128960],7,1⟩,⟨62713237178,[58,3712,436207616,8724152840,34359740448],6,1⟩,⟨34947143872,[2240,16781376,587202560,587204800,587403264,34896742400],7,1⟩,⟨62292233914,[58,15204352,15208064,8592032264,34368129056],7,1⟩,⟨29427349184,[1728,110592,436207616,1073745984,8724185600],6,1⟩,⟨28998108864,[1728,7077888,1074004032,9666036288],7,1⟩,⟨63250341946,[973078528,973078586,973316096,8724185096,34896740384],7,1⟩]
theorem set0OK : ∀ c ∈ set0, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x3ffffffffffff) (ball_cons (certifiedSample 0xffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0x3ffffffffffff) (ball_cons (certifiedSample 0xffffffff) (ball_cons (certifiedSample 0x7fffffffffffff) ball_nil))))))))
def set1 : List Sample := [⟨63250108090,[58,3770,973078528,8724152840,34896611360],7,1⟩,⟨55616679987,[208896,855638016,855638067,1090523137,34896740384],7,1⟩,⟨29451202560,[7188480,452984832,1097601024,8726282240],7,1⟩,⟨35299265208,[56,134218248,939524096,939524152,939526784,34896611360],7,1⟩,⟨28998219456,[1728,7077888,7188480,1074008128,8592065024],7,1⟩,⟨8596329984,[5632,6291456,6393856,8592065024],7,1⟩,⟨55630052544,[3264,208896,855638016,869007360,1090785344,34905131008],7,1⟩,⟨28998219456,[7077888,7079616,7188480,1074008128,8592065024],7,1⟩]
theorem set1OK : ∀ c ∈ set1, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0xffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xffff) (ball_cons (certifiedSample 0x7ffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) ball_nil))))))))
def set2 : List Sample := [⟨62292233914,[15204410,15208064,8592032264,34368129056],7,1⟩,⟨34366032552,[2097672,2097704,6291456,6294144,34359740448],7,1⟩,⟨28998219456,[110592,7077888,7079616,1074008128,8592065024],7,1⟩,⟨28998219456,[1728,110592,7077888,1074008128,8592065024],6,1⟩,⟨35064610858,[42,134250504,704643072,704872448,34896740384,35064610848],7,1⟩,⟨587406336,[200704,16784384,537004032,587202560,587209728],6,1⟩,⟨63250341946,[237568,973078528,973078586,8724185096,34896740384],7,1⟩,⟨37463724065,[1,200704,16781313,134217728,134217761,956301312,34896740384],7,1⟩]
theorem set2OK : ∀ c ∈ set2, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xffffff) (ball_cons (certifiedSample 0xffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0xfffffff) ball_nil))))))))
def set3 : List Sample := [⟨34410216512,[3136,143360,16781376,50331648,50475008,34359871488],6,1⟩,⟨63265312384,[3712,15204352,973078528,8726249984,8739357184,34904999936],7,1⟩,⟨60711206968,[56,229376,11010048,8592064520,9162489864,34905128992],8,1⟩,⟨29451202560,[110592,7077888,452984832,1090785280,8726282240,8731262976],7,1⟩,⟨55616679987,[208896,855638016,1090523137,1090523187,34896740384],6,1⟩,⟨63250341946,[58,237568,973078528,8724185096,43620925480],7,1⟩,⟨3257663488,[2097152,2883584,1076625408,1107558400],6,1⟩,⟨285282304,[16781312,285212672],3,1⟩]
theorem set3OK : ∀ c ∈ set3, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xfffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0xffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0x1ff) (ball_cons (certifiedSample 0xf) ball_nil))))))))
def set4 : List Sample := [⟨29451204288,[110592,7077888,452984832,1090787008,8726282752],8,1⟩,⟨63265312442,[3712,15204352,973078528,8726250042,34904999968],8,1⟩,⟨64356335296,[3776,241664,15466496,1090785344,8726282752,9595290112,34905131008],9,1⟩,⟨64356093632,[3776,15466496,1090781248,2079064128,8726249984,34904999936],8,1⟩,⟨63250108090,[3712,973078528,8724152840,8724152890,34896611360],6,1⟩,⟨7190208,[266304,2130432,7077888,7079616],6,1⟩,⟨64356335296,[3776,241664,1005322240,1090785344,8726282752,8739652096,34905131008],9,1⟩,⟨63265546298,[58,237568,973078528,988282880,8726282248,34905128992],8,1⟩]
theorem set4OK : ∀ c ∈ set4, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x3ffffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0xfffffffff) (ball_cons (certifiedSample 0x3ffffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) ball_nil))))))))
def set5 : List Sample := [⟨855846963,[16781313,537002016,855638016,855638067],6,1⟩,⟨64356093632,[15466496,1005322240,1090781248,1090784960,8726249984,34904999936],8,1⟩,⟨29451204288,[7077888,7188480,7190208,452984832,1090785344,8726282752],8,1⟩,⟨55630049331,[51,208896,13369395,855638016,1090785281,34905128992],8,1⟩,⟨63265312442,[3712,15204352,8726250042,9565110792,34904999968],8,1⟩,⟨62292467770,[237568,15204352,8592064520,8592064570,34368258080],6,1⟩,⟨29451093696,[7077888,452984832,1097596992,1097598656,8726249984],7,1⟩,⟨63265312442,[3712,15204352,8726250042,9565110842,34904999968],8,1⟩]
theorem set5OK : ∀ c ∈ set5, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7ffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7ffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) ball_nil))))))))
def set6 : List Sample := [⟨64356093632,[3776,15466496,989855744,1105985600,8726249984,9830138432,34904999936],8,1⟩,⟨63265312442,[15204352,15208064,15208122,973078528,8726249992,34904999968],8,1⟩,⟨29451202560,[110592,452984832,1097601024,8726282240,8731262976],7,1⟩,⟨64356335296,[3776,241664,1090785344,8726282752,8739652096,9595290112,34905131008],9,1⟩,⟨855850176,[16781376,537004032,855638016,855641280],6,1⟩,⟨63265546298,[237568,973078528,8726282298,8739389448,34905128992],8,1⟩,⟨63265312442,[3712,973078528,988282880,8726250042,34904999968],8,1⟩,⟨29451204288,[110592,452984832,460062720,1090787008,8726282752],8,1⟩]
theorem set6OK : ∀ c ∈ set6, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x3ffffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7ffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) ball_nil))))))))
def set7 : List Sample := [⟨63265312442,[58,3712,8739357192,9565110792,34904999968],8,1⟩,⟨64356093632,[3776,15466496,1005322240,1090781248,8726249984,9817031232,34904999936],8,1⟩,⟨34947143744,[2112,200704,16781376,587206720,34896742400],6,1⟩,⟨55616683200,[3264,208896,855638016,1090523200,35987265600],7,1⟩,⟨29451204288,[1728,110592,7077888,460062720,1090785344,8726282752],8,1⟩,⟨28998219456,[1728,110592,7077888,1074008128,8592065024,19332146304],6,0⟩,⟨29451202560,[110592,7077888,452984832,1090785280,1097601024,8726282240],7,1⟩,⟨63265312384,[3712,15204352,973078528,8726249984,34904999936,35341207552],7,1⟩]
theorem set7OK : ∀ c ∈ set7, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffff) (ball_cons (certifiedSample 0x7fffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) ball_nil))))))))
def set8 : List Sample := [⟨43755151400,[40,172032,536870912,8589967368,9395273736,34896740384],6,1⟩,⟨64356093632,[3776,15466496,989855744,1090781248,8726249984,10655892032,34904999936],8,1⟩,⟨55630049331,[208896,855638016,869007360,1090785331,34905128992],7,1⟩,⟨11312037920,[536870944,8594128928,9160359968],6,1⟩,⟨64356335296,[3776,241664,989855744,1005322240,1105989696,8726282752,34905131008],9,1⟩,⟨29451093696,[7077888,7079616,452984832,8726249984,9817031232],7,1⟩,⟨63265546240,[15441920,988282880,8726282240,34905128960],7,1⟩,⟨64356331520,[241664,15466496,1090785280,34905128960,43631411200,43950178304],8,1⟩]
theorem set8OK : ∀ c ∈ set8, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0xfffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7ffffffffffffffffffffffff) (ball_cons (certifiedSample 0x1ff) (ball_cons (certifiedSample 0x3ffffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x7ffffffffffffffffffffffff) ball_nil))))))))
def set9 : List Sample := [⟨29451202560,[7077888,7188480,452984832,8726282240,9817067520],7,1⟩,⟨63265546240,[15441920,973078528,8726282240,34911944704],7,1⟩,⟨29451204288,[110592,7077888,1090787008,8726282752,9045049856],8,1⟩,⟨27252753088,[704,6553600,1074004032,1476657216,8726249984,10068689472],7,1⟩,⟨63265546240,[237568,973078528,8726282240,8739389440,34905128960],7,1⟩,⟨29451204288,[110592,452986560,460062720,1090785344,8726282752],8,1⟩,⟨63265546298,[58,973316096,988282880,8726282248,34905128992],8,1⟩,⟨29451202560,[110592,7077888,452984832,1090785280,1526992896,8726282240],7,1⟩]
theorem set9OK : ∀ c ∈ set9, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xfffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7fffffffffffffff) ball_nil))))))))
def set10 : List Sample := [⟨64356331520,[241664,15466496,8726282240,9817067520,34905128960,35358113792],8,1⟩,⟨64356093632,[15466496,1090784960,2063859776,8726249984,34904999936],8,1⟩,⟨64356331579,[241664,15466496,8726282248,8726282299,35358113824,35995914273],8,1⟩,⟨64340627195,[989855744,989859520,1090519163,8724152840,34896611360],8,1⟩,⟨64356331579,[241664,15466555,1090785281,8726282248,9581920264,34905128992,34912206880],8,1⟩,⟨63265312442,[58,3712,15204352,8726249992,9565110792,34911815712],8,1⟩,⟨45678764032,[172032,11010048,570425344,8592064512,34905128960,34907750400],7,1⟩,⟨36792580224,[143360,16781312,16783488,285212672,34359871488],6,1⟩]
theorem set10OK : ∀ c ∈ set10, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7ffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x3fffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0x7ffffffffffffffffff) (ball_cons (certifiedSample 0x3fffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffffffffffffffffffffffff) (ball_cons (certifiedSample 0x3fffffff) (ball_cons (certifiedSample 0xfffff) ball_nil))))))))
def set11 : List Sample := [⟨56987648,[102400,2129920,6553600,17043456,37814272,50331648],6,0⟩,⟨43914861120,[2624,233472,17043520,956301312,8724185600,9554919936,34905131008],9,1⟩,⟨19059118129,[49,200704,537002016,805306417,1073745921],7,1⟩,⟨64356335296,[3776,241664,989855744,8726282752,8739652096,9830175296,34905131008],9,1⟩,⟨34930364450,[4130,570425344,570626048,34896740384],7,1⟩]
theorem set11OK : ∀ c ∈ set11, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (ball_cons (certifiedSample 0x7fff) (ball_cons (certifiedSample 0xffffffffffffff) (ball_cons (certifiedSample 0xffffff) (ball_cons (certifiedSample 0x3ffffffffffffffffffffffffffffffffffffff) (ball_cons (certifiedSample 0xffff) ball_nil)))))
def samples : List Sample := set0++set1++set2++set3++set4++set5++set6++set7++set8++set9++set10++set11
theorem validSet : ∀ c ∈ samples, valid 64356335355 (TARGET_FULL &&& 64356335355) c := (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend set0OK set1OK) set2OK) set3OK) set4OK) set5OK) set6OK) set7OK) set8OK) set9OK) set10OK) set11OK)
def prune := dispatchedPlus samples 0xc8f0000000ae000000000000000c500000000000000194200000000000001057000000000000000000000000000000015c50000000030106b9a3200000296800000001802a0cd1900000413730f9d2604000014203f080450300000000000000000000000003041a0498a00000000600000006400c3258c000000f870000000000000082b80000000000000001600000002c0000000000007c82c80000000000000009c0000000280000002b8000020810000000000000018fc5252d5ce80000000000000005c00000015c0008488e800002b990000000980000000000000062d0000008b100000597a000000d48e86262c6008140d190105f872e0000000000003320b000000042000000028000000000000000000000000190000000780000084640000141e000000050000000000000000018000181c980000002500000091400000009400032089800000014000000000000003d1c000321ab964074cd70000019840000000000000000b004a8111e0000000000000000640000000080000000000000032c0000000800000149e800085299000000002000000e5c000000cb009720e190000000140000000000000000d951888bbc0000000180000000000572d69180000003c0000000000000000280000000000000168400000000000000007000000000000000000000000056000000074000000000000026020000000000002e8464000321de000000b31009461eae00000065c0000018500007570e0000016180000003640000000e0000000000000e02640005828640000000000ae84a060000000380000000000000000b008274c9e5c9601778000001858000000001d1e291da0000000b80000006bc0000068b0000fc3bc0000000000000000000000000000000000000000002c00017775c0000001180000004200000005c0000000500002a28b0000f210a0000000000000000000000000000000004300000000000000984c000000000000000000000000000005964640000000000000004cae5851d3c0000000000000058e8000000000000f1c3200031af3000000000000000017000001d440000632880000a6578000000500081fbc0e0000001040000000000015c5190000000140001632740000000c912c60e9900000004a0000001400000000a0000c65090000000000000000000000000180000000000000004a00000b264000000008000f0603000000aae00000010400000005000000000000000000ecf0d276000000000000074b19000000000000000070000000018000000000000000af6009a446400000752800030b2f0000000000000000000000000b800000000000000000000201a28000000000d444ca19000000000000000094000014028c265ebbc0000000180000000000000000000000000000000008400000000c00000000000000dab000000000000002c280000064e8000001990000000960001d402c914263478000000000000000ae0000000000000000000000109400000003a0000000000000094300000000000000000000000000c0000000004022ab8600000003a00000000c0000000000000000098fca1c0c000001404000005ab80285861c4b044ae340000000000000000480006509d00b8f416200000346400000012800000019000000006000000130000003cc80000018c000001e286c517967400000018802c48e57004d08d7e00000000000000000000000019000000006000008474059af41f800000ec3000000048000000000000000108000000570000b50ae0000030280000000f00000000000000000400000000000a755c080000005700017990600000000000000000000024e840000000400000098d400000000000002c99000003f9800000000dac33a907800016b9900000000000000005a1962864e800000005000002e4a00000015c000000100000000cc00000000000000015c00000245000000000000000006000000a64000000210000012af00000000000000001c0000000000000001e00000006200784022800000000000076ba00000000000000026f4000001e6000000014ae18a972c0000032300000065a93bb3ea1d09240a20600000a0b800000000000000bbb0000000180000000000005eba79c0cfe69d0f0c29d060000000000000002800000018a000002e980000000000169d08eae12318bf0000000000000000b8000925ec80000005700000180600000015c0000060180827868400000162a68a093a280000130a00000000000000000a00000a0900000000300000003c00000593a0000000500152c5c60d4204e2d00000540e8900f306400000c4ca102985570000000a00000001300000080480000001901366173a00000006c000000000000015021031d471400000013000000000000000e890000000000000000ac0000e9430000000000000000000000000600422c29380000000700000000800000ae8400026105000001757000000698000000018000000018000000000000000000000043300000000c800000b1988ee19c3a00000321c000000ea003a69e192c60e99ae0000000000254330c8000000090000000000000000500000000b00000000000000000000000012c00000000000000000005ce8984000000002813815cd0000000430000000840000032680000000c80285a819000000000000000000e4c2e69080000000400000002e0005b3b00000000000000012d0000000000000000000000000260000003190000000400000000300000001080000053d0000000000000076740000109e0000000160000000000000d0930000000cb000000c9d000002e06000009a4c0000000000000002000000003c0000000000000000c802e58f1c00000093000000015c00000641800000019000000062000000000000000000000000190000000420001c0d0069680bad80014052200000005c01e1b346400000006800066b5500000002c000000000000005860000000570000b8d4a00000005c00000742000081e1e000001cae00000062801e1a12600405a11700000003800000006000000009800000020000002e28000000000000001a5007760ea20054b1d380000001280000000c80000000700000507e00e8c326800000017000000c8c000000098f46cc7e8400000020000000e190d00bae7800000000000000f0f0000000060000000000000c58580000169180000003f420ce990a0000000880000000b00000000d000004c3c00000015c0000000c8000000000000003a00000000140000d08e80000000000000003a000000000000000000000000000000eae0e00000000142a2a08b8000000000000000000000000000000002600000000000000000000000015c020a019f8000000c00000b9a02000002ef001730368000001f9e00000090c0000000000d83878c800000b1900000000106605b80c00000012800000000000000000000003b5c00000018800001e0600000160c000000100000000018000000000000000340000000340000000e000076b860000003320002e3a4000000000002a08bd80000000000000000000000064f00000000001286c532000149810a030a1cc80000002e0000006040000001740000000000000004c0000f1c320000014c800000ecf000000b1c0002bd9a000000001000000b8c800000019000000034000003368000000000000c4d1900000000071f8d27000003b5cb800000000000000032124818c28000aef9f803a5840400000000000000000c000016c800000000000000003200000000000000192163874c9e0001f8d26000003b300000000100000dd1d0000034060000006640000000e80000001600000002c000003804000006590000000190000000320004a530000000943800c58cd700000000000000ae50000000d2800000000000000006000000095fd1381a013395de8d000000000000000000f0a3af0c800082bbf0000000080000a32740003c18c80000000f00000213a8ac0232fc000000000000000030000e1e2d5e41c0cfc000000000000000000000000000000000000193ab9280000000e0000000400001a365c00000000000000000000000000000020d5c0000000000366828700000004a00000743400000503000000c8d0000000060003cb8f40502665e000000040022831a3200000ae10000015280000f211e000004c320000001080000000000000001400000000000019a01c000ae05f8000000000000cae3a000002c3000000024000009fbc000002264000007c6400000021000000ec20000000000000001640000000000000000000020cc080000000680505c94c000000008740839a060000000000175408180000001d00000392200000005c0190c75e800001019000000000000000000000000c6800000b2400000000000000a064000015cc80000002000000000000000005800078543800000021000001406000000090c820a5c60000028487d5ca837e0000000000000064bd03819f87000034c420000000000000000c800140c81000018a2e000200c640000001e00000000000000008400000015c00000849803aa81b400000000000000013000000b680003052d7000000012000000000000003818000000000000003960000000000000000000000005700f0c86ae000003b4000000512800054e81088408a3c000002c500000081d954030b830000549780004c2c9400000000000000c970000007787108d7f440000001700000000000000000000000005c0000000c80005893c0002b846201dbf0cf00000028200000000a0000b1d32000000000000000260000026d000000000000000000c0000002b80000001600000007a00000445800028f0d80000082900000000000000015c0005c65284040428a000000000585193a780000000c800002bb90000000380020128f00003670c80000002100000163a0000000028060f01f80000003f00000592a000201274000330ce80000291f0001fbc5000019467400000fe6000000d29000000016000002cd800000ee6000001e5700000003a0000000000007c1de0000000000002130a0000007b080000000000000000300005142e000191a4c00000000000000000000000098000000000000000218000026bc0000000000000000700000064d00000001928706a17e5819ab064000000100000003ad00000062e000005d5c0000000000000283b0000000a60000000000000000b00000004c0000000320000000800000000180004e00c0001e57340002e70a80000000a3d1a4c3bc00520bc240005b33000000109d800000b190000016360000000000000edc6000000000000000000000000028000000030000000190000016080000000000000000000000c51b00000002c0000402480000074e00000001c00009c25a000000058000000000000000190000000780000000000000000000000000c1a0498a3c0000098500000000000000000000000003c00000327000000015003d400bf1b40e3f0c000007ef002e96641000000057000000000000000000000980c0965c9465000f020114000000140000002970000008cc00000006ca0a821814000000000000000503a28b4132000000164020b0b8c00000000700000002c00000000000000009800000000000001914000000000000005ad000000000000000302ec4d0b0740000000a0000000000002d233c000007c780000000a8d26760144e196017e0000000640000001f80000005a0000000000000000000000000500000004c8a9c51aa1052a0020c000000c300000000000000003a3571a30740002a3018000000000000038540000000b80000000500000000000000078400000010800000000000000007000000000017040228000015df80000003e00000002c0000000000000000b1504309970000000016811e327000000021000111d9d000001e80000000000000000000000000420000000b402cbf0c800002671e80b48ccd00000000a700e963464000010450000000060000000000000000000003884a00000000000000002c0000070a800001052800000b190000000ae0000027080000000000000000000000000e00000000000332805000000000000000000000000080000000060000000170000000800000000b819db0712803c643c100000002c000145c9400000000000000006000000f2c000000002bc330745000000000 1021 7 5 1
theorem admissible : safe 64356335355 (TARGET_FULL &&& 64356335355) prune := plus_safe validSet _ _ _ _ _
def roots := roots1C 64356335355 2655 12 2655 cutBits guard init lower
def base : St := roots.getD 0 ⟨0,0,[]⟩
def binary := kidsLB 64356335355 cutBits guard 11 base
def unary := kidsLU 64356335355 cutBits guard 11 base
abbrev bf := rejectsG prune 64356335355 cutBits guard 11 1
abbrev uf := rejectsG prune 64356335355 cutBits guard 11 0
theorem b0 : ((binary.drop 0).take 1).all bf = true := closeBool
theorem b1 : ((binary.drop 1).take 1).all bf = true := closeBool
theorem b2 : ((binary.drop 2).take 1).all bf = true := closeBool
theorem b3 : ((binary.drop 3).take 1).all bf = true := closeBool
theorem b4 : ((binary.drop 4).take 1).all bf = true := closeBool
theorem b5 : ((binary.drop 5).take 1).all bf = true := closeBool
theorem b6 : ((binary.drop 6).take 1).all bf = true := closeBool
theorem b7 : ((binary.drop 7).take 1).all bf = true := closeBool
theorem b8 : ((binary.drop 8).take 1).all bf = true := closeBool
theorem b9 : ((binary.drop 9).take 1).all bf = true := closeBool
theorem b10 : ((binary.drop 10).take 1).all bf = true := closeBool
theorem b11 : ((binary.drop 11).take 1).all bf = true := closeBool
theorem b12 : ((binary.drop 12).take 1).all bf = true := closeBool
theorem b13 : ((binary.drop 13).take 1).all bf = true := closeBool
theorem b14 : ((binary.drop 14).take 1).all bf = true := closeBool
theorem b15 : ((binary.drop 15).take 1).all bf = true := closeBool
theorem b16 : ((binary.drop 16).take 1).all bf = true := closeBool
theorem b17 : ((binary.drop 17).take 1).all bf = true := closeBool
theorem b18 : ((binary.drop 18).take 1).all bf = true := closeBool
theorem b19 : ((binary.drop 19).take 1).all bf = true := closeBool
theorem b20 : ((binary.drop 20).take 1).all bf = true := closeBool
theorem b21 : ((binary.drop 21).take 1).all bf = true := closeBool
theorem b22 : ((binary.drop 22).take 1).all bf = true := closeBool
theorem b23 : ((binary.drop 23).take 1).all bf = true := closeBool
theorem b24 : ((binary.drop 24).take 1).all bf = true := closeBool
theorem b25 : ((binary.drop 25).take 1).all bf = true := closeBool
theorem b26 : ((binary.drop 26).take 1).all bf = true := closeBool
theorem b27 : ((binary.drop 27).take 1).all bf = true := closeBool
theorem b28 : ((binary.drop 28).take 1).all bf = true := closeBool
theorem b29 : ((binary.drop 29).take 1).all bf = true := closeBool
theorem b30 : ((binary.drop 30).take 1).all bf = true := closeBool
theorem b31 : ((binary.drop 31).take 1).all bf = true := closeBool
theorem b32 : ((binary.drop 32).take 1).all bf = true := closeBool
theorem b33 : ((binary.drop 33).take 1).all bf = true := closeBool
theorem b34 : ((binary.drop 34).take 1).all bf = true := closeBool
theorem b35 : ((binary.drop 35).take 1).all bf = true := closeBool
theorem b36 : ((binary.drop 36).take 1).all bf = true := closeBool
theorem b37 : (binary.drop 37).all bf = true := closeBool
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bAll : binary.all bf = true := (all_next binary bf 0 1 b0 (all_next binary bf 1 1 b1 (all_next binary bf 2 1 b2 (all_next binary bf 3 1 b3 (all_next binary bf 4 1 b4 (all_next binary bf 5 1 b5 (all_next binary bf 6 1 b6 (all_next binary bf 7 1 b7 (all_next binary bf 8 1 b8 (all_next binary bf 9 1 b9 (all_next binary bf 10 1 b10 (all_next binary bf 11 1 b11 (all_next binary bf 12 1 b12 (all_next binary bf 13 1 b13 (all_next binary bf 14 1 b14 (all_next binary bf 15 1 b15 (all_next binary bf 16 1 b16 (all_next binary bf 17 1 b17 (all_next binary bf 18 1 b18 (all_next binary bf 19 1 b19 (all_next binary bf 20 1 b20 (all_next binary bf 21 1 b21 (all_next binary bf 22 1 b22 (all_next binary bf 23 1 b23 (all_next binary bf 24 1 b24 (all_next binary bf 25 1 b25 (all_next binary bf 26 1 b26 (all_next binary bf 27 1 b27 (all_next binary bf 28 1 b28 (all_next binary bf 29 1 b29 (all_next binary bf 30 1 b30 (all_next binary bf 31 1 b31 (all_next binary bf 32 1 b32 (all_next binary bf 33 1 b33 (all_next binary bf 34 1 b34 (all_next binary bf 35 1 b35 (all_next binary bf 36 1 b36 b37)))))))))))))))))))))))))))))))))))))
theorem u0 : ((unary.drop 0).take 3).all uf = true := closeBool
theorem u1 : ((unary.drop 3).take 3).all uf = true := closeBool
theorem u2 : (unary.drop 6).all uf = true := closeBool
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uAll : unary.all uf = true := (all_next unary uf 0 3 u0 (all_next unary uf 3 3 u1 u2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solution (h : ∀ j ∈ lower, BankLB1 j.1 2655 (j.2-1)) : RF1 64356335355 2655 12 2655 :=
  oneRootD prune admissible cutBits guard init lower base (by decide +kernel) (by decide +kernel)
    (fromKidsG prune (m := 64356335355) (p := cutBits) (g := guard) (k := 9) (nu := 1) base binary unary (by decide +kernel) rfl rfl bAll uAll) h
end Fast681B
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace Deep536A
def job : Job := ⟨62174764665,3679,11,0xfffffffffffffffffffffffffffffffffff,0x820820820820820820820820,0x9249249249238e38e38e38a1,[(62174764608,10),(62159822457,9),(44722199145,8),(53448481905,8),(61218463296,8),(61083749944,8),(61083975736,8),(61083979264,8),(426088000,8),(61218459705,7),(62159822400,7),(62174531136,7),(62174760960,7),(26850203225,7),(27269632025,7),(44034333289,7)]⟩
def s0 : List Sample := [onAxes 60144451640 3597 6 1 [],onAxes 44034165353 2635 6 1 [],onAxes 27269632000 1628 6 1 [],onAxes 51554517032 3596 6 1 [17184129064],onAxes 34374917696 2636 7 1 [4263488],onAxes 60144225848 3595 6 1 [],onAxes 61218459705 2628 7 1 [8604909576,17184129081],onAxes 62174764608 3590 8 1 [2030309440,8739127808]]
theorem s0good : ∀ c ∈ s0, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 40) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 99) ball_nil))))))))
def s1 : List Sample := [onAxes 61218463353 2633 7 1 [17184300624,17195045904],onAxes 34659893297 3161 6 1 [],onAxes 51554291240 3594 6 1 [17184064552],onAxes 61218459705 3141 7 1 [8604909576],onAxes 42960423521 2634 6 1 [8592032289],onAxes 42958326336 2626 4 1 [8598585856],onAxes 60815540280 2572 6 1 [8726282296],onAxes 61218459705 2633 7 1 [17184296976]]
theorem s1good : ∀ c ∈ s1, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 45) (ball_cons (certifiedCount 63) ball_nil))))))))
def s2 : List Sample := [onAxes 34370719777 3141 6 1 [10780672],onAxes 61218459705 3140 7 1 [8604909576,17184129081],onAxes 61218463353 2633 7 1 [15175680,17184300624],onAxes 61218463296 2632 7 1 [17184132672,17184300608],onAxes 61218459705 3588 7 1 [1074008121,8604909576],onAxes 35438071865 2112 6 1 [4329488,4456456,4456505],onAxes 61218459705 2124 7 1 [8604909576,17184129081],onAxes 61218463353 2634 8 1 [17184130105,17184298041]]
theorem s2good : ∀ c ∈ s2, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 24) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 99) ball_nil))))))))
def s3 : List Sample := [onAxes 9276202560 3596 7 1 [269888],onAxes 61218463296 3592 7 1 [1074011712,17184297984],onAxes 9670332992 1614 6 1 [1080299584],onAxes 60144455208 3594 7 1 [229416,14909440],onAxes 61218459705 2632 7 1 [8592064569,17184296976],onAxes 44034333289 2113 6 1 [170560,10915840,8600715784],onAxes 52359823416 1565 7 1 [34907258920],onAxes 35572390520 2631 8 1 [138707464]]
theorem s3good : ∀ c ∈ s3, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 56) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 49) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 56) (ball_cons (certifiedCount 42) (ball_cons (certifiedCount 56) ball_nil))))))))
def s4 : List Sample := [onAxes 61218430016 2120 5 1 [17184265216,17184267328],onAxes 34374647808 1548 5 1 [],onAxes 52349180993 1118 7 1 [],onAxes 61218463353 2638 8 1 [17194878009],onAxes 52357499952 3091 6 1 [12582960],onAxes 44034165353 2633 6 1 [2665],onAxes 61906325561 2572 7 1 [1090785337],onAxes 26850203200 1102 7 1 [8592066112]]
theorem s4good : ∀ c ∈ s4, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 48) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 28) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 84) (ball_cons (certifiedCount 35) ball_nil))))))))
def s5 : List Sample := [onAxes 35448659456 2632 7 1 [4428800,1074011648],onAxes 61218463296 2634 7 1 [17184297984,18258302016],onAxes 61218463353 2116 7 1 [14942265,8604910088,17184132688],onAxes 61218463296 2632 7 1 [17184132672,17184297984],onAxes 34359777913 2626 6 1 [36880,36921],onAxes 61625307192 3612 8 1 [1092882488],onAxes 34370588713 2124 6 1 [102441,10780680],onAxes 44034165353 523 5 1 [42960161320]]
theorem s5good : ∀ c ∈ s5, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 40) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 35) ball_nil))))))))
def s6 : List Sample := [onAxes 34370558561 2632 7 1 [69665,72256],onAxes 53435636800 3092 5 1 [1090526272],onAxes 61488864832 3606 8 1 [8590230016,9680753216],onAxes 61083975736 3604 7 1 [14680120,14909440],onAxes 62174761017 3140 7 1 [8739127353,9561210888],onAxes 34370488937 2634 6 1 [262249],onAxes 61218463353 3656 7 1 [237120,15175737]]
theorem s6good : ∀ c ∈ s6, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 30) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 48) (ball_cons (certifiedCount 54) (ball_cons (certifiedCount 96) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 99) ball_nil)))))))
def samples := s0++s1++s2++s3++s4++s5++s6
theorem certified : ∀ c ∈ samples, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good) s4good) s5good) s6good)
def prune := dispatchedPlus samples 0x2c08300000110a0000f0404000449c680000050100000001a0000000000000000c8000000000000000020000058d80000000f800000000000000000000000000000006d880000000c00000001600000229c0000000880000060b00006b6040000000000000000100000073200000011a0000052bc0000044100000060d0000b1e5e000000000000021068000003970000000000000000000002208680000010100000001600000006c0000000000000000d0000023040000320080000000d8006345b6000151f060000016040111614600000000500000002c00000002c000361068000008aa00000111a0000000c80004ec8d800000000000000000000005240000000000000115010000011020000000440152cbc1000000682000072d1800000006c0000045900000020d00008872e00681082c0000035b0000000220000091061808b087400032a82800000000000000006000000000000200cf80000001a000003604000000008000222d2861c0488302341030a000002c6c0000000000000000c00000105a00000000800000000000000000000000004000000004000046c6800000000644480154000000000001042c18000000000000001480000022340000000000000088b0000002340000000a800000648800001901000000002000000000006080ce80000000100000000a0000000000001840200000001b000000034000021c2c0000000000000002200000156000000000400000001000000028000088e3600000000000000000000000000000000000002010ac0000023410000000000000000020000000000111635b0000398830000001160000d220c0000000100000001600000000000000000150e1ad8100000000300000003c000364e300000000000000092a06a870d6c0000004a8000000001b644480100000000001b163cbc00000000000000002000002f060000000000000041b00000000d000000150386b616080000045400000000000000000000000181410d44042800000a81000000004000000000000000000d1c2db02000158502012811610000006db00000000100000002c0000000340000089b00000000000000001800000001000000445000000000004910a08006b61c08000000000000000360000033060000036040000000580006c13600000360c000004404000000c080000111b0000000000000000480000000d8000016010000000000000000080000065b0000002050000000006c70d2604000000cd80000002200000000a000000030000002c800003cab60000000000000000000000000000000000000000024c000000000000526c800000082e00000111e0001102300000000680000000000000001400000000000000000115240c9b0035b2204005203608000646c10000408810000000000000000000832410580007848600000ac6400000022c00000005800000032000000036017b2686c000007d900000000000000000c000000000000000000000000000000a0406000001a2c000000000000000000000000000002d6c08000000002954408ad00006b62000000003c0005480080000000d0000011360000012b400b6c341000000a83000000b02000000004000006c88000000000011b111a000000004000000000000007280000000080000044540000000b000000000000001b4400000000000000d1b00000000d0000015180000000300302240d80000000000000005a00000000000000001000044d99000000b50000000000000000150000000b60065b1108000001c14000006c100000150b00000000000000360c0000000000000058200000004e00190442c0000004180000000b000000000000001ad800000000800000002000000000000000044000003088416ac606000000006000111cc870602a8d800000e90000120308000001a540293a2880000000000000032040000000080000008080004428b00000000c0000002a00000288d80000000000000852200000002c00000000000001b0d000010b5e0000000040000000080000000000000003600022209c0320c89980008808400000003e00000000000000000000000bb1000020d5a0000000340000000080000088500015a21a0000000d80001ad828000000110075b112000d8b6410000000002a02b4e9b0000000440000000440006465100000000000000050800000004400000091195415102000000000000000a2c00000381000000002000001a36000000000000000068000000320000000000000000400000000a8000000010000000160000000000000001880000000000000005e00000003400000000000000010000028d2000002223400000001250cd868200000033600011142c000000010000006810000000060000000000000000000006409c0038d83020000000000000000000000000000000323a00000000000d16100800000005000000a640c8b3360400008a8d80003820200000000600000162800028d1b00000000b00000003e0000016040000034a0000000000000000000000000040006c44100000001600000191a0000000000000000d80000000d0000000040000000097824c64580000000000000000000000000000000000800000cb200008010a0000000003af2e186000001101000002b1a0000000000000000600000002b00000006c0000000000000000b11527551000000000000000000000000002000000804000000b020000000000000001900000020100000002200000002c00000005800001001000000002000001a08000000078000000000000088040000000000000000880000111900000002200000006c000002c1800000d83000002f14000320214000000000218bd68e000000022000005608000222c8000000008006ce8304000005a0c00e6c3410000bd696000000002010b61a0800062d868000000000000004160000000440000000080000058100000006400000022c00000a968000000000000082080000000340000000200000000c0000000200000000d80000000080000001100000000000000206c0000000d800001ba800000321600000000000000080800000000000001b6c00000006c00000c1b002240e960000000220000000d00000000000000000a00000003c0000036080000030280001cb810000032080001b161000000059800000803000000016000120c10000000458000000000000000620002a1834000000418000000000000101140000000885205420a8000000000000000220000000000000041b00000000b0000019040000000d80000000000000162300000001c0000000000000000d8e6435b02000000000000005e440000000000006c10100000033e0000000080000000d8000000111cb45b604000003604000000110000018af0000005161473216880000059680000000d000000e3a000000000000007888000008810000000000000014080005e586803ec841500000001a00000006c0000000000000000b00000000000000322c000006c5800000a010000032580000000000000000000000000100001030200000362c00008045800000001000000004000000098000002d780000000300597b0040000044d8000002c200000000b00895326c00000006c00000086800000000000002254000000000000000150000000110000000000000000000000000d800000000000010d6c0140d6c28000000000000000220000000360000000000000000000000000000041910c000006c2c00000000000001b3100000006400000000c0001c2c10000000220038603020000000000000000d800004882000000044017ad2c6c00000000000000026000000040000000000000000000000000000000000020000000080000029b2a1ad810100011111c0068f282c0000044100000149000000001800000006c08e1ad81000001102003910d6c000001610000000008d6c0d91100000326a00000002c00000000000000000000000062000000000022624c68c0835b0100000001a000000000000002c20000000000000000440000000940000000300000011c0000022320000020800000000000000000200000306800036022c000000000034341b60000b05080000036c80116c04a0000000020000010520000000bc000007c200000cb2f000001b6c0000000100000000000000001b0000000060000000100000001b00146c682000000000000000000000546c080000000d000000014000000054000000068000000000000000000000000000000000000000010100000110200019043000000459000000000000000d06000000000000002db0000000011ad871a0400000008c0001e042000000000000000014000001a0c02a360c10000011280abc0ad2c00000362c0000000000000000000000000000011163000000000000001881000000000000000428000001c5800000591000001b040000000000000000000000000d0000011160000000000001a893000000000000000006000000000000000000000c813500000001635b221c08000000008d04d93040000000000000002300000000d8044385820000000000000000000000000000000000000000224a0000000005b6046c3000000024000000d6000000000800000c9780000000100000000200000004400000007000000036000000066000001ebc00000001051a6c101000000016000001ad8000003810000000020000303360000000000000000000000001600000006a0000022080000001b00000000000000000200000540c0000000d80000000c000000000000003ac800000042000000b8736d868104000004408000002808000000000000024020000020c4682020cd8000298af00000002000000040c0000045b000030d85000088602000000000000003ca000035b11000c0ad140000b0404000006c222520480d0c045833600002322c0000000680000000a0000011160000006d80000058180003593600000020600007222c00d6c38100001469b18d8504020000000080000000100004408400000006c00000000000000008802080d8100000000000000000000000018800034781000cdb60400000203000e6c34100640550c000000e0200000000001b640cf800000a0500000000c0000106407116c05500001cb8400002a91a0000000080000000c80005c39b0000005040000000d800000008800000702000000004000001e0c0070c10880007470200000000400000000000000000000000000000000000000001a180000000d8000101810000d810400000006c0002c8c60000010ac000000206000002e6c0000048880000c50c000019102000004c6c00054d51000000201000000004000000c1000000000361a748020000000000000000cc0000000580000002f00000002000000006c00000298800000082000000000000000000000003cd8000000000079b0104000000000000000002a0a2c6b600000030200000000400000000000000003000001b04019031a8800000006800000d8b000000000015013e2c0000000000000090b00008a6080000052400001604300000150c00000000000000000c000000430000007022a3c60d6c00000000000000c80800001b1b00000000408e9362400002208080000000a0000882360000016080000000600000000b00000006c4021b027c0000000000002569b0c14702020000000000002204d80000488d00000023e00018360c000000000000008b6000000000008b20e5c2871608200000002d0000000000000008d881b020818000005a804b15110c0000000000032030200000009100006b60c2c082183400000b4200000000b00000001a000000000000008451b443818600343b22e00820360800000281000000002000000036000000010000000153620382820000000000000000d800b2034f800000022000053002000000000d0b3658c00000001b00006b6200000000340000651800000001b00000116400000000c000000000000000360000000000000000d8000006c080000000100000000000000000000000000000000202000000008000000000000000988000010810004f8b1a00007545c00000001800000000000003636000000404000005d10c2010181221469f060000000740031c41300000000000000000000000400400000000000000000000000004000006c2c0000028d800009b14 1021 5 5 1
theorem admissible : safe 62174764665 (TARGET_FULL &&& 62174764665) prune := plus_safe certified _ _ _ _ _

theorem g0_0 : job.deepPart prune 0 0 11 := closeBool
theorem g0_11 : job.deepPart prune 0 11 11 := closeBool
theorem g0_22 : job.deepPart prune 0 22 11 := closeBool
theorem g0_33 : job.deepPart prune 0 33 11 := closeBool
theorem g0_44 : job.deepPart prune 0 44 11 := closeBool
theorem g0_55 : job.deepPart prune 0 55 11 := closeBool
theorem g0_66 : job.deepPart prune 0 66 11 := closeBool
theorem g0_77 : job.deepRest prune 0 77 := closeBool
theorem b0 : job.part prune 0 1 := job.deepOne prune 0 (joinDeep g0_0 (joinDeep g0_11 (joinDeep g0_22 (joinDeep g0_33 (joinDeep g0_44 (joinDeep g0_55 (joinDeep g0_66 g0_77)))))))
theorem g1_0 : job.deepPart prune 1 0 7 := closeBool
theorem g1_7 : job.deepPart prune 1 7 7 := closeBool
theorem g1_14 : job.deepPart prune 1 14 7 := closeBool
theorem g1_21 : job.deepPart prune 1 21 7 := closeBool
theorem g1_28 : job.deepPart prune 1 28 7 := closeBool
theorem g1_35 : job.deepPart prune 1 35 7 := closeBool
theorem g1_42 : job.deepPart prune 1 42 7 := closeBool
theorem g1_49 : job.deepPart prune 1 49 7 := closeBool
theorem g1_56 : job.deepPart prune 1 56 7 := closeBool
theorem g1_63 : job.deepPart prune 1 63 7 := closeBool
theorem g1_70 : job.deepPart prune 1 70 7 := closeBool
theorem g1_77 : job.deepRest prune 1 77 := closeBool
theorem b1 : job.part prune 1 1 := job.deepOne prune 1 (joinDeep g1_0 (joinDeep g1_7 (joinDeep g1_14 (joinDeep g1_21 (joinDeep g1_28 (joinDeep g1_35 (joinDeep g1_42 (joinDeep g1_49 (joinDeep g1_56 (joinDeep g1_63 (joinDeep g1_70 g1_77)))))))))))
theorem g2_0 : job.deepPart prune 2 0 4 := closeBool
theorem g2_4 : job.deepPart prune 2 4 4 := closeBool
theorem g2_8 : job.deepPart prune 2 8 4 := closeBool
theorem g2_12 : job.deepPart prune 2 12 4 := closeBool
theorem g2_16 : job.deepPart prune 2 16 4 := closeBool
theorem g2_20 : job.deepPart prune 2 20 4 := closeBool
theorem g2_24 : job.deepPart prune 2 24 4 := closeBool
theorem g2_28 : job.deepPart prune 2 28 4 := closeBool
theorem g2_32 : job.deepPart prune 2 32 4 := closeBool
theorem g2_36 : job.deepPart prune 2 36 4 := closeBool
theorem g2_40 : job.deepPart prune 2 40 4 := closeBool
theorem g2_44 : job.deepPart prune 2 44 4 := closeBool
theorem g2_48 : job.deepPart prune 2 48 4 := closeBool
theorem g2_52 : job.deepPart prune 2 52 4 := closeBool
theorem g2_56 : job.deepPart prune 2 56 4 := closeBool
theorem g2_60 : job.deepPart prune 2 60 4 := closeBool
theorem g2_64 : job.deepPart prune 2 64 4 := closeBool
theorem g2_68 : job.deepPart prune 2 68 4 := closeBool
theorem g2_72 : job.deepPart prune 2 72 4 := closeBool
theorem g2_76 : job.deepPart prune 2 76 4 := closeBool
theorem g2_80 : job.deepPart prune 2 80 4 := closeBool
theorem g2_84 : job.deepRest prune 2 84 := closeBool
theorem b2 : job.part prune 2 1 := job.deepOne prune 2 (joinDeep g2_0 (joinDeep g2_4 (joinDeep g2_8 (joinDeep g2_12 (joinDeep g2_16 (joinDeep g2_20 (joinDeep g2_24 (joinDeep g2_28 (joinDeep g2_32 (joinDeep g2_36 (joinDeep g2_40 (joinDeep g2_44 (joinDeep g2_48 (joinDeep g2_52 (joinDeep g2_56 (joinDeep g2_60 (joinDeep g2_64 (joinDeep g2_68 (joinDeep g2_72 (joinDeep g2_76 (joinDeep g2_80 g2_84)))))))))))))))))))))
theorem b3 : job.part prune 3 1 := closeBool
theorem g4_0 : job.deepPart prune 4 0 10 := closeBool
theorem g4_10 : job.deepPart prune 4 10 10 := closeBool
theorem g4_20 : job.deepPart prune 4 20 10 := closeBool
theorem g4_30 : job.deepPart prune 4 30 10 := closeBool
theorem g4_40 : job.deepPart prune 4 40 10 := closeBool
theorem g4_50 : job.deepPart prune 4 50 10 := closeBool
theorem g4_60 : job.deepRest prune 4 60 := closeBool
theorem b4 : job.part prune 4 1 := job.deepOne prune 4 (joinDeep g4_0 (joinDeep g4_10 (joinDeep g4_20 (joinDeep g4_30 (joinDeep g4_40 (joinDeep g4_50 g4_60))))))
theorem g5_0 : job.deepPart prune 5 0 13 := closeBool
theorem g5_13 : job.deepPart prune 5 13 13 := closeBool
theorem g5_26 : job.deepPart prune 5 26 13 := closeBool
theorem g5_39 : job.deepRest prune 5 39 := closeBool
theorem b5 : job.part prune 5 1 := job.deepOne prune 5 (joinDeep g5_0 (joinDeep g5_13 (joinDeep g5_26 g5_39)))
theorem b6 : job.part prune 6 1 := closeBool
theorem g7_0 : job.deepPart prune 7 0 13 := closeBool
theorem g7_13 : job.deepPart prune 7 13 13 := closeBool
theorem g7_26 : job.deepPart prune 7 26 13 := closeBool
theorem g7_39 : job.deepPart prune 7 39 13 := closeBool
theorem g7_52 : job.deepPart prune 7 52 13 := closeBool
theorem g7_65 : job.deepPart prune 7 65 13 := closeBool
theorem g7_78 : job.deepRest prune 7 78 := closeBool
theorem b7 : job.part prune 7 1 := job.deepOne prune 7 (joinDeep g7_0 (joinDeep g7_13 (joinDeep g7_26 (joinDeep g7_39 (joinDeep g7_52 (joinDeep g7_65 g7_78))))))
theorem b8 : job.part prune 8 1 := closeBool
theorem b9 : job.part prune 9 1 := closeBool
theorem g10_0 : job.deepPart prune 10 0 13 := closeBool
theorem g10_13 : job.deepPart prune 10 13 13 := closeBool
theorem g10_26 : job.deepPart prune 10 26 13 := closeBool
theorem g10_39 : job.deepRest prune 10 39 := closeBool
theorem b10 : job.part prune 10 1 := job.deepOne prune 10 (joinDeep g10_0 (joinDeep g10_13 (joinDeep g10_26 g10_39)))
theorem g11_0 : job.deepPart prune 11 0 7 := closeBool
theorem g11_7 : job.deepPart prune 11 7 7 := closeBool
theorem g11_14 : job.deepPart prune 11 14 7 := closeBool
theorem g11_21 : job.deepPart prune 11 21 7 := closeBool
theorem g11_28 : job.deepPart prune 11 28 7 := closeBool
theorem g11_35 : job.deepPart prune 11 35 7 := closeBool
theorem g11_42 : job.deepPart prune 11 42 7 := closeBool
theorem g11_49 : job.deepPart prune 11 49 7 := closeBool
theorem g11_56 : job.deepPart prune 11 56 7 := closeBool
theorem g11_63 : job.deepPart prune 11 63 7 := closeBool
theorem g11_70 : job.deepRest prune 11 70 := closeBool
theorem b11 : job.part prune 11 1 := job.deepOne prune 11 (joinDeep g11_0 (joinDeep g11_7 (joinDeep g11_14 (joinDeep g11_21 (joinDeep g11_28 (joinDeep g11_35 (joinDeep g11_42 (joinDeep g11_49 (joinDeep g11_56 (joinDeep g11_63 g11_70))))))))))
theorem b12 : job.part prune 12 3 := closeBool
theorem b15 : job.part prune 15 5 := closeBool
theorem g20_0 : job.deepPart prune 20 0 10 := closeBool
theorem g20_10 : job.deepPart prune 20 10 10 := closeBool
theorem g20_20 : job.deepPart prune 20 20 10 := closeBool
theorem g20_30 : job.deepPart prune 20 30 10 := closeBool
theorem g20_40 : job.deepPart prune 20 40 10 := closeBool
theorem g20_50 : job.deepRest prune 20 50 := closeBool
theorem b20 : job.part prune 20 1 := job.deepOne prune 20 (joinDeep g20_0 (joinDeep g20_10 (joinDeep g20_20 (joinDeep g20_30 (joinDeep g20_40 g20_50)))))
theorem b21 : job.part prune 21 1 := closeBool
theorem b22 : job.part prune 22 3 := closeBool
theorem g25_0 : job.deepPart prune 25 0 13 := closeBool
theorem g25_13 : job.deepPart prune 25 13 13 := closeBool
theorem g25_26 : job.deepPart prune 25 26 13 := closeBool
theorem g25_39 : job.deepRest prune 25 39 := closeBool
theorem b25 : job.part prune 25 1 := job.deepOne prune 25 (joinDeep g25_0 (joinDeep g25_13 (joinDeep g25_26 g25_39)))
theorem b26 : job.part prune 26 6 := closeBool
theorem b32 : job.part prune 32 1 := closeBool
theorem g33_0 : job.deepPart prune 33 0 10 := closeBool
theorem g33_10 : job.deepPart prune 33 10 10 := closeBool
theorem g33_20 : job.deepPart prune 33 20 10 := closeBool
theorem g33_30 : job.deepPart prune 33 30 10 := closeBool
theorem g33_40 : job.deepRest prune 33 40 := closeBool
theorem b33 : job.part prune 33 1 := job.deepOne prune 33 (joinDeep g33_0 (joinDeep g33_10 (joinDeep g33_20 (joinDeep g33_30 g33_40))))
theorem b34 : job.part prune 34 6 := closeBool
theorem b40 : job.part prune 40 1 := closeBool
theorem g41_0 : job.deepPart prune 41 0 9 := closeBool
theorem g41_9 : job.deepPart prune 41 9 9 := closeBool
theorem g41_18 : job.deepPart prune 41 18 9 := closeBool
theorem g41_27 : job.deepPart prune 41 27 9 := closeBool
theorem g41_36 : job.deepRest prune 41 36 := closeBool
theorem b41 : job.part prune 41 1 := job.deepOne prune 41 (joinDeep g41_0 (joinDeep g41_9 (joinDeep g41_18 (joinDeep g41_27 g41_36))))
theorem b42 : job.part prune 42 5 := closeBool
theorem g47_0 : job.deepPart prune 47 0 7 := closeBool
theorem g47_7 : job.deepPart prune 47 7 7 := closeBool
theorem g47_14 : job.deepPart prune 47 14 7 := closeBool
theorem g47_21 : job.deepPart prune 47 21 7 := closeBool
theorem g47_28 : job.deepPart prune 47 28 7 := closeBool
theorem g47_35 : job.deepPart prune 47 35 7 := closeBool
theorem g47_42 : job.deepPart prune 47 42 7 := closeBool
theorem g47_49 : job.deepPart prune 47 49 7 := closeBool
theorem g47_56 : job.deepPart prune 47 56 7 := closeBool
theorem g47_63 : job.deepRest prune 47 63 := closeBool
theorem b47 : job.part prune 47 1 := job.deepOne prune 47 (joinDeep g47_0 (joinDeep g47_7 (joinDeep g47_14 (joinDeep g47_21 (joinDeep g47_28 (joinDeep g47_35 (joinDeep g47_42 (joinDeep g47_49 (joinDeep g47_56 g47_63)))))))))
theorem b48 : job.part prune 48 3 := closeBool
theorem b51 : job.part prune 51 1 := closeBool
theorem g52_0 : job.deepPart prune 52 0 7 := closeBool
theorem g52_7 : job.deepPart prune 52 7 7 := closeBool
theorem g52_14 : job.deepPart prune 52 14 7 := closeBool
theorem g52_21 : job.deepPart prune 52 21 7 := closeBool
theorem g52_28 : job.deepPart prune 52 28 7 := closeBool
theorem g52_35 : job.deepPart prune 52 35 7 := closeBool
theorem g52_42 : job.deepPart prune 52 42 7 := closeBool
theorem g52_49 : job.deepRest prune 52 49 := closeBool
theorem b52 : job.part prune 52 1 := job.deepOne prune 52 (joinDeep g52_0 (joinDeep g52_7 (joinDeep g52_14 (joinDeep g52_21 (joinDeep g52_28 (joinDeep g52_35 (joinDeep g52_42 g52_49)))))))
theorem g53_0 : job.deepPart prune 53 0 11 := closeBool
theorem g53_11 : job.deepPart prune 53 11 11 := closeBool
theorem g53_22 : job.deepPart prune 53 22 11 := closeBool
theorem g53_33 : job.deepPart prune 53 33 11 := closeBool
theorem g53_44 : job.deepRest prune 53 44 := closeBool
theorem b53 : job.part prune 53 1 := job.deepOne prune 53 (joinDeep g53_0 (joinDeep g53_11 (joinDeep g53_22 (joinDeep g53_33 g53_44))))
theorem g54_0 : job.deepPart prune 54 0 13 := closeBool
theorem g54_13 : job.deepPart prune 54 13 13 := closeBool
theorem g54_26 : job.deepPart prune 54 26 13 := closeBool
theorem g54_39 : job.deepPart prune 54 39 13 := closeBool
theorem g54_52 : job.deepRest prune 54 52 := closeBool
theorem b54 : job.part prune 54 1 := job.deepOne prune 54 (joinDeep g54_0 (joinDeep g54_13 (joinDeep g54_26 (joinDeep g54_39 g54_52))))
theorem b55 : job.part prune 55 5 := closeBool
theorem g60_0 : job.deepPart prune 60 0 9 := closeBool
theorem g60_9 : job.deepPart prune 60 9 9 := closeBool
theorem g60_18 : job.deepPart prune 60 18 9 := closeBool
theorem g60_27 : job.deepPart prune 60 27 9 := closeBool
theorem g60_36 : job.deepPart prune 60 36 9 := closeBool
theorem g60_45 : job.deepPart prune 60 45 9 := closeBool
theorem g60_54 : job.deepPart prune 60 54 9 := closeBool
theorem g60_63 : job.deepRest prune 60 63 := closeBool
theorem b60 : job.part prune 60 1 := job.deepOne prune 60 (joinDeep g60_0 (joinDeep g60_9 (joinDeep g60_18 (joinDeep g60_27 (joinDeep g60_36 (joinDeep g60_45 (joinDeep g60_54 g60_63)))))))
theorem b61 : job.part prune 61 3 := closeBool
theorem g64_0 : job.deepPart prune 64 0 6 := closeBool
theorem g64_6 : job.deepPart prune 64 6 6 := closeBool
theorem g64_12 : job.deepPart prune 64 12 6 := closeBool
theorem g64_18 : job.deepPart prune 64 18 6 := closeBool
theorem g64_24 : job.deepPart prune 64 24 6 := closeBool
theorem g64_30 : job.deepPart prune 64 30 6 := closeBool
theorem g64_36 : job.deepPart prune 64 36 6 := closeBool
theorem g64_42 : job.deepPart prune 64 42 6 := closeBool
theorem g64_48 : job.deepPart prune 64 48 6 := closeBool
theorem g64_54 : job.deepRest prune 64 54 := closeBool
theorem b64 : job.part prune 64 1 := job.deepOne prune 64 (joinDeep g64_0 (joinDeep g64_6 (joinDeep g64_12 (joinDeep g64_18 (joinDeep g64_24 (joinDeep g64_30 (joinDeep g64_36 (joinDeep g64_42 (joinDeep g64_48 g64_54)))))))))
theorem b65 : job.part prune 65 1 := closeBool
theorem g66_0 : job.deepPart prune 66 0 13 := closeBool
theorem g66_13 : job.deepPart prune 66 13 13 := closeBool
theorem g66_26 : job.deepPart prune 66 26 13 := closeBool
theorem g66_39 : job.deepPart prune 66 39 13 := closeBool
theorem g66_52 : job.deepRest prune 66 52 := closeBool
theorem b66 : job.part prune 66 1 := job.deepOne prune 66 (joinDeep g66_0 (joinDeep g66_13 (joinDeep g66_26 (joinDeep g66_39 g66_52))))
theorem b67 : job.part prune 67 5 := closeBool
theorem b72 : job.part prune 72 6 := closeBool
theorem b78 : job.part prune 78 6 := closeBool
theorem b84 : job.part prune 84 6 := closeBool
theorem b90 : job.part prune 90 6 := closeBool
theorem b96 : job.part prune 96 6 := closeBool
theorem b102 : job.part prune 102 2 := closeBool
theorem last : job.rest prune 104 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 3679 (x.2-1)) : RF1 62174764665 3679 11 3679 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 (combine b9 (combine b10 (combine b11 (combine b12 (combine b15 (combine b20 (combine b21 (combine b22 (combine b25 (combine b26 (combine b32 (combine b33 (combine b34 (combine b40 (combine b41 (combine b42 (combine b47 (combine b48 (combine b51 (combine b52 (combine b53 (combine b54 (combine b55 (combine b60 (combine b61 (combine b64 (combine b65 (combine b66 (combine b67 (combine b72 (combine b78 (combine b84 (combine b90 (combine b96 (combine b102 last)))))))))))))))))))))))))))))))))))))))))))) h
end Deep536A
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J547
def job : Job := ⟨62174764665,3167,11,0xfffffffffffffffffffffffffffffffffff,0x820820820820,0x9248e38e38e3,[(44722199145,8),(61218463296,8),(61083749944,8),(61083975736,8),(61083979264,8),(426088000,8),(62159822400,7),(27269632025,7)]⟩
def s0 : List Sample := [onAxes 26850203200 1094 7 1 [6656000],onAxes 34370486889 2123 6 1 [10748480],onAxes 26850203200 1098 7 1 [6656000],onAxes 26850203200 1094 7 1 [6555200],onAxes 44034165353 2122 6 1 [1074004073],onAxes 26850203200 1100 7 1 [1074009664],onAxes 26850203200 1098 7 1 [17184166912],onAxes 1080365632 1102 6 1 [70208]]
theorem s0good : ∀ c ∈ s0, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 16) ball_nil))))))))
def s1 : List Sample := [onAxes 6389760 1036 3 1 [],onAxes 60144451640 3084 6 1 [17184129080],onAxes 27269531200 1098 7 1 [419432000],onAxes 26850203200 1038 7 1 [1074106432],onAxes 27263080000 1094 7 1 [419532800],onAxes 62174531193 3162 8 1 [3705],onAxes 26850203200 1102 7 1 [1080299584],onAxes 26850203200 1088 6 1 [104000,6656000]]
theorem s1good : ∀ c ∈ s1, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) ball_nil))))))))
def s2 : List Sample := [onAxes 62174531193 3162 8 1 [14942265],onAxes 27269531200 1034 6 1 [1493434432],onAxes 62174761017 3164 8 1 [14942265],onAxes 61218463353 3148 8 1 [17184130105,17184132729],onAxes 27269531200 1096 6 1 [1493434432,17452500544],onAxes 26850203200 1102 7 1 [17186489344],onAxes 27269632000 1036 6 1 [1493438464],onAxes 26843649600 1092 5 1 [18253682240]]
theorem s2good : ∀ c ∈ s2, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 96) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 18) ball_nil))))))))
def s3 : List Sample := [onAxes 61218463353 3144 8 1 [3705,237120],onAxes 61218463296 2120 7 1 [17184132672,17184297984],onAxes 61083975736 3100 7 1 [229432],onAxes 44034333289 2120 7 1 [167977,170560],onAxes 27263080000 1030 6 1 [1493176384],onAxes 9938768448 1038 7 1 [1342443584,1346703424],onAxes 62174531193 2136 8 1 [17452500025,17452502608],onAxes 26850203200 1100 6 1 [17184130624]]
theorem s3good : ∀ c ∈ s3, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 54) (ball_cons (certifiedCount 56) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 30) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 35) ball_nil))))))))
def s4 : List Sample := [onAxes 62159818809 3076 7 1 [2030047233,2030047289],onAxes 61083975680 1036 6 1 [35307782144],onAxes 61083749888 1034 6 1 [35307653120],onAxes 60144225848 2058 6 1 [17184064568],onAxes 61218463353 2061 8 1 [17184132688,18258138193],onAxes 62159822457 3094 8 1 [1090523257],onAxes 61218459705 3084 7 1 [1074008121],onAxes 44034333289 2123 7 1 [170560]]
theorem s4good : ∀ c ∈ s4, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 55) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 56) ball_nil))))))))
def s5 : List Sample := [onAxes 27263080000 1108 6 1 [104000],onAxes 62159818809 1109 7 1 [35987263521],onAxes 27269633600 1100 7 1 [425984000,17452566080],onAxes 34370488936 2121 6 1 [2664,10750528],onAxes 62174764608 3160 8 1 [237120,14945856],onAxes 9670301248 1100 7 1 [6555200],onAxes 8877508160 1114 6 1 []]
theorem s5good : ∀ c ∈ s5, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 55) (ball_cons (certifiedCount 54) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 24) (ball_cons (certifiedCount 15) ball_nil)))))))
def samples := s0++s1++s2++s3++s4++s5
theorem certified : ∀ c ∈ samples, valid 62174764665 (TARGET_FULL &&& 62174764665) c := (eachAppend (eachAppend (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good) s4good) s5good)
def prune := dispatchedPlus samples 0x5000000a2c00012521c0000058180000001600000005e0000000000000000b00000001600000003a0000000000004058180000000000000022c0000000000000000100000001200000002c0000000580000000000000000000000002c000000c5c000000000000000060000000140000000000000001100000000000000000000000000000000485800000024000000b2c000002a340000000e8000000020000000000000040080004408380000000000000082c00000008c0000000000000001600010082c00000000000000000002ca56030000000460002802580000000000000002200000002c0000000580000001680002410a0000000000000000000000014b000000c9600000000000000002c00000001000000022000000000000000000000000110000001160000000000000000280000000b00000061600000000000000000000024902805e1d62200000002c0000004580000000000000000000000000000000000000000000000088f0b000078c040000046080004444080000000800000222c00000006c000000000000000000000000000000000580000000000000041600000002c000000000000005428000000000000000000000000000000001100000000000000000e00000000000000282000000000000000f100000000140002c8d11d04902910000000000000010580000000780000000000000231600000000000000000000000000000000000000000000000000000000000000000000040000000000000000b00000028600000002c0000000580000a20b0000000000000000000000000580000000100000159500000005200000000000000000000000022000000000000000088000000000000009820000000000000000000000000000000000000000001a00000182c0000000b00000000600000001600000000000000013800000016000000a040000000480000000180000000000000002c0000048280000000280000178f0000000000002804580000008b00000060800000162600000001c0000008b0000002a2000000000000000008000000000000000000000000000000000080000000000000002900000001400000463c0000000e80000000b0000000000000000140000019100000001600000000c0000000080000000000000000a0000000000000046340000000d80000000000784965c005af1458000000140000000050000000000000000000111c5810000000000000000000000000740000000380000000000011292c000000000000000000000000000000000000000000280000001100000079a0000000000000a0a48000005d480000001b5cbc28a040000000000000000f02144cd96000000000000000000000000000000000000000000140000000000005828780000001e00000005e0000000000000000000000000000000001e00000002800000887800000022000000018000000000000000000000000000000000000002010580000028080000000a00000021a0000000000000000000000000000000000000000000000000000000000024000001d1600000002800000000000000000000000000000001e9c0000000000000041600000054e0000000000000000000000000000000000a00000000000000017800000000000000000000000000000000050000002ae0000000000000000000000000000000002e00000003000000007800000000000000016000052a0a00000000000000012000000103000000014000000034000009010000000050000000440000000bc0120a28b80000000000000004400000000178f5014100001469600000000000000005400000000000000000000000014000000008000000010000003a400794050400000000000000000000000000000000a04000001c6c0000000000000010b0000000140000012280000000b0000000160000000000002414bc0000001380005930100000000000000000000000000000000000000001e04000005e3c000008d3000000018000000024000000088000000000000000000000505360000000580000000b000000027000000000000000048000000010000000000000000000051e0a08000003d20000000000000b280a0000000580000000000000000f00000141600000145800000000000000002000000014000174e280000000b00000000200002a71600000005c0000000000000000000000002c00000000000000000000000000005c5233000000000000000011000000000000000a5400000000000000000000000000000000000000003e380000000000000092600000002c0000000000000000600000078a0000000040000000080000000000000000000000161400000005000000000000000000000000000000001418000009c500000820800000020600000000000000857000000000000000004000000058000003c5000000022000000000000000094000009d10000000000000502340000a548c000009cb0000000020000000000000000bc000562860000000160000000040000000140000000900000010c000000000000000000000000000000011070000000000000000000000058980000001000000000000000008800000003000000000000000012000000000000000000042b572c0000000040000000880000000000000000b00000222c000000000000000000000000000000000000001a10580000000000148029600000070a00000005800000003000000000000d0082c0012e48140000008280000000a0000000000000000000000000000000012c00000000e0000000880000000000000001600000000000000000000000011800000000000000000000000000b2b5014100000001d0000000040000000700000000b000000000000000000000221058000000050000082a30000000040000000080000000000000000000000000000000001c00000000000000000000000000000005224000000110000000000001782500000d224c0000008580000000600000000000000008c0000001100000088800000201400000009c0000000b00008c482000000000000000034000000000000aca9e 509 7 5 1
theorem admissible : safe 62174764665 (TARGET_FULL &&& 62174764665) prune := plus_safe certified _ _ _ _ _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.part prune 64 8 := closeBool
theorem b9 : job.rest prune 72 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 3167 (x.2-1)) : RF1 62174764665 3167 11 3167 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 b9))))))))) h
end J547
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J549
def job : Job := ⟨62174531193,2651,10,0x7ffffffffffffffffffffff,0x20,0x23,[(61083749888,7)]⟩
def s0 : List Sample := [onAxes 61083749888 2584 7 1 [14683648],onAxes 61083749888 2578 7 1 [8738832896],onAxes 61083749888 2570 7 1 [35307653120],onAxes 27269531200 602 6 1 [],onAxes 62174527488 2136 6 1 [43631247360],onAxes 61083749888 2586 7 1 [34911291392],onAxes 61069069880 531 7 1 [43620764200],onAxes 35299266088 2579 6 1 [939524616,939527680]]
theorem s0good : ∀ c ∈ s0, valid 62174531193 (TARGET_FULL &&& 62174531193) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 20) ball_nil))))))))
def s1 : List Sample := [onAxes 52359594032 2072 6 1 [2097200,807403520],onAxes 61083749888 2586 7 1 [8726253056],onAxes 62174531136 2570 7 1 [9548333568,35995781184],onAxes 17999855616 2072 4 1 [547356672,813694976],onAxes 62159588985 2577 7 1 [1090522689],onAxes 61083749888 2586 7 1 [34905001472],onAxes 61069069880 2050 6 1 [8724152888,9529459256],onAxes 61083749944 2578 7 1 [14680120,8738832904]]
theorem s1good : ∀ c ∈ s1, valid 62174531193 (TARGET_FULL &&& 62174531193) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 48) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 54) ball_nil))))))))
def s2 : List Sample := [onAxes 61083749944 2563 7 1 [9531556360,9544139272],onAxes 27269531200 520 6 1 [1090782784,9011462656],onAxes 62174527488 2120 6 1 [43631247360,43916460032],onAxes 52359597568 2586 7 1 [512],onAxes 18134074880 2570 7 1 [939525632],onAxes 51942264368 2578 6 1 [134218288],onAxes 17999857152 2578 7 1 [14681600],onAxes 34366033449 2571 6 1 [6295040]]
theorem s2good : ∀ c ∈ s2, valid 62174531193 (TARGET_FULL &&& 62174531193) c := (ball_cons (certifiedCount 54) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 20) ball_nil))))))))
def s3 : List Sample := [onAxes 43889198648 2578 7 1 [939524152],onAxes 26724009472 2584 7 1 [939525632]]
theorem s3good : ∀ c ∈ s3, valid 62174531193 (TARGET_FULL &&& 62174531193) c := (ball_cons (certifiedCount 21) (ball_cons (certifiedCount 24) ball_nil))
def samples := s0++s1++s2++s3
theorem certified : ∀ c ∈ samples, valid 62174531193 (TARGET_FULL &&& 62174531193) c := (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good)
def prune := quickAny samples 5
theorem admissible : safe 62174531193 (TARGET_FULL &&& 62174531193) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.part prune 64 8 := closeBool
theorem b9 : job.rest prune 72 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2651 (x.2-1)) : RF1 62174531193 2651 10 2651 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 b9))))))))) h
end J549
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J300
def job : Job := ⟨801045487,2909,12,0xfffffffffffffffffffffffffffffffffffffff,0x20820820820820,0x24922861861861,[(255652815,11),(664697319,11),(732871403,11),(788724719,11),(800852975,11),(801045440,11),(12516335,10),(12250030,8),(251720655,8)]⟩
def s0 : List Sample := [onAxes 715655808 2584 7 1 [],onAxes 234938382 784 6 1 [234881038],onAxes 234939278 768 7 1 [234881038,234938368],onAxes 234939264 512 6 1 [67166464,234938624],onAxes 715655850 2560 7 1 [704643114,715653120],onAxes 234881934 785 7 1 [8],onAxes 186909312 600 6 1 []]
theorem s0good : ∀ c ∈ s0, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 36) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 12) ball_nil)))))))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 801045487 (TARGET_FULL &&& 801045487) c := s0good
def prune := quickAny samples 5
theorem admissible : safe 801045487 (TARGET_FULL &&& 801045487) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.rest prune 8 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2909 (x.2-1)) : RF1 801045487 2909 12 2909 := job.conclude prune admissible (combine b0 b1) h
end J300
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J183
def job : Job := ⟨62174764608,2654,10,0x7ffffffffffffffffffffffff,0x0,0x0,[]⟩
def s0 : List Sample := [onAxes 61083749888 2584 7 1 [14683648],onAxes 61083975680 2584 7 1 [939753472],onAxes 27269632000 596 7 1 [8730738688],onAxes 53435636800 2132 7 1 [822086720],onAxes 53435636800 2134 6 1 [],onAxes 26589793792 2586 7 1 [2048],onAxes 26061672448 604 7 1 [],onAxes 52489846784 2584 7 1 [10715136]]
theorem s0good : ∀ c ∈ s0, valid 62174764608 (TARGET_FULL &&& 62174764608) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 24) ball_nil))))))))
def s1 : List Sample := [onAxes 8992690752 598 6 1 []]
theorem s1good : ∀ c ∈ s1, valid 62174764608 (TARGET_FULL &&& 62174764608) c := (ball_cons (certifiedCount 16) ball_nil)
def samples := s0++s1
theorem certified : ∀ c ∈ samples, valid 62174764608 (TARGET_FULL &&& 62174764608) c := (eachAppend s0good s1good)
def prune := quickAny samples 5
theorem admissible : safe 62174764608 (TARGET_FULL &&& 62174764608) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.part prune 64 8 := closeBool
theorem b9 : job.rest prune 72 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2654 (x.2-1)) : RF1 62174764608 2654 10 2654 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 b9))))))))) h
end J183
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J150
def job : Job := ⟨732871360,2638,10,0x7fffffffffffffff,0x20820820820820,0x25964924924922,[(187478720,8),(184595136,6),(187433664,6),(187478016,6),(587348160,6),(715655808,6),(715825152,6),(11274944,5),(170435200,5)]⟩
def s0 : List Sample := [onAxes 570427520 2050 3 1 [128],onAxes 50343936 68 3 1 [8192],onAxes 167772800 514 3 1 [128],onAxes 2662400 516 3 1 [8192]]
theorem s0good : ∀ c ∈ s0, valid 732871360 (TARGET_FULL &&& 732871360) c := (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) ball_nil))))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 732871360 (TARGET_FULL &&& 732871360) c := s0good
def prune := quickAny samples 4
theorem admissible : safe 732871360 (TARGET_FULL &&& 732871360) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 9 := closeBool
theorem b1 : job.part prune 9 9 := closeBool
theorem b2 : job.part prune 18 9 := closeBool
theorem b3 : job.part prune 27 9 := closeBool
theorem b4 : job.part prune 36 9 := closeBool
theorem b5 : job.rest prune 45 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2638 (x.2-1)) : RF1 732871360 2638 10 2638 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 b5))))) h
end J150
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J308
def job : Job := ⟨50478382063,2767,11,0x3ffffffffffffffffffffffffffffffffffffff,0x20820820,0x238e38e3,[(48330362925,8),(48330365760,8),(49404185518,8),(49404370990,8),(3461965,8)]⟩
def s0 : List Sample := [onAxes 48318569325 2631 8 1 [],onAxes 13962104845 588 7 1 [1074008077],onAxes 13962104845 588 7 1 [53261],onAxes 39728601445 2117 6 1 [1073748289],onAxes 34359892293 2119 6 1 [151557],onAxes 13962104845 585 7 1 [53261],onAxes 13958697805 581 7 1 [845],onAxes 13962104845 581 7 1 [8593375240]]
theorem s0good : ∀ c ∈ s0, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) ball_nil))))))))
def s1 : List Sample := [onAxes 13962104845 581 7 1 [3461120],onAxes 41876093415 2115 7 1 [2147643522],onAxes 16106189775 517 7 1 [1073746881,3221237955],onAxes 41876093415 2117 7 1 [2147494338],onAxes 13962052429 521 6 1 [1074004801],onAxes 13962052416 74 6 1 [9666036288],onAxes 15036112910 521 6 1 [2148065282],onAxes 16106189775 577 7 1 [2147545218,2147546050]]
theorem s1good : ∀ c ∈ s1, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 55) (ball_cons (certifiedCount 48) (ball_cons (certifiedCount 55) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 48) ball_nil))))))))
def s2 : List Sample := [onAxes 13958697805 581 6 1 [54080],onAxes 16110120975 577 7 1 [3932175,2148069378],onAxes 16110121935 527 8 1 [3222024387,9666073161],onAxes 16110121935 581 8 1 [3932175,2148017090],onAxes 16110120975 76 7 1 [8592064527,10740080650],onAxes 16106189775 577 7 1 [62400,2147545218],onAxes 13962104845 68 6 1 [8592064525,8593375240],onAxes 13962104845 589 7 1 [8592085000]]
theorem s2good : ∀ c ∈ s2, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 48) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) ball_nil))))))))
def s3 : List Sample := [onAxes 16110120975 525 7 1 [1074008079,3222024195],onAxes 41886317031 2247 8 1 [10223655],onAxes 48330365805 2062 8 1 [8592065069,9666073161],onAxes 49404185518 2699 7 1 [8592032302],onAxes 48330181440 586 7 1 [35442133056],onAxes 16110121935 583 8 1 [3932175,3222024387],onAxes 13962105664 588 6 1 [1074008896],onAxes 4298637838 649 6 1 [524802]]
theorem s3good : ∀ c ∈ s3, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 99) (ball_cons (certifiedCount 100) (ball_cons (certifiedCount 63) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 91) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 16) ball_nil))))))))
def s4 : List Sample := [onAxes 49404370990 2700 7 1 [8592064558]]
theorem s4good : ∀ c ∈ s4, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (ball_cons (certifiedCount 63) ball_nil)
def samples := s0++s1++s2++s3++s4
theorem certified : ∀ c ∈ samples, valid 50478382063 (TARGET_FULL &&& 50478382063) c := (eachAppend (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good) s4good)
def prune := dispatchedPlus samples 0x211c6000000000000000e98000000000002910880000388021f228041800000000200f853a600000000e00000029800000003a000042204000007c0800084b8100002011c0421a0a600000a70c00000078100006981200000000000000002800000f21001029c300000008140131484200000001826286043000000000000000010000000000000001d2c000000034000004c5800000e8400000001a59004226000000008000000681000000002000000000000080cd000000221000008510008840a0400000142000000c1f0000682300000000600000000c00004429f00082810828621302000d386828000010010000000000000000600000000c00000000400000203a000000000005303cf80000028d000000040000002a100000000000000000600000001c000000004000007008000000050000000000000000600000000a00000000000000000000000000000000002001e60d9900000180a0000434140000000000000001a0000000120000000340000044c00000001c000100e0a142011e1c0000010900000000d000000002000000004000000cc00300410500000000a0000030040000004c002460f9d0000005300000a18140190404c0000103810000000000050c084400000102810611098261029a3000000000000f2468e00000001c000050f020000000000000000000303020a0000018380000000600000080c000000a9f0000000060000000000002a74d00000000000000001200000001000000000000000901 127 5 5 1
theorem admissible : safe 50478382063 (TARGET_FULL &&& 50478382063) prune := plus_safe certified _ _ _ _ _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.part prune 64 8 := closeBool
theorem b9 : job.rest prune 72 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2767 (x.2-1)) : RF1 50478382063 2767 11 2767 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 b9))))))))) h
end J308
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J640
def job : Job := ⟨1039654781,2911,12,0xfffffffffffffffffffffffffffffffffffffff,0x20820820820,0x21861861861,[(494262109,11),(903306613,11),(971480697,11),(1023663997,11),(1039404925,11),(1039650877,11),(1039654720,11)]⟩
def s0 : List Sample := [onAxes 872562740 2321 6 1 [67256324],onAxes 950013440 530 6 1 [2048,547358720,547360256],onAxes 352407573 337 7 1 [16863233],onAxes 954433536 528 6 1 [551682048,551780352],onAxes 954433536 528 6 1 [551682048,939753472],onAxes 1022607360 2580 7 1 [82853888],onAxes 469876764 784 6 1 [469762076,469876736],onAxes 954207744 528 6 1 [551553024,939527680]]
theorem s0good : ∀ c ∈ s0, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 36) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 20) ball_nil))))))))
def s1 : List Sample := [onAxes 873660468 2073 7 1 [68354052,873660420],onAxes 486541149 784 7 1 [16777309,16779101],onAxes 469762844 528 6 1 [67109636,469762076],onAxes 352408917 81 7 1 [67126596,352407552],onAxes 889412928 2128 7 1 [67128640,67329344],onAxes 939525688 2578 6 1 [1592,939524152],onAxes 352407573 272 6 1 [16781333,352407552],onAxes 889409589 2128 7 1 [67325956,889192501]]
theorem s1good : ∀ c ∈ s1, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 35) ball_nil))))))))
def s2 : List Sample := [onAxes 357826581 17 6 1 [22282241,85196805],onAxes 419534400 532 6 1 [16782912],onAxes 954433536 532 6 1 [551682048],onAxes 469763868 272 6 1 [134218268,469763840],onAxes 486659904 594 7 1 [67227904],onAxes 477216796 532 7 1 [74465284,74465308],onAxes 469876764 272 6 1 [134250524,469876736],onAxes 477216768 528 6 1 [74465280,469876736]]
theorem s2good : ∀ c ∈ s2, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 20) ball_nil))))))))
def s3 : List Sample := [onAxes 889412928 2130 7 1 [67326208],onAxes 486659904 596 7 1 [67127104],onAxes 903089525 2067 8 1 [30670913,97780037],onAxes 7722816 524 7 1 [1066816,1333056],onAxes 352408917 276 7 1 [16782657,16782677],onAxes 486541149 529 7 1 [16779073,83887941],onAxes 6555200 74 6 1 [2359872,2360896],onAxes 6389760 520 3 1 []]
theorem s3good : ∀ c ∈ s3, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 64) (ball_cons (certifiedCount 36) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 4) ball_nil))))))))
def s4 : List Sample := [onAxes 872418356 2067 6 1 [67108864,67111940],onAxes 950013440 2586 6 1 [],onAxes 402751488 532 3 1 [],onAxes 939753512 2580 6 1 [134250536],onAxes 939527728 2066 6 1 [134217728,134218288,939524656]]
theorem s4good : ∀ c ∈ s4, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 16) ball_nil)))))
def samples := s0++s1++s2++s3++s4
theorem certified : ∀ c ∈ samples, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (eachAppend (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good) s4good)
def prune := dispatchedPlus samples 0x5215340800e328848000011820000ca344000163e080000001180000120400000000000000005000000491000000012483d1074600000004000000000154620a0200000000600000128c00000000000000000000000044011020c3800000091070428724000000000000000000000000000000000000000000440000006040000000f8b446d00600000000400301480801534491000018093000020e4a005901c043214805100000010900011a40400c0f4a1c0022c7ca80000002300652043e0000000080002864b0000008a2000000044000002a8c000008808038791210008a08260000000040000001180000000000000000400000009400044083000000000000050e4a0000000000000001180000000000000004430b8f0e8c000000c700000002200403a54000000328800000080800000aa20c4c1221a000041c9422402390a1023922200001090e00000000800f0294380000118100000230200ca23e900000000f80000001900000002c0000000880000000a80000002200000004200a0808080000009100008d28200000062c00000000801524692800000f83000002344000000094000000000000000010038ea2140000024891171e1d180008c80e000000000912953448000000110000491890000000440000000080000049280480910e0084101444c0a2481c0000000000000000000000000000000028c0000001100000d11f00000003e00000008000004050814290122000000002000000000008041129a044058e 127 5 5 0
theorem admissible : safe 1039654781 (TARGET_FULL &&& 1039654781) prune := plus_safe certified _ _ _ _ _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.rest prune 24 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2911 (x.2-1)) : RF1 1039654781 2911 12 2911 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 b3))) h
end J640
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J674
def job : Job := ⟨62174761017,2653,10,0xffffffffffffffffffffffff,0x820,0x8e3,[(27269632000,7),(61083975680,7)]⟩
def s0 : List Sample := [onAxes 61083975680 2584 7 1 [939753472],onAxes 61083975680 2572 7 1 [939753472],onAxes 27269632000 604 7 1 [8726351872],onAxes 27269632000 596 7 1 [8730738688],onAxes 26590019584 2588 7 1 [],onAxes 52489846784 2584 7 1 [10715136],onAxes 17999953920 2580 7 1 [14778368],onAxes 34645151793 2133 6 1 []]
theorem s0good : ∀ c ∈ s0, valid 62174761017 (TARGET_FULL &&& 62174761017) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 24) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 20) ball_nil))))))))
def s1 : List Sample := [onAxes 35718893600 2068 6 1 [1090523168],onAxes 35165245489 2132 7 1 [805306417],onAxes 35299491872 2068 6 1 [134250528,939556864]]
theorem s1good : ∀ c ∈ s1, valid 62174761017 (TARGET_FULL &&& 62174761017) c := (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 16) ball_nil)))
def samples := s0++s1
theorem certified : ∀ c ∈ samples, valid 62174761017 (TARGET_FULL &&& 62174761017) c := (eachAppend s0good s1good)
def prune := quickAny samples 5
theorem admissible : safe 62174761017 (TARGET_FULL &&& 62174761017) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.rest prune 56 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2653 (x.2-1)) : RF1 62174761017 2653 10 2653 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 b7))))))) h
end J674
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J647
def job : Job := ⟨1039654781,2910,12,0xfffffffffffffffffffffffffffffffffffffff,0x20820820820,0x21861861861,[(494262109,11),(903306613,11),(971480697,11),(1023663997,11),(1039404925,11),(1039650877,11),(1039654720,11)]⟩
def s0 : List Sample := [onAxes 469878556 784 7 1 [469763840,469876736],onAxes 477103900 528 7 1 [74449156,469763840],onAxes 939525688 2578 6 1 [134217728],onAxes 822287424 2128 6 1 [822086720],onAxes 469763868 786 7 1 [134217728],onAxes 469876764 788 7 1 [134217728],onAxes 402751488 528 3 1 []]
theorem s0good : ∀ c ∈ s0, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 4) ball_nil)))))))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 1039654781 (TARGET_FULL &&& 1039654781) c := s0good
def prune := quickAny samples 5
theorem admissible : safe 1039654781 (TARGET_FULL &&& 1039654781) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.rest prune 16 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2910 (x.2-1)) : RF1 1039654781 2910 12 2910 := job.conclude prune admissible (combine b0 (combine b1 b2)) h
end J647
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J661
def job : Job := ⟨1039654781,2907,12,0xfffffffffffffffffffffffffffffffffffffff,0x20820820820,0x21861861861,[(494262109,11),(903306613,11),(971480697,11),(1023663997,11),(1039404925,11),(1039650877,11),(1039654720,11)]⟩
def s0 : List Sample := [onAxes 469763868 784 6 1 [469762076],onAxes 352408917 80 7 1 [67126596,352321557],⟨872631552,[67128576,537004032,872434944],6,1⟩,onAxes 469876764 785 7 1 [67108864],onAxes 7389212 777 6 1 [1048576]]
theorem s0good : ∀ c ∈ s0, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 16) ball_nil)))))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 1039654781 (TARGET_FULL &&& 1039654781) c := s0good
def prune := quickAny samples 5
theorem admissible : safe 1039654781 (TARGET_FULL &&& 1039654781) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.rest prune 8 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2907 (x.2-1)) : RF1 1039654781 2907 12 2907 := job.conclude prune admissible (combine b0 b1) h
end J661
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J251
def job : Job := ⟨255651855,981,9,0x7fffffffffffffff,0x0,0x0,[]⟩
def s0 : List Sample := [onAxes 238551054 401 5 1 [],onAxes 103866368 404 6 1 [2154496],onAxes 1331205 261 4 1 [],onAxes 51130368 148 4 1 [],onAxes 2662400 644 3 1 [],onAxes 3194880 772 3 1 [],onAxes 117702663 465 5 1 [],onAxes 170434560 656 6 1 [167813120]]
theorem s0good : ∀ c ∈ s0, valid 255651855 (TARGET_FULL &&& 255651855) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 9) ball_nil))))))))
def s1 : List Sample := [onAxes 3194892 769 6 1 [49164],onAxes 1331205 69 4 1 [],onAxes 102236166 145 4 1 [],onAxes 102236166 273 4 1 [],onAxes 51130368 84 4 1 []]
theorem s1good : ∀ c ∈ s1, valid 255651855 (TARGET_FULL &&& 255651855) c := (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 8) ball_nil)))))
def samples := s0++s1
theorem certified : ∀ c ∈ samples, valid 255651855 (TARGET_FULL &&& 255651855) c := (eachAppend s0good s1good)
def prune := quickAny samples 5
theorem admissible : safe 255651855 (TARGET_FULL &&& 255651855) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.rest prune 64 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 981 (x.2-1)) : RF1 255651855 981 9 981 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 b8)))))))) h
end J251
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J0
def job : Job := ⟨801045487,991,11,0xfffffffffffffffffffffffffffffffffffffff,0x0,0x0,[]⟩
def s0 : List Sample := [onAxes 715685930 665 7 1 [],onAxes 715655850 153 7 1 [136317576],onAxes 2860 769 4 1 [],onAxes 587345920 84 5 1 [50343936],onAxes 11012778 515 5 1 [11010178],onAxes 151589 324 4 1 [20517],onAxes 582486912 920 7 1 [34081664],onAxes 2860 770 4 1 []]
theorem s0good : ∀ c ∈ s0, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 36) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 24) (ball_cons (certifiedCount 8) ball_nil))))))))
def s1 : List Sample := [onAxes 654471207 468 7 1 [16781351],onAxes 570950314 657 6 1 [648],onAxes 571088938 145 6 1 [139272],onAxes 11182080 648 4 1 [],onAxes 11182080 644 4 1 [],onAxes 654473703 146 7 1 [16937025,67125543],onAxes 180268 769 4 1 [],onAxes 50608192 22 6 1 [33824768,50606144]]
theorem s1good : ∀ c ∈ s1, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 60) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 12) ball_nil))))))))
def s2 : List Sample := [onAxes 10750528 584 4 1 [],onAxes 11980845 845 6 1 [],onAxes 10750528 578 4 1 [],onAxes 637534246 273 5 1 [100663302],onAxes 570564642 16 4 1 [33562658,33693698],onAxes 637536678 387 6 1 [637534338],onAxes 637536678 146 5 1 [67109158],onAxes 704645760 530 5 1 [167772800]]
theorem s2good : ∀ c ∈ s2, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 9) ball_nil))))))))
def s3 : List Sample := [⟨9175075,[524290,524323,9175041],4,1⟩,onAxes 715655808 658 6 1 [145228288],onAxes 587345955 144 5 1 [16920577,33562659],onAxes 596520995 85 6 1 [42737666,42737699],onAxes 22853 327 5 1 [],onAxes 2359913 587 5 1 [],onAxes 570964160 222 6 1 [],onAxes 570425378 145 3 1 []]
theorem s3good : ∀ c ∈ s3, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 4) ball_nil))))))))
def s4 : List Sample := [onAxes 570427520 146 3 1 [],onAxes 570564608 148 3 1 [],onAxes 11557696 846 6 1 [4096],onAxes 100818950 404 5 1 [67125254],onAxes 537022501 325 5 1 [],onAxes 22853 326 5 1 [16384,16645]]
theorem s4good : ∀ c ∈ s4, valid 801045487 (TARGET_FULL &&& 801045487) c := (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 12) ball_nil))))))
def samples := s0++s1++s2++s3++s4
theorem certified : ∀ c ∈ samples, valid 801045487 (TARGET_FULL &&& 801045487) c := (eachAppend (eachAppend (eachAppend (eachAppend s0good s1good) s2good) s3good) s4good)
def prune := quickAny samples 5
theorem admissible : safe 801045487 (TARGET_FULL &&& 801045487) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 2 := closeBool
theorem b1 : job.part prune 2 2 := closeBool
theorem b2 : job.part prune 4 2 := closeBool
theorem b3 : job.part prune 6 2 := closeBool
theorem b4 : job.part prune 8 2 := closeBool
theorem b5 : job.part prune 10 2 := closeBool
theorem b6 : job.part prune 12 2 := closeBool
theorem b7 : job.part prune 14 2 := closeBool
theorem b8 : job.part prune 16 2 := closeBool
theorem b9 : job.part prune 18 2 := closeBool
theorem b10 : job.part prune 20 2 := closeBool
theorem b11 : job.part prune 22 2 := closeBool
theorem b12 : job.part prune 24 2 := closeBool
theorem b13 : job.part prune 26 2 := closeBool
theorem b14 : job.part prune 28 2 := closeBool
theorem b15 : job.part prune 30 2 := closeBool
theorem b16 : job.part prune 32 2 := closeBool
theorem b17 : job.part prune 34 2 := closeBool
theorem b18 : job.part prune 36 2 := closeBool
theorem b19 : job.part prune 38 2 := closeBool
theorem b20 : job.part prune 40 2 := closeBool
theorem b21 : job.part prune 42 2 := closeBool
theorem b22 : job.part prune 44 2 := closeBool
theorem b23 : job.part prune 46 2 := closeBool
theorem b24 : job.part prune 48 2 := closeBool
theorem b25 : job.part prune 50 2 := closeBool
theorem b26 : job.part prune 52 2 := closeBool
theorem b27 : job.part prune 54 2 := closeBool
theorem b28 : job.part prune 56 2 := closeBool
theorem b29 : job.part prune 58 2 := closeBool
theorem b30 : job.part prune 60 2 := closeBool
theorem b31 : job.part prune 62 2 := closeBool
theorem b32 : job.part prune 64 2 := closeBool
theorem b33 : job.part prune 66 2 := closeBool
theorem b34 : job.part prune 68 2 := closeBool
theorem b35 : job.part prune 70 2 := closeBool
theorem b36 : job.part prune 72 2 := closeBool
theorem b37 : job.part prune 74 2 := closeBool
theorem b38 : job.part prune 76 2 := closeBool
theorem b39 : job.part prune 78 2 := closeBool
theorem b40 : job.part prune 80 2 := closeBool
theorem b41 : job.part prune 82 2 := closeBool
theorem b42 : job.part prune 84 2 := closeBool
theorem b43 : job.part prune 86 2 := closeBool
theorem b44 : job.part prune 88 2 := closeBool
theorem b45 : job.part prune 90 2 := closeBool
theorem b46 : job.part prune 92 2 := closeBool
theorem b47 : job.part prune 94 2 := closeBool
theorem b48 : job.part prune 96 2 := closeBool
theorem b49 : job.part prune 98 2 := closeBool
theorem b50 : job.part prune 100 2 := closeBool
theorem b51 : job.part prune 102 2 := closeBool
theorem b52 : job.part prune 104 2 := closeBool
theorem b53 : job.part prune 106 2 := closeBool
theorem b54 : job.part prune 108 2 := closeBool
theorem b55 : job.rest prune 110 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 991 (x.2-1)) : RF1 801045487 991 11 991 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 (combine b9 (combine b10 (combine b11 (combine b12 (combine b13 (combine b14 (combine b15 (combine b16 (combine b17 (combine b18 (combine b19 (combine b20 (combine b21 (combine b22 (combine b23 (combine b24 (combine b25 (combine b26 (combine b27 (combine b28 (combine b29 (combine b30 (combine b31 (combine b32 (combine b33 (combine b34 (combine b35 (combine b36 (combine b37 (combine b38 (combine b39 (combine b40 (combine b41 (combine b42 (combine b43 (combine b44 (combine b45 (combine b46 (combine b47 (combine b48 (combine b49 (combine b50 (combine b51 (combine b52 (combine b53 (combine b54 b55))))))))))))))))))))))))))))))))))))))))))))))))))))))) h
end J0
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J283
def job : Job := ⟨654473703,2389,9,0xfffffffffffffff,0x820820,0x9658e3,[(587348160,6),(637536678,6),(570427554,4),(570566784,4)]⟩
def s0 : List Sample := [onAxes 654313959 2320 7 1 [16777319],onAxes 654473664 2128 7 1 [67268864],onAxes 117469639 340 7 1 [117440519],onAxes 637536550 2321 6 1 [],onAxes 587217088 2132 6 1 [],onAxes 117461126 341 6 1 []]
theorem s0good : ∀ c ∈ s0, valid 654473703 (TARGET_FULL &&& 654473703) c := (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 27) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 15) ball_nil))))))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 654473703 (TARGET_FULL &&& 654473703) c := s0good
def prune := quickAny samples 5
theorem admissible : safe 654473703 (TARGET_FULL &&& 654473703) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 6 := closeBool
theorem b1 : job.part prune 6 6 := closeBool
theorem b2 : job.part prune 12 6 := closeBool
theorem b3 : job.part prune 18 6 := closeBool
theorem b4 : job.part prune 24 6 := closeBool
theorem b5 : job.part prune 30 6 := closeBool
theorem b6 : job.part prune 36 6 := closeBool
theorem b7 : job.rest prune 42 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2389 (x.2-1)) : RF1 654473703 2389 9 2389 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 b7))))))) h
end J283
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J667
def job : Job := ⟨1039654781,2903,12,0xfffffffffffffffffffffffffffffffffffffff,0x20820820820,0x21861861861,[(494262109,11),(903306613,11),(971480697,11),(1023663997,11),(1039404925,11),(1039650877,11),(1039654720,11)]⟩
def s0 : List Sample := [onAxes 6389760 516 3 1 [65536],onAxes 805306416 2049 3 1 [16]]
theorem s0good : ∀ c ∈ s0, valid 1039654781 (TARGET_FULL &&& 1039654781) c := (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) ball_nil))
def samples := s0
theorem certified : ∀ c ∈ samples, valid 1039654781 (TARGET_FULL &&& 1039654781) c := s0good
def prune := quickAny samples 4
theorem admissible : safe 1039654781 (TARGET_FULL &&& 1039654781) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 3 := closeBool
theorem b1 : job.part prune 3 3 := closeBool
theorem b2 : job.part prune 6 3 := closeBool
theorem b3 : job.part prune 9 3 := closeBool
theorem b4 : job.rest prune 12 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 2903 (x.2-1)) : RF1 1039654781 2903 12 2903 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 b4)))) h
end J667
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J553
def job : Job := ⟨61218459705,1613,9,0x7fffffffffffffff,0x20,0x24,[(60144451584,5)]⟩
def s0 : List Sample := [onAxes 34374647808 1540 6 1 [14712832],onAxes 34359967784 1540 5 1 [32808,229384],onAxes 60144222264 1544 5 1 [17184063544],onAxes 60144451584 1544 6 1 [17184292864],onAxes 34366259240 1548 6 1 [229416],onAxes 34374516784 1548 6 1 [14680112],onAxes 60144451640 1548 6 1 [8592261176],onAxes 60144451640 1544 6 1 [14680120,14909440]]
theorem s0good : ∀ c ∈ s0, valid 61218459705 (TARGET_FULL &&& 61218459705) c := (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) ball_nil))))))))
def s1 : List Sample := [onAxes 60144451640 1548 6 1 [65592],onAxes 60144451640 1548 6 1 [2097208],onAxes 61218226233 1097 6 1 [9666035721],onAxes 61218459704 1037 6 1 [8592265224],onAxes 34370453504 1548 4 1 [],onAxes 61218394153 585 6 1 [167977],onAxes 60144451640 1033 6 1 [14909440,8592261128],onAxes 60144451640 1544 6 1 [229432,14909440]]
theorem s1good : ∀ c ∈ s1, valid 61218459705 (TARGET_FULL &&& 61218459705) c := (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 56) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 49) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 35) ball_nil))))))))
def s2 : List Sample := [onAxes 34374647808 1548 5 1 [4423680,14712832],onAxes 34366128184 1549 6 1 [6389760],onAxes 51554488353 1613 7 1 [],onAxes 35444457505 1613 7 1 [],onAxes 34359939105 1092 5 1 [4129,200705],onAxes 34370486305 584 5 1 [262177,2359329],onAxes 34364133425 1093 6 1 [4194353]]
theorem s2good : ∀ c ∈ s2, valid 61218459705 (TARGET_FULL &&& 61218459705) c := (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 16) ball_nil)))))))
def samples := s0++s1++s2
theorem certified : ∀ c ∈ samples, valid 61218459705 (TARGET_FULL &&& 61218459705) c := (eachAppend (eachAppend s0good s1good) s2good)
def prune := quickAny samples 5
theorem admissible : safe 61218459705 (TARGET_FULL &&& 61218459705) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 4 := closeBool
theorem b1 : job.part prune 4 4 := closeBool
theorem b2 : job.part prune 8 4 := closeBool
theorem b3 : job.part prune 12 4 := closeBool
theorem b4 : job.part prune 16 4 := closeBool
theorem b5 : job.part prune 20 4 := closeBool
theorem b6 : job.part prune 24 4 := closeBool
theorem b7 : job.part prune 28 4 := closeBool
theorem b8 : job.part prune 32 4 := closeBool
theorem b9 : job.part prune 36 4 := closeBool
theorem b10 : job.part prune 40 4 := closeBool
theorem b11 : job.part prune 44 4 := closeBool
theorem b12 : job.part prune 48 4 := closeBool
theorem b13 : job.part prune 52 4 := closeBool
theorem b14 : job.rest prune 56 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 1613 (x.2-1)) : RF1 61218459705 1613 9 1613 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 (combine b8 (combine b9 (combine b10 (combine b11 (combine b12 (combine b13 b14)))))))))))))) h
end J553
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J311
def job : Job := ⟨11998638784,670,9,0x3fffffffffffff,0x0,0x0,[]⟩
def s0 : List Sample := [onAxes 9666081344 654 6 1 [8768],onAxes 3274452992 668 6 1 [52428800],onAxes 11814088704 644 6 1 [8592850944],onAxes 1076670464 652 5 1 [569344,2662400],onAxes 1110224896 140 6 1 [35684352,36216832],onAxes 11998638080 732 6 0 [],onAxes 11998593728 664 7 1 [184550080],onAxes 3224145920 648 6 1 [2148044800]]
theorem s0good : ∀ c ∈ s0, valid 11998638784 (TARGET_FULL &&& 11998638784) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 15) (ball_cons (certifiedCount 35) (ball_cons (certifiedCount 32) (ball_cons (certifiedCount 12) ball_nil))))))))
def s1 : List Sample := [onAxes 8592831040 652 6 1 [536576,537152],onAxes 2200743936 660 7 1 [2928640],onAxes 8592863808 650 7 1 [2928640]]
theorem s1good : ∀ c ∈ s1, valid 11998638784 (TARGET_FULL &&& 11998638784) c := (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) ball_nil)))
def samples := s0++s1
theorem certified : ∀ c ∈ samples, valid 11998638784 (TARGET_FULL &&& 11998638784) c := (eachAppend s0good s1good)
def prune := quickAny samples 5
theorem admissible : safe 11998638784 (TARGET_FULL &&& 11998638784) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.rest prune 56 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 670 (x.2-1)) : RF1 11998638784 670 9 670 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 b7))))))) h
end J311
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J363
def job : Job := ⟨494262109,1887,10,0xffffffffffffffffffffffff,0x20820820820820,0x238e38e38e38a2,[(3461965,8),(426088000,8),(7456540,7),(221564941,7),(221565760,7),(426086425,7),(477103900,7),(477216796,7),(477218560,7)]⟩
def s0 : List Sample := [onAxes 54093 582 6 1 [16653],onAxes 3408645 779 5 1 [262149],onAxes 359923733 1369 6 1 [],onAxes 3408717 329 6 1 [2097992],onAxes 7454748 1289 6 1 [2211848],onAxes 3457037 777 5 1 [],onAxes 352583701 1361 5 1 [],onAxes 291869760 1628 6 1 [64]]
theorem s0good : ∀ c ∈ s0, valid 494262109 (TARGET_FULL &&& 494262109) c := (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 25) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 20) (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 25) ball_nil))))))))
def s1 : List Sample := [onAxes 3199560 590 6 1 [],onAxes 352325653 1104 5 1 [67108885],onAxes 3166784 774 5 1 []]
theorem s1good : ∀ c ∈ s1, valid 494262109 (TARGET_FULL &&& 494262109) c := (ball_cons (certifiedCount 16) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 9) ball_nil)))
def samples := s0++s1
theorem certified : ∀ c ∈ samples, valid 494262109 (TARGET_FULL &&& 494262109) c := (eachAppend s0good s1good)
def prune := quickAny samples 5
theorem admissible : safe 494262109 (TARGET_FULL &&& 494262109) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.rest prune 64 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 1887 (x.2-1)) : RF1 494262109 1887 10 1887 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 b8)))))))) h
end J363
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace PEqualNP.Outside.V_meta_124609__k14.Search.Projection
namespace J28
def job : Job := ⟨494260253,1821,9,0x7fffffffffffffff,0x0,0x0,[]⟩
def s0 : List Sample := [onAxes 353456149 1301 7 1 [],⟨20485,[5,16388],3,1⟩,onAxes 6656001 1548 5 1 [],onAxes 20485 260 3 1 [],onAxes 285282304 1028 3 1 [],onAxes 352407573 1285 6 1 [352387088],onAxes 352407573 1300 6 1 [352321557],onAxes 352407573 1285 6 1 [352321557]]
theorem s0good : ∀ c ∈ s0, valid 494260253 (TARGET_FULL &&& 494260253) c := (ball_cons (certifiedCount 24) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 18) (ball_cons (certifiedCount 18) ball_nil))))))))
def s1 : List Sample := [onAxes 1331205 261 4 1 [],onAxes 285282304 1040 3 1 [],onAxes 3461120 776 4 1 [],onAxes 419532800 532 6 1 [402751488],onAxes 6656000 1540 4 1 [],onAxes 335564821 1045 6 1 [335560724],onAxes 53261 517 6 1 [49164],onAxes 221564928 780 5 1 []]
theorem s1good : ∀ c ∈ s1, valid 494260253 (TARGET_FULL &&& 494260253) c := (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 4) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 8) (ball_cons (certifiedCount 12) (ball_cons (certifiedCount 9) (ball_cons (certifiedCount 20) ball_nil))))))))
def s2 : List Sample := [onAxes 352391188 277 6 1 [335609876]]
theorem s2good : ∀ c ∈ s2, valid 494260253 (TARGET_FULL &&& 494260253) c := (ball_cons (certifiedCount 12) ball_nil)
def samples := s0++s1++s2
theorem certified : ∀ c ∈ samples, valid 494260253 (TARGET_FULL &&& 494260253) c := (eachAppend (eachAppend s0good s1good) s2good)
def prune := quickAny samples 5
theorem admissible : safe 494260253 (TARGET_FULL &&& 494260253) prune := quickAny_safe certified _
theorem b0 : job.part prune 0 8 := closeBool
theorem b1 : job.part prune 8 8 := closeBool
theorem b2 : job.part prune 16 8 := closeBool
theorem b3 : job.part prune 24 8 := closeBool
theorem b4 : job.part prune 32 8 := closeBool
theorem b5 : job.part prune 40 8 := closeBool
theorem b6 : job.part prune 48 8 := closeBool
theorem b7 : job.part prune 56 8 := closeBool
theorem b8 : job.rest prune 64 := closeBool
theorem solution (h : ∀ x ∈ job.lanes, BankLB1 x.1 1821 (x.2-1)) : RF1 494260253 1821 9 1821 := job.conclude prune admissible (combine b0 (combine b1 (combine b2 (combine b3 (combine b4 (combine b5 (combine b6 (combine b7 b8)))))))) h
end J28
end PEqualNP.Outside.V_meta_124609__k14.Search.Projection

namespace PEqualNP.Outside.V_meta_124609__k14.Search
namespace FiniteGraph
open Projection

abbrev Exact (m a k : Nat) := RF1 m a k a

theorem embedCut {m a k r n b q : Nat} (t : Nat) (ps : List (Nat × Nat)) (other : BankLB1 n b q)
    (sub : t &&& m = t := by decide) (nz : TARGET_FULL &&& t ≠ 0 := by decide) (np : TARGET_FULL &&& t ≠ t := by decide)
    (loss : k ≤ q + (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn t w = true)).card := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (iso : (Sym.applySw ps t = n ∧ Sym.applySw ps (TARGET_FULL &&& t) = TARGET_FULL &&& n) ∧
      (avMA1 t (inpA1 a)).image (Sym.applySw ps) ⊆ avMA1 n (inpA1 b) := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : RF1 m a k r :=
  cutExact1 sub nz np rfl loss (moveBank ps iso other)

theorem poolCut {m a k r n b q : Nat} (child : BankLB1 n b q)
    (sub : n &&& m = n := by decide) (ne0 : TARGET_FULL &&& n ≠ 0 := by decide)
    (ne1 : TARGET_FULL &&& n ≠ n := by decide) (pool : avMA1 n (inpA1 a) = avMA1 n (inpA1 b) := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel)
    (loss : k ≤ q + (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w = true)).card := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : RF1 m a k r :=
  cutExact1 sub ne0 ne1 pool loss child

theorem reshape {m n a b k : Nat} (sw : List (Nat × Nat)) (dst : BankLB1 n b k)
    (ok : (Sym.applySw sw m = n ∧ Sym.applySw sw (TARGET_FULL &&& m) = (TARGET_FULL &&& n)) ∧
     (avMA1 m (inpA1 a)).image (Sym.applySw sw) ⊆ avMA1 n (inpA1 b) := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : BankLB1 m a k :=
  moveBank sw ok dst

theorem adaptPool {m a b k : Nat} (other : BankLB1 m b k)
    (same : avMA1 m (inpA1 a) = avMA1 m (inpA1 b) := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : BankLB1 m a k :=
  samePool1 same other

theorem leaf {m a k r : Nat} (n : Nat) (L : List (Nat × Nat))
    (subs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1))
    (h : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (2^n-1) (packedGuard L.length) (packedBInit k L) k L &&
     (roots1C m a k r (2^n-1) (packedGuard L.length) (packedBInit k L) L).all (reject1C m (2^n-1) (packedGuard L.length) k 1)) = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : RF1 m a k r :=
  plainCert (2^n-1) (packedGuard L.length) (packedBInit k L) L h subs

theorem plainLeaf {m a k r : Nat} (n : Nat)
    (h : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (2^n-1) 0 0 k [] &&
     (roots1C m a k r (2^n-1) 0 0 []).all (reject1C m (2^n-1) 0 k 1)) = true := by set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in decide +kernel) : RF1 m a k r :=
  plainCert (2^n-1) 0 0 [] h ball_nil

theorem c0 : Exact 801045487 991 11 := Projection.J0.solution ball_nil
theorem c1 : Exact 187245 838 8 := plainLeaf 35
theorem c2 : BankLB1 187245 838 8 := tabulate 35 [838] (ball_cons c1 ball_nil)
theorem c3 : Exact 801045487 990 11 := poolCut c2
theorem c4 : BankLB1 11799405 841 8 := reshape [(0,6),(2,9),(3,8),(5,11),(12,18),(14,21),(15,20),(17,23)] c2
theorem c5 : Exact 801045487 989 11 := poolCut c4
theorem c6 : BankLB1 12247086 905 8 := reshape [(0,13),(1,6),(2,9),(3,8),(5,11),(3,21),(2,20),(5,23),(12,19),(14,3),(15,2),(17,5)] c2
theorem c7 : Exact 801045487 987 11 := poolCut c6
theorem c164 : BankLB1 187478720 726 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 187478720) (a := 726) (k := 7) (r := 0) 36)
theorem c165 : BankLB1 11451072 710 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 11451072) (a := 710) (k := 6) (r := 0) 32)
theorem c166 : BankLB1 715655808 658 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 715655808) (a := 658) (k := 5) (r := 0) 20)
theorem c167 : BankLB1 715825152 660 5 := reshape [(7,13),(9,15),(11,17)] c166
theorem c168 : Exact 732871360 726 9 := leaf 63 [(187478720,8),(11451072,7),(715655808,6),(715825152,6)] (ball_cons c164 (ball_cons (adaptPool c165) (ball_cons (adaptPool c166) (ball_cons (adaptPool c167) ball_nil))))
theorem c169 : BankLB1 732871360 726 9 := tabulate 63 [726] (ball_cons c168 ball_nil)
theorem c10 : Exact 801045487 983 11 := embedCut 732871360 [] c169
theorem c11 : Exact 654471207 453 8 := plainLeaf 35
theorem c12 : BankLB1 654471207 453 8 := tabulate 35 [453] (ball_cons c11 ball_nil)
theorem c13 : Exact 801045487 975 11 := poolCut c12
theorem c14 : BankLB1 801045487 991 11 := tabulate 156 [991,990,989,987,983,975] (ball_cons c0 (ball_cons c3 (ball_cons c5 (ball_cons c7 (ball_cons c10 (ball_cons c13 ball_nil))))))
theorem c15 : Exact 1073741823 2015 12 := poolCut c14
theorem c16 : BankLB1 801045487 990 11 := tabulate 156 [990] (ball_cons c3 ball_nil)
theorem c17 : Exact 1073741823 2014 12 := poolCut c16
theorem c18 : BankLB1 801045487 989 11 := tabulate 156 [989] (ball_cons c5 ball_nil)
theorem c19 : Exact 1073741823 2013 12 := poolCut c18
theorem c20 : BankLB1 801045487 987 11 := tabulate 156 [987] (ball_cons c7 ball_nil)
theorem c21 : Exact 1073741823 2011 12 := poolCut c20
theorem c22 : BankLB1 801045487 983 11 := tabulate 156 [983] (ball_cons c10 ball_nil)
theorem c23 : Exact 1073741823 2007 12 := poolCut c22
theorem c24 : BankLB1 801045487 975 11 := tabulate 156 [975] (ball_cons c13 ball_nil)
theorem c25 : Exact 1073741823 1999 12 := poolCut c24
theorem c26 : BankLB1 1073741823 2015 12 := tabulate 224 [2015,2014,2013,2011,2007,1999] (ball_cons c15 (ball_cons c17 (ball_cons c19 (ball_cons c21 (ball_cons c23 (ball_cons c25 ball_nil))))))
theorem c27 : Exact 68719476735 2047 13 := poolCut c26
theorem c28 : Exact 494260253 1821 9 := Projection.J28.solution ball_nil
theorem c29 : BankLB1 352407573 1300 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 352407573) (a := 1300) (k := 7) (r := 0) 18)
theorem c30 : Exact 494260253 1820 9 := poolCut c29
theorem c31 : Exact 7720989 1801 8 := plainLeaf 36
theorem c32 : BankLB1 7720989 1801 8 := tabulate 36 [1801] (ball_cons c31 ball_nil)
theorem c33 : Exact 494260253 1817 9 := poolCut c32
theorem c34 : Exact 357912597 1301 8 := plainLeaf 36
theorem c35 : BankLB1 357912597 1301 8 := tabulate 36 [1301] (ball_cons c34 ball_nil)
theorem c36 : Exact 494260253 1813 9 := poolCut c35
theorem c37 : BankLB1 352407573 1285 7 := reshape [(0,4),(2,28),(0,16),(12,2),(14,26),(0,14),(24,0)] c29
theorem c38 : Exact 494260253 1805 9 := poolCut c37
theorem c39 : BankLB1 494260253 1821 9 := tabulate 63 [1821,1820,1817,1813,1805] (ball_cons c28 (ball_cons c30 (ball_cons c33 (ball_cons c36 (ball_cons c38 ball_nil)))))
theorem c40 : Exact 494262109 1823 10 := poolCut c39
theorem c41 : Exact 494262109 1822 10 := poolCut c29
theorem c42 : Exact 3461965 781 8 := plainLeaf 36
theorem c43 : BankLB1 3461965 781 8 := tabulate 36 [781] (ball_cons c42 ball_nil)
theorem c44 : Exact 494262109 1821 10 := poolCut c43
theorem c45 : Exact 3461965 779 8 := plainLeaf 36
theorem c46 : BankLB1 3461965 779 8 := tabulate 36 [779] (ball_cons c45 ball_nil)
theorem c47 : Exact 494262109 1819 10 := poolCut c46
theorem c48 : BankLB1 3461965 775 8 := reshape [(0,6),(2,9),(3,8),(12,18),(14,21),(15,20)] c46
theorem c49 : Exact 494262109 1815 10 := poolCut c48
theorem c50 : Exact 494262109 1807 10 := poolCut c37
theorem c51 : BankLB1 494262109 1823 10 := tabulate 96 [1823,1822,1821,1819,1815,1807] (ball_cons c40 (ball_cons c41 (ball_cons c44 (ball_cons c47 (ball_cons c49 (ball_cons c50 ball_nil))))))
theorem c52 : Exact 1039654781 3871 11 := poolCut c51
theorem c53 : Exact 1039654781 3870 11 := poolCut c29
theorem c54 : BankLB1 494262109 1821 10 := tabulate 96 [1821] (ball_cons c44 ball_nil)
theorem c55 : Exact 1039654781 3869 11 := poolCut c54
theorem c56 : BankLB1 494262109 1819 10 := tabulate 96 [1819] (ball_cons c47 ball_nil)
theorem c57 : Exact 1039654781 3867 11 := poolCut c56
theorem c58 : BankLB1 494262109 1815 10 := tabulate 96 [1815] (ball_cons c49 ball_nil)
theorem c59 : Exact 1039654781 3863 11 := poolCut c58
theorem c60 : Exact 1039654781 3855 11 := poolCut c37
theorem c61 : BankLB1 1039654781 3871 11 := tabulate 156 [3871,3870,3869,3867,3863,3855] (ball_cons c52 (ball_cons c53 (ball_cons c55 (ball_cons c57 (ball_cons c59 (ball_cons c60 ball_nil))))))
theorem c62 : Exact 68719476735 4031 13 := poolCut c61
theorem c63 : BankLB1 426086400 600 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 426086400) (a := 600) (k := 7) (r := 0) 20)
theorem c64 : Exact 68719476735 3067 13 := poolCut c63
theorem c65 : BankLB1 954207744 2584 7 := reshape [(9,15),(10,16),(11,12),(18,23),(24,29)] c63
theorem c66 : Exact 68719476735 3069 13 := poolCut c65
theorem c67 : BankLB1 187478016 600 7 := reshape [(13,16),(19,22),(25,28)] c63
theorem c68 : Exact 68719476735 3963 13 := poolCut c67
theorem c69 : BankLB1 715655808 2584 7 := reshape [(7,16),(9,15),(11,12),(18,23),(19,22),(24,29),(25,28)] c63
theorem c70 : Exact 68719476735 3965 13 := poolCut c69
theorem c71 : BankLB1 419534400 582 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 419534400) (a := 582) (k := 7) (r := 0) 20)
theorem c72 : Exact 68719476735 3055 13 := poolCut c71
theorem c73 : BankLB1 3727374 393 7 := reshape [(1,6),(2,12),(3,24),(9,19),(10,13),(14,16),(15,28),(20,15),(21,27)] c71
theorem c74 : Exact 68719476735 3579 13 := poolCut c73
theorem c75 : BankLB1 54093 582 7 := reshape [(0,10),(2,28),(3,16),(8,24),(9,12),(14,27)] c71
theorem c76 : Exact 68719476735 3838 13 := poolCut c75
theorem c77 : BankLB1 184595136 582 7 := reshape [(7,10),(13,16),(25,28)] c71
theorem c78 : Exact 68719476735 3951 13 := poolCut c77
theorem c79 : BankLB1 234881934 657 7 := reshape [(0,8),(1,26),(3,14),(4,1),(7,24),(9,12),(16,27),(25,28)] c29
theorem c80 : Exact 238551950 665 8 := poolCut c79
theorem c81 : BankLB1 238551950 665 8 := tabulate 35 [665] (ball_cons c80 ball_nil)
theorem c82 : Exact 68719476735 3837 13 := poolCut c81
theorem c83 : BankLB1 889409589 2388 8 := reshape [(0,26),(1,14),(3,0),(4,8),(5,20),(7,16),(9,28),(12,25),(17,19),(21,29),(24,27)] c81
theorem c84 : Exact 68719476735 3070 13 := poolCut c83
theorem c85 : BankLB1 654471207 2388 8 := reshape [(0,26),(1,8),(3,0),(5,20),(7,13),(1,14),(9,12),(9,25),(17,19),(21,29),(24,27)] c81
theorem c86 : Exact 68719476735 3966 13 := poolCut c85
theorem c87 : BankLB1 234881934 387 7 := reshape [(0,27),(1,16),(2,28),(3,4),(7,14),(8,26),(9,2),(12,25),(24,8)] c29
theorem c88 : Exact 238551950 395 8 := poolCut c87
theorem c89 : BankLB1 238551950 395 8 := tabulate 35 [395] (ball_cons c88 ball_nil)
theorem c90 : Exact 68719476735 3567 13 := poolCut c89
theorem c91 : BankLB1 238551950 410 8 := reshape [(1,26),(2,25),(3,27),(7,8),(19,20)] c89
theorem c92 : Exact 68719476735 3582 13 := poolCut c91
theorem c93 : BankLB1 654471207 2437 8 := reshape [(0,26),(1,8),(3,0),(5,20),(7,13),(1,14),(9,12),(9,25),(17,19),(21,29),(24,27)] c89
theorem c94 : Exact 68719476735 4015 13 := poolCut c93
theorem c95 : BankLB1 835129393 2133 8 := reshape [(0,6),(2,28),(3,16),(4,0),(5,12),(8,24),(9,22),(11,18),(5,9),(14,29),(15,23),(17,15)] c2
theorem c96 : Exact 68719476735 3063 13 := poolCut c95
theorem c97 : BankLB1 596520995 2133 8 := reshape [(0,6),(1,0),(2,25),(3,13),(5,12),(8,24),(9,19),(11,18),(5,9),(14,29),(15,23),(17,15)] c2
theorem c98 : Exact 68719476735 3959 13 := poolCut c97
theorem c99 : Exact 68719476735 2043 13 := poolCut c6
theorem c100 : Exact 68719476735 2045 13 := poolCut c4
theorem c101 : Exact 68719476735 2046 13 := poolCut c2
theorem c102 : Exact 68719476735 4029 13 := poolCut c43
theorem c103 : BankLB1 3461965 782 8 := reshape [(0,6),(2,9),(3,8),(12,18),(14,21),(15,20)] c43
theorem c104 : Exact 68719476735 4030 13 := poolCut c103
theorem c105 : Exact 68719476735 4023 13 := poolCut c48
theorem c106 : Exact 68719476735 4027 13 := poolCut c46
theorem c107 : Exact 68719476735 2031 13 := poolCut c12
theorem c108 : BankLB1 234881934 643 7 := reshape [(0,3),(1,14),(0,26),(4,8),(7,16),(9,28),(12,25),(24,27)] c29
theorem c109 : Exact 238551950 651 8 := poolCut c108
theorem c110 : BankLB1 238551950 651 8 := tabulate 35 [651] (ball_cons c109 ball_nil)
theorem c111 : Exact 68719476735 3823 13 := poolCut c110
theorem c112 : BankLB1 3461952 326 7 := reshape [(6,21),(8,27),(9,15),(12,18),(14,24),(9,12),(16,6),(9,22),(20,28)] c63
theorem c113 : Exact 3461965 327 8 := poolCut c112
theorem c114 : BankLB1 3461965 327 8 := tabulate 36 [327] (ball_cons c113 ball_nil)
theorem c115 : Exact 68719476735 3575 13 := poolCut c114
theorem c116 : BankLB1 3461965 587 8 := reshape [(0,6),(2,9),(3,8),(12,18),(14,21),(15,20)] c114
theorem c117 : Exact 68719476735 3835 13 := poolCut c116
theorem c118 : BankLB1 187433664 216 7 := reshape [(6,10),(7,16),(9,28),(6,21),(12,25),(15,19),(18,9),(6,27),(24,6)] c71
theorem c119 : Exact 187478720 220 8 := poolCut c118
theorem c120 : BankLB1 187478720 220 8 := tabulate 36 [220] (ball_cons c119 ball_nil)
theorem c121 : Exact 68719476735 3581 13 := poolCut c120
theorem c122 : BankLB1 119304199 213 8 := reshape [(0,14),(1,16),(2,12),(4,13),(18,20),(19,22),(24,26),(25,28)] c35
theorem c123 : Exact 255651855 725 9 := poolCut c122
theorem c124 : BankLB1 255651855 725 9 := tabulate 63 [725] (ball_cons c123 ball_nil)
theorem c125 : Exact 68719476735 3831 13 := poolCut c124
theorem c126 : Exact 238608398 921 8 := plainLeaf 35
theorem c127 : BankLB1 234938382 785 7 := reshape [(0,13),(1,24),(2,28),(3,26),(4,27),(12,25),(14,4),(15,2),(16,3)] c29
theorem c128 : Exact 238608398 793 8 := poolCut c127
theorem c129 : BankLB1 234938382 657 7 := reshape [(0,3),(1,26),(0,14),(4,1),(12,15),(13,24),(16,27),(25,28)] c29
theorem c130 : Exact 238608398 665 8 := poolCut c129
theorem c131 : BankLB1 238608384 408 7 := reshape [(6,26),(9,20),(10,14),(12,25),(13,16),(15,28),(19,15),(21,27),(24,21)] c71
theorem c132 : Exact 238608398 409 8 := poolCut c131
theorem c133 : BankLB1 238608398 921 8 := tabulate 35 [921,793,665,409] (ball_cons c126 (ball_cons c128 (ball_cons c130 (ball_cons c132 ball_nil))))
theorem c134 : Exact 68719476735 4091 13 := poolCut c133
theorem c135 : BankLB1 238551950 921 8 := reshape [(7,13),(8,14),(9,15)] c133
theorem c136 : Exact 68719476735 4093 13 := poolCut c135
theorem c137 : BankLB1 889409589 2389 8 := reshape [(0,1),(2,25),(3,24),(4,13),(5,19),(12,2),(14,26),(15,28),(16,14),(17,20),(21,29),(16,27)] c133
theorem c138 : Exact 68719476735 3071 13 := poolCut c137
theorem c139 : BankLB1 654471207 2389 8 := reshape [(0,1),(0,13),(2,25),(3,24),(5,19),(12,2),(0,14),(0,26),(15,12),(17,20),(21,29),(0,27)] c133
theorem c140 : Exact 68719476735 3967 13 := poolCut c139
theorem c141 : BankLB1 187478720 590 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 187478720) (a := 590) (k := 7) (r := 0) 36)
theorem c142 : BankLB1 184595136 582 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 184595136) (a := 582) (k := 5) (r := 0) 20)
theorem c143 : BankLB1 187433664 586 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 187433664) (a := 586) (k := 5) (r := 0) 20)
theorem c144 : BankLB1 187478016 588 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 187478016) (a := 588) (k := 5) (r := 0) 20)
theorem c145 : BankLB1 587348160 2118 5 := reshape [(9,11),(15,17),(27,29)] c142
theorem c146 : BankLB1 715655808 2570 5 := reshape [(7,13),(9,15),(11,12),(18,23),(24,29)] c144
theorem c147 : BankLB1 715825152 2572 5 := reshape [(12,17),(18,23),(24,29)] c144
theorem c148 : BankLB1 11274944 2634 4 := subRefute1From_of_rootFree1 (plainLeaf (m := 11274944) (a := 2634) (k := 4) (r := 0) 15)
theorem c149 : BankLB1 170435200 526 4 := subRefute1From_of_rootFree1 (plainLeaf (m := 170435200) (a := 526) (k := 4) (r := 0) 16)
theorem c150 : Exact 732871360 2638 10 := Projection.J150.solution (ball_cons (adaptPool c141) (ball_cons (adaptPool c142) (ball_cons (adaptPool c143) (ball_cons (adaptPool c144) (ball_cons (adaptPool c145) (ball_cons (adaptPool c146) (ball_cons (adaptPool c147) (ball_cons (adaptPool c148) (ball_cons (adaptPool c149) ball_nil)))))))))
theorem c151 : BankLB1 732871360 2638 10 := tabulate 63 [2638] (ball_cons c150 ball_nil)
theorem c152 : Exact 1005567680 2638 10 := poolCut c151
theorem c153 : BankLB1 1005567680 2638 10 := tabulate 99 [2638] (ball_cons c152 ball_nil)
theorem c154 : Exact 68719476735 2927 13 := poolCut c153
theorem c155 : Exact 654471207 2501 8 := plainLeaf 35
theorem c156 : BankLB1 117469191 389 7 := reshape [(0,4),(1,16),(2,28),(0,13),(12,2),(0,14),(0,26),(24,0),(25,12)] c29
theorem c157 : Exact 654471207 2437 8 := poolCut c156
theorem c158 : BankLB1 637689894 2309 7 := reshape [(1,16),(2,12),(5,15),(6,14),(9,17),(10,13),(24,26),(25,28),(27,29)] c71
theorem c159 : Exact 654471207 2373 8 := poolCut c158
theorem c160 : BankLB1 117469191 197 7 := reshape [(0,26),(1,14),(4,1),(12,28),(13,16),(25,12)] c29
theorem c161 : Exact 654471207 2245 8 := poolCut c160
theorem c162 : BankLB1 654471207 2501 8 := tabulate 35 [2501,2437,2373,2245,453] (ball_cons c155 (ball_cons c157 (ball_cons c159 (ball_cons c161 (ball_cons c11 ball_nil)))))
theorem c163 : Exact 68719476735 4079 13 := poolCut c162
theorem c170 : Exact 68719476735 2039 13 := poolCut c169
theorem c307 : BankLB1 3461965 591 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 3461965) (a := 591) (k := 7) (r := 0) 36)
theorem c372 : BankLB1 7456540 1551 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 7456540) (a := 1551) (k := 6) (r := 0) 35)
theorem c373 : Exact 7722845 1615 9 := leaf 63 [(3461965,8),(7456540,7)] (ball_cons (adaptPool c307) (ball_cons (adaptPool c372) ball_nil))
theorem c374 : Exact 7722845 1614 9 := poolCut c75
theorem c239 : BankLB1 3461965 334 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 3461965) (a := 334) (k := 7) (r := 0) 36)
theorem c375 : BankLB1 3461965 589 7 := reshape [(0,6),(2,9),(3,8),(12,18),(14,21),(15,20)] c239
theorem c376 : BankLB1 7456540 1549 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 7456540) (a := 1549) (k := 6) (r := 0) 35)
theorem c377 : BankLB1 7341852 1545 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 7341852) (a := 1545) (k := 5) (r := 0) 20)
theorem c378 : Exact 7722845 1613 9 := leaf 63 [(3461965,8),(7456540,7),(7341852,6)] (ball_cons (adaptPool c375) (ball_cons (adaptPool c376) (ball_cons (adaptPool c377) ball_nil)))
theorem c379 : BankLB1 3461133 585 7 := reshape [(0,24),(2,28),(3,27),(14,16),(20,22)] c63
theorem c380 : Exact 7722845 1611 9 := poolCut c379
theorem c381 : BankLB1 3461965 583 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 3461965) (a := 583) (k := 7) (r := 0) 36)
theorem c382 : BankLB1 7341852 1539 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 7341852) (a := 1539) (k := 5) (r := 0) 20)
theorem c383 : BankLB1 7454748 1541 5 := reshape [(8,14),(9,15),(10,16)] c382
theorem c384 : Exact 7722845 1607 9 := leaf 63 [(3461965,8),(7341852,6),(7454748,6)] (ball_cons (adaptPool c381) (ball_cons (adaptPool c382) (ball_cons (adaptPool c383) ball_nil)))
theorem c385 : BankLB1 7722845 1615 9 := tabulate 63 [1615,1614,1613,1611,1607] (ball_cons c373 (ball_cons c374 (ball_cons c378 (ball_cons c380 (ball_cons c384 ball_nil)))))
theorem c386 : Exact 494262109 1631 10 := poolCut c385
theorem c197 : Exact 494262109 1630 10 := poolCut c75
theorem c387 : BankLB1 469763868 1553 7 := reshape [(0,8),(3,14),(4,26),(9,12),(10,24),(16,27)] c29
theorem c388 : Exact 494262109 1629 10 := poolCut c387
theorem c389 : BankLB1 469876764 1553 7 := reshape [(0,3),(0,14),(4,26),(12,15),(16,24),(16,27)] c29
theorem c390 : Exact 494262109 1627 10 := poolCut c389
theorem c391 : BankLB1 357912597 1109 8 := reshape [(0,14),(2,12),(4,16),(18,20),(24,26)] c35
theorem c392 : Exact 494262109 1623 10 := poolCut c391
theorem c393 : BankLB1 469763868 1539 7 := reshape [(0,3),(0,26),(4,14),(8,4),(9,28),(10,16),(12,9),(24,27)] c29
theorem c394 : Exact 494262109 1615 10 := poolCut c393
theorem c423 : BankLB1 494262109 1631 10 := tabulate 96 [1631,1630,1629,1627,1623,1615] (ball_cons c386 (ball_cons c197 (ball_cons c388 (ball_cons c390 (ball_cons c392 (ball_cons c394 ball_nil))))))
theorem c436 : BankLB1 494262109 863 10 := reshape [(0,24),(2,28),(3,27),(4,26),(8,10),(14,16),(20,22)] c423
theorem c571 : Exact 903306613 2399 10 := poolCut c137
theorem c572 : BankLB1 352407573 340 7 := reshape [(0,4),(12,28),(14,26),(16,24)] c29
theorem c573 : Exact 903306613 2398 10 := poolCut c572
theorem c228 : BankLB1 3727374 777 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 3727374) (a := 777) (k := 5) (r := 0) 20)
theorem c279 : BankLB1 587348160 2132 5 := reshape [(1,6),(2,12),(3,24),(7,13),(11,19),(7,14),(15,25),(17,20),(21,29)] c228
theorem c280 : BankLB1 637536678 2321 5 := reshape [(1,14),(3,26),(5,20),(7,13),(8,1),(11,19),(15,25),(21,29)] c228
theorem c281 : BankLB1 570427554 2065 3 := subRefute1From_of_rootFree1 (plainLeaf (m := 570427554) (a := 2065) (k := 3) (r := 0) 9)
theorem c282 : BankLB1 570566784 2068 3 := reshape [(1,13),(5,17)] c281
theorem c283 : Exact 654473703 2389 9 := Projection.J283.solution (ball_cons (adaptPool c279) (ball_cons (adaptPool c280) (ball_cons (adaptPool c281) (ball_cons (adaptPool c282) ball_nil))))
theorem c284 : BankLB1 654473703 2389 9 := tabulate 60 [2389] (ball_cons c283 ball_nil)
theorem c574 : BankLB1 889412981 2389 9 := reshape [(1,4),(7,10),(13,16),(25,28)] c284
theorem c575 : Exact 903306613 2397 10 := poolCut c574
theorem c408 : BankLB1 352407573 337 7 := reshape [(0,26),(2,28),(4,24),(12,2),(14,4),(16,0)] c29
theorem c576 : Exact 903306613 2395 10 := poolCut c408
theorem c410 : BankLB1 357912597 341 8 := reshape [(0,4),(12,28),(14,26),(16,24),(18,22)] c35
theorem c577 : Exact 903306613 2391 10 := poolCut c410
theorem c442 : BankLB1 872418612 2307 7 := reshape [(2,12),(4,16),(5,15),(6,8),(9,11),(24,26),(27,29)] c71
theorem c578 : Exact 903306613 2383 10 := poolCut c442
theorem c579 : BankLB1 903306613 2399 10 := tabulate 100 [2399,2398,2397,2395,2391,2383] (ball_cons c571 (ball_cons c573 (ball_cons c575 (ball_cons c576 (ball_cons c577 (ball_cons c578 ball_nil))))))
theorem c580 : Exact 956538489 2647 9 := plainLeaf 63
theorem c581 : BankLB1 822284337 2132 5 := reshape [(0,1),(2,12),(3,24),(4,13),(5,19),(14,16),(15,28),(17,20),(21,29)] c228
theorem c582 : BankLB1 939527736 2578 5 := reshape [(1,27),(2,9),(3,1),(4,13),(5,19),(10,14),(11,20),(15,28),(21,29)] c228
theorem c583 : BankLB1 939753528 2580 5 := reshape [(1,27),(2,28),(3,1),(4,13),(5,19),(14,16),(15,2),(17,20),(21,29)] c228
theorem c584 : Exact 956538489 2646 9 := leaf 63 [(822284337,6),(939527736,6),(939753528,6)] (ball_cons (adaptPool c581) (ball_cons (adaptPool c582) (ball_cons (adaptPool c583) ball_nil)))
theorem c585 : BankLB1 419534400 596 5 := reshape [(1,6),(2,12),(3,24),(9,19),(10,13),(14,16),(15,20),(15,28),(21,27)] c228
theorem c586 : BankLB1 822287424 2132 5 := reshape [(1,6),(2,12),(3,24),(10,13),(11,19),(14,16),(15,28),(17,20),(21,29)] c228
theorem c587 : BankLB1 939527736 2577 5 := reshape [(2,28),(3,4),(3,10),(5,22),(8,27),(9,2),(3,8),(11,20),(21,29)] c377
theorem c588 : BankLB1 805309488 2065 3 := reshape [(1,4),(7,10),(25,28)] c281
theorem c589 : BankLB1 805506048 2068 3 := reshape [(1,16),(5,17),(7,10),(25,28)] c281
theorem c590 : Exact 956538489 2645 9 := leaf 63 [(419534400,6),(822287424,6),(939527736,6),(805309488,4),(805506048,4)] (ball_cons (adaptPool c585) (ball_cons (adaptPool c586) (ball_cons (adaptPool c587) (ball_cons (adaptPool c588) (ball_cons (adaptPool c589) ball_nil)))))
theorem c591 : BankLB1 419534400 594 5 := reshape [(2,12),(3,24),(4,6),(8,16),(9,22),(15,20),(21,27),(9,28)] c377
theorem c592 : BankLB1 822284337 2129 5 := reshape [(0,4),(2,12),(3,24),(0,10),(5,22),(8,16),(9,28),(17,20),(21,29)] c377
theorem c593 : BankLB1 822287424 2130 5 := reshape [(2,12),(3,24),(4,6),(8,16),(9,28),(11,22),(17,20),(21,29)] c377
theorem c594 : BankLB1 939753528 2577 5 := reshape [(2,15),(3,4),(3,10),(5,22),(8,16),(9,28),(3,27),(17,20),(21,29)] c377
theorem c595 : BankLB1 805506048 2066 3 := reshape [(1,10),(5,17),(7,16),(11,5),(25,28)] c281
theorem c596 : Exact 956538489 2643 9 := leaf 63 [(419534400,6),(822284337,6),(822287424,6),(939753528,6),(805506048,4)] (ball_cons (adaptPool c591) (ball_cons (adaptPool c592) (ball_cons (adaptPool c593) (ball_cons (adaptPool c594) (ball_cons (adaptPool c595) ball_nil)))))
theorem c597 : BankLB1 822284337 2117 7 := reshape [(0,6),(4,10),(5,9),(15,17),(27,29)] c71
theorem c598 : Exact 956538489 2631 9 := poolCut c597
theorem c599 : BankLB1 956538489 2647 9 := tabulate 63 [2647,2646,2645,2643,2631] (ball_cons c580 (ball_cons c584 (ball_cons c590 (ball_cons c596 (ball_cons c598 ball_nil)))))
theorem c600 : Exact 971480697 2655 10 := poolCut c599
theorem c601 : BankLB1 956538489 2646 9 := tabulate 63 [2646] (ball_cons c584 ball_nil)
theorem c602 : Exact 971480697 2654 10 := poolCut c601
theorem c603 : Exact 971480697 2653 10 := poolCut c65
theorem c604 : BankLB1 954433536 2584 7 := reshape [(12,17),(18,23),(24,29)] c63
theorem c605 : Exact 971480697 2651 10 := poolCut c604
theorem c606 : Exact 971480697 2647 10 := poolCut c95
theorem c607 : Exact 971480697 2639 10 := poolCut c597
theorem c608 : BankLB1 971480697 2655 10 := tabulate 100 [2655,2654,2653,2651,2647,2639] (ball_cons c600 (ball_cons c602 (ball_cons c603 (ball_cons c605 (ball_cons c606 (ball_cons c607 ball_nil))))))
theorem c609 : Exact 1023663997 2903 10 := poolCut c137
theorem c193 : BankLB1 469763868 786 7 := reshape [(0,3),(0,4),(8,26),(9,28),(10,24),(12,9),(14,8),(16,27)] c29
theorem c610 : Exact 1023663997 2902 10 := poolCut c193
theorem c406 : BankLB1 469763868 785 7 := reshape [(0,10),(2,28),(3,26),(4,24),(8,4),(9,2),(12,9),(14,27),(16,3)] c29
theorem c611 : Exact 1023663997 2901 10 := poolCut c406
theorem c612 : Exact 1023663997 2899 10 := poolCut c408
theorem c613 : Exact 1023663997 2887 10 := poolCut c442
theorem c614 : BankLB1 1023663997 2903 10 := tabulate 96 [2903,2902,2901,2899,2887] (ball_cons c609 (ball_cons c610 (ball_cons c611 (ball_cons c612 (ball_cons c613 ball_nil)))))
theorem c615 : BankLB1 1006636860 2835 8 := reshape [(1,8),(3,26),(4,14),(5,20),(9,25),(10,13),(11,19),(15,28),(21,29)] c133
theorem c616 : Exact 1039404925 2907 10 := poolCut c615
theorem c617 : Exact 1039404925 2906 10 := poolCut c193
theorem c618 : Exact 1039404925 2905 10 := poolCut c406
theorem c619 : BankLB1 886050100 2323 8 := reshape [(0,10),(2,9),(3,4),(5,15),(6,26),(8,6),(2,28),(11,12),(11,20),(14,29),(5,22),(17,23)] c2
theorem c620 : Exact 1039404925 2899 10 := poolCut c619
theorem c621 : Exact 1039404925 2891 10 := poolCut c442
theorem c622 : BankLB1 1039404925 2907 10 := tabulate 99 [2907,2906,2905,2899,2891] (ball_cons c616 (ball_cons c617 (ball_cons c618 (ball_cons c620 (ball_cons c621 ball_nil)))))
theorem c623 : Exact 1039650877 2909 10 := poolCut c137
theorem c624 : BankLB1 469876764 788 7 := reshape [(0,3),(0,4),(12,15),(14,26),(12,28),(16,24),(16,27)] c29
theorem c625 : Exact 1039650877 2908 10 := poolCut c624
theorem c626 : Exact 1039650877 2905 10 := poolCut c408
theorem c627 : Exact 1039650877 2901 10 := poolCut c410
theorem c628 : BankLB1 872628276 2309 7 := reshape [(2,12),(4,16),(5,15),(6,14),(9,17),(10,4),(24,26),(27,29)] c71
theorem c629 : Exact 1039650877 2893 10 := poolCut c628
theorem c630 : BankLB1 1039650877 2909 10 := tabulate 100 [2909,2908,2905,2901,2893] (ball_cons c623 (ball_cons c625 (ball_cons c626 (ball_cons c627 (ball_cons c629 ball_nil)))))
theorem c631 : BankLB1 494262080 862 9 := reshape [(0,24),(2,28),(3,27),(4,26),(8,10),(14,16),(20,22)] c385
theorem c632 : Exact 1039654720 2910 10 := poolCut c631
theorem c633 : Exact 1039654720 2908 10 := poolCut c65
theorem c634 : Exact 1039654720 2906 10 := poolCut c604
theorem c635 : BankLB1 835132480 2134 8 := reshape [(0,10),(2,28),(3,16),(5,22),(8,24),(9,18),(11,12),(11,9),(14,29),(15,23),(17,15)] c2
theorem c636 : Exact 1039654720 2902 10 := poolCut c635
theorem c637 : BankLB1 822287424 2118 7 := reshape [(9,11),(15,17),(27,29)] c71
theorem c638 : Exact 1039654720 2894 10 := poolCut c637
theorem c639 : BankLB1 1039654720 2910 10 := tabulate 100 [2910,2908,2906,2902,2894] (ball_cons c632 (ball_cons c633 (ball_cons c634 (ball_cons c636 (ball_cons c638 ball_nil)))))
theorem c640 : Exact 1039654781 2911 12 := Projection.J640.solution (ball_cons (adaptPool c436) (ball_cons (adaptPool c579) (ball_cons (adaptPool c608) (ball_cons (adaptPool c614) (ball_cons (adaptPool c622) (ball_cons (adaptPool c630) (ball_cons (adaptPool c639) ball_nil)))))))
theorem c199 : Exact 494262109 862 10 := poolCut c193
theorem c641 : BankLB1 494262109 862 10 := tabulate 96 [862] (ball_cons c199 ball_nil)
theorem c642 : BankLB1 903306613 2398 10 := tabulate 100 [2398] (ball_cons c573 ball_nil)
theorem c643 : BankLB1 971480697 2654 10 := tabulate 100 [2654] (ball_cons c602 ball_nil)
theorem c644 : BankLB1 1023663997 2902 10 := tabulate 96 [2902] (ball_cons c610 ball_nil)
theorem c645 : BankLB1 1039404925 2906 10 := tabulate 99 [2906] (ball_cons c617 ball_nil)
theorem c646 : BankLB1 1039650877 2908 10 := tabulate 100 [2908] (ball_cons c625 ball_nil)
theorem c647 : Exact 1039654781 2910 12 := Projection.J647.solution (ball_cons (adaptPool c641) (ball_cons (adaptPool c642) (ball_cons (adaptPool c643) (ball_cons (adaptPool c644) (ball_cons (adaptPool c645) (ball_cons (adaptPool c646) (ball_cons c639 ball_nil)))))))
theorem c276 : BankLB1 234881934 785 7 := reshape [(0,7),(1,24),(2,28),(3,26),(4,8),(9,2),(12,25),(14,27),(16,3)] c29
theorem c277 : Exact 255652815 861 10 := poolCut c276
theorem c278 : BankLB1 255652815 861 10 := tabulate 96 [861] (ball_cons c277 ball_nil)
theorem c285 : Exact 664697319 2397 10 := poolCut c284
theorem c286 : BankLB1 664697319 2397 10 := tabulate 100 [2397] (ball_cons c285 ball_nil)
theorem c287 : Exact 732871403 2653 10 := poolCut c69
theorem c288 : BankLB1 732871403 2653 10 := tabulate 100 [2653] (ball_cons c287 ball_nil)
theorem c289 : Exact 788724719 2901 10 := poolCut c276
theorem c290 : BankLB1 788724719 2901 10 := tabulate 96 [2901] (ball_cons c289 ball_nil)
theorem c291 : Exact 800852975 2905 10 := poolCut c276
theorem c292 : BankLB1 800852975 2905 10 := tabulate 99 [2905] (ball_cons c291 ball_nil)
theorem c293 : Exact 801045440 2908 10 := poolCut c69
theorem c294 : BankLB1 801045440 2908 10 := tabulate 100 [2908] (ball_cons c293 ball_nil)
theorem c295 : BankLB1 3670926 777 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 3670926) (a := 777) (k := 6) (r := 0) 20)
theorem c296 : Exact 12516335 2893 9 := poolCut c295
theorem c297 : BankLB1 12516335 2893 9 := tabulate 99 [2893] (ball_cons c296 ball_nil)
theorem c298 : BankLB1 12250030 2829 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 12250030) (a := 2829) (k := 7) (r := 0) 63)
theorem c299 : BankLB1 251720655 853 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 251720655) (a := 853) (k := 7) (r := 0) 55)
theorem c300 : Exact 801045487 2909 12 := Projection.J300.solution (ball_cons (adaptPool c278) (ball_cons (adaptPool c286) (ball_cons (adaptPool c288) (ball_cons (adaptPool c290) (ball_cons (adaptPool c292) (ball_cons (adaptPool c294) (ball_cons (adaptPool c297) (ball_cons (adaptPool c298) (ball_cons (adaptPool c299) ball_nil)))))))))
theorem c301 : BankLB1 801045487 2909 12 := tabulate 156 [2909] (ball_cons c300 ball_nil)
theorem c654 : Exact 1039654781 2909 12 := embedCut 1039654781 [(1,4),(7,10),(13,16),(19,22),(25,28)] c301
theorem c409 : Exact 494262109 859 10 := poolCut c408
theorem c655 : BankLB1 494262109 859 10 := tabulate 96 [859] (ball_cons c409 ball_nil)
theorem c656 : BankLB1 903306613 2395 10 := reshape [(0,14),(2,12),(4,16),(5,17),(6,8),(18,20),(24,26)] c642
theorem c657 : BankLB1 971480697 2651 10 := tabulate 100 [2651] (ball_cons c605 ball_nil)
theorem c658 : BankLB1 1023663997 2899 10 := tabulate 96 [2899] (ball_cons c612 ball_nil)
theorem c659 : BankLB1 1039650877 2905 10 := tabulate 100 [2905] (ball_cons c626 ball_nil)
theorem c660 : BankLB1 1039654720 2906 10 := tabulate 100 [2906] (ball_cons c634 ball_nil)
theorem c661 : Exact 1039654781 2907 12 := Projection.J661.solution (ball_cons (adaptPool c655) (ball_cons (adaptPool c656) (ball_cons (adaptPool c657) (ball_cons (adaptPool c658) (ball_cons c622 (ball_cons (adaptPool c659) (ball_cons (adaptPool c660) ball_nil)))))))
theorem c427 : BankLB1 494262109 1623 10 := tabulate 96 [1623] (ball_cons c392 ball_nil)
theorem c440 : BankLB1 494262109 855 10 := reshape [(0,24),(2,28),(3,27),(4,26),(8,10),(14,16),(20,22)] c427
theorem c662 : BankLB1 903306613 2391 10 := tabulate 100 [2391] (ball_cons c577 ball_nil)
theorem c663 : BankLB1 971480697 2647 10 := tabulate 100 [2647] (ball_cons c606 ball_nil)
theorem c664 : BankLB1 1039404925 2899 10 := tabulate 99 [2899] (ball_cons c620 ball_nil)
theorem c665 : BankLB1 1039650877 2901 10 := tabulate 100 [2901] (ball_cons c627 ball_nil)
theorem c666 : BankLB1 1039654720 2902 10 := tabulate 100 [2902] (ball_cons c636 ball_nil)
theorem c667 : Exact 1039654781 2903 12 := Projection.J667.solution (ball_cons (adaptPool c440) (ball_cons (adaptPool c662) (ball_cons (adaptPool c663) (ball_cons c614 (ball_cons (adaptPool c664) (ball_cons (adaptPool c665) (ball_cons (adaptPool c666) ball_nil)))))))
theorem c668 : BankLB1 971480640 2638 10 := reshape [(7,10),(13,16),(19,22),(25,28)] c151
theorem c669 : Exact 1039654781 2895 12 := poolCut c668
theorem c670 : BankLB1 1039654781 2911 12 := tabulate 156 [2911,2910,2909,2907,2903,2895] (ball_cons c640 (ball_cons c647 (ball_cons c654 (ball_cons c661 (ball_cons c667 (ball_cons c669 ball_nil))))))
theorem c180 : Exact 1073741823 2903 12 := embedCut 1039654781 [] c670
theorem c181 : BankLB1 1073741823 2903 12 := tabulate 224 [2903] (ball_cons c180 ball_nil)
theorem c182 : Exact 68719476735 2935 13 := poolCut c181
theorem c183 : Exact 62174764608 2654 10 := Projection.J183.solution ball_nil
theorem c184 : BankLB1 62174764608 2654 10 := tabulate 99 [2654] (ball_cons c183 ball_nil)
theorem c185 : Exact 68719476735 3039 13 := poolCut c184
theorem c186 : BankLB1 46903769792 2654 10 := reshape [(7,10),(13,16),(19,22),(25,28),(31,34)] c184
theorem c187 : Exact 68719476735 3935 13 := poolCut c186
theorem c188 : Exact 486659933 1878 9 := plainLeaf 55
theorem c189 : Exact 486659933 1814 9 := poolCut c29
theorem c190 : Exact 486659933 1622 9 := poolCut c75
theorem c191 : BankLB1 469763868 1298 7 := reshape [(0,3),(8,14),(9,12),(10,16),(24,27)] c29
theorem c192 : Exact 486659933 1366 9 := poolCut c191
theorem c194 : Exact 486659933 854 9 := poolCut c193
theorem c195 : BankLB1 486659933 1878 9 := tabulate 55 [1878,1814,1622,1366,854] (ball_cons c188 (ball_cons c189 (ball_cons c190 (ball_cons c192 (ball_cons c194 ball_nil)))))
theorem c196 : Exact 494262109 1886 10 := poolCut c195
theorem c198 : Exact 494262109 1374 10 := poolCut c191
theorem c200 : BankLB1 494262109 1886 10 := tabulate 96 [1886,1822,1630,1374,862] (ball_cons c196 (ball_cons c41 (ball_cons c197 (ball_cons c198 (ball_cons c199 ball_nil)))))
theorem c201 : Exact 1039654781 3934 11 := poolCut c200
theorem c202 : Exact 1039654781 3678 11 := poolCut c75
theorem c203 : Exact 1039654781 3422 11 := poolCut c191
theorem c204 : Exact 1039654781 2910 11 := poolCut c193
theorem c205 : Exact 1039654781 1886 11 := poolCut c2
theorem c206 : BankLB1 1039654781 3934 11 := tabulate 156 [3934,3870,3678,3422,2910,1886] (ball_cons c201 (ball_cons c53 (ball_cons c202 (ball_cons c203 (ball_cons c204 (ball_cons c205 ball_nil))))))
theorem c207 : Exact 68719476735 4094 13 := poolCut c206
theorem c218 : Exact 1073741823 2910 12 := embedCut 1039654781 [] c670
theorem c219 : BankLB1 1073741823 2910 12 := tabulate 224 [2910] (ball_cons c218 ball_nil)
theorem c220 : Exact 68719476735 2942 13 := poolCut c219
theorem c478 : BankLB1 835132480 3166 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 835132480) (a := 3166) (k := 6) (r := 0) 35)
theorem c479 : BankLB1 26850203200 1614 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 26850203200) (a := 1614) (k := 6) (r := 0) 35)
theorem c480 : BankLB1 27269632000 1628 6 := reshape [(6,24),(9,28),(10,27),(12,18),(15,22),(16,21),(33,34)] c479
theorem c481 : BankLB1 61083749888 3610 6 := reshape [(6,29),(9,22),(10,21),(11,18),(12,23),(15,28),(16,27),(10,16),(9,15),(30,35),(33,34)] c479
theorem c482 : Exact 62174764608 3678 9 := leaf 99 [(835132480,7),(26850203200,7),(27269632000,7),(61083749888,7)] (ball_cons (adaptPool c478) (ball_cons (adaptPool c479) (ball_cons (adaptPool c480) (ball_cons (adaptPool c481) ball_nil))))
theorem c483 : BankLB1 26850203200 1550 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 26850203200) (a := 1550) (k := 7) (r := 0) 35)
theorem c484 : Exact 62174764608 3614 9 := poolCut c483
theorem c485 : BankLB1 26850203200 1102 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 26850203200) (a := 1102) (k := 7) (r := 0) 35)
theorem c486 : Exact 62174764608 3166 9 := poolCut c485
theorem c487 : BankLB1 27269632000 604 7 := reshape [(6,24),(9,28),(10,27),(12,18),(15,22),(16,21),(33,34)] c485
theorem c488 : Exact 62174764608 2654 9 := poolCut c487
theorem c489 : BankLB1 61083749888 1562 7 := reshape [(6,29),(9,22),(10,21),(11,18),(12,23),(15,28),(16,27),(10,16),(9,15),(30,35),(33,34)] c483
theorem c490 : Exact 62174764608 1630 9 := poolCut c489
theorem c491 : BankLB1 62174764608 3678 9 := tabulate 99 [3678,3614,3166,2654,1630] (ball_cons c482 (ball_cons c484 (ball_cons c486 (ball_cons c488 (ball_cons c490 ball_nil)))))
theorem c492 : BankLB1 53435636800 3158 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 53435636800) (a := 3158) (k := 5) (r := 0) 32)
theorem c493 : BankLB1 61069069880 3603 5 := reshape [(3,6),(4,10),(5,11),(9,12),(4,16),(5,17),(24,27),(30,33)] c492
theorem c494 : BankLB1 61069295672 3605 5 := reshape [(3,6),(4,10),(5,11),(12,15),(24,27),(30,33)] c492
theorem c495 : BankLB1 419534400 1622 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 419534400) (a := 1622) (k := 5) (r := 0) 20)
theorem c496 : Exact 62159822457 3671 8 := leaf 91 [(53435636800,6),(61069069880,6),(61069295672,6),(419534400,6)] (ball_cons (adaptPool c492) (ball_cons (adaptPool c493) (ball_cons (adaptPool c494) (ball_cons (adaptPool c495) ball_nil))))
theorem c497 : Exact 62159822457 3607 8 := plainLeaf 91
theorem c498 : Exact 62159822457 3159 8 := plainLeaf 91
theorem c499 : Exact 62159822457 2647 8 := plainLeaf 91
theorem c500 : Exact 62159822457 1623 8 := plainLeaf 91
theorem c501 : BankLB1 62159822457 3671 8 := tabulate 91 [3671,3607,3159,2647,1623] (ball_cons c496 (ball_cons c497 (ball_cons c498 (ball_cons c499 (ball_cons c500 ball_nil)))))
theorem c502 : Exact 44722199145 2655 7 := plainLeaf 80
theorem c503 : Exact 698616425 2635 6 := plainLeaf 35
theorem c504 : Exact 698616425 2571 6 := plainLeaf 35
theorem c505 : Exact 698616425 2123 6 := plainLeaf 35
theorem c506 : Exact 698616425 587 6 := plainLeaf 35
theorem c507 : BankLB1 698616425 2635 6 := tabulate 35 [2635,2571,2123,587] (ball_cons c503 (ball_cons c504 (ball_cons c505 (ball_cons c506 ball_nil))))
theorem c508 : Exact 44722199145 2639 7 := poolCut c507
theorem c509 : Exact 44722199145 2591 7 := plainLeaf 80
theorem c510 : Exact 44722199145 2575 7 := plainLeaf 80
theorem c511 : Exact 44722199145 2143 7 := plainLeaf 80
theorem c512 : Exact 44722199145 2127 7 := plainLeaf 80
theorem c513 : Exact 44722199145 607 7 := plainLeaf 80
theorem c514 : Exact 44722199145 591 7 := plainLeaf 80
theorem c515 : BankLB1 44722199145 2655 7 := tabulate 80 [2655,2639,2591,2575,2143,2127,607,591] (ball_cons c502 (ball_cons c508 (ball_cons c509 (ball_cons c510 (ball_cons c511 (ball_cons c512 (ball_cons c513 (ball_cons c514 ball_nil))))))))
theorem c516 : BankLB1 53448481905 3167 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 53448481905) (a := 3167) (k := 7) (r := 0) 80)
theorem c517 : BankLB1 61218463296 3662 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 61218463296) (a := 3662) (k := 7) (r := 0) 64)
theorem c518 : Exact 61083749944 3611 7 := poolCut c481
theorem c519 : Exact 61083749944 3099 7 := plainLeaf 54
theorem c520 : Exact 61083749944 2587 7 := plainLeaf 54
theorem c521 : Exact 61083749944 1563 7 := plainLeaf 54
theorem c522 : BankLB1 61083749944 3611 7 := tabulate 54 [3611,3099,2587,1563] (ball_cons c518 (ball_cons c519 (ball_cons c520 (ball_cons c521 ball_nil))))
theorem c523 : BankLB1 61083975736 3613 7 := reshape [(9,15),(10,16),(11,17)] c522
theorem c524 : Exact 61083979264 3614 7 := poolCut c481
theorem c525 : Exact 61083979264 3102 7 := plainLeaf 56
theorem c526 : Exact 61083979264 2590 7 := plainLeaf 56
theorem c527 : Exact 61083979264 1566 7 := plainLeaf 56
theorem c528 : BankLB1 61083979264 3614 7 := tabulate 56 [3614,3102,2590,1566] (ball_cons c524 (ball_cons c525 (ball_cons c526 (ball_cons c527 ball_nil))))
theorem c314 : Exact 3461965 847 7 := plainLeaf 36
theorem c315 : Exact 3461965 846 7 := plainLeaf 36
theorem c316 : Exact 3461965 845 7 := plainLeaf 36
theorem c317 : Exact 3461965 843 7 := plainLeaf 36
theorem c318 : Exact 3461965 839 7 := plainLeaf 36
theorem c319 : Exact 3461965 783 7 := plainLeaf 36
theorem c320 : Exact 3461965 782 7 := plainLeaf 36
theorem c321 : Exact 3461965 781 7 := plainLeaf 36
theorem c322 : Exact 3461965 779 7 := plainLeaf 36
theorem c323 : Exact 3461965 775 7 := plainLeaf 36
theorem c324 : Exact 3461965 591 7 := plainLeaf 36
theorem c325 : Exact 3461965 590 7 := plainLeaf 36
theorem c326 : Exact 3461965 589 7 := plainLeaf 36
theorem c327 : Exact 3461965 587 7 := plainLeaf 36
theorem c328 : Exact 3461965 583 7 := plainLeaf 36
theorem c329 : Exact 3461965 335 7 := plainLeaf 36
theorem c330 : Exact 3461965 334 7 := plainLeaf 36
theorem c331 : Exact 3461965 333 7 := plainLeaf 36
theorem c332 : Exact 3461965 331 7 := plainLeaf 36
theorem c333 : Exact 3461965 327 7 := plainLeaf 36
theorem c334 : BankLB1 3461965 847 7 := tabulate 36 [847,846,845,843,839,783,782,781,779,775,591,590,589,587,583,335,334,333,331,327] (ball_cons c314 (ball_cons c315 (ball_cons c316 (ball_cons c317 (ball_cons c318 (ball_cons c319 (ball_cons c320 (ball_cons c321 (ball_cons c322 (ball_cons c323 (ball_cons c324 (ball_cons c325 (ball_cons c326 (ball_cons c327 (ball_cons c328 (ball_cons c329 (ball_cons c330 (ball_cons c331 (ball_cons c332 (ball_cons c333 ball_nil))))))))))))))))))))
theorem c335 : BankLB1 426088000 1630 7 := reshape [(0,24),(2,28),(3,27),(8,10),(14,16),(20,22)] c334
theorem c529 : BankLB1 61218459705 3661 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 61218459705) (a := 3661) (k := 6) (r := 0) 63)
theorem c530 : BankLB1 62159822400 3670 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 62159822400) (a := 3670) (k := 6) (r := 0) 60)
theorem c531 : BankLB1 62174531136 3674 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 62174531136) (a := 3674) (k := 6) (r := 0) 60)
theorem c532 : BankLB1 62174760960 3676 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 62174760960) (a := 3676) (k := 6) (r := 0) 63)
theorem c533 : BankLB1 26850203225 1615 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 26850203225) (a := 1615) (k := 6) (r := 0) 50)
theorem c534 : BankLB1 27269632025 1629 6 := reshape [(3,4),(6,24),(9,28),(10,27),(12,18),(15,22),(16,21),(33,34)] c533
theorem c535 : BankLB1 44034333289 2639 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 44034333289) (a := 2639) (k := 6) (r := 0) 56)
theorem c536 : Exact 62174764665 3679 11 := Projection.Deep536A.solution (ball_cons (adaptPool c491) (ball_cons (adaptPool c501) (ball_cons (adaptPool c515) (ball_cons (adaptPool c516) (ball_cons (adaptPool c517) (ball_cons (adaptPool c522) (ball_cons (adaptPool c523) (ball_cons (adaptPool c528) (ball_cons (adaptPool c335) (ball_cons (adaptPool c529) (ball_cons (adaptPool c530) (ball_cons (adaptPool c531) (ball_cons (adaptPool c532) (ball_cons (adaptPool c533) (ball_cons (adaptPool c534) (ball_cons (adaptPool c535) ball_nil))))))))))))))))
theorem c311 : Exact 11998638784 670 9 := Projection.J311.solution ball_nil
theorem c312 : BankLB1 11998638784 670 9 := tabulate 54 [670] (ball_cons c311 ball_nil)
theorem c537 : BankLB1 27269633600 1566 9 := reshape [(7,10),(13,16),(19,22),(25,28),(31,34)] c312
theorem c538 : Exact 62174764665 3615 11 := poolCut c537
theorem c539 : BankLB1 44722199145 2143 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 44722199145) (a := 2143) (k := 7) (r := 0) 80)
theorem c303 : BankLB1 48330362925 2637 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 48330362925) (a := 2637) (k := 7) (r := 0) 64)
theorem c540 : BankLB1 61218463296 3150 7 := reshape [(0,6),(2,9),(3,10),(5,11),(12,18),(14,16),(15,20),(14,21),(17,23),(15,22),(32,34),(33,32)] c303
theorem c541 : BankLB1 61083749944 3099 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 61083749944) (a := 3099) (k := 7) (r := 0) 54)
theorem c542 : BankLB1 61083975736 3101 7 := reshape [(9,15),(10,16),(11,17)] c541
theorem c543 : BankLB1 61083979264 3102 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 61083979264) (a := 3102) (k := 7) (r := 0) 56)
theorem c544 : BankLB1 426088000 1118 7 := reshape [(0,24),(2,28),(3,10),(6,0),(8,27),(9,2),(12,18),(14,16),(15,20),(14,21),(15,22)] c307
theorem c545 : BankLB1 62159822400 3158 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 62159822400) (a := 3158) (k := 6) (r := 0) 60)
theorem c546 : BankLB1 27269632025 1117 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 27269632025) (a := 1117) (k := 6) (r := 0) 50)
theorem c547 : Exact 62174764665 3167 11 := Projection.J547.solution (ball_cons (adaptPool c539) (ball_cons (adaptPool c540) (ball_cons (adaptPool c541) (ball_cons (adaptPool c542) (ball_cons (adaptPool c543) (ball_cons (adaptPool c544) (ball_cons (adaptPool c545) (ball_cons (adaptPool c546) ball_nil))))))))
theorem c240 : BankLB1 6657625 1102 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 6657625) (a := 1102) (k := 6) (r := 0) 35)
theorem c548 : BankLB1 61083749888 2586 6 := reshape [(0,35),(3,34),(4,33),(6,29),(9,22),(10,21),(11,18),(12,23),(15,28),(16,27),(10,16),(9,15)] c240
theorem c549 : Exact 62174531193 2651 10 := Projection.J549.solution (ball_cons (adaptPool c548) ball_nil)
theorem c550 : BankLB1 62174531193 2651 10 := tabulate 91 [2651] (ball_cons c549 ball_nil)
theorem c551 : Exact 62174764665 2655 11 := poolCut c550
theorem c270 : BankLB1 44034165312 586 4 := subRefute1From_of_rootFree1 (plainLeaf (m := 44034165312) (a := 586) (k := 4) (r := 0) 20)
theorem c552 : BankLB1 60144451584 1548 4 := reshape [(6,16),(9,22),(11,17),(15,18),(6,21),(11,23),(30,34),(33,30)] c270
theorem c553 : Exact 61218459705 1613 9 := Projection.J553.solution (ball_cons (adaptPool c552) ball_nil)
theorem c554 : BankLB1 61218459705 1613 9 := tabulate 63 [1613] (ball_cons c553 ball_nil)
theorem c555 : Exact 62174764665 1631 11 := poolCut c554
theorem c556 : BankLB1 62174764665 3679 11 := tabulate 140 [3679,3615,3167,2655,1631] (ball_cons c536 (ball_cons c538 (ball_cons c547 (ball_cons c551 (ball_cons c555 ball_nil)))))
theorem c223 : Exact 68719476735 3551 13 := embedCut 62174764665 [] c556
theorem c231 : Exact 1073741823 2907 12 := embedCut 1039654781 [] c670
theorem c232 : BankLB1 1073741823 2907 12 := tabulate 224 [2907] (ball_cons c231 ball_nil)
theorem c233 : Exact 68719476735 2939 13 := poolCut c232
theorem c234 : BankLB1 3461952 334 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 3461952) (a := 334) (k := 5) (r := 0) 20)
theorem c235 : BankLB1 6657600 1102 5 := reshape [(8,10),(14,16),(20,22)] c234
theorem c236 : BankLB1 7341852 1291 5 := subRefute1From_of_rootFree1 (plainLeaf (m := 7341852) (a := 1291) (k := 5) (r := 0) 20)
theorem c237 : BankLB1 7454748 1293 5 := reshape [(8,14),(9,15),(10,16)] c236
theorem c238 : Exact 7722845 1359 9 := leaf 63 [(3461952,6),(6657600,6),(7341852,6),(7454748,6)] (ball_cons (adaptPool c234) (ball_cons (adaptPool c235) (ball_cons (adaptPool c236) (ball_cons (adaptPool c237) ball_nil))))
theorem c241 : BankLB1 7456540 1294 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 7456540) (a := 1294) (k := 6) (r := 0) 35)
theorem c242 : Exact 7722845 1358 9 := leaf 63 [(3461965,8),(6657625,7),(7456540,7)] (ball_cons (adaptPool c239) (ball_cons (adaptPool c240) (ball_cons (adaptPool c241) ball_nil)))
theorem c243 : BankLB1 7341852 1289 7 := reshape [(2,12),(3,24),(4,6),(8,16),(9,28),(15,20),(21,27),(22,9)] c71
theorem c244 : Exact 7722845 1357 9 := poolCut c243
theorem c245 : BankLB1 7454748 1289 7 := reshape [(2,12),(3,24),(4,6),(9,22),(10,14),(10,16),(15,28),(20,15),(21,27)] c71
theorem c246 : Exact 7722845 1355 9 := poolCut c245
theorem c247 : BankLB1 6657600 1094 7 := reshape [(6,21),(9,15),(10,27),(12,18),(9,12),(16,24),(9,22),(6,16),(9,28)] c63
theorem c248 : Exact 7722845 1351 9 := poolCut c247
theorem c249 : BankLB1 7722845 1359 9 := tabulate 63 [1359,1358,1357,1355,1351] (ball_cons c238 (ball_cons c242 (ball_cons c244 (ball_cons c246 (ball_cons c248 ball_nil)))))
theorem c250 : Exact 68719476735 3583 13 := poolCut c249
theorem c251 : Exact 255651855 981 9 := Projection.J251.solution ball_nil
theorem c252 : BankLB1 119304199 405 8 := reshape [(1,4),(13,16),(19,22),(25,28)] c35
theorem c253 : Exact 255651855 917 9 := poolCut c252
theorem c254 : BankLB1 119304199 341 8 := reshape [(0,4),(1,0),(12,28),(13,24),(14,26),(16,13),(18,22),(19,18),(25,12)] c35
theorem c255 : Exact 255651855 853 9 := poolCut c254
theorem c258 : Exact 255651855 469 9 := embedCut 238608398 [(0,27),(1,0),(2,12),(3,24),(5,19),(2,15),(13,1),(14,13),(2,25),(17,20),(21,29),(26,14)] c12
theorem c259 : BankLB1 255651855 981 9 := tabulate 63 [981,917,853,725,469] (ball_cons c251 (ball_cons c253 (ball_cons c255 (ball_cons c123 (ball_cons c258 ball_nil)))))
theorem c260 : Exact 68719476735 4087 13 := poolCut c259
theorem c269 : Exact 68719476735 3839 13 := embedCut 486659933 [(0,8),(3,14),(4,26),(9,12),(10,24),(16,27)] c195
theorem c275 : Exact 68719476735 2015 13 := embedCut 61218459705 [] c554
theorem c302 : Exact 68719476735 2941 13 := poolCut c301
theorem c304 : BankLB1 48330365760 2638 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 48330365760) (a := 2638) (k := 7) (r := 0) 64)
theorem c305 : BankLB1 49404185518 2699 7 := subRefute1From_of_rootFree1 (plainLeaf (m := 49404185518) (a := 2699) (k := 7) (r := 0) 63)
theorem c306 : BankLB1 49404370990 2701 7 := reshape [(7,13),(8,14),(9,15),(11,17)] c305
theorem c308 : Exact 50478382063 2767 11 := Projection.J308.solution (ball_cons (adaptPool c303) (ball_cons (adaptPool c304) (ball_cons (adaptPool c305) (ball_cons (adaptPool c306) (ball_cons (adaptPool c307) ball_nil)))))
theorem c309 : BankLB1 50478382063 2767 11 := tabulate 154 [2767] (ball_cons c308 ball_nil)
theorem c310 : Exact 68719476735 3807 13 := poolCut c309
theorem c313 : Exact 68719476735 3999 13 := poolCut c312
theorem c336 : BankLB1 7456540 1807 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 7456540) (a := 1807) (k := 6) (r := 0) 35)
theorem c337 : Exact 221564941 861 6 := plainLeaf 35
theorem c338 : Exact 221564941 860 6 := plainLeaf 35
theorem c339 : Exact 221564941 857 6 := plainLeaf 35
theorem c340 : Exact 221564941 853 6 := plainLeaf 35
theorem c341 : Exact 221564941 845 6 := plainLeaf 35
theorem c342 : Exact 221564941 797 6 := plainLeaf 35
theorem c343 : Exact 221564941 796 6 := plainLeaf 35
theorem c344 : Exact 221564941 793 6 := plainLeaf 35
theorem c345 : Exact 221564941 789 6 := plainLeaf 35
theorem c346 : Exact 221564941 781 6 := plainLeaf 35
theorem c347 : Exact 221564941 605 6 := plainLeaf 35
theorem c348 : Exact 221564941 604 6 := plainLeaf 35
theorem c349 : Exact 221564941 601 6 := plainLeaf 35
theorem c350 : Exact 221564941 597 6 := plainLeaf 35
theorem c351 : Exact 221564941 589 6 := plainLeaf 35
theorem c352 : Exact 221564941 349 6 := plainLeaf 35
theorem c353 : Exact 221564941 348 6 := plainLeaf 35
theorem c354 : Exact 221564941 345 6 := plainLeaf 35
theorem c355 : Exact 221564941 341 6 := plainLeaf 35
theorem c356 : Exact 221564941 333 6 := plainLeaf 35
theorem c357 : BankLB1 221564941 861 6 := tabulate 35 [861,860,857,853,845,797,796,793,789,781,605,604,601,597,589,349,348,345,341,333] (ball_cons c337 (ball_cons c338 (ball_cons c339 (ball_cons c340 (ball_cons c341 (ball_cons c342 (ball_cons c343 (ball_cons c344 (ball_cons c345 (ball_cons c346 (ball_cons c347 (ball_cons c348 (ball_cons c349 (ball_cons c350 (ball_cons c351 (ball_cons c352 (ball_cons c353 (ball_cons c354 (ball_cons c355 (ball_cons c356 ball_nil))))))))))))))))))))
theorem c358 : BankLB1 221565760 862 6 := reshape [(0,6),(2,9),(3,8),(12,18),(14,21),(15,20),(26,27)] c357
theorem c359 : BankLB1 426086425 1629 6 := reshape [(0,24),(2,28),(3,27),(4,26),(14,16),(20,22)] c357
theorem c360 : BankLB1 477103900 1819 6 := subRefute1From_of_rootFree1 (plainLeaf (m := 477103900) (a := 1819) (k := 6) (r := 0) 35)
theorem c361 : BankLB1 477216796 1821 6 := reshape [(8,14),(9,15),(10,16)] c360
theorem c362 : BankLB1 477218560 1822 6 := reshape [(2,28),(3,27),(4,26),(8,10),(14,16),(20,22)] c336
theorem c363 : Exact 494262109 1887 10 := Projection.J363.solution (ball_cons (adaptPool c334) (ball_cons (adaptPool c335) (ball_cons (adaptPool c336) (ball_cons (adaptPool c357) (ball_cons (adaptPool c358) (ball_cons (adaptPool c359) (ball_cons (adaptPool c360) (ball_cons (adaptPool c361) (ball_cons (adaptPool c362) ball_nil)))))))))
theorem c364 : BankLB1 477103900 1817 8 := reshape [(1,4),(8,14),(9,15),(10,13),(19,22),(25,28)] c133
theorem c365 : Exact 494262109 1885 10 := poolCut c364
theorem c366 : BankLB1 477216796 1817 8 := reshape [(1,4),(13,16),(19,22),(25,28)] c133
theorem c367 : Exact 494262109 1883 10 := poolCut c366
theorem c368 : BankLB1 494260253 1877 9 := reshape [(1,4),(13,16),(19,22),(25,28)] c259
theorem c369 : Exact 494262109 1879 10 := poolCut c368
theorem c370 : BankLB1 486659933 1863 9 := reshape [(0,24),(2,28),(3,27),(4,26),(8,10),(14,16)] c195
theorem c371 : Exact 494262109 1871 10 := poolCut c370
theorem c395 : BankLB1 477103900 1307 8 := reshape [(0,4),(1,10),(2,12),(3,24),(5,22),(8,13),(9,25),(2,28),(14,27),(17,20),(21,29),(26,14)] c162
theorem c396 : Exact 494262109 1375 10 := poolCut c395
theorem c397 : BankLB1 425985600 1112 7 := reshape [(6,10),(9,28),(6,16),(12,18),(15,22),(6,21),(12,9),(6,27),(24,6)] c71
theorem c398 : Exact 494262109 1373 10 := poolCut c397
theorem c399 : BankLB1 477216768 1304 7 := reshape [(6,26),(9,20),(10,14),(12,22),(15,28),(21,27),(12,15),(24,21)] c71
theorem c400 : Exact 494262109 1371 10 := poolCut c399
theorem c401 : Exact 494262109 1367 10 := poolCut c247
theorem c402 : BankLB1 469763868 1283 7 := reshape [(0,27),(2,28),(3,4),(3,16),(8,26),(9,2),(10,14),(12,9),(24,8)] c29
theorem c403 : Exact 494262109 1359 10 := poolCut c402
theorem c404 : BankLB1 486659933 855 9 := reshape [(0,10),(2,28),(3,16),(8,24),(9,12),(14,27)] c195
theorem c405 : Exact 494262109 863 10 := poolCut c404
theorem c407 : Exact 494262109 861 10 := poolCut c406
theorem c411 : Exact 494262109 855 10 := poolCut c410
theorem c412 : Exact 494262109 847 10 := poolCut c71
theorem c413 : BankLB1 494262109 1887 10 := tabulate 96 [1887,1886,1885,1883,1879,1871,1823,1822,1821,1819,1815,1807,1631,1630,1629,1627,1623,1615,1375,1374,1373,1371,1367,1359,863,862,861,859,855,847] (ball_cons c363 (ball_cons c196 (ball_cons c365 (ball_cons c367 (ball_cons c369 (ball_cons c371 (ball_cons c40 (ball_cons c41 (ball_cons c44 (ball_cons c47 (ball_cons c49 (ball_cons c50 (ball_cons c386 (ball_cons c197 (ball_cons c388 (ball_cons c390 (ball_cons c392 (ball_cons c394 (ball_cons c396 (ball_cons c198 (ball_cons c398 (ball_cons c400 (ball_cons c401 (ball_cons c403 (ball_cons c405 (ball_cons c199 (ball_cons c407 (ball_cons c409 (ball_cons c411 (ball_cons c412 ball_nil))))))))))))))))))))))))))))))
theorem c477 : Exact 68719476735 4095 13 := embedCut 494262109 [] c413
theorem c557 : Exact 66537906045 3935 12 := poolCut c556
theorem c558 : BankLB1 62174764665 3615 11 := tabulate 140 [3615] (ball_cons c538 ball_nil)
theorem c559 : Exact 66537906045 3871 12 := poolCut c558
theorem c562 : Exact 66537906045 3679 12 := embedCut 65514495869 [(1,4),(7,10),(13,16),(19,22),(31,34)] c309
theorem c563 : BankLB1 62174764665 3167 11 := tabulate 140 [3167] (ball_cons c547 ball_nil)
theorem c564 : Exact 66537906045 3423 12 := poolCut c563
theorem c566 : Exact 66537906045 2911 12 := embedCut 62174764608 [] c184
theorem c567 : BankLB1 62174764665 1631 11 := tabulate 140 [1631] (ball_cons c555 ball_nil)
theorem c568 : Exact 66537906045 1887 12 := poolCut c567
theorem c569 : BankLB1 66537906045 3935 12 := tabulate 216 [3935,3871,3679,3423,2911,1887] (ball_cons c557 (ball_cons c559 (ball_cons c562 (ball_cons c564 (ball_cons c566 (ball_cons c568 ball_nil))))))
theorem c570 : Exact 68719476735 4063 13 := poolCut c569
theorem c671 : Exact 68719476735 2943 13 := poolCut c670
theorem c672 : BankLB1 27269632000 604 6 := reshape [(0,30),(3,34),(4,33),(6,24),(9,28),(10,27),(12,18),(15,22),(16,21)] c240
theorem c673 : BankLB1 61083975680 2588 6 := reshape [(0,35),(3,34),(4,33),(6,29),(9,28),(10,27),(12,23),(15,22),(16,21),(17,18)] c240
theorem c674 : Exact 62174761017 2653 10 := Projection.J674.solution (ball_cons (adaptPool c672) (ball_cons (adaptPool c673) ball_nil))
theorem c675 : BankLB1 62174761017 2653 10 := tabulate 96 [2653] (ball_cons c674 ball_nil)
theorem c676 : BankLB1 29451204288 606 8 := subRefute1From_of_rootFree1 (plainLeaf (m := 29451204288) (a := 606) (k := 8) (r := 0) 96)
theorem c677 : BankLB1 46182349547 2639 8 := subRefute1From_of_rootFree1 (plainLeaf (m := 46182349547) (a := 2639) (k := 8) (r := 0) 99)
theorem c678 : BankLB1 62159822457 2647 8 := subRefute1From_of_rootFree1 (plainLeaf (m := 62159822457) (a := 2647) (k := 8) (r := 0) 91)
theorem c679 : BankLB1 63265546298 2589 8 := subRefute1From_of_rootFree1 (plainLeaf (m := 63265546298) (a := 2589) (k := 8) (r := 0) 96)
theorem c680 : BankLB1 63265549952 2590 8 := subRefute1From_of_rootFree1 (plainLeaf (m := 63265549952) (a := 2590) (k := 8) (r := 0) 99)
theorem c681 : Exact 64356335355 2655 12 := Projection.Fast681B.solution (ball_cons (adaptPool c550) (ball_cons (adaptPool c675) (ball_cons (adaptPool c184) (ball_cons (adaptPool c676) (ball_cons (adaptPool c677) (ball_cons (adaptPool c678) (ball_cons (adaptPool c679) (ball_cons (adaptPool c680) ball_nil))))))))
theorem c682 : BankLB1 64356335355 2655 12 := tabulate 216 [2655] (ball_cons c681 ball_nil)
theorem c683 : Exact 68719476735 2911 13 := poolCut c682
theorem completeLower : SubRefute 68719476735 13 1 := subRefute_of_from_all (tabulate (a := 4095) 308 [2047,4031,3067,3069,3963,3965,3055,3579,3838,3951,3837,3070,3966,3567,3582,4015,3063,3959,2043,2045,2046,4029,4030,4023,4027,2031,3823,3575,3835,3581,3831,4091,4093,3071,3967,2927,4079,2039,2935,3039,3935,4094,2942,3551,2939,3583,4087,3839,2015,2941,3807,3999,4095,4063,2943,2911] (ball_cons c27 (ball_cons c62 (ball_cons c64 (ball_cons c66 (ball_cons c68 (ball_cons c70 (ball_cons c72 (ball_cons c74 (ball_cons c76 (ball_cons c78 (ball_cons c82 (ball_cons c84 (ball_cons c86 (ball_cons c90 (ball_cons c92 (ball_cons c94 (ball_cons c96 (ball_cons c98 (ball_cons c99 (ball_cons c100 (ball_cons c101 (ball_cons c102 (ball_cons c104 (ball_cons c105 (ball_cons c106 (ball_cons c107 (ball_cons c111 (ball_cons c115 (ball_cons c117 (ball_cons c121 (ball_cons c125 (ball_cons c134 (ball_cons c136 (ball_cons c138 (ball_cons c140 (ball_cons c154 (ball_cons c163 (ball_cons c170 (ball_cons c182 (ball_cons c185 (ball_cons c187 (ball_cons c207 (ball_cons c220 (ball_cons c223 (ball_cons c233 (ball_cons c250 (ball_cons c260 (ball_cons c269 (ball_cons c275 (ball_cons c302 (ball_cons c310 (ball_cons c313 (ball_cons c477 (ball_cons c570 (ball_cons c671 (ball_cons c683 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FiniteGraph
end PEqualNP.Outside.V_meta_124609__k14.Search

theorem PEqualNP.Outside.V_meta_124609__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C →
  14 ≤ C.size)) :=
  PEqualNP.Outside.V_meta_124609__k14.Search.solvedOf PEqualNP.Outside.V_meta_124609__k14.Search.FiniteGraph.completeLower
