import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124869__k14.Foudress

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

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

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
              Bool.rec (motive := fun _ => Bool)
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

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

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

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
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
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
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
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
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
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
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
    exact ⟨Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < (64 : ℕ))), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 8539834856

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (pool : List ℕ) (M : ℕ) : Finset ℕ := (pool.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (pool : List ℕ) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM pool M)

lemma subRefute_cap_k (pool : List ℕ) {M k nu : ℕ} (h : SubRefute pool M k k) : SubRefute pool M k nu :=
  fun hb => h (build_cap_k hb)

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

def mkInpw (pool : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (pool.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (pool : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  pool.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (pool.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat_by_cases (pool : List ℕ) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode pool M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute pool p.1 (p.2 - 1) nu)
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K),
      (!noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true) ∨
      ∀ zs : List ℕ, livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset → zs.length ≤ K → False) :
    SubRefute pool M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM pool p.1) := by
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
  have hinv_l : LaneInv (avM pool) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM pool (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
  rcases hRoots l hl_root with h2 | hCut
  · have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    rw [h1] at h2; exact Bool.noConfusion h2
  · exact hCut zs hpor' hzs_le

theorem prove_submat (pool : List ℕ) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode pool M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute pool p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true ∨
      ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List ℕ,
        liveTrace (bopM M) (uopM M) target nu zs (l.map W.tt).toFinset → zs.length ≤ K → False) :
    SubRefute pool M K nu := by
  apply prove_submat_by_cases pool hchk hL
  intro l hl
  rcases hRoots with hall | hcuts
  · left
    exact List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  · exact Or.inr (fun zs hc hk => hcuts l hl zs (livePor_to_trace hc) hk)

theorem excludeRoot (pool : List ℕ) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode pool M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute pool p.1 (p.2 - 1) nu)
    (l : List W) (hl : List.Sublist l inpw)
    (hdec : !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true)
    (zs : List ℕ) (hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset)
    (hzs_le : zs.length ≤ K) : False := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM pool p.1) := by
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
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt hl
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (hl.subset hw))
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
  have hinv_l : LaneInv (avM pool) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM pool (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := hl.subset hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hy := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at hy
  rw [hy] at hdec
  exact Bool.noConfusion hdec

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

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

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
lemma hGOAL_eq : enc (allCells.map (fun p => (8539834856 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def poolFrom (code : ℕ) : List ℕ :=
  (INP_ALL.zipIdx.filter (fun p => code.testBit p.2)).map Prod.fst

def blockedPool (xs : List ℕ) : Prop :=
  ∀ zs : List ℕ, liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 zs xs.toFinset →
    zs.length ≤ 13 → False

theorem blockByRestriction (xs : List ℕ) (m k : ℕ)
    (hsub : m &&& CELL_FULL = m) (h0 : TARGET_FULL &&& m ≠ 0) (h1 : TARGET_FULL &&& m ≠ m)
    (hbudget : 13 ≤ k + (xs.toFinset.filter (fun w => isFlatOn m w = true)).card)
    (h : SubRefute xs m k 1) : blockedPool xs := by
  intro zs htr hlen
  have hav : ∀ w ∈ xs.toFinset, inAvailM m (avM xs m) (w &&& m) := by
    intro w hw
    by_cases z : w &&& m = 0
    · exact Or.inl z
    by_cases o : w &&& m = m
    · exact Or.inr (Or.inl o)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩), z, o⟩))
  obtain ⟨j, u, hj, hu, hb⟩ := liveTrace_proj_submat hsub h0 h1 zs xs.toFinset (avM xs m) htr hav
  exact h (build_mono_u (build_mono hb (by omega)) hu)

def exchangePositions : List ℕ := [2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11, 14, 13, 12, 15, 16, 17, 20, 19, 18, 21, 22, 23, 26, 25, 24, 27, 28, 29, 32, 31, 30, 33, 34, 35]

def exchangeIndex (i : ℕ) : ℕ := exchangePositions.getD i i

def exchangeColumns (x : ℕ) : ℕ :=
  enc (exchangePositions.map fun j => x.testBit j) ||| ((x >>> 36) <<< 36)

theorem exchange_testBit (x i : ℕ) : (exchangeColumns x).testBit i = x.testBit (exchangeIndex i) := by
  have hl : exchangePositions.length = 36 := by decide
  simp only [exchangeColumns, Nat.testBit_lor, testBit_enc, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, exchangeIndex]
  by_cases h : i < 36
  · have hh : i < exchangePositions.length := hl ▸ h
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hh, Nat.not_le.mpr h]
  · have hh : exchangePositions.length ≤ i := by omega
    have hi : 36 ≤ i := by omega
    have hsum : 36 + (i - 36) = i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hh, hi, hsum]

theorem exchangeIndex_twice (i : ℕ) : exchangeIndex (exchangeIndex i) = i := by
  by_cases hi : i < 36
  · have checked : ∀ j : Fin 36, exchangeIndex (exchangeIndex j.val) = j.val := by decide +kernel
    exact checked ⟨i, hi⟩
  · have h : exchangePositions.length ≤ i := by change 36 ≤ i; omega
    simp [exchangeIndex, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem exchange_injective : Function.Injective exchangeColumns := by
  intro a b he
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun z : ℕ => z.testBit (exchangeIndex i)) he
  simpa only [exchange_testBit, exchangeIndex_twice] using ht

theorem exchange_and (a b : ℕ) : exchangeColumns (a &&& b) = exchangeColumns a &&& exchangeColumns b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [exchange_testBit, Nat.testBit_land]

theorem exchange_or (a b : ℕ) : exchangeColumns (a ||| b) = exchangeColumns a ||| exchangeColumns b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [exchange_testBit, Nat.testBit_lor]

theorem exchange_xor (a b : ℕ) : exchangeColumns (a ^^^ b) = exchangeColumns a ^^^ exchangeColumns b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [exchange_testBit, Nat.testBit_xor]

theorem exchange_zero : exchangeColumns 0 = 0 := by decide +kernel

theorem exchange_bop {m a b z : ℕ} (hz : z ∈ bopM m a b) :
    exchangeColumns z ∈ bopM (exchangeColumns m) (exchangeColumns a) (exchangeColumns b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  obtain ⟨hz, h0, hm⟩ := hz
  refine ⟨?_, ?_, fun h => hm (exchange_injective h)⟩
  · rcases hz with rfl | rfl
    · exact Or.inl (exchange_and a b)
    · exact Or.inr (exchange_or a b)
  · intro he; exact h0 (exchange_injective (he.trans exchange_zero.symm))

theorem exchange_uop {m a z : ℕ} (hz : z ∈ uopM m a) :
    exchangeColumns z ∈ uopM (exchangeColumns m) (exchangeColumns a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  obtain ⟨rfl, h0, hm⟩ := hz
  exact ⟨exchange_xor m a, fun h => h0 (exchange_injective (h.trans exchange_zero.symm)), fun h => hm (exchange_injective h)⟩

theorem exchange_build {m goal k nu : ℕ} {av : Finset ℕ}
    (h : build (bopM m) (uopM m) goal k nu av) :
    build (bopM (exchangeColumns m)) (uopM (exchangeColumns m)) (exchangeColumns goal) k nu (av.image exchangeColumns) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨u, hu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨exchangeColumns a, Finset.mem_image_of_mem _ ha, exchangeColumns b,
        Finset.mem_image_of_mem _ hb, fun he => hab (exchange_injective he), exchangeColumns z, exchange_bop hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨u, hu, exchangeColumns a, Finset.mem_image_of_mem _ ha, exchangeColumns z, exchange_uop hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

theorem mirror_reduced (h : SubRefute INP_ALL 64356335355 12 1) : SubRefute INP_ALL 67628691390 12 1 := by
  intro hb
  have he := exchange_build hb
  have hm : exchangeColumns 67628691390 = 64356335355 := by decide +kernel
  have ht : exchangeColumns (TARGET_FULL &&& 67628691390) = (TARGET_FULL &&& 64356335355) := by decide +kernel
  have hsubset : (avM INP_ALL 67628691390).image exchangeColumns ⊆ avM INP_ALL 64356335355 := by decide +kernel
  rw [hm, ht] at he
  exact h (build_subset he hsubset)

theorem lower_on_pool {m k c : ℕ} (h : SubRefute INP_ALL m k 1) : SubRefute (poolFrom c) m k 1 := by
  intro hb; apply h; apply build_subset hb
  unfold avM poolFrom
  intro x hx
  obtain ⟨hx, h0, hm⟩ := Finset.mem_filter.mp hx
  obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  have hz' := (List.mem_filter.mp hz).1
  have hin : z.1 ∈ INP_ALL := by
    have hh : z.1 ∈ INP_ALL.zipIdx.map Prod.fst := List.mem_map.mpr ⟨z, hz', rfl⟩
    have eq : INP_ALL.zipIdx.map Prod.fst = INP_ALL := by decide +kernel
    rw [eq] at hh
    exact hh
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨z.1,hin,he⟩), h0, hm⟩

def moveBits (p : List ℕ) (x : ℕ) : ℕ :=
  enc (p.map fun j => x.testBit j) ||| ((x >>> 36) <<< 36)

def moveIndex (p : List ℕ) (i : ℕ) : ℕ := p.getD i i

def coversBitIndices (p : List ℕ) : Prop :=
  p.length = 36 ∧ ∀ i : Fin 36, ∃ j : Fin 36, moveIndex p j.val = i.val

instance (p : List ℕ) : Decidable (coversBitIndices p) := by
  unfold coversBitIndices
  infer_instance

theorem moved_bit (p : List ℕ) (hl : p.length = 36) (x i : ℕ) :
    (moveBits p x).testBit i = x.testBit (moveIndex p i) := by
  simp only [moveBits, Nat.testBit_lor, testBit_enc, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, moveIndex]
  by_cases h : i < 36
  · have hh : i < p.length := hl ▸ h
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hh, Nat.not_le.mpr h]
  · have hh : p.length ≤ i := by omega
    have hi : 36 ≤ i := by omega
    have hz : 36 + (i - 36) = i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hh, hi, hz]

theorem moved_injective {p : List ℕ} (hc : coversBitIndices p) : Function.Injective (moveBits p) := by
  intro a b he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 36
  · obtain ⟨j, hj⟩ := hc.2 ⟨i, hi⟩
    have e := congrArg (fun v : ℕ => v.testBit j.val) he
    simpa only [moved_bit p hc.1, hj] using e
  · have hh : p.length ≤ i := by have hl := hc.1; omega
    have e := congrArg (fun v : ℕ => v.testBit i) he
    simpa only [moved_bit p hc.1, moveIndex, List.getD_eq_getElem?_getD, List.getElem?_eq_none hh, Option.getD_none] using e

theorem moved_and {p : List ℕ} (hc : coversBitIndices p) (a b : ℕ) :
    moveBits p (a &&& b) = moveBits p a &&& moveBits p b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [moved_bit p hc.1, Nat.testBit_land]

theorem moved_or {p : List ℕ} (hc : coversBitIndices p) (a b : ℕ) :
    moveBits p (a ||| b) = moveBits p a ||| moveBits p b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [moved_bit p hc.1, Nat.testBit_lor]

theorem moved_xor {p : List ℕ} (hc : coversBitIndices p) (a b : ℕ) :
    moveBits p (a ^^^ b) = moveBits p a ^^^ moveBits p b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [moved_bit p hc.1, Nat.testBit_xor]

theorem moved_zero {p : List ℕ} (hc : coversBitIndices p) : moveBits p 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [moved_bit p hc.1, Nat.zero_testBit]

theorem moved_bop {p : List ℕ} (hc : coversBitIndices p) {m a b z : ℕ} (hz : z ∈ bopM m a b) :
    moveBits p z ∈ bopM (moveBits p m) (moveBits p a) (moveBits p b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  obtain ⟨hz, h0, hm⟩ := hz
  refine ⟨?_, ?_, fun h => hm (moved_injective hc h)⟩
  · rcases hz with rfl | rfl
    · exact Or.inl (moved_and hc a b)
    · exact Or.inr (moved_or hc a b)
  · intro h
    exact h0 (moved_injective hc (h.trans (moved_zero hc).symm))

theorem moved_uop {p : List ℕ} (hc : coversBitIndices p) {m a z : ℕ} (hz : z ∈ uopM m a) :
    moveBits p z ∈ uopM (moveBits p m) (moveBits p a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  obtain ⟨rfl, h0, hm⟩ := hz
  exact ⟨moved_xor hc m a, fun h => h0 (moved_injective hc (h.trans (moved_zero hc).symm)), fun h => hm (moved_injective hc h)⟩

theorem moved_build {p : List ℕ} (hc : coversBitIndices p) {m goal k nu : ℕ} {av : Finset ℕ}
    (h : build (bopM m) (uopM m) goal k nu av) :
    build (bopM (moveBits p m)) (uopM (moveBits p m)) (moveBits p goal) k nu (av.image (moveBits p)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨u, hu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨moveBits p a, Finset.mem_image_of_mem _ ha, moveBits p b,
        Finset.mem_image_of_mem _ hb, fun he => hab (moved_injective hc he), moveBits p z, moved_bop hc hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨u, hu, moveBits p a, Finset.mem_image_of_mem _ ha, moveBits p z, moved_uop hc hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

theorem permutedLower (p : List ℕ) {destPool srcPool : List ℕ} {dest src k nu : ℕ}
    (hc : coversBitIndices p) (hm : moveBits p dest = src)
    (ht : moveBits p (TARGET_FULL &&& dest) = (TARGET_FULL &&& src))
    (ha : (avM destPool dest).image (moveBits p) ⊆ avM srcPool src)
    (known : SubRefute srcPool src k nu) : SubRefute destPool dest k nu := by
  intro hb
  have h := moved_build hc hb
  rw [hm, ht] at h
  exact known (build_subset h ha)

structure SearchProblem where
  cells : ℕ
  positive : ℕ
  missing : ℕ
  pairMask : ℕ
  guard : ℕ
  initial : ℕ
  budget : ℕ
  bounds : List (ℕ × ℕ)

def SearchProblem.inputs (d : SearchProblem) (pool : List ℕ) : List W :=
  mkInpw pool d.cells d.positive d.bounds

def SearchProblem.valid (d : SearchProblem) (pool : List ℕ) : Bool :=
  checkNode pool d.cells d.positive d.missing d.pairMask d.guard d.initial d.budget d.bounds (d.inputs pool)

def SearchProblem.eligible (d : SearchProblem) (pool : List ℕ) : List (List W) :=
  (d.inputs pool).sublists.filter (okRoot d.pairMask d.guard d.initial d.budget)

def SearchProblem.starts (d : SearchProblem) (pool : List ℕ) : List St :=
  (d.eligible pool).map (fun l => ⟨0, d.initial - sumC l, l⟩)

def SearchProblem.rejects (d : SearchProblem) (k nu : ℕ) (s : St) : Bool :=
  !noptF d.cells d.positive d.missing d.pairMask d.guard k nu s.ls s.pz s.ws

theorem checkSearchProblem (d : SearchProblem) (pool : List ℕ)
    (hv : d.valid pool = true) (hHints : ∀ b ∈ d.bounds, SubRefute pool b.1 (b.2 - 1) 1)
    (hRoots : (d.starts pool).all (d.rejects d.budget 1) = true) : SubRefute pool d.cells d.budget 1 :=
  prove_submat pool hv hHints (Or.inl hRoots)

def SearchProblem.binKids (d : SearchProblem) (k nu : ℕ) (states : List St) : List St :=
  states.flatMap (if Nat.beq nu 0 then kidsL0 d.cells d.pairMask d.guard k else kidsLB d.cells d.pairMask d.guard k)

def SearchProblem.notKids (d : SearchProblem) (k : ℕ) (states : List St) : List St :=
  states.flatMap (kidsLU d.cells d.pairMask d.guard k)

theorem checkNextSearch (d : SearchProblem) (k nu : ℕ) (states : List St)
    (hn : states.all (fun s => !isGoalW d.positive s.ws) = true)
    (hb : (d.binKids (k+2) nu states).all (d.rejects (k+2) nu) = true)
    (hu : (if Nat.beq nu 0 then true else (d.notKids (k+2) states).all (d.rejects (k+2) (nu-1))) = true) :
    states.all (d.rejects (k+3) nu) = true :=
  expand_refute d.cells d.positive d.missing d.pairMask d.guard k nu states hn hb hu

def blockedOn (m k : ℕ) (xs : List ℕ) : Prop :=
  ∀ zs : List ℕ, liveTrace (bopM m) (uopM m) (TARGET_FULL &&& m) 1 zs xs.toFinset → zs.length ≤ k → False

theorem blockOnRestriction (src m k h : ℕ) (pool : List ℕ)
    (hsub : src &&& m = m) (h0 : (TARGET_FULL &&& src) &&& m ≠ 0) (h1 : (TARGET_FULL &&& src) &&& m ≠ m)
    (hbudget : k ≤ h + ((pool.map (· &&& src)).toFinset.filter (fun w => isFlatOn m w = true)).card)
    (proof : SubRefute pool m h 1) : blockedOn src k (pool.map (· &&& src)) := by
  intro zs htr hlen
  have ht : (TARGET_FULL &&& src) &&& m = TARGET_FULL &&& m := by rw [Nat.and_assoc, hsub]
  have hav : ∀ w ∈ (pool.map (· &&& src)).toFinset, inAvailM m (avM pool m) (w &&& m) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    rw [Nat.and_assoc, hsub]
    by_cases hzero : a &&& m = 0
    · exact Or.inl hzero
    by_cases hone : a &&& m = m
    · exact Or.inr (Or.inl hone)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), hzero, hone⟩))
  have hsub' : m &&& src = m := Nat.and_comm _ _ |>.trans hsub
  obtain ⟨j,u,hj,hu,hb⟩ := liveTrace_proj_submat hsub' h0 h1 zs (pool.map (· &&& src)).toFinset (avM pool m) htr hav
  rw [ht] at hb
  exact proof (build_mono_u (build_mono hb (by omega)) hu)

def canonicalBlocked (m k : ℕ) (xs : List ℕ) : Prop :=
  ∀ zs : List ℕ, livePor (bopM m) (uopM m) (TARGET_FULL &&& m) 1 0 zs xs.toFinset → zs.length ≤ k → False

theorem exactSite (d : SearchProblem) (pool : List ℕ) (xs : List ℕ)
    (hv : d.valid pool = true) (hHints : ∀ b ∈ d.bounds, SubRefute pool b.1 (b.2 - 1) 1)
    (hdec : d.rejects d.budget 1 ⟨0, d.initial - sumC (d.inputs pool), d.inputs pool⟩ = true)
    (he : (d.inputs pool).map W.tt = xs) (ht : d.positive = TARGET_FULL &&& d.cells) :
    canonicalBlocked d.cells d.budget xs := by
  intro zs hpor hk
  apply excludeRoot pool hv hHints (d.inputs pool) (List.Sublist.refl _) hdec zs _ hk
  rw [he, ht]
  exact hpor

theorem canonicalOnRestriction (src m k h : ℕ) (pool : List ℕ)
    (hsub : src &&& m = m) (h0 : (TARGET_FULL &&& src) &&& m ≠ 0) (h1 : (TARGET_FULL &&& src) &&& m ≠ m)
    (hbudget : k ≤ h + ((pool.map (· &&& src)).toFinset.filter (fun w => isFlatOn m w = true)).card)
    (proof : SubRefute pool m h 1) : canonicalBlocked src k (pool.map (· &&& src)) :=
  fun zs hp hk => blockOnRestriction src m k h pool hsub h0 h1 hbudget proof zs (livePor_to_trace hp) hk

theorem lowerOnAvailable {pool larger : List ℕ} {m k h : ℕ} (hav : avM pool m ⊆ avM larger m)
    (hk : k ≤ h) (proof : SubRefute larger m h 1) : SubRefute pool m k 1 :=
  fun hb => proof (build_mono (build_subset hb hav) hk)

def cutPair (w : W) : ℕ × ℕ := (w.tt, w.s1)

def joinedCuts (s : List (ℕ × ℕ)) : ℕ :=
  s.foldr (fun p x => p.2 ||| x) 0

theorem joinedCuts_words (l : List W) : joinedCuts (l.map cutPair) = ncuts true l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (w.s1 ||| joinedCuts (l.map cutPair)) = w.s1 ||| ncuts true l
    rw [ih]

def gatePool (m c : ℕ) : List ℕ := (poolFrom c).map (· &&& m)

def tableCovered (pairMask : ℕ) (pools : List (List ℕ)) (s : List (ℕ × ℕ)) : Bool :=
  !Nat.beq (joinedCuts s) pairMask || pools.contains (s.map Prod.fst)

theorem aggregateChecked (d : SearchProblem) (pool : List ℕ) (codes : List ℕ) (cuts : List (ℕ × ℕ))
    (hv : d.valid pool = true) (hints : ∀ b ∈ d.bounds, SubRefute pool b.1 (b.2-1) 1)
    (hsize : (d.inputs pool).length < d.budget + 1) (hp : (d.inputs pool).map cutPair = cuts)
    (ht : d.positive = TARGET_FULL &&& d.cells)
    (coverage : cuts.sublists.all (tableCovered d.pairMask (codes.map (gatePool d.cells))) = true)
    (refuted : ∀ c ∈ codes, canonicalBlocked d.cells d.budget (gatePool d.cells c)) :
    SubRefute pool d.cells d.budget 1 := by
  apply prove_submat_by_cases pool hv hints
  intro l hl
  right
  obtain ⟨hb, hok⟩ := List.mem_filter.mp hl
  have hsub := List.mem_sublists.mp hb
  have hls : Nat.beq l.length (d.budget+1) = false := by
    obtain h := hsub.length_le
    cases h : Nat.beq l.length (d.budget+1)
    · rfl
    · have he := Nat.beq_eq.mp h; omega
  unfold okRoot at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  have hseps := hok.1.2
  rw [hls] at hseps
  have hss : (l.map cutPair) ∈ cuts.sublists := by
    rw [← hp]
    exact List.mem_sublists.mpr (hsub.map cutPair)
  have hloc := List.all_eq_true.mp coverage _ hss
  unfold tableCovered at hloc
  rw [joinedCuts_words] at hloc
  change ncuts true l = d.pairMask at hseps
  rw [hseps] at hloc
  have hmem : (l.map W.tt) ∈ codes.map (gatePool d.cells) := by
    have he : Prod.fst ∘ cutPair = W.tt := rfl
    simpa only [Nat.beq_refl, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.map_map, he] using hloc
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hmem
  rw [← he, ht]
  exact refuted c hc

def commonCodes : List ℕ := [3735, 3751, 3763, 3765, 3766, 3767]
def commonSite : SearchProblem := ⟨64340868859, 4177758440, 60163110419, ((2 : ℕ) ^ 154 - 1), 0, 0, 12, []⟩
def commonCuts : List (ℕ × ℕ) := [(59, (((780907384382 : ℕ) * 10000000000000000 + 3522553909527531) * 10000000000000000 + 9171204339714040)), (3776, (((2677396746453 : ℕ) * 10000000000000000 + 7791613404094398) * 10000000000000000 + 6628088716902424)), (241664, (((10709586985815 : ℕ) * 10000000000000000 + 1166481662039190) * 10000000000000000 + 3364051537952864)), (989855744, (((14279496950626 : ℕ) * 10000000000000000 + 8310809266781597) * 10000000000000000 + 7180061541597312)), (63350767616, (((28447381311501 : ℕ) * 10000000000000000 + 1413504469968083) * 10000000000000000 + 1600448698320640)), (2181046402, (((206626971788979 : ℕ) * 10000000000000000 + 5671798737593743) * 10000000000000000 + 6003497211728066)), (8724185608, (((29451364211001 : ℕ) * 10000000000000000 + 1985810532377842) * 10000000000000000 + 4064838545721079)), (17448371216, (((59348961225818 : ℕ) * 10000000000000000 + 8409395624734656) * 10000000000000000 + 6078828364472852)), (34896742432, (((114235594488776 : ℕ) * 10000000000000000 + 6843014909741372) * 10000000000000000 + 6532635692366848))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem commonCover : commonCuts.sublists.all (tableCovered commonSite.pairMask (commonCodes.map (gatePool 64340868859))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem commonApply
    (h : ∀ c ∈ commonCodes, canonicalBlocked 64340868859 12 (gatePool 64340868859 c)) :
    SubRefute (poolFrom 3775) 64340868859 12 1 :=
  aggregateChecked commonSite (poolFrom 3775) commonCodes commonCuts
    (by decide +kernel) ball_nil (by decide +kernel) (by decide +kernel) (by decide +kernel) commonCover h

def coreCodes : List ℕ := [3743, 3759, 3767, 3771, 3773, 3774, 3775]
def coreSite : SearchProblem := ⟨64356335355, 4177758440, 60178576915, ((2 : ℕ) ^ 224 - 1), 0, 0, 13, []⟩
def coreCuts : List (ℕ × ℕ) := [(59, ((((2879676915694735 : ℕ) * 10000000000000000 + 3103329382102561) * 10000000000000000 + 5952873212803780) * 10000000000000000 + 8560428002377720)), (3776, ((((9873177996667663 : ℕ) * 10000000000000000 + 9211415024351639) * 10000000000000000 + 7552708278988427) * 10000000000000000 + 7452391637843992)), (241664, (((((3 : ℕ) * 10000000000000000 + 9492711986670655) * 10000000000000000 + 6845660100799413) * 10000000000000000 + 3282038557851241) * 10000000000000000 + 8567984829694048)), (15466496, (((((163 : ℕ) * 10000000000000000 + 2365428782387101) * 10000000000000000 + 6287284026137772) * 10000000000000000 + 8714415486486062) * 10000000000000000 + 3965896377896832)), (989855744, (((((168 : ℕ) * 10000000000000000 + 5022383590400021) * 10000000000000000 + 5340585766011332) * 10000000000000000 + 6265152337747620) * 10000000000000000 + 7568788306006016)), (63350767616, (((((336 : ℕ) * 10000000000000000 + 9633378487362053) * 10000000000000000 + 2170449403005775) * 10000000000000000 + 9009213820577872) * 10000000000000000 + 7494536665292800)), (2181570690, (((((2514 : ℕ) * 10000000000000000 + 2103240108671146) * 10000000000000000 + 1862809937279058) * 10000000000000000 + 9878096973583957) * 10000000000000000 + 6939411412226370)), (8726282760, (((((358 : ℕ) * 10000000000000000 + 3963612790362004) * 10000000000000000 + 4472765362110299) * 10000000000000000 + 2635120178126403) * 10000000000000000 + 3089116648824311)), (17452565520, (((((716 : ℕ) * 10000000000000000 + 9572755246880121) * 10000000000000000 + 4776526931055368) * 10000000000000000 + 9673685602695202) * 10000000000000000 + 8923030586803220)), (34905131040, (((((1432 : ℕ) * 10000000000000000 + 2690213440143155) * 10000000000000000 + 5029678667965500) * 10000000000000000 + 8875058808520534) * 10000000000000000 + 6658909480257536))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreCover : coreCuts.sublists.all (tableCovered coreSite.pairMask (coreCodes.map (gatePool 64356335355))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreApply
    (h : ∀ c ∈ coreCodes, canonicalBlocked 64356335355 13 (gatePool 64356335355 c)) :
    SubRefute (poolFrom 3775) 64356335355 13 1 :=
  aggregateChecked coreSite (poolFrom 3775) coreCodes coreCuts
    (by decide +kernel) ball_nil (by decide +kernel) (by decide +kernel) (by decide +kernel) coreCover h

def redCodes : List ℕ := [1759, 1775, 1783, 1787, 1789, 1790, 1791, 2783, 2799, 2807, 2811, 2813, 2814, 2815, 3295, 3311, 3319, 3323, 3325, 3326, 3327, 3679, 3695, 3703, 3707, 3709, 3710, 3711, 3743, 3759, 3767, 3771, 3773, 3774, 3775, 3807, 3823, 3831, 3835, 3837, 3838, 3839]
def redSite : SearchProblem := ⟨64356335355, 4177758440, 60178576915, ((2 : ℕ) ^ 224 - 1), 0, 0, 12, []⟩
def redCuts : List (ℕ × ℕ) := [(59, ((((2879676915694735 : ℕ) * 10000000000000000 + 3103329382102561) * 10000000000000000 + 5952873212803780) * 10000000000000000 + 8560428002377720)), (3776, ((((9873177996667663 : ℕ) * 10000000000000000 + 9211415024351639) * 10000000000000000 + 7552708278988427) * 10000000000000000 + 7452391637843992)), (241664, (((((3 : ℕ) * 10000000000000000 + 9492711986670655) * 10000000000000000 + 6845660100799413) * 10000000000000000 + 3282038557851241) * 10000000000000000 + 8567984829694048)), (15466496, (((((163 : ℕ) * 10000000000000000 + 2365428782387101) * 10000000000000000 + 6287284026137772) * 10000000000000000 + 8714415486486062) * 10000000000000000 + 3965896377896832)), (989855744, (((((168 : ℕ) * 10000000000000000 + 5022383590400021) * 10000000000000000 + 5340585766011332) * 10000000000000000 + 6265152337747620) * 10000000000000000 + 7568788306006016)), (63350767616, (((((336 : ℕ) * 10000000000000000 + 9633378487362053) * 10000000000000000 + 2170449403005775) * 10000000000000000 + 9009213820577872) * 10000000000000000 + 7494536665292800)), (1090785345, (((((6 : ℕ) * 10000000000000000 + 6641917696448683) * 10000000000000000 + 7503317930055413) * 10000000000000000 + 2587085006482347) * 10000000000000000 + 1450816056983713)), (2181570690, (((((2514 : ℕ) * 10000000000000000 + 2103240108671146) * 10000000000000000 + 1862809937279058) * 10000000000000000 + 9878096973583957) * 10000000000000000 + 6939411412226370)), (8726282760, (((((358 : ℕ) * 10000000000000000 + 3963612790362004) * 10000000000000000 + 4472765362110299) * 10000000000000000 + 2635120178126403) * 10000000000000000 + 3089116648824311)), (17452565520, (((((716 : ℕ) * 10000000000000000 + 9572755246880121) * 10000000000000000 + 4776526931055368) * 10000000000000000 + 9673685602695202) * 10000000000000000 + 8923030586803220)), (34905131040, (((((1432 : ℕ) * 10000000000000000 + 2690213440143155) * 10000000000000000 + 5029678667965500) * 10000000000000000 + 8875058808520534) * 10000000000000000 + 6658909480257536))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem redCover : redCuts.sublists.all (tableCovered redSite.pairMask (redCodes.map (gatePool 64356335355))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem redApply
    (h : ∀ c ∈ redCodes, canonicalBlocked 64356335355 12 (gatePool 64356335355 c)) :
    SubRefute INP_ALL 64356335355 12 1 :=
  aggregateChecked redSite INP_ALL redCodes redCuts
    (by decide +kernel) ball_nil (by decide +kernel) (by decide +kernel) (by decide +kernel) redCover h

def wholeCodes : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3743, 3759, 3767, 3771, 3773, 3774, 3775, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
def wholeSite : SearchProblem := ⟨68719476735, 8539834856, 60179641879, ((2 : ℕ) ^ 323 - 1), 0, 0, 13, []⟩
def wholeCuts : List (ℕ × ℕ) := [(63, ((((((4888895668031 : ℕ) * 10000000000000000 + 2349893741901809) * 10000000000000000 + 5711420943728421) * 10000000000000000 + 419070707334818) * 10000000000000000 + 3902836875050054) * 10000000000000000 + 479063684808688)), (4032, ((((((15644466137699 : ℕ) * 10000000000000000 + 9519659974085790) * 10000000000000000 + 6276547019930947) * 10000000000000000 + 3341026263471626) * 10000000000000000 + 5027525508665880) * 10000000000000000 + 2677125952307248)), (258048, ((((((146015017285199 : ℕ) * 10000000000000000 + 5516826424800712) * 10000000000000000 + 5247772186025163) * 10000000000000000 + 1583789456763528) * 10000000000000000 + 7480487311998219) * 10000000000000000 + 7615226186105280)), (16515072, (((((((1 : ℕ) * 10000000000000000 + 513081244534367) * 10000000000000000 + 7211502585651301) * 10000000000000000 + 7839597393596608) * 10000000000000000 + 5169649052793466) * 10000000000000000 + 4660416107636224) * 10000000000000000 + 5587484184444416)), (1056964608, (((((((1 : ℕ) * 10000000000000000 + 679955550003168) * 10000000000000000 + 2462844011269237) * 10000000000000000 + 2771957403153817) * 10000000000000000 + 3364241994629980) * 10000000000000000 + 806522329958911) * 10000000000000000 + 6063814776815616)), (67645734912, (((((((2 : ℕ) * 10000000000000000 + 1359585173628466) * 10000000000000000 + 5578630399881639) * 10000000000000000 + 1587994944424397) * 10000000000000000 + 7984769090991381) * 10000000000000000 + 9087538659808171) * 10000000000000000 + 715248539271168)), (1090785345, ((((((188059520650552 : ℕ) * 10000000000000000 + 7219056662322151) * 10000000000000000 + 9781136831034585) * 10000000000000000 + 6731535409127646) * 10000000000000000 + 4499971730666093) * 10000000000000000 + 9590367948833345)), (2181570690, (((((((1 : ℕ) * 10000000000000000 + 1056358339701199) * 10000000000000000 + 2942754669493195) * 10000000000000000 + 1214668300113135) * 10000000000000000 + 5929094511020226) * 10000000000000000 + 1373061424777283) * 10000000000000000 + 8360645020714114)), (4363141380, (((((((17 : ℕ) * 10000000000000000 + 126401737356067) * 10000000000000000 + 7203185523571323) * 10000000000000000 + 3612784584434593) * 10000000000000000 + 5916906466629712) * 10000000000000000 + 605875175841304) * 10000000000000000 + 667175656884484)), (8726282760, (((((((2 : ℕ) * 10000000000000000 + 2700120365802630) * 10000000000000000 + 3026622398513875) * 10000000000000000 + 9492239744022269) * 10000000000000000 + 4247811186672893) * 10000000000000000 + 4788274144132066) * 10000000000000000 + 946614502223855)), (17452565520, (((((((4 : ℕ) * 10000000000000000 + 5402848142628210) * 10000000000000000 + 5973198723567079) * 10000000000000000 + 4741308888754949) * 10000000000000000 + 7172029713838315) * 10000000000000000 + 4963654716251715) * 10000000000000000 + 3348579368247336)), (34905131040, (((((((9 : ℕ) * 10000000000000000 + 779622175026921) * 10000000000000000 + 2005850975053162) * 10000000000000000 + 5903204922940907) * 10000000000000000 + 4870584019173088) * 10000000000000000 + 5206019109585155) * 10000000000000000 + 9174730623500288))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wholeCover : wholeCuts.sublists.all (tableCovered wholeSite.pairMask (wholeCodes.map (gatePool 68719476735))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wholeApply
    (h : ∀ c ∈ wholeCodes, canonicalBlocked 68719476735 13 (gatePool 68719476735 c)) :
    SubRefute INP_ALL 68719476735 13 1 :=
  aggregateChecked wholeSite INP_ALL wholeCodes wholeCuts
    (by decide +kernel) ball_nil (by decide +kernel) (by decide +kernel) (by decide +kernel) wholeCover h

def remainingCodes : List ℕ := [1783, 2807, 3319, 3703, 3831]

theorem aggregateCommon
    (h : ∀ c ∈ commonCodes, canonicalBlocked 64340868859 12 (gatePool 64340868859 c)) :
    SubRefute (poolFrom 3775) 64340868859 12 1 := commonApply h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aggregateCore
    (hCommon : SubRefute (poolFrom 3775) 64340868859 12 1)
    (hSpecial : canonicalBlocked 64356335355 13 (gatePool 64356335355 3767)) :
    SubRefute (poolFrom 3775) 64356335355 13 1 := by
  have steps : ∀ c ∈ coreCodes, c = 3767 ∨ (
      13 ≤ 12 + ((gatePool 64356335355 c).toFinset.filter (fun w => isFlatOn 64340868859 w = true)).card ∧
      avM (poolFrom c) 64340868859 ⊆ avM (poolFrom 3775) 64340868859) := by decide +kernel
  apply coreApply; intro c hc
  rcases steps c hc with rfl | ⟨hb, hav⟩
  · exact hSpecial
  · exact canonicalOnRestriction 64356335355 64340868859 13 12 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
      (lowerOnAvailable hav (by decide +kernel) hCommon)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aggregateReduced
    (hCore : SubRefute (poolFrom 3775) 64356335355 13 1)
    (hShared : SubRefute (poolFrom 3831) 64340868859 11 1)
    (hRemaining : ∀ c ∈ remainingCodes, canonicalBlocked 64356335355 12 (gatePool 64356335355 c)) :
    SubRefute INP_ALL 64356335355 12 1 := by
  have steps : ∀ c ∈ redCodes, c ∈ remainingCodes ∨
      (12 ≤ 11 + ((gatePool 64356335355 c).toFinset.filter (fun w => isFlatOn 64340868859 w = true)).card ∧
       avM (poolFrom c) 64340868859 ⊆ avM (poolFrom 3831) 64340868859) ∨
      avM (poolFrom c) 64356335355 ⊆ avM (poolFrom 3775) 64356335355 := by decide +kernel
  apply redApply; intro c hc
  rcases steps c hc with hr | ⟨hb, hav⟩ | hav
  · exact hRemaining c hr
  · exact canonicalOnRestriction 64356335355 64340868859 12 11 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
      (lowerOnAvailable hav (by decide +kernel) hShared)
  · exact canonicalOnRestriction 64356335355 64356335355 12 12 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_add_right _ _)
      (lowerOnAvailable hav (by decide +kernel) hCore)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aggregateWhole
    (hCore : SubRefute (poolFrom 3775) 64356335355 13 1)
    (hRed : SubRefute INP_ALL 64356335355 12 1) : SubRefute INP_ALL CELL_FULL 13 1 := by
  have steps : ∀ c ∈ wholeCodes,
      13 ≤ 12 + ((gatePool 68719476735 c).toFinset.filter (fun w => isFlatOn 64356335355 w = true)).card ∨
      13 ≤ 12 + ((gatePool 68719476735 c).toFinset.filter (fun w => isFlatOn 67628691390 w = true)).card ∨
      avM (poolFrom c) 64356335355 ⊆ avM (poolFrom 3775) 64356335355 := by decide +kernel
  apply wholeApply; intro c hc
  rcases steps c hc with hd | hm | hav
  · exact canonicalOnRestriction 68719476735 64356335355 13 12 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hd (lower_on_pool hRed)
  · exact canonicalOnRestriction 68719476735 67628691390 13 12 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hm (lower_on_pool (mirror_reduced hRed))
  · exact canonicalOnRestriction 68719476735 64356335355 13 13 (poolFrom c)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_add_right _ _)
      (lowerOnAvailable hav (by decide +kernel) hCore)

theorem aggregateAll
    (hCommon : SubRefute (poolFrom 3775) 64340868859 12 1)
    (hSpecial : canonicalBlocked 64356335355 13 (gatePool 64356335355 3767))
    (hShared : SubRefute (poolFrom 3831) 64340868859 11 1)
    (hRemaining : ∀ c ∈ remainingCodes, canonicalBlocked 64356335355 12 (gatePool 64356335355 c)) :
    SubRefute INP_ALL CELL_FULL 13 1 :=
  let hCore := aggregateCore hCommon hSpecial
  aggregateWhole hCore (aggregateReduced hCore hShared hRemaining)

def circuitSearch (m p pairN g b k : ℕ) (lanes : List (ℕ × ℕ)) : SearchProblem :=
  ⟨m, p, m ^^^ p, 2 ^ pairN - 1, g, b, k, lanes⟩

def smallSearch (m p pairN k : ℕ) : SearchProblem := circuitSearch m p pairN 0 0 k []

theorem checkedSmall (pool : List ℕ) (m p pairN k : ℕ)
    (h : ((smallSearch m p pairN k).valid pool &&
         ((smallSearch m p pairN k).starts pool).all ((smallSearch m p pairN k).rejects k 1)) = true) :
    SubRefute pool m k 1 :=
  checkSearchProblem (smallSearch m p pairN k) pool (Bool.and_eq_true_iff.mp h).1 ball_nil
    (Bool.and_eq_true_iff.mp h).2

def gateWindow (states : List St) (i count : ℕ) : List St :=
  (states.drop i).take count

theorem gateJoin {states : List St} {f : St → Bool} (i n : ℕ)
    (left : (gateWindow states i n).all f = true)
    (right : (states.drop (i + n)).all f = true) : (states.drop i).all f = true := by
  have h : (((states.drop i).take n) ++ ((states.drop i).drop n)).all f = true := by
    rw [List.all_append, List.drop_drop]
    rw [show ((states.drop i).take n).all f = true from left, right]
    rfl
  simpa only [List.take_append_drop] using h

theorem gateSingleton {s : St} {f : St → Bool} (h : [s].all f = true) : f s = true :=
  List.all_eq_true.mp h s (List.mem_cons_self)

def gateChunks (states : List St) (f : St → Bool) : ℕ → List ℕ → Prop
  | i, [] => (states.drop i).all f = true
  | i, n :: ns => (gateWindow states i n).all f = true ∧ gateChunks states f (i + n) ns

theorem gateEnd {states : List St} {f : St → Bool} {i : ℕ}
    (h : (states.drop i).all f = true) : gateChunks states f i [] := h

theorem gateCombine (states : List St) (f : St → Bool) (widths : List ℕ)
    (h : gateChunks states f 0 widths) : states.all f = true := by
  have fold : ∀ (ns : List ℕ) (i : ℕ), gateChunks states f i ns → (states.drop i).all f = true := by
    intro ns
    induction ns with
    | nil => intro i hnil; exact hnil
    | cons n ns ih => intro i hn; exact gateJoin i n hn.1 (ih (i + n) hn.2)
  exact fold widths 0 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_0 : SubRefute (poolFrom 3766) 61203287673 8 1 :=
  checkedSmall (poolFrom 3766) 61203287673 1073743976 35 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_1 : SubRefute (poolFrom 3766) 44023417449 7 1 :=
  checkedSmall (poolFrom 3766) 44023417449 1073743976 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_2 : SubRefute (poolFrom 3766) 61203517497 7 1 :=
  checkedSmall (poolFrom 3766) 61203517497 1073971240 36 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_3 : SubRefute (poolFrom 3766) 237177 7 1 :=
  checkedSmall (poolFrom 3766) 237177 231528 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_4 : SubRefute (poolFrom 3766) 52613553265 7 1 :=
  checkedSmall (poolFrom 3766) 52613553265 1073940576 36 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_5 : SubRefute (poolFrom 3766) 52613550129 6 1 :=
  checkedSmall (poolFrom 3766) 52613550129 1073938464 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_6 : SubRefute (poolFrom 3766) 44023585385 7 1 :=
  checkedSmall (poolFrom 3766) 44023585385 1073907816 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_7 : SubRefute (poolFrom 3766) 104025 6 1 :=
  checkedSmall (poolFrom 3766) 104025 98376 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_8 : SubRefute (poolFrom 3766) 61203521088 7 1 :=
  checkedSmall (poolFrom 3766) 61203521088 1073973312 36 7 (by decide +kernel)

def dCommon0_3_4_9 := circuitSearch 61203521145 1073973352 64 9150170671482912 9726455458703521 10 [(61203287673,9), (44023417449,8), (61203517497,8), (237177,8), (52613553265,8), (52613550129,7), (44023585385,8), (104025,7), (61203521088,8)]
namespace GateCommon0_3_4_9
def roots : List St := dCommon0_3_4_9.starts (poolFrom 3766)
def states1 : List St := dCommon0_3_4_9.binKids 9 1 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states1.all (dCommon0_3_4_9.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [9,3,1,4] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states7 : List St := dCommon0_3_4_9.notKids 9 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part8 : states7.all (dCommon0_3_4_9.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : roots.all (dCommon0_3_4_9.rejects 10 1) = true :=
  checkNextSearch dCommon0_3_4_9 7 1 roots (by decide +kernel) part6 part8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dCommon0_3_4_9.starts (poolFrom 3766)).all (dCommon0_3_4_9.rejects 10 1) = true :=
  part9
end GateCommon0_3_4_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_9 : SubRefute (poolFrom 3766) 61203521145 10 1 :=
  checkSearchProblem dCommon0_3_4_9 (poolFrom 3766) (by decide +kernel) (ball_cons hCommon0_3_4_0 (ball_cons hCommon0_3_4_1 (ball_cons hCommon0_3_4_2 (ball_cons hCommon0_3_4_3 (ball_cons hCommon0_3_4_4 (ball_cons hCommon0_3_4_5 (ball_cons hCommon0_3_4_6 (ball_cons hCommon0_3_4_7 (ball_cons hCommon0_3_4_8 (ball_nil)))))))))) GateCommon0_3_4_9.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3766 : canonicalBlocked 64340868859 12 ((poolFrom 3766).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 61203521145 12 10 (poolFrom 3766) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon0_3_4_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_10 : SubRefute (poolFrom 3751) 46892321472 7 1 :=
  checkedSmall (poolFrom 3751) 46892321472 3909093568 32 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_11 : SubRefute (poolFrom 3751) 11995755200 7 1 :=
  checkedSmall (poolFrom 3751) 11995755200 3372253376 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_12 : SubRefute (poolFrom 3751) 11995754496 6 1 :=
  checkedSmall (poolFrom 3751) 11995754496 3372253184 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_13 : SubRefute (poolFrom 3751) 721599168 7 1 :=
  checkedSmall (poolFrom 3751) 721599168 688031936 32 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_14 : SubRefute (poolFrom 3751) 46892494848 7 1 :=
  checkedSmall (poolFrom 3751) 46892494848 3909255168 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_15 : SubRefute (poolFrom 3751) 44711451200 7 1 :=
  checkedSmall (poolFrom 3751) 44711451200 1761773632 32 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_16 : SubRefute (poolFrom 3751) 184595136 6 1 :=
  checkedSmall (poolFrom 3751) 184595136 151027904 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_17 : SubRefute (poolFrom 3751) 38168309760 6 1 :=
  checkedSmall (poolFrom 3751) 38168309760 3775004672 20 6 (by decide +kernel)

def dCommon0_3_4_18 := circuitSearch 46892497600 3909257408 60 142971416741920 156373896280226 10 [(46892321472,8), (11995755200,8), (11995754496,7), (721599168,8), (46892494848,8), (44711451200,8), (184595136,7), (38168309760,7)]
namespace GateCommon0_3_4_18
def roots : List St := dCommon0_3_4_18.starts (poolFrom 3751)
def states1 : List St := dCommon0_3_4_18.binKids 9 1 roots
def states6 : List St := gateWindow states1 14 1
def states7 : List St := dCommon0_3_4_18.binKids 8 1 states6
def states10 : List St := gateWindow states7 15 1
def states11 : List St := dCommon0_3_4_18.binKids 7 1 states10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part12 : states11.all (dCommon0_3_4_18.rejects 7 1) = true :=
  by decide +kernel
def states13 : List St := dCommon0_3_4_18.notKids 7 states10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part14 : states13.all (dCommon0_3_4_18.rejects 7 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part15 : states10.all (dCommon0_3_4_18.rejects 8 1) = true :=
  checkNextSearch dCommon0_3_4_18 5 1 states10 (by decide +kernel) part12 part14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part17 : states7.all (dCommon0_3_4_18.rejects 8 1) = true :=
  by
    refine gateCombine states7 _ [14,1,1,2] ⟨?_,?_,part15,?_,gateEnd ?_⟩ <;> decide +kernel
def states18 : List St := dCommon0_3_4_18.notKids 8 states6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part19 : states18.all (dCommon0_3_4_18.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part20 : states6.all (dCommon0_3_4_18.rejects 9 1) = true :=
  checkNextSearch dCommon0_3_4_18 6 1 states6 (by decide +kernel) part17 part19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part28 : states1.all (dCommon0_3_4_18.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [2,6,1,5,1,1,1,2,7,2,3,3] ⟨?_,?_,?_,?_,part20,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states29 : List St := dCommon0_3_4_18.notKids 9 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part30 : states29.all (dCommon0_3_4_18.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part31 : roots.all (dCommon0_3_4_18.rejects 10 1) = true :=
  checkNextSearch dCommon0_3_4_18 7 1 roots (by decide +kernel) part28 part30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dCommon0_3_4_18.starts (poolFrom 3751)).all (dCommon0_3_4_18.rejects 10 1) = true :=
  part31
end GateCommon0_3_4_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_18 : SubRefute (poolFrom 3751) 46892497600 10 1 :=
  checkSearchProblem dCommon0_3_4_18 (poolFrom 3751) (by decide +kernel) (ball_cons hCommon0_3_4_10 (ball_cons hCommon0_3_4_11 (ball_cons hCommon0_3_4_12 (ball_cons hCommon0_3_4_13 (ball_cons hCommon0_3_4_14 (ball_cons hCommon0_3_4_15 (ball_cons hCommon0_3_4_16 (ball_cons hCommon0_3_4_17 (ball_nil))))))))) GateCommon0_3_4_18.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3751 : canonicalBlocked 64340868859 12 ((poolFrom 3751).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 46892497600 12 10 (poolFrom 3751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon0_3_4_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_19 : SubRefute (poolFrom 3735) 26843648025 7 1 :=
  checkedSmall (poolFrom 3735) 26843648025 1073840136 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_20 : SubRefute (poolFrom 3735) 52613550129 7 1 :=
  checkedSmall (poolFrom 3735) 52613550129 1073938464 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_21 : SubRefute (poolFrom 3735) 61203517497 8 1 :=
  checkedSmall (poolFrom 3735) 61203517497 1073971240 36 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_22 : SubRefute (poolFrom 3735) 52613553265 8 1 :=
  checkedSmall (poolFrom 3735) 52613553265 1073940576 36 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_23 : SubRefute (poolFrom 3735) 44023585385 7 1 :=
  checkedSmall (poolFrom 3735) 44023585385 1073907816 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_24 : SubRefute (poolFrom 3735) 44023417449 6 1 :=
  checkedSmall (poolFrom 3735) 44023417449 1073743976 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_25 : SubRefute (poolFrom 3735) 44023585344 6 1 :=
  checkedSmall (poolFrom 3735) 44023585344 1073907776 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_26 : SubRefute (poolFrom 3735) 52613553216 6 1 :=
  checkedSmall (poolFrom 3735) 52613553216 1073940544 20 6 (by decide +kernel)

def dCommon0_3_4_27 := circuitSearch 61203521145 1073973352 64 142971416741920 156374969751714 10 [(26843648025,8), (52613550129,8), (61203517497,9), (52613553265,9), (44023585385,8), (44023417449,7), (44023585344,7), (52613553216,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon0_3_4_27 : SubRefute (poolFrom 3735) 61203521145 10 1 :=
  checkSearchProblem dCommon0_3_4_27 (poolFrom 3735) (by decide +kernel) (ball_cons hCommon0_3_4_19 (ball_cons hCommon0_3_4_20 (ball_cons hCommon0_3_4_21 (ball_cons hCommon0_3_4_22 (ball_cons hCommon0_3_4_23 (ball_cons hCommon0_3_4_24 (ball_cons hCommon0_3_4_25 (ball_cons hCommon0_3_4_26 (ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3735 : canonicalBlocked 64340868859 12 ((poolFrom 3735).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 61203521145 12 10 (poolFrom 3735) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon0_3_4_27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_0 : SubRefute (poolFrom 3765) 452986587 8 1 :=
  checkedSmall (poolFrom 3765) 452986587 419430600 36 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_1 : SubRefute (poolFrom 3765) 112347 7 1 :=
  checkedSmall (poolFrom 3765) 112347 98504 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_2 : SubRefute (poolFrom 3765) 318846163 7 1 :=
  checkedSmall (poolFrom 3765) 318846163 285278400 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_3 : SubRefute (poolFrom 3765) 104025 7 1 :=
  checkedSmall (poolFrom 3765) 104025 98376 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_4 : SubRefute (poolFrom 3765) 184595136 6 1 :=
  checkedSmall (poolFrom 3765) 184595136 151027904 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_5 : SubRefute (poolFrom 3765) 318846144 6 1 :=
  checkedSmall (poolFrom 3765) 318846144 285278400 20 6 (by decide +kernel)

def dCommon1_2_6 := circuitSearch 453097179 419528904 64 34905131040 38177220769 10 [(452986587,9), (112347,8), (318846163,8), (104025,8), (184595136,7), (318846144,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_6 : SubRefute (poolFrom 3765) 453097179 10 1 :=
  checkSearchProblem dCommon1_2_6 (poolFrom 3765) (by decide +kernel) (ball_cons hCommon1_2_0 (ball_cons hCommon1_2_1 (ball_cons hCommon1_2_2 (ball_cons hCommon1_2_3 (ball_cons hCommon1_2_4 (ball_cons hCommon1_2_5 (ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3765 : canonicalBlocked 64340868859 12 ((poolFrom 3765).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 453097179 12 10 (poolFrom 3765) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon1_2_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_7 : SubRefute (poolFrom 3763) 44023585344 7 1 :=
  checkedSmall (poolFrom 3763) 44023585344 1073907776 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_8 : SubRefute (poolFrom 3763) 26843648025 6 1 :=
  checkedSmall (poolFrom 3763) 26843648025 1073840136 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_9 : SubRefute (poolFrom 3763) 104025 6 1 :=
  checkedSmall (poolFrom 3763) 104025 98376 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_10 : SubRefute (poolFrom 3763) 52613553216 7 1 :=
  checkedSmall (poolFrom 3763) 52613553216 1073940544 20 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_11 : SubRefute (poolFrom 3763) 52613550129 6 1 :=
  checkedSmall (poolFrom 3763) 52613550129 1073938464 20 6 (by decide +kernel)

def dCommon1_2_12 := circuitSearch 61203521145 1073973352 64 545392672 596261090 10 [(44023585344,8), (26843648025,7), (104025,7), (52613553216,8), (52613550129,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon1_2_12 : SubRefute (poolFrom 3763) 61203521145 10 1 :=
  checkSearchProblem dCommon1_2_12 (poolFrom 3763) (by decide +kernel) (ball_cons hCommon1_2_7 (ball_cons hCommon1_2_8 (ball_cons hCommon1_2_9 (ball_cons hCommon1_2_10 (ball_cons hCommon1_2_11 (ball_nil)))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3763 : canonicalBlocked 64340868859 12 ((poolFrom 3763).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 61203521145 12 10 (poolFrom 3763) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon1_2_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_0 : SubRefute (poolFrom 3767) 104025 6 1 :=
  checkedSmall (poolFrom 3767) 104025 98376 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_1 : SubRefute (poolFrom 3767) 26843648025 6 1 :=
  checkedSmall (poolFrom 3767) 26843648025 1073840136 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_2 : SubRefute (poolFrom 3767) 44023417449 6 1 :=
  checkedSmall (poolFrom 3767) 44023417449 1073743976 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_3 : SubRefute (poolFrom 3767) 52613553216 6 1 :=
  checkedSmall (poolFrom 3767) 52613553216 1073940544 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_4 : SubRefute (poolFrom 3767) 61203521088 7 1 :=
  checkedSmall (poolFrom 3767) 61203521088 1073973312 36 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_5 : SubRefute (poolFrom 3767) 61203287673 7 1 :=
  checkedSmall (poolFrom 3767) 61203287673 1073743976 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_6 : SubRefute (poolFrom 3767) 44023585344 6 1 :=
  checkedSmall (poolFrom 3767) 44023585344 1073907776 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_7 : SubRefute (poolFrom 3767) 26843649625 7 1 :=
  checkedSmall (poolFrom 3767) 26843649625 1073840200 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_8 : SubRefute (poolFrom 3767) 52613550129 6 1 :=
  checkedSmall (poolFrom 3767) 52613550129 1073938464 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_9 : SubRefute (poolFrom 3767) 61203517497 7 1 :=
  checkedSmall (poolFrom 3767) 61203517497 1073971240 36 7 (by decide +kernel)

def dCommon5_10 := circuitSearch 61203521145 1073973352 64 585610922974906400 622493149357291747 10 [(104025,7), (26843648025,7), (44023417449,7), (52613553216,7), (61203521088,8), (61203287673,8), (44023585344,7), (26843649625,8), (52613550129,7), (61203517497,8)]
namespace GateCommon5_10
def roots : List St := ([119, 123, 125, 126, 127] : List ℕ).map fun n =>
  let ws := ((dCommon5_10.inputs (poolFrom 3767)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dCommon5_10.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dCommon5_10.starts (poolFrom 3767) = roots :=
  by rfl
def states1 : List St := gateWindow roots 0 1
def states2 : List St := dCommon5_10.binKids 9 1 states1
def states5 : List St := gateWindow states2 4 1
def states6 : List St := dCommon5_10.binKids 8 1 states5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : states6.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states6 _ [12,4] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states10 : List St := dCommon5_10.notKids 8 states5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part11 : states10.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part12 : states5.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states5 (by decide +kernel) part9 part11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part19 : states2.all (dCommon5_10.rejects 9 1) = true :=
  by
    refine gateCombine states2 _ [3,1,1,1,2,3,2,4,11] ⟨?_,?_,part12,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states20 : List St := dCommon5_10.notKids 9 states1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part21 : states20.all (dCommon5_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part22 : states1.all (dCommon5_10.rejects 10 1) = true :=
  checkNextSearch dCommon5_10 7 1 states1 (by decide +kernel) part19 part21
def states23 : List St := gateWindow roots 1 1
def states24 : List St := dCommon5_10.binKids 9 1 states23
def states27 : List St := gateWindow states24 7 1
def states28 : List St := dCommon5_10.binKids 8 1 states27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part32 : states28.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states28 _ [7,1,8] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states33 : List St := dCommon5_10.notKids 8 states27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part34 : states33.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part35 : states27.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states27 (by decide +kernel) part32 part34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part41 : states24.all (dCommon5_10.rejects 9 1) = true :=
  by
    refine gateCombine states24 _ [6,1,1,7,6,1,3,4] ⟨?_,?_,part35,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states42 : List St := dCommon5_10.notKids 9 states23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part43 : states42.all (dCommon5_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part44 : states23.all (dCommon5_10.rejects 10 1) = true :=
  checkNextSearch dCommon5_10 7 1 states23 (by decide +kernel) part41 part43
def states45 : List St := gateWindow roots 2 1
def states46 : List St := dCommon5_10.binKids 9 1 states45
def states48 : List St := gateWindow states46 1 1
def states49 : List St := dCommon5_10.binKids 8 1 states48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part52 : states49.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states49 _ [14,3] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states53 : List St := dCommon5_10.notKids 8 states48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part54 : states53.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part55 : states48.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states48 (by decide +kernel) part52 part54
def states58 : List St := gateWindow states46 6 1
def states59 : List St := dCommon5_10.binKids 8 1 states58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part62 : states59.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states59 _ [9,7] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states63 : List St := dCommon5_10.notKids 8 states58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part64 : states63.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part65 : states58.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states58 (by decide +kernel) part62 part64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part74 : states46.all (dCommon5_10.rejects 9 1) = true :=
  by
    refine gateCombine states46 _ [1,1,2,2,1,2,1,5,2,6,2,2,3] ⟨?_,part55,?_,?_,part65,?_,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states75 : List St := dCommon5_10.notKids 9 states45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part76 : states75.all (dCommon5_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part77 : states45.all (dCommon5_10.rejects 10 1) = true :=
  checkNextSearch dCommon5_10 7 1 states45 (by decide +kernel) part74 part76
def states78 : List St := gateWindow roots 3 1
def states79 : List St := dCommon5_10.binKids 9 1 states78
def states85 : List St := gateWindow states79 8 1
def states86 : List St := dCommon5_10.binKids 8 1 states85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part87 : states86.all (dCommon5_10.rejects 8 1) = true :=
  by decide +kernel
def states88 : List St := dCommon5_10.notKids 8 states85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part89 : states88.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part90 : states85.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states85 (by decide +kernel) part87 part89
def states92 : List St := gateWindow states79 14 1
def states93 : List St := dCommon5_10.binKids 8 1 states92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part100 : states93.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states93 _ [6,2,3,3,4,1] ⟨?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states101 : List St := dCommon5_10.notKids 8 states92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part102 : states101.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part103 : states92.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states92 (by decide +kernel) part100 part102
def states105 : List St := gateWindow states79 16 1
def states106 : List St := dCommon5_10.binKids 8 1 states105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part109 : states106.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states106 _ [16,2] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states110 : List St := dCommon5_10.notKids 8 states105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part111 : states110.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part112 : states105.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states105 (by decide +kernel) part109 part111
def states115 : List St := gateWindow states79 22 1
def states116 : List St := dCommon5_10.binKids 8 1 states115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part119 : states116.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states116 _ [15,2] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states120 : List St := dCommon5_10.notKids 8 states115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part121 : states120.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part122 : states115.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states115 (by decide +kernel) part119 part121
def states124 : List St := gateWindow states79 24 1
def states125 : List St := dCommon5_10.binKids 8 1 states124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part126 : states125.all (dCommon5_10.rejects 8 1) = true :=
  by decide +kernel
def states127 : List St := dCommon5_10.notKids 8 states124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part128 : states127.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part129 : states124.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states124 (by decide +kernel) part126 part128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part134 : states79.all (dCommon5_10.rejects 9 1) = true :=
  by
    refine gateCombine states79 _ [1,2,3,1,1,1,5,1,1,1,4,1,1,1,1,1,2,2,1] ⟨?_,?_,?_,?_,?_,part90,?_,part103,?_,part112,?_,?_,part122,?_,part129,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states135 : List St := dCommon5_10.notKids 9 states78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part136 : states135.all (dCommon5_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part137 : states78.all (dCommon5_10.rejects 10 1) = true :=
  checkNextSearch dCommon5_10 7 1 states78 (by decide +kernel) part134 part136
def states138 : List St := gateWindow roots 4 1
def states139 : List St := dCommon5_10.binKids 9 1 states138
def states145 : List St := gateWindow states139 11 1
def states146 : List St := dCommon5_10.binKids 8 1 states145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part149 : states146.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states146 _ [8,6] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states150 : List St := dCommon5_10.notKids 8 states145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part151 : states150.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part152 : states145.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states145 (by decide +kernel) part149 part151
def states160 : List St := gateWindow states139 24 1
def states161 : List St := dCommon5_10.binKids 8 1 states160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part165 : states161.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states161 _ [8,7,4] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states166 : List St := dCommon5_10.notKids 8 states160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part167 : states166.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part168 : states160.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states160 (by decide +kernel) part165 part167
def states175 : List St := gateWindow states139 41 1
def states176 : List St := dCommon5_10.binKids 8 1 states175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part180 : states176.all (dCommon5_10.rejects 8 1) = true :=
  by
    refine gateCombine states176 _ [9,4,10] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states181 : List St := dCommon5_10.notKids 8 states175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part182 : states181.all (dCommon5_10.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part183 : states175.all (dCommon5_10.rejects 9 1) = true :=
  checkNextSearch dCommon5_10 6 1 states175 (by decide +kernel) part180 part182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part190 : states139.all (dCommon5_10.rejects 9 1) = true :=
  by
    refine gateCombine states139 _ [3,2,4,1,1,1,1,3,1,4,1,1,1,1,5,1,1,1,7,1,1,1,1,1,1,1,2] ⟨?_,?_,?_,?_,?_,part152,?_,?_,?_,?_,?_,?_,?_,part168,?_,?_,?_,?_,?_,?_,part183,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states191 : List St := dCommon5_10.notKids 9 states138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part192 : states191.all (dCommon5_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part193 : states138.all (dCommon5_10.rejects 10 1) = true :=
  checkNextSearch dCommon5_10 7 1 states138 (by decide +kernel) part190 part192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part194 : roots.all (dCommon5_10.rejects 10 1) = true :=
  by
    refine gateCombine roots _ [1,1,1,1,1] ⟨part22,part44,part77,part137,part193,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dCommon5_10.starts (poolFrom 3767)).all (dCommon5_10.rejects 10 1) = true :=
  by rw [enumerated]; exact part194
end GateCommon5_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hCommon5_10 : SubRefute (poolFrom 3767) 61203521145 10 1 :=
  checkSearchProblem dCommon5_10 (poolFrom 3767) (by decide +kernel) (ball_cons hCommon5_0 (ball_cons hCommon5_1 (ball_cons hCommon5_2 (ball_cons hCommon5_3 (ball_cons hCommon5_4 (ball_cons hCommon5_5 (ball_cons hCommon5_6 (ball_cons hCommon5_7 (ball_cons hCommon5_8 (ball_cons hCommon5_9 (ball_nil))))))))))) GateCommon5_10.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonRoot3767 : canonicalBlocked 64340868859 12 ((poolFrom 3767).map (· &&& 64340868859)) :=
  canonicalOnRestriction 64340868859 61203521145 12 10 (poolFrom 3767) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hCommon5_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_0 : SubRefute (poolFrom 3831) 184595136 5 1 :=
  checkedSmall (poolFrom 3831) 184595136 151027904 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_1 : SubRefute (poolFrom 3831) 11995754496 5 1 :=
  permutedLower [0,1,2,3,4,5,30,31,6,33,7,8,12,13,9,15,10,11,14,16,17,18,19,20,24,25,21,27,22,23,26,28,29,32,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_2 : SubRefute (poolFrom 3831) 20719939584 5 1 :=
  permutedLower [0,1,2,3,4,5,30,31,6,34,7,8,12,13,9,16,10,11,14,15,17,18,19,20,24,25,21,28,22,23,26,27,29,32,33,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_3 : SubRefute (poolFrom 3831) 452986587 6 1 :=
  checkedSmall (poolFrom 3831) 452986587 419430600 36 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_4 : SubRefute (poolFrom 3831) 29444014107 6 1 :=
  permutedLower [0,1,2,3,4,5,30,31,6,33,34,7,8,9,10,11,12,13,14,15,16,17,18,19,24,25,20,27,28,21,22,23,26,29,32,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_5 : SubRefute (poolFrom 3831) 112347 6 1 :=
  checkedSmall (poolFrom 3831) 112347 98504 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_6 : SubRefute (poolFrom 3831) 28991139867 6 1 :=
  permutedLower [0,1,2,3,4,5,30,31,6,33,34,7,12,13,8,15,16,9,10,11,14,17,18,19,20,21,22,23,24,25,26,27,28,29,32,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_7 : SubRefute (poolFrom 3831) 28353495066 5 1 :=
  checkedSmall (poolFrom 3831) 28353495066 2550136840 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_8 : SubRefute (poolFrom 3831) 62277029562 6 1 :=
  checkedSmall (poolFrom 3831) 62277029562 2147485864 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_9 : SubRefute (poolFrom 3831) 20719939603 6 1 :=
  permutedLower [2,34,3,16,4,28,5,30,6,12,0,24,7,8,9,10,11,14,15,17,18,19,20,21,22,23,26,27,29,32,33,31,35,13,1,25] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_10 : SubRefute (poolFrom 3831) 973082298 6 1 :=
  checkedSmall (poolFrom 3831) 973082298 939526312 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_11 : SubRefute (poolFrom 3831) 27263078425 6 1 :=
  permutedLower [1,34,2,16,4,28,5,30,6,12,0,24,7,8,9,10,11,13,14,17,18,19,20,21,22,33,23,15,3,27,25,26,29,31,32,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_10

def dShared3_12 := circuitSearch 29444124699 3640754184 64 2233928386592 2303755425954 8 [(11995754496,6), (20719939584,6), (29444014107,7), (28991139867,7), (28353495066,6), (20719939603,7), (27263078425,7)]
namespace GateShared3_12
def roots : List St := ([119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255] : List ℕ).map fun n =>
  let ws := ((dShared3_12.inputs (poolFrom 3831)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dShared3_12.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dShared3_12.starts (poolFrom 3831) = roots :=
  by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1 : roots.all (dShared3_12.rejects 8 1) = true :=
  by
    refine gateCombine roots _ [4,1,15,5] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dShared3_12.starts (poolFrom 3831)).all (dShared3_12.rejects 8 1) = true :=
  by rw [enumerated]; exact part1
end GateShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_12 : SubRefute (poolFrom 3831) 29444124699 8 1 :=
  checkSearchProblem dShared3_12 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_1 (ball_cons hShared3_2 (ball_cons hShared3_4 (ball_cons hShared3_6 (ball_cons hShared3_7 (ball_cons hShared3_9 (ball_cons hShared3_11 (ball_nil)))))))) GateShared3_12.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_13 : SubRefute (poolFrom 3831) 453097179 8 1 :=
  permutedLower [0,1,2,3,4,5,8,11,14,17,18,19,12,13,20,15,16,21,22,23,26,29,30,31,24,25,32,27,28,33,6,7,34,9,10,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_14 : SubRefute (poolFrom 3831) 62277267130 8 1 :=
  permutedLower [10,34,0,16,4,2,6,8,12,14,18,19,9,33,20,15,3,21,22,23,24,25,26,27,11,35,28,17,5,29,7,31,30,13,1,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_15 : SubRefute (poolFrom 3831) 436209306 5 1 :=
  permutedLower [0,1,2,3,4,5,6,8,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,29,30,25,31,27,28,32,33,7,34,9,10,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_16 : SubRefute (poolFrom 3831) 104025 5 1 :=
  permutedLower [1,0,2,3,4,5,7,8,11,13,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,12,31,15,16,32,33,6,34,9,10,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_17 : SubRefute (poolFrom 3831) 11995709451 5 1 :=
  permutedLower [2,4,5,6,7,8,30,31,9,33,10,11,0,1,12,3,13,14,15,16,17,18,19,20,24,25,21,27,22,23,26,28,29,32,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_18 : SubRefute (poolFrom 3831) 28353496730 6 1 :=
  permutedLower [10,34,0,28,4,2,7,31,5,25,1,6,9,33,8,27,3,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,29,30,32,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_19 : SubRefute (poolFrom 3831) 20719940800 6 1 :=
  checkedSmall (poolFrom 3831) 20719940800 3506503872 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_20 : SubRefute (poolFrom 3831) 419534425 6 1 :=
  permutedLower [1,10,2,16,4,28,5,6,7,12,0,24,8,11,13,14,17,18,19,20,21,22,23,25,26,9,29,15,3,27,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_21 : SubRefute (poolFrom 3831) 318846144 5 1 :=
  permutedLower [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,16,15,17,18,19,20,21,22,23,24,25,26,28,27,29,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_22 : SubRefute (poolFrom 3831) 11995755200 6 1 :=
  permutedLower [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,16,15,17,18,19,20,21,22,23,24,25,26,28,27,29,30,31,32,34,33,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_23 : SubRefute (poolFrom 3831) 184550091 5 1 :=
  permutedLower [2,4,5,8,10,11,6,7,12,9,13,14,0,1,15,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_24 : SubRefute (poolFrom 3831) 453097152 6 1 :=
  permutedLower [0,1,2,3,4,5,27,15,8,11,9,14,25,13,17,18,7,19,20,21,22,23,26,29,24,12,30,31,6,32,28,16,33,34,10,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

def dShared3_25 := circuitSearch 29444126427 3640754376 100 ((4024287619772 : ℕ) * 10000000000000000 + 1568301482641440) ((4277679438407 : ℕ) * 10000000000000000 + 173766491977891) 9 [(28353495066,6), (20719939603,7), (436209306,6), (104025,6), (29444014107,7), (11995709451,6), (28353496730,7), (11995754496,6), (20719940800,7), (28991139867,7), (419534425,7), (318846144,6), (11995755200,7), (29444124699,9), (184550091,6), (453097152,7)]
namespace GateShared3_25
def roots : List St := ([237, 253, 365, 381, 429, 445, 461, 477, 493, 509] : List ℕ).map fun n =>
  let ws := ((dShared3_25.inputs (poolFrom 3831)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dShared3_25.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dShared3_25.starts (poolFrom 3831) = roots :=
  by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1 : roots.all (dShared3_25.rejects 9 1) = true :=
  by
    refine gateCombine roots _ [6,1,3] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dShared3_25.starts (poolFrom 3831)).all (dShared3_25.rejects 9 1) = true :=
  by rw [enumerated]; exact part1
end GateShared3_25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_25 : SubRefute (poolFrom 3831) 29444126427 9 1 :=
  checkSearchProblem dShared3_25 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_7 (ball_cons hShared3_9 (ball_cons hShared3_15 (ball_cons hShared3_16 (ball_cons hShared3_4 (ball_cons hShared3_17 (ball_cons hShared3_18 (ball_cons hShared3_1 (ball_cons hShared3_19 (ball_cons hShared3_6 (ball_cons hShared3_20 (ball_cons hShared3_21 (ball_cons hShared3_22 (ball_cons hShared3_12 (ball_cons hShared3_23 (ball_cons hShared3_24 (ball_nil))))))))))))))))) GateShared3_25.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_26 : SubRefute (poolFrom 3831) 63351013115 9 1 :=
  permutedLower [10,34,2,16,4,8,6,30,14,12,0,18,9,33,19,15,3,20,21,22,23,24,25,26,11,35,27,17,5,28,7,31,29,13,1,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_27 : SubRefute (poolFrom 3831) 55616679987 8 1 :=
  permutedLower [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,17,16,15,18,19,20,21,22,23,24,25,26,29,28,27,30,31,32,35,34,33] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_28 : SubRefute (poolFrom 3831) 721423083 6 1 :=
  checkedSmall (poolFrom 3831) 721423083 687868136 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_29 : SubRefute (poolFrom 3831) 38168312000 6 1 :=
  permutedLower [25,13,0,31,1,7,29,17,2,35,3,11,4,5,8,9,10,14,15,16,18,19,20,21,24,12,22,30,23,6,26,27,28,32,33,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_30 : SubRefute (poolFrom 3831) 45097331328 5 1 :=
  permutedLower [0,1,2,3,4,5,17,15,6,13,8,10,35,33,12,31,14,16,18,19,20,21,22,23,11,9,24,7,25,26,27,28,29,30,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_31 : SubRefute (poolFrom 3831) 44023585344 5 1 :=
  permutedLower [0,1,2,3,4,5,17,15,7,12,8,10,35,33,13,30,14,16,18,19,20,21,22,23,11,9,24,6,25,26,27,28,29,31,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_32 : SubRefute (poolFrom 3831) 45801802368 5 1 :=
  permutedLower [0,1,2,3,4,5,29,27,6,25,8,10,35,33,12,31,13,14,15,16,17,18,19,20,11,9,21,7,22,23,24,26,28,30,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

def dShared3_33 := circuitSearch 46892497600 3909257408 60 34905131040 37086701729 8 [(38168312000,7), (11995754496,6), (184595136,6), (45097331328,6), (44023585344,6), (45801802368,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_33 : SubRefute (poolFrom 3831) 46892497600 8 1 :=
  checkSearchProblem dShared3_33 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_29 (ball_cons hShared3_1 (ball_cons hShared3_0 (ball_cons hShared3_30 (ball_cons hShared3_31 (ball_cons hShared3_32 (ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_34 : SubRefute (poolFrom 3831) 46892321515 8 1 :=
  permutedLower [2,4,8,10,12,13,6,7,14,9,15,11,0,1,16,3,17,5,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_35 : SubRefute (poolFrom 3831) 61203521145 8 1 :=
  permutedLower [10,34,1,16,4,2,7,8,13,14,18,19,9,33,20,15,3,21,22,23,24,25,26,27,11,35,28,17,5,29,6,30,31,12,0,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_36 : SubRefute (poolFrom 3831) 55616683200 8 1 :=
  permutedLower [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,16,15,17,18,19,20,21,22,23,24,25,26,28,27,29,30,31,32,34,33,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_37 : SubRefute (poolFrom 3831) 45097159338 5 1 :=
  permutedLower [0,2,4,6,8,10,5,3,12,1,13,14,35,33,15,31,16,17,18,19,20,21,22,23,11,9,24,7,25,26,27,28,29,30,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

def dShared3_38 := circuitSearch 46171077355 3221391592 63 2080 2145 7 [(44023585344,6), (45097159338,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_38 : SubRefute (poolFrom 3831) 46171077355 7 1 :=
  checkSearchProblem dShared3_38 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_31 (ball_cons hShared3_37 (ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_39 : SubRefute (poolFrom 3831) 46892321472 6 1 :=
  permutedLower [35,33,0,31,1,30,29,27,2,25,3,24,4,5,8,10,12,13,14,15,16,17,18,19,11,9,20,7,21,6,22,23,26,28,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_40 : SubRefute (poolFrom 3831) 45097331370 6 1 :=
  permutedLower [0,2,4,6,8,10,5,3,12,14,1,16,35,33,18,19,31,20,21,22,23,24,25,26,11,9,27,28,7,29,17,15,30,32,13,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_41 : SubRefute (poolFrom 3831) 45801974400 6 1 :=
  permutedLower [0,1,2,3,4,5,17,15,6,8,13,10,35,33,12,14,31,16,18,19,20,21,22,23,11,9,24,26,7,28,29,27,30,32,25,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_42 : SubRefute (poolFrom 3831) 46171077312 6 1 :=
  permutedLower [0,1,2,3,4,5,6,30,8,10,12,14,9,33,16,18,15,19,20,21,22,23,24,25,11,35,26,27,17,28,7,31,29,32,13,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_43 : SubRefute (poolFrom 3831) 46892494848 6 1 :=
  permutedLower [0,1,2,3,4,5,27,15,6,7,33,8,25,13,9,10,31,11,14,16,18,19,20,21,24,12,22,23,30,26,29,17,28,32,35,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_44 : SubRefute (poolFrom 3831) 44711283305 6 1 :=
  permutedLower [9,33,1,3,2,27,6,30,4,0,7,24,8,10,12,13,14,15,16,17,18,19,20,21,11,35,22,5,23,29,25,26,28,31,32,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_45 : SubRefute (poolFrom 3831) 45801802410 6 1 :=
  permutedLower [0,2,4,6,8,10,5,3,12,13,1,14,35,33,15,16,31,17,18,19,20,21,22,23,11,9,24,26,7,28,29,27,30,32,25,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_46 : SubRefute (poolFrom 3831) 38168166435 5 1 :=
  permutedLower [2,3,4,6,7,8,30,31,9,35,10,11,0,1,12,5,13,14,15,16,17,18,19,20,24,25,21,29,22,23,26,27,28,32,33,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_47 : SubRefute (poolFrom 3831) 38168168675 6 1 :=
  permutedLower [25,1,2,31,3,7,29,5,4,35,8,11,9,10,12,13,14,15,16,17,18,19,20,21,24,0,22,30,23,6,26,27,28,32,33,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_48 : SubRefute (poolFrom 3831) 44023585385 6 1 :=
  permutedLower [1,2,4,7,8,10,5,3,13,14,0,16,35,33,18,19,30,20,21,22,23,24,25,26,11,9,27,28,6,29,17,15,31,32,12,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_49 : SubRefute (poolFrom 3831) 46170901227 6 1 :=
  permutedLower [2,4,8,10,12,13,6,30,14,15,0,16,9,33,17,18,3,19,20,21,22,23,24,25,11,35,26,27,5,28,7,31,29,32,1,34] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_19

def dShared3_50 := circuitSearch 46892497643 3909257448 96 (((1769900412 : ℕ) * 10000000000000000 + 5817954874234697) * 10000000000000000 + 417844138936352) (((1878817361 : ℕ) * 10000000000000000 + 2005229301438771) * 10000000000000000 + 2245259737905314) 9 [(38168312000,7), (721423083,7), (11995754496,6), (45801802368,6), (46171077355,8), (184550091,6), (46892321472,7), (45097331370,7), (45801974400,7), (46171077312,7), (46892494848,7), (44711283305,7), (45801802410,7), (184595136,6), (38168166435,6), (44023585344,6), (38168168675,7), (45097331328,6), (44023585385,7), (46892497600,9), (11995755200,7), (46892321515,9), (46170901227,7)]
namespace GateShared3_50
def roots : List St := ([250, 378, 442, 474, 506] : List ℕ).map fun n =>
  let ws := ((dShared3_50.inputs (poolFrom 3831)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dShared3_50.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dShared3_50.starts (poolFrom 3831) = roots :=
  by rfl
def states1 : List St := gateWindow roots 2 1
def states2 : List St := dShared3_50.binKids 8 1 states1
def states3 : List St := gateWindow states2 5 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4 : states3.all (dShared3_50.rejects 8 1) = true :=
  checkNextSearch dShared3_50 5 1 states3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states2.all (dShared3_50.rejects 8 1) = true :=
  by
    refine gateCombine states2 _ [5,1,3,1,5,3] ⟨?_,part4,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states1.all (dShared3_50.rejects 9 1) = true :=
  checkNextSearch dShared3_50 6 1 states1 (by decide +kernel) part5 (by decide +kernel)
def states7 : List St := gateWindow roots 3 1
def states8 : List St := dShared3_50.binKids 8 1 states7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : states8.all (dShared3_50.rejects 8 1) = true :=
  by
    refine gateCombine states8 _ [7,8,5] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part10 : states7.all (dShared3_50.rejects 9 1) = true :=
  checkNextSearch dShared3_50 6 1 states7 (by decide +kernel) part9 (by decide +kernel)
def states11 : List St := gateWindow roots 4 1
def states12 : List St := dShared3_50.binKids 8 1 states11
def states13 : List St := gateWindow states12 4 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part14 : states13.all (dShared3_50.rejects 8 1) = true :=
  checkNextSearch dShared3_50 5 1 states13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part15 : states12.all (dShared3_50.rejects 8 1) = true :=
  by
    refine gateCombine states12 _ [4,1,4,2,3,3,9] ⟨?_,part14,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part16 : states11.all (dShared3_50.rejects 9 1) = true :=
  checkNextSearch dShared3_50 6 1 states11 (by decide +kernel) part15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part17 : roots.all (dShared3_50.rejects 9 1) = true :=
  by
    refine gateCombine roots _ [1,1,1,1,1] ⟨?_,?_,part6,part10,part16,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dShared3_50.starts (poolFrom 3831)).all (dShared3_50.rejects 9 1) = true :=
  by rw [enumerated]; exact part17
end GateShared3_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_50 : SubRefute (poolFrom 3831) 46892497643 9 1 :=
  checkSearchProblem dShared3_50 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_29 (ball_cons hShared3_28 (ball_cons hShared3_1 (ball_cons hShared3_32 (ball_cons hShared3_38 (ball_cons hShared3_23 (ball_cons hShared3_39 (ball_cons hShared3_40 (ball_cons hShared3_41 (ball_cons hShared3_42 (ball_cons hShared3_43 (ball_cons hShared3_44 (ball_cons hShared3_45 (ball_cons hShared3_0 (ball_cons hShared3_46 (ball_cons hShared3_31 (ball_cons hShared3_47 (ball_cons hShared3_30 (ball_cons hShared3_48 (ball_cons hShared3_33 (ball_cons hShared3_22 (ball_cons hShared3_34 (ball_cons hShared3_49 (ball_nil)))))))))))))))))))))))) GateShared3_50.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_51 : SubRefute (poolFrom 3831) 63250108090 8 1 :=
  permutedLower [10,34,0,28,4,2,6,8,12,13,14,15,9,33,16,27,3,17,18,19,20,21,22,23,11,35,24,29,5,26,7,31,30,25,1,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_52 : SubRefute (poolFrom 3831) 989859579 7 1 :=
  checkedSmall (poolFrom 3831) 989859579 956303592 54 7 (by decide +kernel)

def dShared3_53 := circuitSearch 20719940819 3506503872 56 32 32 7 [(20719940800,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_53 : SubRefute (poolFrom 3831) 20719940819 7 1 :=
  checkSearchProblem dShared3_53 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_19 (ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_54 : SubRefute (poolFrom 3831) 63350771451 7 1 :=
  permutedLower [10,34,2,8,4,12,6,30,13,14,0,15,9,33,16,17,3,18,19,20,21,22,23,24,11,35,25,26,5,27,7,31,28,29,1,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_53

def dShared3_55 := circuitSearch 64340627195 4177529064 99 8521760 8788000 9 [(46892321515,9), (63250108090,9), (989859579,8), (63350771451,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_55 : SubRefute (poolFrom 3831) 64340627195 9 1 :=
  checkSearchProblem dShared3_55 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_34 (ball_cons hShared3_51 (ball_cons hShared3_52 (ball_cons hShared3_54 (ball_nil))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_56 : SubRefute (poolFrom 3831) 237177 6 1 :=
  permutedLower [1,0,2,3,4,5,7,6,8,9,10,11,13,14,18,19,20,21,22,23,24,25,26,27,28,12,29,15,16,17,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_10

def dShared3_57 := circuitSearch 990101184 956532928 50 32 32 7 [(453097152,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_57 : SubRefute (poolFrom 3831) 990101184 7 1 :=
  checkSearchProblem dShared3_57 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_24 (ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_58 : SubRefute (poolFrom 3831) 855850176 6 1 :=
  permutedLower [12,13,0,16,1,17,6,7,2,10,3,11,4,5,8,9,14,15,18,19,20,21,22,23,24,25,26,28,27,29,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_59 : SubRefute (poolFrom 3831) 721599168 6 1 :=
  permutedLower [12,13,0,15,1,17,6,7,2,9,3,11,4,5,8,10,14,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_60 : SubRefute (poolFrom 3831) 245499 7 1 :=
  checkedSmall (poolFrom 3831) 245499 231656 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_61 : SubRefute (poolFrom 3831) 108186 5 1 :=
  permutedLower [0,1,2,3,4,5,6,8,11,12,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,13,31,15,16,32,33,7,34,9,10,35] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_7

def dShared3_62 := circuitSearch 990101243 956532968 96 ((62879494058 : ℕ) * 10000000000000000 + 9399504710666272) ((68773015156 : ℕ) * 10000000000000000 + 221313508972706) 9 [(721423083,7), (237177,7), (990101184,8), (855850176,7), (452986587,7), (721599168,7), (184550091,6), (973082298,7), (104025,6), (989859579,8), (184595136,6), (245499,8), (453097179,9), (108186,6), (436209306,6)]
namespace GateShared3_62
def roots : List St := ([247, 251, 253, 254, 255] : List ℕ).map fun n =>
  let ws := ((dShared3_62.inputs (poolFrom 3831)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dShared3_62.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dShared3_62.starts (poolFrom 3831) = roots :=
  by rfl
def states1 : List St := gateWindow roots 0 1
def states2 : List St := dShared3_62.binKids 8 1 states1
def states3 : List St := gateWindow states2 4 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4 : states3.all (dShared3_62.rejects 8 1) = true :=
  checkNextSearch dShared3_62 5 1 states3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states2.all (dShared3_62.rejects 8 1) = true :=
  by
    refine gateCombine states2 _ [4,1,5,4] ⟨?_,part4,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states1.all (dShared3_62.rejects 9 1) = true :=
  checkNextSearch dShared3_62 6 1 states1 (by decide +kernel) part5 (by decide +kernel)
def states7 : List St := gateWindow roots 4 1
def states8 : List St := dShared3_62.binKids 8 1 states7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : states8.all (dShared3_62.rejects 8 1) = true :=
  by
    refine gateCombine states8 _ [8,1,1] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part10 : states7.all (dShared3_62.rejects 9 1) = true :=
  checkNextSearch dShared3_62 6 1 states7 (by decide +kernel) part9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part11 : roots.all (dShared3_62.rejects 9 1) = true :=
  by
    refine gateCombine roots _ [1,1,1,1,1] ⟨part6,?_,?_,?_,part10,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dShared3_62.starts (poolFrom 3831)).all (dShared3_62.rejects 9 1) = true :=
  by rw [enumerated]; exact part11
end GateShared3_62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_62 : SubRefute (poolFrom 3831) 990101243 9 1 :=
  checkSearchProblem dShared3_62 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_28 (ball_cons hShared3_56 (ball_cons hShared3_57 (ball_cons hShared3_58 (ball_cons hShared3_3 (ball_cons hShared3_59 (ball_cons hShared3_23 (ball_cons hShared3_10 (ball_cons hShared3_16 (ball_cons hShared3_52 (ball_cons hShared3_0 (ball_cons hShared3_60 (ball_cons hShared3_13 (ball_cons hShared3_61 (ball_cons hShared3_15 (ball_nil)))))))))))))))) GateShared3_62.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_63 : SubRefute (poolFrom 3831) 62159822457 9 1 :=
  permutedLower [10,34,1,16,4,28,6,30,2,12,0,24,9,33,7,15,3,27,8,13,14,18,19,20,11,35,21,17,5,29,22,23,25,26,31,32] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_64 : SubRefute (poolFrom 3831) 64340868800 9 1 :=
  permutedLower [9,33,0,15,1,27,6,30,2,12,3,24,10,34,4,16,5,28,8,14,18,19,20,21,11,35,22,17,23,29,7,31,26,13,32,25] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_65 : SubRefute (poolFrom 3831) 55616683251 9 1 :=
  permutedLower [10,34,2,16,4,28,6,30,3,12,0,24,8,9,14,15,18,19,20,21,22,23,26,27,11,35,32,17,5,29,7,31,33,13,1,25] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_66 : SubRefute (poolFrom 3831) 53687299250 6 1 :=
  permutedLower [10,34,0,16,4,2,7,31,3,13,1,6,8,9,12,14,15,18,19,20,21,22,23,24,11,35,25,17,5,26,27,28,29,30,32,33] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hShared3_3

def dShared3_67 := circuitSearch 54526160050 2952988832 56 32 32 7 [(53687299250,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_67 : SubRefute (poolFrom 3831) 54526160050 7 1 :=
  checkSearchProblem dShared3_67 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_66 (ball_nil)) (by decide +kernel)

def dShared3_68 := circuitSearch 64340868859 4177758440 154 ((((49818267 : ℕ) * 10000000000000000 + 7411641330463157) * 10000000000000000 + 8907307671758811) * 10000000000000000 + 3932098920908832) ((((57553733 : ℕ) * 10000000000000000 + 1156881023551775) * 10000000000000000 + 860882746132370) * 10000000000000000 + 7006779035883682) 11 [(453097179,9), (62277267130,9), (63351013115,10), (29444126427,10), (55616679987,9), (46892321515,9), (61203521145,9), (29444124699,9), (55616683200,9), (46892497643,10), (64340627195,10), (62159822457,10), (63250108090,9), (64340868800,10), (55616683251,10), (990101243,10), (46892497600,9), (44711283305,7), (419534425,7), (28353495066,6), (184595136,6), (45801802410,7), (453097152,7), (28991139867,7), (184550091,6), (989859579,8), (46171077355,8), (104025,6), (990101184,8), (54526160050,8), (11995754496,6)]
namespace GateShared3_68
def roots : List St := ([495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023] : List ℕ).map fun n =>
  let ws := ((dShared3_68.inputs (poolFrom 3831)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dShared3_68.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dShared3_68.starts (poolFrom 3831) = roots :=
  by rfl
def states1 : List St := gateWindow roots 15 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2 : states1.all (dShared3_68.rejects 11 1) = true :=
  checkNextSearch dShared3_68 8 1 states1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states3 : List St := gateWindow roots 29 1
def states4 : List St := dShared3_68.binKids 10 1 states3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states4.all (dShared3_68.rejects 10 1) = true :=
  by
    refine gateCombine states4 _ [2,2,1,4] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states3.all (dShared3_68.rejects 11 1) = true :=
  checkNextSearch dShared3_68 8 1 states3 (by decide +kernel) part5 (by decide +kernel)
def states7 : List St := gateWindow roots 35 1
def states8 : List St := dShared3_68.binKids 10 1 states7
def states9 : List St := gateWindow states8 1 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part10 : states9.all (dShared3_68.rejects 10 1) = true :=
  checkNextSearch dShared3_68 7 1 states9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part11 : states8.all (dShared3_68.rejects 10 1) = true :=
  by
    refine gateCombine states8 _ [1,1,3,1,1,4,5,6,3] ⟨?_,part10,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part12 : states7.all (dShared3_68.rejects 11 1) = true :=
  checkNextSearch dShared3_68 8 1 states7 (by decide +kernel) part11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part13 : roots.all (dShared3_68.rejects 11 1) = true :=
  by
    refine gateCombine roots _ [5,1,2,1,2,1,3,1,1,5,5,1,1,1,1,1,1,1,1,1] ⟨?_,?_,?_,?_,?_,?_,?_,part2,?_,?_,?_,?_,?_,part6,?_,?_,?_,?_,?_,part12,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dShared3_68.starts (poolFrom 3831)).all (dShared3_68.rejects 11 1) = true :=
  by rw [enumerated]; exact part13
end GateShared3_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hShared3_68 : SubRefute (poolFrom 3831) 64340868859 11 1 :=
  checkSearchProblem dShared3_68 (poolFrom 3831) (by decide +kernel) (ball_cons hShared3_13 (ball_cons hShared3_14 (ball_cons hShared3_26 (ball_cons hShared3_25 (ball_cons hShared3_27 (ball_cons hShared3_34 (ball_cons hShared3_35 (ball_cons hShared3_12 (ball_cons hShared3_36 (ball_cons hShared3_50 (ball_cons hShared3_55 (ball_cons hShared3_63 (ball_cons hShared3_51 (ball_cons hShared3_64 (ball_cons hShared3_65 (ball_cons hShared3_62 (ball_cons hShared3_33 (ball_cons hShared3_44 (ball_cons hShared3_20 (ball_cons hShared3_7 (ball_cons hShared3_0 (ball_cons hShared3_45 (ball_cons hShared3_24 (ball_cons hShared3_6 (ball_cons hShared3_23 (ball_cons hShared3_52 (ball_cons hShared3_38 (ball_cons hShared3_16 (ball_cons hShared3_57 (ball_cons hShared3_67 (ball_cons hShared3_1 (ball_nil)))))))))))))))))))))))))))))))) GateShared3_68.verified

lemma emptyRowCommon : SubRefute (poolFrom 3831) 64340868859 11 1 := hShared3_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_0 : SubRefute (poolFrom 3767) 11998638080 7 1 :=
  checkedSmall (poolFrom 3767) 11998638080 3372253184 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_1 : SubRefute (poolFrom 3767) 15179385 8 1 :=
  checkedSmall (poolFrom 3767) 15179385 231528 63 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_2 : SubRefute (poolFrom 3767) 52626398272 7 1 :=
  checkedSmall (poolFrom 3767) 52626398272 1073940544 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_3 : SubRefute (poolFrom 3767) 44034165353 7 1 :=
  checkedSmall (poolFrom 3767) 44034165353 1073743976 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_4 : SubRefute (poolFrom 3767) 323826880 7 1 :=
  checkedSmall (poolFrom 3767) 323826880 285278400 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_5 : SubRefute (poolFrom 3767) 55629840435 8 1 :=
  checkedSmall (poolFrom 3767) 55629840435 4043309088 60 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_6 : SubRefute (poolFrom 3767) 26850201625 6 1 :=
  checkedSmall (poolFrom 3767) 26850201625 1073840136 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_7 : SubRefute (poolFrom 3767) 187433675 7 1 :=
  checkedSmall (poolFrom 3767) 187433675 150995144 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_8 : SubRefute (poolFrom 3767) 44034333248 7 1 :=
  checkedSmall (poolFrom 3767) 44034333248 1073907776 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_9 : SubRefute (poolFrom 3767) 38177341440 5 1 :=
  checkedSmall (poolFrom 3767) 38177341440 3774873600 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_10 : SubRefute (poolFrom 3767) 61218459648 5 1 :=
  checkedSmall (poolFrom 3767) 61218459648 1073971200 32 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_11 : SubRefute (poolFrom 3767) 38177484800 7 1 :=
  checkedSmall (poolFrom 3767) 38177484800 3775004672 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_12 : SubRefute (poolFrom 3767) 6657625 6 1 :=
  checkedSmall (poolFrom 3767) 6657625 98376 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_13 : SubRefute (poolFrom 3767) 27269529625 5 1 :=
  checkedSmall (poolFrom 3767) 27269529625 1493172232 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_14 : SubRefute (poolFrom 3767) 323749056 5 1 :=
  checkedSmall (poolFrom 3767) 323749056 285212864 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_15 : SubRefute (poolFrom 3767) 187478720 7 1 :=
  checkedSmall (poolFrom 3767) 187478720 151027904 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_16 : SubRefute (poolFrom 3767) 11998593035 7 1 :=
  checkedSmall (poolFrom 3767) 11998593035 3372220424 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_17 : SubRefute (poolFrom 3767) 20724920320 7 1 :=
  checkedSmall (poolFrom 3767) 20724920320 3506503680 35 7 (by decide +kernel)

def dSpecial3767_18 := circuitSearch 64356335355 4177758440 224 (((1 : ℕ) * 10000000000000000 + 6483482090586754) * 10000000000000000 + 3762872899340320) (((1 : ℕ) * 10000000000000000 + 9059030096722319) * 10000000000000000 + 3306013491419429) 13 [(11998638080,8), (15179385,9), (52626398272,8), (44034165353,8), (323826880,8), (55629840435,9), (26850201625,7), (187433675,8), (44034333248,8), (38177341440,6), (61218459648,6), (38177484800,8), (6657625,7), (27269529625,6), (323749056,6), (187478720,8), (11998593035,8), (20724920320,8)]
namespace GateSpecial3767_18
def roots : List St := ([511] : List ℕ).map fun n =>
  let ws := ((dSpecial3767_18.inputs (poolFrom 3767)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dSpecial3767_18.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dSpecial3767_18.starts (poolFrom 3767) = roots :=
  by rfl
def states1 : List St := dSpecial3767_18.binKids 12 1 roots
def states3 : List St := gateWindow states1 1 1
def states4 : List St := dSpecial3767_18.binKids 11 1 states3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part11 : states4.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states4 _ [2,1,3,4,5,10] ⟨?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states12 : List St := dSpecial3767_18.notKids 11 states3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part13 : states12.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part14 : states3.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states3 (by decide +kernel) part11 part13
def states17 : List St := gateWindow states1 6 1
def states18 : List St := dSpecial3767_18.binKids 11 1 states17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part21 : states18.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states18 _ [7,10] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states22 : List St := dSpecial3767_18.notKids 11 states17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part23 : states22.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part24 : states17.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states17 (by decide +kernel) part21 part23
def states26 : List St := gateWindow states1 9 1
def states27 : List St := dSpecial3767_18.binKids 11 1 states26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part35 : states27.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states27 _ [1,1,1,8,5,14,4] ⟨?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states36 : List St := dSpecial3767_18.notKids 11 states26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part37 : states36.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part38 : states26.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states26 (by decide +kernel) part35 part37
def states42 : List St := gateWindow states1 15 1
def states43 : List St := dSpecial3767_18.binKids 11 1 states42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part50 : states43.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states43 _ [2,1,4,4,5,9] ⟨?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states51 : List St := dSpecial3767_18.notKids 11 states42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part52 : states51.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part53 : states42.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states42 (by decide +kernel) part50 part52
def states55 : List St := gateWindow states1 17 1
def states56 : List St := dSpecial3767_18.binKids 11 1 states55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part65 : states56.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states56 _ [1,1,7,3,2,2,4,2] ⟨?_,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states66 : List St := dSpecial3767_18.notKids 11 states55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part67 : states66.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part68 : states55.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states55 (by decide +kernel) part65 part67
def states70 : List St := gateWindow states1 19 1
def states71 : List St := dSpecial3767_18.binKids 11 1 states70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part75 : states71.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states71 _ [5,6,4] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part76 : states70.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states70 (by decide +kernel) part75 (by decide +kernel)
def states80 : List St := gateWindow states1 23 1
def states81 : List St := dSpecial3767_18.binKids 11 1 states80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part88 : states81.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states81 _ [1,1,1,5,4,7] ⟨?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states89 : List St := dSpecial3767_18.notKids 11 states80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part90 : states89.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part91 : states80.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states80 (by decide +kernel) part88 part90
def states97 : List St := gateWindow states1 32 1
def states98 : List St := dSpecial3767_18.binKids 11 1 states97
def states99 : List St := gateWindow states98 0 1
def states100 : List St := dSpecial3767_18.binKids 10 1 states99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part103 : states100.all (dSpecial3767_18.rejects 10 1) = true :=
  by
    refine gateCombine states100 _ [9,15] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states104 : List St := dSpecial3767_18.notKids 10 states99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part105 : states104.all (dSpecial3767_18.rejects 10 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part106 : states99.all (dSpecial3767_18.rejects 11 1) = true :=
  checkNextSearch dSpecial3767_18 8 1 states99 (by decide +kernel) part103 part105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part113 : states98.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states98 _ [1,2,1,1,9,6,15] ⟨part106,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states114 : List St := dSpecial3767_18.notKids 11 states97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part115 : states114.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part116 : states97.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states97 (by decide +kernel) part113 part115
def states118 : List St := gateWindow states1 37 1
def states119 : List St := dSpecial3767_18.binKids 11 1 states118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part122 : states119.all (dSpecial3767_18.rejects 11 1) = true :=
  by
    refine gateCombine states119 _ [3,10] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states123 : List St := dSpecial3767_18.notKids 11 states118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part124 : states123.all (dSpecial3767_18.rejects 11 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part125 : states118.all (dSpecial3767_18.rejects 12 1) = true :=
  checkNextSearch dSpecial3767_18 9 1 states118 (by decide +kernel) part122 part124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part129 : states1.all (dSpecial3767_18.rejects 12 1) = true :=
  by
    refine gateCombine states1 _ [1,1,2,2,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,4,1,2,7,13] ⟨?_,part14,?_,?_,part24,?_,part38,?_,?_,?_,part53,?_,part68,?_,part76,?_,?_,?_,part91,?_,?_,?_,?_,?_,part116,?_,part125,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states130 : List St := dSpecial3767_18.notKids 12 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part131 : states130.all (dSpecial3767_18.rejects 12 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part132 : roots.all (dSpecial3767_18.rejects 13 1) = true :=
  checkNextSearch dSpecial3767_18 10 1 roots (by decide +kernel) part129 part131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dSpecial3767_18.starts (poolFrom 3767)).all (dSpecial3767_18.rejects 13 1) = true :=
  by rw [enumerated]; exact part132
end GateSpecial3767_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSpecial3767_18 : SubRefute (poolFrom 3767) 64356335355 13 1 :=
  checkSearchProblem dSpecial3767_18 (poolFrom 3767) (by decide +kernel) (ball_cons hSpecial3767_0 (ball_cons hSpecial3767_1 (ball_cons hSpecial3767_2 (ball_cons hSpecial3767_3 (ball_cons hSpecial3767_4 (ball_cons hSpecial3767_5 (ball_cons hSpecial3767_6 (ball_cons hSpecial3767_7 (ball_cons hSpecial3767_8 (ball_cons hSpecial3767_9 (ball_cons hSpecial3767_10 (ball_cons hSpecial3767_11 (ball_cons hSpecial3767_12 (ball_cons hSpecial3767_13 (ball_cons hSpecial3767_14 (ball_cons hSpecial3767_15 (ball_cons hSpecial3767_16 (ball_cons hSpecial3767_17 (ball_nil))))))))))))))))))) GateSpecial3767_18.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma specialRoot : canonicalBlocked 64356335355 13 ((poolFrom 3767).map (· &&& 64356335355)) :=
  canonicalOnRestriction 64356335355 64356335355 13 13 (poolFrom 3767) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hSpecial3767_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_0 : SubRefute (poolFrom 1783) 10750569 5 1 :=
  checkedSmall (poolFrom 1783) 10750569 2152 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_1 : SubRefute (poolFrom 1783) 10918464 5 1 :=
  checkedSmall (poolFrom 1783) 10918464 165952 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_2 : SubRefute (poolFrom 1783) 13048896 5 1 :=
  checkedSmall (poolFrom 1783) 13048896 198720 20 5 (by decide +kernel)

def dReduced1783_2807_3319_3703_3 := circuitSearch 15179385 231528 63 133152 145635 9 [(10750569,6), (10918464,6), (13048896,6)]
namespace GateReduced1783_2807_3319_3703_3
def roots : List St := ([63] : List ℕ).map fun n =>
  let ws := ((dReduced1783_2807_3319_3703_3.inputs (poolFrom 1783)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dReduced1783_2807_3319_3703_3.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dReduced1783_2807_3319_3703_3.starts (poolFrom 1783) = roots :=
  by rfl
def states1 : List St := dReduced1783_2807_3319_3703_3.binKids 8 1 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7 : states1.all (dReduced1783_2807_3319_3703_3.rejects 8 1) = true :=
  by
    refine gateCombine states1 _ [5,5,6,4,15] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states8 : List St := dReduced1783_2807_3319_3703_3.notKids 8 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : states8.all (dReduced1783_2807_3319_3703_3.rejects 8 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part10 : roots.all (dReduced1783_2807_3319_3703_3.rejects 9 1) = true :=
  checkNextSearch dReduced1783_2807_3319_3703_3 6 1 roots (by decide +kernel) part7 part9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dReduced1783_2807_3319_3703_3.starts (poolFrom 1783)).all (dReduced1783_2807_3319_3703_3.rejects 9 1) = true :=
  by rw [enumerated]; exact part10
end GateReduced1783_2807_3319_3703_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_3 : SubRefute (poolFrom 1783) 15179385 9 1 :=
  checkSearchProblem dReduced1783_2807_3319_3703_3 (poolFrom 1783) (by decide +kernel) (ball_cons hReduced1783_2807_3319_3703_0 (ball_cons hReduced1783_2807_3319_3703_1 (ball_cons hReduced1783_2807_3319_3703_2 (ball_nil)))) GateReduced1783_2807_3319_3703_3.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduce_1783 : canonicalBlocked 64356335355 12 ((poolFrom 1783).map (· &&& 64356335355)) :=
  canonicalOnRestriction 64356335355 15179385 12 9 (poolFrom 1783) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hReduced1783_2807_3319_3703_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_4 : SubRefute (poolFrom 2807) 20724920320 7 1 :=
  checkedSmall (poolFrom 2807) 20724920320 3506503680 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_5 : SubRefute (poolFrom 2807) 323826880 7 1 :=
  checkedSmall (poolFrom 2807) 323826880 285278400 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_6 : SubRefute (poolFrom 2807) 54539062400 6 1 :=
  checkedSmall (poolFrom 2807) 54539062400 2952792192 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_7 : SubRefute (poolFrom 2807) 54774414528 7 1 :=
  checkedSmall (poolFrom 2807) 54774414528 3221424320 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_8 : SubRefute (poolFrom 2807) 53700406400 6 1 :=
  checkedSmall (poolFrom 2807) 53700406400 2147682432 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_9 : SubRefute (poolFrom 2807) 52626398272 6 1 :=
  checkedSmall (poolFrom 2807) 52626398272 1073940544 35 6 (by decide +kernel)

def dReduced1783_2807_3319_3703_10 := circuitSearch 55630052544 4043507904 100 34905131040 38177224866 10 [(20724920320,8), (323826880,8), (54539062400,7), (54774414528,8), (53700406400,7), (52626398272,7)]
namespace GateReduced1783_2807_3319_3703_10
def roots : List St := ([127] : List ℕ).map fun n =>
  let ws := ((dReduced1783_2807_3319_3703_10.inputs (poolFrom 2807)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dReduced1783_2807_3319_3703_10.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dReduced1783_2807_3319_3703_10.starts (poolFrom 2807) = roots :=
  by rfl
def states1 : List St := dReduced1783_2807_3319_3703_10.binKids 9 1 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states1.all (dReduced1783_2807_3319_3703_10.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [2,7,6,5] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states7 : List St := dReduced1783_2807_3319_3703_10.notKids 9 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part8 : states7.all (dReduced1783_2807_3319_3703_10.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part9 : roots.all (dReduced1783_2807_3319_3703_10.rejects 10 1) = true :=
  checkNextSearch dReduced1783_2807_3319_3703_10 7 1 roots (by decide +kernel) part6 part8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dReduced1783_2807_3319_3703_10.starts (poolFrom 2807)).all (dReduced1783_2807_3319_3703_10.rejects 10 1) = true :=
  by rw [enumerated]; exact part9
end GateReduced1783_2807_3319_3703_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_10 : SubRefute (poolFrom 2807) 55630052544 10 1 :=
  checkSearchProblem dReduced1783_2807_3319_3703_10 (poolFrom 2807) (by decide +kernel) (ball_cons hReduced1783_2807_3319_3703_4 (ball_cons hReduced1783_2807_3319_3703_5 (ball_cons hReduced1783_2807_3319_3703_6 (ball_cons hReduced1783_2807_3319_3703_7 (ball_cons hReduced1783_2807_3319_3703_8 (ball_cons hReduced1783_2807_3319_3703_9 (ball_nil))))))) GateReduced1783_2807_3319_3703_10.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduce_2807 : canonicalBlocked 64356335355 12 ((poolFrom 2807).map (· &&& 64356335355)) :=
  canonicalOnRestriction 64356335355 55630052544 12 10 (poolFrom 2807) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hReduced1783_2807_3319_3703_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_11 : SubRefute (poolFrom 3319) 11998638080 7 1 :=
  checkedSmall (poolFrom 3319) 11998638080 3372253184 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_12 : SubRefute (poolFrom 3319) 187478720 7 1 :=
  checkedSmall (poolFrom 3319) 187478720 151027904 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_13 : SubRefute (poolFrom 3319) 46182349504 7 1 :=
  checkedSmall (poolFrom 3319) 46182349504 3221391552 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_14 : SubRefute (poolFrom 3319) 46903767040 7 1 :=
  checkedSmall (poolFrom 3319) 46903767040 3909255168 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_15 : SubRefute (poolFrom 3319) 11998638784 8 1 :=
  checkedSmall (poolFrom 3319) 11998638784 3372253376 56 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_16 : SubRefute (poolFrom 3319) 44034333248 6 1 :=
  checkedSmall (poolFrom 3319) 44034333248 1073907776 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_17 : SubRefute (poolFrom 3319) 44722199104 7 1 :=
  checkedSmall (poolFrom 3319) 44722199104 1761773632 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_18 : SubRefute (poolFrom 3319) 45812984448 7 1 :=
  checkedSmall (poolFrom 3319) 45812984448 2818738304 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_19 : SubRefute (poolFrom 3319) 184595136 6 1 :=
  checkedSmall (poolFrom 3319) 184595136 151027904 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_20 : SubRefute (poolFrom 3319) 46903593664 7 1 :=
  checkedSmall (poolFrom 3319) 46903593664 3909093568 64 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_21 : SubRefute (poolFrom 3319) 45812812416 6 1 :=
  checkedSmall (poolFrom 3319) 45812812416 2818574464 35 6 (by decide +kernel)

def dReduced1783_2807_3319_3703_22 := circuitSearch 46903769792 3909257408 100 37479099070394009632 40974745742934157474 10 [(11998638080,8), (187478720,8), (46182349504,8), (46903767040,8), (11998638784,9), (44034333248,7), (44722199104,8), (45812984448,8), (184595136,7), (46903593664,8), (45812812416,7)]
namespace GateReduced1783_2807_3319_3703_22
def roots : List St := ([127] : List ℕ).map fun n =>
  let ws := ((dReduced1783_2807_3319_3703_22.inputs (poolFrom 3319)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dReduced1783_2807_3319_3703_22.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dReduced1783_2807_3319_3703_22.starts (poolFrom 3319) = roots :=
  by rfl
def states1 : List St := dReduced1783_2807_3319_3703_22.binKids 9 1 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states1.all (dReduced1783_2807_3319_3703_22.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [3,9,9] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states6 : List St := dReduced1783_2807_3319_3703_22.notKids 9 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7 : states6.all (dReduced1783_2807_3319_3703_22.rejects 9 0) = true :=
  by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part8 : roots.all (dReduced1783_2807_3319_3703_22.rejects 10 1) = true :=
  checkNextSearch dReduced1783_2807_3319_3703_22 7 1 roots (by decide +kernel) part5 part7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dReduced1783_2807_3319_3703_22.starts (poolFrom 3319)).all (dReduced1783_2807_3319_3703_22.rejects 10 1) = true :=
  by rw [enumerated]; exact part8
end GateReduced1783_2807_3319_3703_22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_22 : SubRefute (poolFrom 3319) 46903769792 10 1 :=
  checkSearchProblem dReduced1783_2807_3319_3703_22 (poolFrom 3319) (by decide +kernel) (ball_cons hReduced1783_2807_3319_3703_11 (ball_cons hReduced1783_2807_3319_3703_12 (ball_cons hReduced1783_2807_3319_3703_13 (ball_cons hReduced1783_2807_3319_3703_14 (ball_cons hReduced1783_2807_3319_3703_15 (ball_cons hReduced1783_2807_3319_3703_16 (ball_cons hReduced1783_2807_3319_3703_17 (ball_cons hReduced1783_2807_3319_3703_18 (ball_cons hReduced1783_2807_3319_3703_19 (ball_cons hReduced1783_2807_3319_3703_20 (ball_cons hReduced1783_2807_3319_3703_21 (ball_nil)))))))))))) GateReduced1783_2807_3319_3703_22.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduce_3319 : canonicalBlocked 64356335355 12 ((poolFrom 3319).map (· &&& 64356335355)) :=
  canonicalOnRestriction 64356335355 46903769792 12 10 (poolFrom 3319) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hReduced1783_2807_3319_3703_22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_23 : SubRefute (poolFrom 3703) 45108169386 7 1 :=
  checkedSmall (poolFrom 3703) 45108169386 2147485864 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_24 : SubRefute (poolFrom 3703) 45108341376 7 1 :=
  checkedSmall (poolFrom 3703) 45108341376 2147649664 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_25 : SubRefute (poolFrom 3703) 53700406450 8 1 :=
  checkedSmall (poolFrom 3703) 53700406450 2147682464 54 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_26 : SubRefute (poolFrom 3703) 62292467770 7 1 :=
  checkedSmall (poolFrom 3703) 62292467770 2147713064 60 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_27 : SubRefute (poolFrom 3703) 27924211354 7 1 :=
  checkedSmall (poolFrom 3703) 27924211354 2147582088 50 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_28 : SubRefute (poolFrom 3703) 27924209690 6 1 :=
  checkedSmall (poolFrom 3703) 27924209690 2147581960 32 6 (by decide +kernel)

def dReduced1783_2807_3319_3703_29 := circuitSearch 62292471482 2147715240 96 34905131040 38160439458 10 [(45108169386,8), (45108341376,8), (53700406450,9), (62292467770,8), (27924211354,8), (27924209690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GateReduced1783_2807_3319_3703_29.verified : (dReduced1783_2807_3319_3703_29.starts (poolFrom 3703)).all (dReduced1783_2807_3319_3703_29.rejects 10 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hReduced1783_2807_3319_3703_29 : SubRefute (poolFrom 3703) 62292471482 10 1 :=
  checkSearchProblem dReduced1783_2807_3319_3703_29 (poolFrom 3703) (by decide +kernel) (ball_cons hReduced1783_2807_3319_3703_23 (ball_cons hReduced1783_2807_3319_3703_24 (ball_cons hReduced1783_2807_3319_3703_25 (ball_cons hReduced1783_2807_3319_3703_26 (ball_cons hReduced1783_2807_3319_3703_27 (ball_cons hReduced1783_2807_3319_3703_28 (ball_nil))))))) GateReduced1783_2807_3319_3703_29.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduce_3703 : canonicalBlocked 64356335355 12 ((poolFrom 3703).map (· &&& 64356335355)) :=
  canonicalOnRestriction 64356335355 62292471482 12 10 (poolFrom 3703) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hReduced1783_2807_3319_3703_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_0 : SubRefute (poolFrom 3254) 38177484800 7 1 :=
  checkedSmall (poolFrom 3254) 38177484800 3775004672 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_1 : SubRefute (poolFrom 3254) 323826880 7 1 :=
  checkedSmall (poolFrom 3254) 323826880 285278400 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_2 : SubRefute (poolFrom 3254) 52626398272 7 1 :=
  checkedSmall (poolFrom 3254) 52626398272 1073940544 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_3 : SubRefute (poolFrom 3254) 20724920320 7 1 :=
  checkedSmall (poolFrom 3254) 20724920320 3506503680 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_4 : SubRefute (poolFrom 3254) 55629843648 7 1 :=
  checkedSmall (poolFrom 3254) 55629843648 4043311296 64 7 (by decide +kernel)

def dBridge0_1_2_3_4_5 := circuitSearch 55630052544 4043507904 100 545392672 579479714 10 [(38177484800,8), (323826880,8), (52626398272,8), (20724920320,8), (55629843648,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_5 : canonicalBlocked 55630052544 10 ((poolFrom 3254).map (· &&& 55630052544)) :=
  exactSite dBridge0_1_2_3_4_5 (poolFrom 3254) ((poolFrom 3254).map (· &&& 55630052544)) (by decide +kernel) (ball_cons hBridge0_1_2_3_4_0 (ball_cons hBridge0_1_2_3_4_1 (ball_cons hBridge0_1_2_3_4_2 (ball_cons hBridge0_1_2_3_4_3 (ball_cons hBridge0_1_2_3_4_4 (ball_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma intermediateRoot3254 : canonicalBlocked 55630052544 10 ((poolFrom 3254).map (· &&& 55630052544)) := hBridge0_1_2_3_4_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_6 : SubRefute (poolFrom 3190) 54539267200 8 1 :=
  checkedSmall (poolFrom 3190) 54539267200 2952988800 56 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_7 : SubRefute (poolFrom 3190) 54539062400 7 1 :=
  checkedSmall (poolFrom 3190) 54539062400 2952792192 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_8 : SubRefute (poolFrom 3190) 55629843648 8 1 :=
  checkedSmall (poolFrom 3190) 55629843648 4043311296 64 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_9 : SubRefute (poolFrom 3190) 54526160000 7 1 :=
  checkedSmall (poolFrom 3190) 54526160000 2952988800 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_10 : SubRefute (poolFrom 3190) 55630049280 7 1 :=
  checkedSmall (poolFrom 3190) 55630049280 4043505664 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_11 : SubRefute (poolFrom 3190) 54774414528 7 1 :=
  checkedSmall (poolFrom 3190) 54774414528 3221424320 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_12 : SubRefute (poolFrom 3190) 38177484800 6 1 :=
  checkedSmall (poolFrom 3190) 38177484800 3775004672 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_13 : SubRefute (poolFrom 3190) 323826880 6 1 :=
  checkedSmall (poolFrom 3190) 323826880 285278400 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_14 : SubRefute (poolFrom 3190) 53700406400 6 1 :=
  checkedSmall (poolFrom 3190) 53700406400 2147682432 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_15 : SubRefute (poolFrom 3190) 869219520 7 1 :=
  checkedSmall (poolFrom 3190) 869219520 822282432 64 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_16 : SubRefute (poolFrom 3190) 55616683200 8 1 :=
  checkedSmall (poolFrom 3190) 55616683200 4043507904 60 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_17 : SubRefute (poolFrom 3190) 20724921536 7 1 :=
  checkedSmall (poolFrom 3190) 20724921536 3506503872 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_18 : SubRefute (poolFrom 3190) 38177487040 7 1 :=
  checkedSmall (poolFrom 3190) 38177487040 3775006912 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_19 : SubRefute (poolFrom 3190) 53687299200 6 1 :=
  checkedSmall (poolFrom 3190) 53687299200 2147682432 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_20 : SubRefute (poolFrom 3190) 53448481856 7 1 :=
  checkedSmall (poolFrom 3190) 53448481856 1896024128 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_21 : SubRefute (poolFrom 3190) 54761045184 6 1 :=
  checkedSmall (poolFrom 3190) 54761045184 3221424320 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_22 : SubRefute (poolFrom 3190) 855850176 6 1 :=
  checkedSmall (poolFrom 3190) 855850176 822282432 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_23 : SubRefute (poolFrom 3190) 869010624 5 1 :=
  checkedSmall (poolFrom 3190) 869010624 822085824 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_24 : SubRefute (poolFrom 3190) 38168312000 6 1 :=
  checkedSmall (poolFrom 3190) 38168312000 3775006912 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_25 : SubRefute (poolFrom 3190) 20719940800 6 1 :=
  checkedSmall (poolFrom 3190) 20719940800 3506503872 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_26 : SubRefute (poolFrom 3190) 38177343680 5 1 :=
  checkedSmall (poolFrom 3190) 38177343680 3774875840 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_27 : SubRefute (poolFrom 3190) 318846144 5 1 :=
  checkedSmall (poolFrom 3190) 318846144 285278400 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_28 : SubRefute (poolFrom 3190) 55616679936 6 1 :=
  checkedSmall (poolFrom 3190) 55616679936 4043505664 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_29 : SubRefute (poolFrom 3190) 52626398272 6 1 :=
  checkedSmall (poolFrom 3190) 52626398272 1073940544 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_30 : SubRefute (poolFrom 3190) 54539059200 4 1 :=
  checkedSmall (poolFrom 3190) 54539059200 2952790016 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_31 : SubRefute (poolFrom 3190) 54539264000 5 1 :=
  checkedSmall (poolFrom 3190) 54539264000 2952986624 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_32 : SubRefute (poolFrom 3190) 323749056 4 1 :=
  checkedSmall (poolFrom 3190) 323749056 285212864 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_33 : SubRefute (poolFrom 3190) 20724843712 5 1 :=
  checkedSmall (poolFrom 3190) 20724843712 3506438336 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_34 : SubRefute (poolFrom 3190) 851971200 4 1 :=
  checkedSmall (poolFrom 3190) 851971200 805308544 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_35 : SubRefute (poolFrom 3190) 53700201600 4 1 :=
  checkedSmall (poolFrom 3190) 53700201600 2147485824 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_36 : SubRefute (poolFrom 3190) 13315200 4 1 :=
  checkedSmall (poolFrom 3190) 13315200 198784 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_37 : SubRefute (poolFrom 3190) 53435636800 6 1 :=
  checkedSmall (poolFrom 3190) 53435636800 1896024128 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_38 : SubRefute (poolFrom 3190) 52613553216 5 1 :=
  checkedSmall (poolFrom 3190) 52613553216 1073940544 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_39 : SubRefute (poolFrom 3190) 13581504 4 1 :=
  checkedSmall (poolFrom 3190) 13581504 198848 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_40 : SubRefute (poolFrom 3190) 13048896 4 1 :=
  checkedSmall (poolFrom 3190) 13048896 198720 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_41 : SubRefute (poolFrom 3190) 596523200 4 1 :=
  checkedSmall (poolFrom 3190) 596523200 553781440 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_42 : SubRefute (poolFrom 3190) 54774411264 4 1 :=
  checkedSmall (poolFrom 3190) 54774411264 3221422080 32 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_43 : SubRefute (poolFrom 3190) 20406154432 4 1 :=
  checkedSmall (poolFrom 3190) 20406154432 3221291200 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_44 : SubRefute (poolFrom 3190) 37590282240 3 1 :=
  checkedSmall (poolFrom 3190) 37590282240 3221356544 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_45 : SubRefute (poolFrom 3190) 5059776 3 1 :=
  checkedSmall (poolFrom 3190) 5059776 65728 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_46 : SubRefute (poolFrom 3190) 839068800 4 1 :=
  checkedSmall (poolFrom 3190) 839068800 805505152 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_47 : SubRefute (poolFrom 3190) 20719862976 4 1 :=
  checkedSmall (poolFrom 3190) 20719862976 3506438336 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_48 : SubRefute (poolFrom 3190) 323825664 3 1 :=
  checkedSmall (poolFrom 3190) 323825664 285278208 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_49 : SubRefute (poolFrom 3190) 596520960 3 1 :=
  checkedSmall (poolFrom 3190) 596520960 553779200 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_50 : SubRefute (poolFrom 3190) 37581109440 4 1 :=
  checkedSmall (poolFrom 3190) 37581109440 3221358784 18 4 (by decide +kernel)

def dBridge0_1_2_3_4_51 := circuitSearch 55630052544 4043507904 100 ((((((9 : ℕ) * 10000000000000000 + 6362544257228624) * 10000000000000000 + 5495764834733888) * 10000000000000000 + 3465488129161964) * 10000000000000000 + 9777839871647308) * 10000000000000000 + 4773950994647072) ((((((11 : ℕ) * 10000000000000000 + 1466232336477091) * 10000000000000000 + 2932216539412939) * 10000000000000000 + 4260641766638248) * 10000000000000000 + 405096837562587) * 10000000000000000 + 6266807324186785) 10 [(54539267200,9), (54539062400,8), (55629843648,9), (54526160000,8), (55630049280,8), (54774414528,8), (38177484800,7), (323826880,7), (53700406400,7), (869219520,8), (55616683200,9), (20724921536,8), (38177487040,8), (53687299200,7), (53448481856,8), (54761045184,7), (855850176,7), (869010624,6), (38168312000,7), (20719940800,7), (38177343680,6), (318846144,6), (55616679936,7), (52626398272,7), (54539059200,5), (54539264000,6), (323749056,5), (20724843712,6), (851971200,5), (53700201600,5), (13315200,5), (53435636800,7), (52613553216,6), (13581504,5), (13048896,5), (596523200,5), (54774411264,5), (20406154432,5), (37590282240,4), (5059776,4), (839068800,5), (20719862976,5), (323825664,4), (596520960,4), (37581109440,5)]
namespace GateBridge0_1_2_3_4_51
def roots : List St := [⟨0, dBridge0_1_2_3_4_51.initial - sumC (dBridge0_1_2_3_4_51.inputs (poolFrom 3190)), dBridge0_1_2_3_4_51.inputs (poolFrom 3190)⟩]
def states1 : List St := dBridge0_1_2_3_4_51.binKids 9 1 roots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part2 : states1.all (dBridge0_1_2_3_4_51.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [1,4,6,1,1,1,10,4] ⟨?_,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part3 : roots.all (dBridge0_1_2_3_4_51.rejects 10 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_51 7 1 roots (by decide +kernel) part2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : dBridge0_1_2_3_4_51.rejects 10 1 ⟨0, dBridge0_1_2_3_4_51.initial - sumC (dBridge0_1_2_3_4_51.inputs (poolFrom 3190)), dBridge0_1_2_3_4_51.inputs (poolFrom 3190)⟩ = true :=
  gateSingleton (f := (dBridge0_1_2_3_4_51.rejects 10 1)) part3
end GateBridge0_1_2_3_4_51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_51 : canonicalBlocked 55630052544 10 ((poolFrom 3190).map (· &&& 55630052544)) :=
  exactSite dBridge0_1_2_3_4_51 (poolFrom 3190) ((poolFrom 3190).map (· &&& 55630052544)) (by decide +kernel) (ball_cons hBridge0_1_2_3_4_6 (ball_cons hBridge0_1_2_3_4_7 (ball_cons hBridge0_1_2_3_4_8 (ball_cons hBridge0_1_2_3_4_9 (ball_cons hBridge0_1_2_3_4_10 (ball_cons hBridge0_1_2_3_4_11 (ball_cons hBridge0_1_2_3_4_12 (ball_cons hBridge0_1_2_3_4_13 (ball_cons hBridge0_1_2_3_4_14 (ball_cons hBridge0_1_2_3_4_15 (ball_cons hBridge0_1_2_3_4_16 (ball_cons hBridge0_1_2_3_4_17 (ball_cons hBridge0_1_2_3_4_18 (ball_cons hBridge0_1_2_3_4_19 (ball_cons hBridge0_1_2_3_4_20 (ball_cons hBridge0_1_2_3_4_21 (ball_cons hBridge0_1_2_3_4_22 (ball_cons hBridge0_1_2_3_4_23 (ball_cons hBridge0_1_2_3_4_24 (ball_cons hBridge0_1_2_3_4_25 (ball_cons hBridge0_1_2_3_4_26 (ball_cons hBridge0_1_2_3_4_27 (ball_cons hBridge0_1_2_3_4_28 (ball_cons hBridge0_1_2_3_4_29 (ball_cons hBridge0_1_2_3_4_30 (ball_cons hBridge0_1_2_3_4_31 (ball_cons hBridge0_1_2_3_4_32 (ball_cons hBridge0_1_2_3_4_33 (ball_cons hBridge0_1_2_3_4_34 (ball_cons hBridge0_1_2_3_4_35 (ball_cons hBridge0_1_2_3_4_36 (ball_cons hBridge0_1_2_3_4_37 (ball_cons hBridge0_1_2_3_4_38 (ball_cons hBridge0_1_2_3_4_39 (ball_cons hBridge0_1_2_3_4_40 (ball_cons hBridge0_1_2_3_4_41 (ball_cons hBridge0_1_2_3_4_42 (ball_cons hBridge0_1_2_3_4_43 (ball_cons hBridge0_1_2_3_4_44 (ball_cons hBridge0_1_2_3_4_45 (ball_cons hBridge0_1_2_3_4_46 (ball_cons hBridge0_1_2_3_4_47 (ball_cons hBridge0_1_2_3_4_48 (ball_cons hBridge0_1_2_3_4_49 (ball_cons hBridge0_1_2_3_4_50 (ball_nil)))))))))))))))))))))))))))))))))))))))))))))) GateBridge0_1_2_3_4_51.verified (by decide +kernel) (by decide +kernel)

lemma intermediateRoot3190 : canonicalBlocked 55630052544 10 ((poolFrom 3190).map (· &&& 55630052544)) := hBridge0_1_2_3_4_51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_52 : SubRefute (poolFrom 2294) 54539267200 7 1 :=
  checkedSmall (poolFrom 2294) 54539267200 2952988800 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_53 : SubRefute (poolFrom 2294) 55630049280 7 1 :=
  checkedSmall (poolFrom 2294) 55630049280 4043505664 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_54 : SubRefute (poolFrom 2294) 318846144 6 1 :=
  checkedSmall (poolFrom 2294) 318846144 285278400 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_55 : SubRefute (poolFrom 2294) 53448481856 7 1 :=
  checkedSmall (poolFrom 2294) 53448481856 1896024128 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_56 : SubRefute (poolFrom 2294) 20719939584 6 1 :=
  checkedSmall (poolFrom 2294) 20719939584 3506503680 20 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_57 : SubRefute (poolFrom 2294) 53700406400 6 1 :=
  checkedSmall (poolFrom 2294) 53700406400 2147682432 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_58 : SubRefute (poolFrom 2294) 52626398272 6 1 :=
  checkedSmall (poolFrom 2294) 52626398272 1073940544 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_59 : SubRefute (poolFrom 2294) 54539062400 6 1 :=
  checkedSmall (poolFrom 2294) 54539062400 2952792192 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_60 : SubRefute (poolFrom 2294) 55616683200 8 1 :=
  checkedSmall (poolFrom 2294) 55616683200 4043507904 60 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_61 : SubRefute (poolFrom 2294) 54761045184 6 1 :=
  checkedSmall (poolFrom 2294) 54761045184 3221424320 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_62 : SubRefute (poolFrom 2294) 53435636800 6 1 :=
  checkedSmall (poolFrom 2294) 53435636800 1896024128 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_63 : SubRefute (poolFrom 2294) 38177487040 7 1 :=
  checkedSmall (poolFrom 2294) 38177487040 3775006912 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_64 : SubRefute (poolFrom 2294) 855850176 6 1 :=
  checkedSmall (poolFrom 2294) 855850176 822282432 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_65 : SubRefute (poolFrom 2294) 852176000 5 1 :=
  checkedSmall (poolFrom 2294) 852176000 805505152 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_66 : SubRefute (poolFrom 2294) 55616679936 6 1 :=
  checkedSmall (poolFrom 2294) 55616679936 4043505664 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_67 : SubRefute (poolFrom 2294) 52613553216 5 1 :=
  checkedSmall (poolFrom 2294) 52613553216 1073940544 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_68 : SubRefute (poolFrom 2294) 53687299200 5 1 :=
  checkedSmall (poolFrom 2294) 53687299200 2147682432 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_69 : SubRefute (poolFrom 2294) 54526160000 6 1 :=
  checkedSmall (poolFrom 2294) 54526160000 2952988800 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_70 : SubRefute (poolFrom 2294) 20406153216 4 1 :=
  checkedSmall (poolFrom 2294) 20406153216 3221291008 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_71 : SubRefute (poolFrom 2294) 5059776 4 1 :=
  checkedSmall (poolFrom 2294) 5059776 65728 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_72 : SubRefute (poolFrom 2294) 54525955200 5 1 :=
  checkedSmall (poolFrom 2294) 54525955200 2952792192 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_73 : SubRefute (poolFrom 2294) 851971200 4 1 :=
  checkedSmall (poolFrom 2294) 851971200 805308544 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_74 : SubRefute (poolFrom 2294) 323749056 4 1 :=
  checkedSmall (poolFrom 2294) 323749056 285212864 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_75 : SubRefute (poolFrom 2294) 13581504 5 1 :=
  checkedSmall (poolFrom 2294) 13581504 198848 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_76 : SubRefute (poolFrom 2294) 13048896 4 1 :=
  checkedSmall (poolFrom 2294) 13048896 198720 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_77 : SubRefute (poolFrom 2294) 323825664 4 1 :=
  checkedSmall (poolFrom 2294) 323825664 285278208 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_78 : SubRefute (poolFrom 2294) 13315200 4 1 :=
  checkedSmall (poolFrom 2294) 13315200 198784 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_79 : SubRefute (poolFrom 2294) 20719862976 4 1 :=
  checkedSmall (poolFrom 2294) 20719862976 3506438336 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_80 : SubRefute (poolFrom 2294) 38168309760 5 1 :=
  checkedSmall (poolFrom 2294) 38168309760 3775004672 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_81 : SubRefute (poolFrom 2294) 53435633664 4 1 :=
  checkedSmall (poolFrom 2294) 53435633664 1896022016 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_82 : SubRefute (poolFrom 2294) 38177341440 4 1 :=
  checkedSmall (poolFrom 2294) 38177341440 3774873600 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_83 : SubRefute (poolFrom 2294) 869010624 4 1 :=
  checkedSmall (poolFrom 2294) 869010624 822085824 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_84 : SubRefute (poolFrom 2294) 52626197568 3 1 :=
  checkedSmall (poolFrom 2294) 52626197568 1073743936 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_85 : SubRefute (poolFrom 2294) 53700403200 3 1 :=
  checkedSmall (poolFrom 2294) 53700403200 2147680256 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_86 : SubRefute (poolFrom 2294) 52626395136 3 1 :=
  checkedSmall (poolFrom 2294) 52626395136 1073938432 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_87 : SubRefute (poolFrom 2294) 54539059200 3 1 :=
  checkedSmall (poolFrom 2294) 54539059200 2952790016 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_88 : SubRefute (poolFrom 2294) 53700201600 3 1 :=
  checkedSmall (poolFrom 2294) 53700201600 2147485824 18 3 (by decide +kernel)

def dBridge0_1_2_3_4_89 := circuitSearch 55630052544 4043507904 100 (((((342 : ℕ) * 10000000000000000 + 3485291066747910) * 10000000000000000 + 4339066777167784) * 10000000000000000 + 9823963738698927) * 10000000000000000 + 9045219506063392) (((((406 : ℕ) * 10000000000000000 + 5388783042126234) * 10000000000000000 + 135164085344228) * 10000000000000000 + 6311161738223108) * 10000000000000000 + 1749992050407586) 10 [(54539267200,8), (55630049280,8), (318846144,7), (53448481856,8), (20719939584,7), (53700406400,7), (52626398272,7), (54539062400,7), (55616683200,9), (54761045184,7), (53435636800,7), (38177487040,8), (855850176,7), (852176000,6), (55616679936,7), (52613553216,6), (53687299200,6), (54526160000,7), (20406153216,5), (5059776,5), (54525955200,6), (851971200,5), (323749056,5), (13581504,6), (13048896,5), (323825664,5), (13315200,5), (20719862976,5), (38168309760,6), (53435633664,5), (38177341440,5), (869010624,5), (52626197568,4), (53700403200,4), (52626395136,4), (54539059200,4), (53700201600,4)]
namespace GateBridge0_1_2_3_4_89
def roots : List St := [⟨0, dBridge0_1_2_3_4_89.initial - sumC (dBridge0_1_2_3_4_89.inputs (poolFrom 2294)), dBridge0_1_2_3_4_89.inputs (poolFrom 2294)⟩]
def states1 : List St := dBridge0_1_2_3_4_89.binKids 9 1 roots
def states2 : List St := gateWindow states1 7 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part3 : states2.all (dBridge0_1_2_3_4_89.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_89 6 1 states2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states4 : List St := gateWindow states1 19 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states4.all (dBridge0_1_2_3_4_89.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_89 6 1 states4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part6 : states1.all (dBridge0_1_2_3_4_89.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [1,1,2,1,2,1,2,1,1,3,2,1,1,1,6,1,7,1,1,1,6] ⟨?_,?_,?_,?_,?_,part3,?_,?_,?_,?_,?_,?_,?_,part5,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part7 : roots.all (dBridge0_1_2_3_4_89.rejects 10 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_89 7 1 roots (by decide +kernel) part6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : dBridge0_1_2_3_4_89.rejects 10 1 ⟨0, dBridge0_1_2_3_4_89.initial - sumC (dBridge0_1_2_3_4_89.inputs (poolFrom 2294)), dBridge0_1_2_3_4_89.inputs (poolFrom 2294)⟩ = true :=
  gateSingleton (f := (dBridge0_1_2_3_4_89.rejects 10 1)) part7
end GateBridge0_1_2_3_4_89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_89 : canonicalBlocked 55630052544 10 ((poolFrom 2294).map (· &&& 55630052544)) :=
  exactSite dBridge0_1_2_3_4_89 (poolFrom 2294) ((poolFrom 2294).map (· &&& 55630052544)) (by decide +kernel) (ball_cons hBridge0_1_2_3_4_52 (ball_cons hBridge0_1_2_3_4_53 (ball_cons hBridge0_1_2_3_4_54 (ball_cons hBridge0_1_2_3_4_55 (ball_cons hBridge0_1_2_3_4_56 (ball_cons hBridge0_1_2_3_4_57 (ball_cons hBridge0_1_2_3_4_58 (ball_cons hBridge0_1_2_3_4_59 (ball_cons hBridge0_1_2_3_4_60 (ball_cons hBridge0_1_2_3_4_61 (ball_cons hBridge0_1_2_3_4_62 (ball_cons hBridge0_1_2_3_4_63 (ball_cons hBridge0_1_2_3_4_64 (ball_cons hBridge0_1_2_3_4_65 (ball_cons hBridge0_1_2_3_4_66 (ball_cons hBridge0_1_2_3_4_67 (ball_cons hBridge0_1_2_3_4_68 (ball_cons hBridge0_1_2_3_4_69 (ball_cons hBridge0_1_2_3_4_70 (ball_cons hBridge0_1_2_3_4_71 (ball_cons hBridge0_1_2_3_4_72 (ball_cons hBridge0_1_2_3_4_73 (ball_cons hBridge0_1_2_3_4_74 (ball_cons hBridge0_1_2_3_4_75 (ball_cons hBridge0_1_2_3_4_76 (ball_cons hBridge0_1_2_3_4_77 (ball_cons hBridge0_1_2_3_4_78 (ball_cons hBridge0_1_2_3_4_79 (ball_cons hBridge0_1_2_3_4_80 (ball_cons hBridge0_1_2_3_4_81 (ball_cons hBridge0_1_2_3_4_82 (ball_cons hBridge0_1_2_3_4_83 (ball_cons hBridge0_1_2_3_4_84 (ball_cons hBridge0_1_2_3_4_85 (ball_cons hBridge0_1_2_3_4_86 (ball_cons hBridge0_1_2_3_4_87 (ball_cons hBridge0_1_2_3_4_88 (ball_nil)))))))))))))))))))))))))))))))))))))) GateBridge0_1_2_3_4_89.verified (by decide +kernel) (by decide +kernel)

lemma intermediateRoot2294 : canonicalBlocked 55630052544 10 ((poolFrom 2294).map (· &&& 55630052544)) := hBridge0_1_2_3_4_89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_90 : SubRefute (poolFrom 1270) 38177487040 8 1 :=
  checkedSmall (poolFrom 1270) 38177487040 3775006912 56 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_91 : SubRefute (poolFrom 1270) 53448481856 8 1 :=
  checkedSmall (poolFrom 1270) 53448481856 1896024128 56 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_92 : SubRefute (poolFrom 1270) 38177484800 7 1 :=
  checkedSmall (poolFrom 1270) 38177484800 3775004672 35 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_93 : SubRefute (poolFrom 1270) 54774414528 8 1 :=
  checkedSmall (poolFrom 1270) 54774414528 3221424320 63 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_94 : SubRefute (poolFrom 1270) 13315200 5 1 :=
  checkedSmall (poolFrom 1270) 13315200 198784 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_95 : SubRefute (poolFrom 1270) 851971200 5 1 :=
  checkedSmall (poolFrom 1270) 851971200 805308544 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_96 : SubRefute (poolFrom 1270) 855850176 6 1 :=
  checkedSmall (poolFrom 1270) 855850176 822282432 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_97 : SubRefute (poolFrom 1270) 20724921536 7 1 :=
  checkedSmall (poolFrom 1270) 20724921536 3506503872 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_98 : SubRefute (poolFrom 1270) 53448281152 4 1 :=
  checkedSmall (poolFrom 1270) 53448281152 1895827520 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_99 : SubRefute (poolFrom 1270) 54539059200 3 1 :=
  checkedSmall (poolFrom 1270) 54539059200 2952790016 18 3 (by decide +kernel)

def dBridge0_1_2_3_4_100 := circuitSearch 55630052544 4043507904 100 585610922974906400 695113695529150561 10 [(38177487040,9), (53448481856,9), (38177484800,8), (54774414528,9), (13315200,6), (851971200,6), (855850176,7), (20724921536,8), (53448281152,5), (54539059200,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_100 : canonicalBlocked 55630052544 10 ((poolFrom 1270).map (· &&& 55630052544)) :=
  exactSite dBridge0_1_2_3_4_100 (poolFrom 1270) ((poolFrom 1270).map (· &&& 55630052544)) (by decide +kernel) (ball_cons hBridge0_1_2_3_4_90 (ball_cons hBridge0_1_2_3_4_91 (ball_cons hBridge0_1_2_3_4_92 (ball_cons hBridge0_1_2_3_4_93 (ball_cons hBridge0_1_2_3_4_94 (ball_cons hBridge0_1_2_3_4_95 (ball_cons hBridge0_1_2_3_4_96 (ball_cons hBridge0_1_2_3_4_97 (ball_cons hBridge0_1_2_3_4_98 (ball_cons hBridge0_1_2_3_4_99 (ball_nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma intermediateRoot1270 : canonicalBlocked 55630052544 10 ((poolFrom 1270).map (· &&& 55630052544)) := hBridge0_1_2_3_4_100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_101 : SubRefute (poolFrom 3318) 55630049280 7 1 :=
  checkedSmall (poolFrom 3318) 55630049280 4043505664 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_102 : SubRefute (poolFrom 3318) 54774414528 7 1 :=
  checkedSmall (poolFrom 3318) 54774414528 3221424320 63 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_103 : SubRefute (poolFrom 3318) 20724920320 6 1 :=
  checkedSmall (poolFrom 3318) 20724920320 3506503680 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_104 : SubRefute (poolFrom 3318) 323826880 6 1 :=
  checkedSmall (poolFrom 3318) 323826880 285278400 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_105 : SubRefute (poolFrom 3318) 38177484800 6 1 :=
  checkedSmall (poolFrom 3318) 38177484800 3775004672 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_106 : SubRefute (poolFrom 3318) 55629843648 7 1 :=
  checkedSmall (poolFrom 3318) 55629843648 4043311296 64 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_107 : SubRefute (poolFrom 3318) 20724921536 7 1 :=
  checkedSmall (poolFrom 3318) 20724921536 3506503872 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_108 : SubRefute (poolFrom 3318) 54539267200 7 1 :=
  checkedSmall (poolFrom 3318) 54539267200 2952988800 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_109 : SubRefute (poolFrom 3318) 53448481856 7 1 :=
  checkedSmall (poolFrom 3318) 53448481856 1896024128 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_110 : SubRefute (poolFrom 3318) 53700406400 6 1 :=
  checkedSmall (poolFrom 3318) 53700406400 2147682432 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_111 : SubRefute (poolFrom 3318) 54539062400 6 1 :=
  checkedSmall (poolFrom 3318) 54539062400 2952792192 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_112 : SubRefute (poolFrom 3318) 38177487040 7 1 :=
  checkedSmall (poolFrom 3318) 38177487040 3775006912 56 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_113 : SubRefute (poolFrom 3318) 52626398272 6 1 :=
  checkedSmall (poolFrom 3318) 52626398272 1073940544 35 6 (by decide +kernel)

def dBridge0_1_2_3_4_114 := circuitSearch 55616683200 4043507904 60 0 0 8 []
namespace GateBridge0_1_2_3_4_114
def roots : List St := ([119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255] : List ℕ).map fun n =>
  let ws := ((dBridge0_1_2_3_4_114.inputs (poolFrom 3318)).zipIdx.filter (fun p => n.testBit p.2)).map Prod.fst
  ⟨0, dBridge0_1_2_3_4_114.initial - sumC ws, ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : dBridge0_1_2_3_4_114.starts (poolFrom 3318) = roots :=
  by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part1 : roots.all (dBridge0_1_2_3_4_114.rejects 8 1) = true :=
  by
    refine gateCombine roots _ [5,2,5,13] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : (dBridge0_1_2_3_4_114.starts (poolFrom 3318)).all (dBridge0_1_2_3_4_114.rejects 8 1) = true :=
  by rw [enumerated]; exact part1
end GateBridge0_1_2_3_4_114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_114 : SubRefute (poolFrom 3318) 55616683200 8 1 :=
  checkSearchProblem dBridge0_1_2_3_4_114 (poolFrom 3318) (by decide +kernel) (ball_nil) GateBridge0_1_2_3_4_114.verified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_115 : SubRefute (poolFrom 3318) 869219520 7 1 :=
  checkedSmall (poolFrom 3318) 869219520 822282432 64 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_116 : SubRefute (poolFrom 3318) 55616474304 6 1 :=
  checkedSmall (poolFrom 3318) 55616474304 4043311296 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_117 : SubRefute (poolFrom 3318) 835132480 5 1 :=
  checkedSmall (poolFrom 3318) 835132480 822282304 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_118 : SubRefute (poolFrom 3318) 855850176 6 1 :=
  checkedSmall (poolFrom 3318) 855850176 822282432 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_119 : SubRefute (poolFrom 3318) 54526160000 6 1 :=
  checkedSmall (poolFrom 3318) 54526160000 2952988800 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_120 : SubRefute (poolFrom 3318) 20719939584 5 1 :=
  checkedSmall (poolFrom 3318) 20719939584 3506503680 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_121 : SubRefute (poolFrom 3318) 55616679936 6 1 :=
  checkedSmall (poolFrom 3318) 55616679936 4043505664 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_122 : SubRefute (poolFrom 3318) 20719940800 6 1 :=
  checkedSmall (poolFrom 3318) 20719940800 3506503872 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_123 : SubRefute (poolFrom 3318) 38168312000 6 1 :=
  checkedSmall (poolFrom 3318) 38168312000 3775006912 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_124 : SubRefute (poolFrom 3318) 38177341440 4 1 :=
  checkedSmall (poolFrom 3318) 38177341440 3774873600 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_125 : SubRefute (poolFrom 3318) 869010624 5 1 :=
  checkedSmall (poolFrom 3318) 869010624 822085824 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_126 : SubRefute (poolFrom 3318) 54761045184 6 1 :=
  checkedSmall (poolFrom 3318) 54761045184 3221424320 35 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_127 : SubRefute (poolFrom 3318) 13048896 4 1 :=
  checkedSmall (poolFrom 3318) 13048896 198720 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_128 : SubRefute (poolFrom 3318) 20724842496 4 1 :=
  checkedSmall (poolFrom 3318) 20724842496 3506438144 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_129 : SubRefute (poolFrom 3318) 852176000 5 1 :=
  checkedSmall (poolFrom 3318) 852176000 805505152 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_130 : SubRefute (poolFrom 3318) 53435636800 6 1 :=
  checkedSmall (poolFrom 3318) 53435636800 1896024128 32 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_131 : SubRefute (poolFrom 3318) 53687299200 5 1 :=
  checkedSmall (poolFrom 3318) 53687299200 2147682432 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_132 : SubRefute (poolFrom 3318) 54525955200 5 1 :=
  checkedSmall (poolFrom 3318) 54525955200 2952792192 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_133 : SubRefute (poolFrom 3318) 20724843712 5 1 :=
  checkedSmall (poolFrom 3318) 20724843712 3506438336 36 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_134 : SubRefute (poolFrom 3318) 38177343680 5 1 :=
  checkedSmall (poolFrom 3318) 38177343680 3774875840 35 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_135 : SubRefute (poolFrom 3318) 52613553216 5 1 :=
  checkedSmall (poolFrom 3318) 52613553216 1073940544 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_136 : SubRefute (poolFrom 3318) 38168309760 5 1 :=
  checkedSmall (poolFrom 3318) 38168309760 3775004672 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_137 : SubRefute (poolFrom 3318) 13315200 4 1 :=
  checkedSmall (poolFrom 3318) 13315200 198784 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_138 : SubRefute (poolFrom 3318) 318846144 5 1 :=
  checkedSmall (poolFrom 3318) 318846144 285278400 20 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_139 : SubRefute (poolFrom 3318) 323749056 4 1 :=
  checkedSmall (poolFrom 3318) 323749056 285212864 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_140 : SubRefute (poolFrom 3318) 851971200 4 1 :=
  checkedSmall (poolFrom 3318) 851971200 805308544 20 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_141 : SubRefute (poolFrom 3318) 13581504 4 1 :=
  checkedSmall (poolFrom 3318) 13581504 198848 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_142 : SubRefute (poolFrom 3318) 53448478720 4 1 :=
  checkedSmall (poolFrom 3318) 53448478720 1896022016 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_143 : SubRefute (poolFrom 3318) 54774411264 4 1 :=
  checkedSmall (poolFrom 3318) 54774411264 3221422080 32 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_144 : SubRefute (poolFrom 3318) 20406154432 4 1 :=
  checkedSmall (poolFrom 3318) 20406154432 3221291200 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_145 : SubRefute (poolFrom 3318) 20719862976 4 1 :=
  checkedSmall (poolFrom 3318) 20719862976 3506438336 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_146 : SubRefute (poolFrom 3318) 596523200 4 1 :=
  checkedSmall (poolFrom 3318) 596523200 553781440 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_147 : SubRefute (poolFrom 3318) 52626197568 3 1 :=
  checkedSmall (poolFrom 3318) 52626197568 1073743936 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_148 : SubRefute (poolFrom 3318) 37590284480 4 1 :=
  checkedSmall (poolFrom 3318) 37590284480 3221358784 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_149 : SubRefute (poolFrom 3318) 53700201600 3 1 :=
  checkedSmall (poolFrom 3318) 53700201600 2147485824 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_150 : SubRefute (poolFrom 3318) 37590282240 3 1 :=
  checkedSmall (poolFrom 3318) 37590282240 3221356544 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_151 : SubRefute (poolFrom 3318) 55629840384 4 1 :=
  checkedSmall (poolFrom 3318) 55629840384 4043309056 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_152 : SubRefute (poolFrom 3318) 53435633664 4 1 :=
  checkedSmall (poolFrom 3318) 53435633664 1896022016 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_153 : SubRefute (poolFrom 3318) 20406153216 3 1 :=
  checkedSmall (poolFrom 3318) 20406153216 3221291008 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_154 : SubRefute (poolFrom 3318) 54774205632 4 1 :=
  checkedSmall (poolFrom 3318) 54774205632 3221227712 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_155 : SubRefute (poolFrom 3318) 54539059200 3 1 :=
  checkedSmall (poolFrom 3318) 54539059200 2952790016 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_156 : SubRefute (poolFrom 3318) 37581109440 4 1 :=
  checkedSmall (poolFrom 3318) 37581109440 3221358784 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_157 : SubRefute (poolFrom 3318) 839068800 4 1 :=
  checkedSmall (poolFrom 3318) 839068800 805505152 18 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_158 : SubRefute (poolFrom 3318) 54539264000 4 1 :=
  checkedSmall (poolFrom 3318) 54539264000 2952986624 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_159 : SubRefute (poolFrom 3318) 52626395136 3 1 :=
  checkedSmall (poolFrom 3318) 52626395136 1073938432 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_160 : SubRefute (poolFrom 3318) 53700403200 3 1 :=
  checkedSmall (poolFrom 3318) 53700403200 2147680256 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_161 : SubRefute (poolFrom 3318) 869216256 4 1 :=
  checkedSmall (poolFrom 3318) 869216256 822280192 35 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_162 : SubRefute (poolFrom 3318) 53448281152 4 1 :=
  checkedSmall (poolFrom 3318) 53448281152 1895827520 36 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_163 : SubRefute (poolFrom 3318) 596520960 3 1 :=
  checkedSmall (poolFrom 3318) 596520960 553779200 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_164 : SubRefute (poolFrom 3318) 5059776 3 1 :=
  checkedSmall (poolFrom 3318) 5059776 65728 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_165 : SubRefute (poolFrom 3318) 323825664 3 1 :=
  checkedSmall (poolFrom 3318) 323825664 285278208 18 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_166 : SubRefute (poolFrom 3318) 38168168640 3 1 :=
  checkedSmall (poolFrom 3318) 38168168640 3774875840 14 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_167 : SubRefute (poolFrom 3318) 822287424 3 1 :=
  checkedSmall (poolFrom 3318) 822287424 822282304 14 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_168 : SubRefute (poolFrom 3318) 835129344 2 1 :=
  checkedSmall (poolFrom 3318) 835129344 822280192 20 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_169 : SubRefute (poolFrom 3318) 20401173696 3 1 :=
  checkedSmall (poolFrom 3318) 20401173696 3221291200 20 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_170 : SubRefute (poolFrom 3318) 54526156800 3 1 :=
  checkedSmall (poolFrom 3318) 54526156800 2952986624 20 3 (by decide +kernel)

def dBridge0_1_2_3_4_171 := circuitSearch 55630052544 4043507904 100 ((((((((137533218954405 : ℕ) * 10000000000000000 + 4989870245131023) * 10000000000000000 + 3550116252168032) * 10000000000000000 + 6181377736630931) * 10000000000000000 + 5781062156649615) * 10000000000000000 + 8844444317490595) * 10000000000000000 + 9304469116627527) * 10000000000000000 + 8473993962784800) ((((((((163321730408307 : ℕ) * 10000000000000000 + 7495449997735316) * 10000000000000000 + 9623242572597055) * 10000000000000000 + 4288721073830167) * 10000000000000000 + 6412965357999034) * 10000000000000000 + 3219162758426379) * 10000000000000000 + 7501861562027458) * 10000000000000000 + 6490868752857250) 10 [(55630049280,8), (54774414528,8), (20724920320,7), (323826880,7), (38177484800,7), (55629843648,8), (20724921536,8), (54539267200,8), (53448481856,8), (53700406400,7), (54539062400,7), (38177487040,8), (52626398272,7), (55616683200,9), (869219520,8), (55616474304,7), (835132480,6), (855850176,7), (54526160000,7), (20719939584,6), (55616679936,7), (20719940800,7), (38168312000,7), (38177341440,5), (869010624,6), (54761045184,7), (13048896,5), (20724842496,5), (852176000,6), (53435636800,7), (53687299200,6), (54525955200,6), (20724843712,6), (38177343680,6), (52613553216,6), (38168309760,6), (13315200,5), (318846144,6), (323749056,5), (851971200,5), (13581504,5), (53448478720,5), (54774411264,5), (20406154432,5), (20719862976,5), (596523200,5), (52626197568,4), (37590284480,5), (53700201600,4), (37590282240,4), (55629840384,5), (53435633664,5), (20406153216,4), (54774205632,5), (54539059200,4), (37581109440,5), (839068800,5), (54539264000,5), (52626395136,4), (53700403200,4), (869216256,5), (53448281152,5), (596520960,4), (5059776,4), (323825664,4), (38168168640,4), (822287424,4), (835129344,3), (20401173696,4), (54526156800,4)]
namespace GateBridge0_1_2_3_4_171
def roots : List St := [⟨0, dBridge0_1_2_3_4_171.initial - sumC (dBridge0_1_2_3_4_171.inputs (poolFrom 3318)), dBridge0_1_2_3_4_171.inputs (poolFrom 3318)⟩]
def states1 : List St := dBridge0_1_2_3_4_171.binKids 9 1 roots
def states2 : List St := gateWindow states1 2 1
def states3 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part4 : states3.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states3 _ [12,3,5,6] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part5 : states2.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states2 (by decide +kernel) part4 (by decide +kernel)
def states6 : List St := gateWindow states1 5 1
def states7 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states6
def states8 : List St := gateWindow states7 14 1
def states9 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part10 : states9.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states9 _ [6,4] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part11 : states8.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states8 (by decide +kernel) part10 (by decide +kernel)
def states12 : List St := gateWindow states7 19 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part13 : states12.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part14 : states7.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states7 _ [9,1,1,3,1,3,1,1,5] ⟨?_,?_,?_,?_,part11,?_,?_,part13,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part15 : states6.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states6 (by decide +kernel) part14 (by decide +kernel)
def states16 : List St := gateWindow states1 7 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part17 : states16.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states18 : List St := gateWindow states1 10 1
def states19 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part20 : states19.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states19 _ [7,2,2,5,3] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part21 : states18.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states18 (by decide +kernel) part20 (by decide +kernel)
def states22 : List St := gateWindow states1 12 1
def states23 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part24 : states23.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states23 _ [11,6] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part25 : states22.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states22 (by decide +kernel) part24 (by decide +kernel)
def states26 : List St := gateWindow states1 13 1
def states27 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states26
def states28 : List St := gateWindow states27 5 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part29 : states28.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part30 : states27.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states27 _ [5,1,15,11] ⟨?_,part29,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part31 : states26.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states26 (by decide +kernel) part30 (by decide +kernel)
def states32 : List St := gateWindow states1 15 1
def states33 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part34 : states33.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states33 _ [18,5] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part35 : states32.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states32 (by decide +kernel) part34 (by decide +kernel)
def states36 : List St := gateWindow states1 17 1
def states37 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part38 : states37.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states37 _ [1,8,3,21,1] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part39 : states36.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states36 (by decide +kernel) part38 (by decide +kernel)
def states40 : List St := gateWindow states1 18 1
def states41 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states40
def states42 : List St := gateWindow states41 3 1
def states43 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part44 : states43.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states43 _ [12,1,11] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part45 : states42.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states42 (by decide +kernel) part44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part46 : states41.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states41 _ [3,1,4,4,2,10,10,4] ⟨?_,part45,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part47 : states40.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states40 (by decide +kernel) part46 (by decide +kernel)
def states48 : List St := gateWindow states1 19 1
def states49 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states48
def states50 : List St := gateWindow states49 18 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part51 : states50.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part52 : states49.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states49 _ [4,1,5,1,1,6,1,5,4,6] ⟨?_,?_,?_,?_,?_,?_,part51,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part53 : states48.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states48 (by decide +kernel) part52 (by decide +kernel)
def states54 : List St := gateWindow states1 23 1
def states55 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states54
def states56 : List St := gateWindow states55 3 1
def states57 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part58 : states57.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states57 _ [2,1,14,7] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part59 : states56.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states56 (by decide +kernel) part58 (by decide +kernel)
def states60 : List St := gateWindow states55 6 1
def states61 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part62 : states61.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states61 _ [8,9,13] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part63 : states60.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states60 (by decide +kernel) part62 (by decide +kernel)
def states64 : List St := gateWindow states55 23 1
def states65 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part66 : states65.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states65 _ [13,10] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part67 : states64.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states64 (by decide +kernel) part66 (by decide +kernel)
def states68 : List St := gateWindow states55 43 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part69 : states68.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part70 : states55.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states55 _ [3,1,2,1,1,1,3,3,1,2,5,1,5,2,1,3,3,3,2,1,3] ⟨?_,part59,?_,part63,?_,?_,?_,?_,?_,?_,?_,part67,?_,?_,?_,?_,?_,?_,?_,part69,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part71 : states54.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states54 (by decide +kernel) part70 (by decide +kernel)
def states72 : List St := gateWindow states1 24 1
def states73 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states72
def states74 : List St := gateWindow states73 8 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part75 : states74.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part76 : states73.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states73 _ [2,1,2,3,1,1,1,3,1,2,7,8] ⟨?_,?_,?_,?_,part75,?_,?_,?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part77 : states72.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states72 (by decide +kernel) part76 (by decide +kernel)
def states78 : List St := gateWindow states1 25 1
def states79 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states78
def states80 : List St := gateWindow states79 0 1
def states81 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part82 : states81.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states81 _ [8,4,11,1] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part83 : states80.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states80 (by decide +kernel) part82 (by decide +kernel)
def states84 : List St := gateWindow states79 1 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part85 : states84.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states86 : List St := gateWindow states79 16 1
def states87 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part88 : states87.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states87 _ [1,9,4,7,3] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part89 : states86.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states86 (by decide +kernel) part88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part90 : states79.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states79 _ [1,1,1,1,1,4,3,1,3,1,3,6,6] ⟨part83,part85,?_,?_,?_,?_,?_,?_,?_,part89,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part91 : states78.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states78 (by decide +kernel) part90 (by decide +kernel)
def states92 : List St := gateWindow states1 26 1
def states93 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states92
def states94 : List St := gateWindow states93 4 1
def states95 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part96 : states95.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states95 _ [15,8] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part97 : states94.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states94 (by decide +kernel) part96 (by decide +kernel)
def states98 : List St := gateWindow states93 11 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part99 : states98.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states100 : List St := gateWindow states93 30 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part101 : states100.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states102 : List St := gateWindow states93 31 1
def states103 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part104 : states103.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states103 _ [9,3] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part105 : states102.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states102 (by decide +kernel) part104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part106 : states93.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states93 _ [1,1,1,1,1,3,1,1,1,1,4,2,1,1,1,5,4,1,1,3,1,8,3] ⟨?_,?_,?_,?_,part97,?_,?_,?_,?_,part99,?_,?_,?_,?_,?_,?_,?_,part101,part105,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states107 : List St := dBridge0_1_2_3_4_171.notKids 8 states92
def states108 : List St := gateWindow states107 1 1
def states109 : List St := dBridge0_1_2_3_4_171.binKids 7 0 states108
def states110 : List St := gateWindow states109 5 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part111 : states110.all (dBridge0_1_2_3_4_171.rejects 7 0) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 4 0 states110 (by decide +kernel) (by decide +kernel) rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part112 : states109.all (dBridge0_1_2_3_4_171.rejects 7 0) = true :=
  by
    refine gateCombine states109 _ [5,1,12] ⟨?_,part111,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part113 : states108.all (dBridge0_1_2_3_4_171.rejects 8 0) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 0 states108 (by decide +kernel) part112 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part114 : states107.all (dBridge0_1_2_3_4_171.rejects 8 0) = true :=
  by
    refine gateCombine states107 _ [1,1,5] ⟨?_,part113,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part115 : states92.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states92 (by decide +kernel) part106 part114
def states116 : List St := gateWindow states1 27 1
def states117 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states116
def states118 : List St := gateWindow states117 9 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part119 : states118.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states120 : List St := gateWindow states117 25 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part121 : states120.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part122 : states117.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states117 _ [1,1,7,1,5,1,9,1,5] ⟨?_,?_,?_,part119,?_,?_,?_,part121,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part123 : states116.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states116 (by decide +kernel) part122 (by decide +kernel)
def states124 : List St := gateWindow states1 28 1
def states125 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states124
def states126 : List St := gateWindow states125 4 1
def states127 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part128 : states127.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states127 _ [15,3] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part129 : states126.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states126 (by decide +kernel) part128 (by decide +kernel)
def states130 : List St := gateWindow states125 13 1
def states131 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part132 : states131.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states131 _ [17,9] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part133 : states130.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states130 (by decide +kernel) part132 (by decide +kernel)
def states134 : List St := gateWindow states125 16 1
def states135 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states134
def states136 : List St := gateWindow states135 12 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part137 : states136.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 4 1 states136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part138 : states135.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states135 _ [5,7,1,11] ⟨?_,?_,part137,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part139 : states134.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states134 (by decide +kernel) part138 (by decide +kernel)
def states140 : List St := gateWindow states125 22 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part141 : states140.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part142 : states125.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states125 _ [4,1,2,6,1,2,1,3,2,1,9,1,6,1] ⟨?_,part129,?_,?_,part133,?_,part139,?_,?_,part141,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part143 : states124.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states124 (by decide +kernel) part142 (by decide +kernel)
def states144 : List St := gateWindow states1 29 1
def states145 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part146 : states145.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states145 _ [12,15] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part147 : states144.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states144 (by decide +kernel) part146 (by decide +kernel)
def states148 : List St := gateWindow states1 30 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part149 : states148.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def states150 : List St := gateWindow states1 38 1
def states151 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states150
def states152 : List St := gateWindow states151 2 1
def states153 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part154 : states153.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states153 _ [10,7,10,2] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part155 : states152.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states152 (by decide +kernel) part154 (by decide +kernel)
def states156 : List St := gateWindow states151 7 1
def states157 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part158 : states157.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states157 _ [15,10] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part159 : states156.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states156 (by decide +kernel) part158 (by decide +kernel)
def states160 : List St := gateWindow states151 13 1
def states161 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part162 : states161.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states161 _ [22,1] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part163 : states160.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states160 (by decide +kernel) part162 (by decide +kernel)
def states164 : List St := gateWindow states151 30 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part165 : states164.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part166 : states151.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states151 _ [1,1,1,1,1,2,1,5,1,2,10,1,3,1,11] ⟨?_,?_,part155,?_,?_,?_,part159,?_,part163,?_,?_,?_,?_,part165,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part167 : states150.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states150 (by decide +kernel) part166 (by decide +kernel)
def states168 : List St := gateWindow states1 39 1
def states169 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states168
def states170 : List St := gateWindow states169 4 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part171 : states170.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part172 : states169.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states169 _ [1,3,1,9,9,1] ⟨?_,?_,part171,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part173 : states168.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states168 (by decide +kernel) part172 (by decide +kernel)
def states174 : List St := gateWindow states1 40 1
def states175 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part176 : states175.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states175 _ [3,3,1,12,12] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part177 : states174.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states174 (by decide +kernel) part176 (by decide +kernel)
def states178 : List St := gateWindow states1 49 1
def states179 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part180 : states179.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states179 _ [6,7,2] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
def states181 : List St := dBridge0_1_2_3_4_171.notKids 8 states178
def states182 : List St := gateWindow states181 1 1
def states183 : List St := dBridge0_1_2_3_4_171.binKids 7 0 states182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part184 : states183.all (dBridge0_1_2_3_4_171.rejects 7 0) = true :=
  by
    refine gateCombine states183 _ [17,2,1,9] ⟨?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part185 : states182.all (dBridge0_1_2_3_4_171.rejects 8 0) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 0 states182 (by decide +kernel) part184 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part186 : states181.all (dBridge0_1_2_3_4_171.rejects 8 0) = true :=
  by
    refine gateCombine states181 _ [1,1,2] ⟨?_,part185,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part187 : states178.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states178 (by decide +kernel) part180 part186
def states188 : List St := gateWindow states1 53 1
def states189 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part190 : states189.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states189 _ [5,1,2,1,2] ⟨?_,?_,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part191 : states188.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states188 (by decide +kernel) part190 (by decide +kernel)
def states192 : List St := gateWindow states1 56 1
def states193 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states192
def states194 : List St := gateWindow states193 2 1
def states195 : List St := dBridge0_1_2_3_4_171.binKids 7 1 states194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part196 : states195.all (dBridge0_1_2_3_4_171.rejects 7 1) = true :=
  by
    refine gateCombine states195 _ [11,11,2] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part197 : states194.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states194 (by decide +kernel) part196 (by decide +kernel)
def states198 : List St := gateWindow states193 15 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part199 : states198.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part200 : states193.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states193 _ [2,1,1,11,1,11,5] ⟨?_,part197,?_,?_,part199,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part201 : states192.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states192 (by decide +kernel) part200 (by decide +kernel)
def states202 : List St := gateWindow states1 57 1
def states203 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part204 : states203.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states203 _ [8,15,5] ⟨?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part205 : states202.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states202 (by decide +kernel) part204 (by decide +kernel)
def states206 : List St := gateWindow states1 58 1
def states207 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states206
def states208 : List St := gateWindow states207 3 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part209 : states208.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 5 1 states208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part210 : states207.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states207 _ [3,1,11,6,4] ⟨?_,part209,?_,?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part211 : states206.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states206 (by decide +kernel) part210 (by decide +kernel)
def states212 : List St := gateWindow states1 72 1
def states213 : List St := dBridge0_1_2_3_4_171.binKids 8 1 states212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part214 : states213.all (dBridge0_1_2_3_4_171.rejects 8 1) = true :=
  by
    refine gateCombine states213 _ [9,2] ⟨?_,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part215 : states212.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 6 1 states212 (by decide +kernel) part214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part216 : states1.all (dBridge0_1_2_3_4_171.rejects 9 1) = true :=
  by
    refine gateCombine states1 _ [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,6,1,1,1,1,3,5,1,1,1,1,1,1,1,1,1,1,3,4,2,3,1,1,1] ⟨?_,part5,?_,?_,part15,?_,part17,?_,?_,part21,?_,part25,part31,?_,part35,?_,part39,part47,part53,?_,part71,part77,part91,part115,part123,part143,part147,part149,?_,?_,part167,part173,part177,?_,?_,part187,?_,?_,?_,part191,?_,?_,part201,part205,part211,?_,?_,?_,?_,?_,part215,?_,gateEnd ?_⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma part217 : roots.all (dBridge0_1_2_3_4_171.rejects 10 1) = true :=
  checkNextSearch dBridge0_1_2_3_4_171 7 1 roots (by decide +kernel) part216 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma verified : dBridge0_1_2_3_4_171.rejects 10 1 ⟨0, dBridge0_1_2_3_4_171.initial - sumC (dBridge0_1_2_3_4_171.inputs (poolFrom 3318)), dBridge0_1_2_3_4_171.inputs (poolFrom 3318)⟩ = true :=
  gateSingleton (f := (dBridge0_1_2_3_4_171.rejects 10 1)) part217
end GateBridge0_1_2_3_4_171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hBridge0_1_2_3_4_171 : canonicalBlocked 55630052544 10 ((poolFrom 3318).map (· &&& 55630052544)) :=
  exactSite dBridge0_1_2_3_4_171 (poolFrom 3318) ((poolFrom 3318).map (· &&& 55630052544)) (by decide +kernel) (ball_cons hBridge0_1_2_3_4_101 (ball_cons hBridge0_1_2_3_4_102 (ball_cons hBridge0_1_2_3_4_103 (ball_cons hBridge0_1_2_3_4_104 (ball_cons hBridge0_1_2_3_4_105 (ball_cons hBridge0_1_2_3_4_106 (ball_cons hBridge0_1_2_3_4_107 (ball_cons hBridge0_1_2_3_4_108 (ball_cons hBridge0_1_2_3_4_109 (ball_cons hBridge0_1_2_3_4_110 (ball_cons hBridge0_1_2_3_4_111 (ball_cons hBridge0_1_2_3_4_112 (ball_cons hBridge0_1_2_3_4_113 (ball_cons hBridge0_1_2_3_4_114 (ball_cons hBridge0_1_2_3_4_115 (ball_cons hBridge0_1_2_3_4_116 (ball_cons hBridge0_1_2_3_4_117 (ball_cons hBridge0_1_2_3_4_118 (ball_cons hBridge0_1_2_3_4_119 (ball_cons hBridge0_1_2_3_4_120 (ball_cons hBridge0_1_2_3_4_121 (ball_cons hBridge0_1_2_3_4_122 (ball_cons hBridge0_1_2_3_4_123 (ball_cons hBridge0_1_2_3_4_124 (ball_cons hBridge0_1_2_3_4_125 (ball_cons hBridge0_1_2_3_4_126 (ball_cons hBridge0_1_2_3_4_127 (ball_cons hBridge0_1_2_3_4_128 (ball_cons hBridge0_1_2_3_4_129 (ball_cons hBridge0_1_2_3_4_130 (ball_cons hBridge0_1_2_3_4_131 (ball_cons hBridge0_1_2_3_4_132 (ball_cons hBridge0_1_2_3_4_133 (ball_cons hBridge0_1_2_3_4_134 (ball_cons hBridge0_1_2_3_4_135 (ball_cons hBridge0_1_2_3_4_136 (ball_cons hBridge0_1_2_3_4_137 (ball_cons hBridge0_1_2_3_4_138 (ball_cons hBridge0_1_2_3_4_139 (ball_cons hBridge0_1_2_3_4_140 (ball_cons hBridge0_1_2_3_4_141 (ball_cons hBridge0_1_2_3_4_142 (ball_cons hBridge0_1_2_3_4_143 (ball_cons hBridge0_1_2_3_4_144 (ball_cons hBridge0_1_2_3_4_145 (ball_cons hBridge0_1_2_3_4_146 (ball_cons hBridge0_1_2_3_4_147 (ball_cons hBridge0_1_2_3_4_148 (ball_cons hBridge0_1_2_3_4_149 (ball_cons hBridge0_1_2_3_4_150 (ball_cons hBridge0_1_2_3_4_151 (ball_cons hBridge0_1_2_3_4_152 (ball_cons hBridge0_1_2_3_4_153 (ball_cons hBridge0_1_2_3_4_154 (ball_cons hBridge0_1_2_3_4_155 (ball_cons hBridge0_1_2_3_4_156 (ball_cons hBridge0_1_2_3_4_157 (ball_cons hBridge0_1_2_3_4_158 (ball_cons hBridge0_1_2_3_4_159 (ball_cons hBridge0_1_2_3_4_160 (ball_cons hBridge0_1_2_3_4_161 (ball_cons hBridge0_1_2_3_4_162 (ball_cons hBridge0_1_2_3_4_163 (ball_cons hBridge0_1_2_3_4_164 (ball_cons hBridge0_1_2_3_4_165 (ball_cons hBridge0_1_2_3_4_166 (ball_cons hBridge0_1_2_3_4_167 (ball_cons hBridge0_1_2_3_4_168 (ball_cons hBridge0_1_2_3_4_169 (ball_cons hBridge0_1_2_3_4_170 (ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) GateBridge0_1_2_3_4_171.verified (by decide +kernel) (by decide +kernel)

lemma intermediateRoot3318 : canonicalBlocked 55630052544 10 ((poolFrom 3318).map (· &&& 55630052544)) := hBridge0_1_2_3_4_171

def intermediate3831Codes : List ℕ := [3254, 3190, 2294, 1270, 3318]

def intermediate3831Site : SearchProblem :=
  ⟨55630052544, 4043507904, 51586544640, (2 : ℕ) ^ 100 - 1, 0, 0, 10, []⟩

def intermediate3831Cuts : List (ℕ × ℕ) := [(3264, ((123915014685 : ℕ) * 10000000000000000 + 664127656885246)), (208896, ((743490088110 : ℕ) * 10000000000000000 + 5097451320121350)), (855638016, ((15861212519581 : ℕ) * 10000000000000000 + 2457719380705408)), (54760833024, ((31598389368244 : ℕ) * 10000000000000000 + 7663427591340800)), (1090785344, ((1360405406670 : ℕ) * 10000000000000000 + 9391934645873653)), (2181570688, ((108337663029436 : ℕ) * 10000000000000000 + 9750586279963796)), (17452565504, ((35811439295289 : ℕ) * 10000000000000000 + 2002610997134625)), (34905131008, ((71375033228966 : ℕ) * 10000000000000000 + 3322529906360896))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intermediate3831Cover :
    intermediate3831Cuts.sublists.all
      (tableCovered intermediate3831Site.pairMask (intermediate3831Codes.map (gatePool 55630052544))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aggregate3831
    (h : ∀ c ∈ intermediate3831Codes, canonicalBlocked 55630052544 10 (gatePool 55630052544 c)) :
    SubRefute (poolFrom 3831) 55630052544 10 1 :=
  aggregateChecked intermediate3831Site (poolFrom 3831) intermediate3831Codes intermediate3831Cuts
    (by decide +kernel) ball_nil (by decide +kernel) (by decide +kernel) (by decide +kernel) intermediate3831Cover h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reducedHardBoard : SubRefute (poolFrom 3831) 55630052544 10 1 :=
  aggregate3831 (ball_cons intermediateRoot3254 (ball_cons intermediateRoot3190 (ball_cons intermediateRoot2294 (ball_cons intermediateRoot1270 (ball_cons intermediateRoot3318 (ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduce_3831 : canonicalBlocked 64356335355 12 (gatePool 64356335355 3831) :=
  canonicalOnRestriction 64356335355 55630052544 12 10 (poolFrom 3831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) reducedHardBoard

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma commonBoard : SubRefute (poolFrom 3775) 64340868859 12 1 :=
  aggregateCommon (ball_cons commonRoot3735 (ball_cons commonRoot3751 (ball_cons commonRoot3763 (ball_cons commonRoot3765 (ball_cons commonRoot3766 (ball_cons commonRoot3767 (ball_nil)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute INP_ALL CELL_FULL 13 1 :=
  aggregateAll commonBoard specialRoot emptyRowCommon (ball_cons reduce_1783 (ball_cons reduce_2807 (ball_cons reduce_3319 (ball_cons reduce_3703 (ball_cons reduce_3831 (ball_nil))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (8539834856 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM INP_ALL CELL_FULL) (beh X_FULL i) := by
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
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124869__k14.Foudress

namespace PEqualNP.Outside.V_meta_124869__k14.Witness

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [0, 15]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.and, [4, 12]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by decide +kernel
theorem oneNot : PEqualNP.NotBracket.notCount witness ≤ 1 := by decide +kernel
theorem size : witness.size ≤ 14 := by decide +kernel
theorem represents : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) witness := by decide +kernel

end PEqualNP.Outside.V_meta_124869__k14.Witness

open PEqualNP.Outside.V_meta_124869__k14.Witness in
theorem PEqualNP.Outside.V_meta_124869__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, legal, earlier, oneNot, size, represents⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : PEqualNP.Outside.V_meta_124869__k14.Foudress.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124869__k14.Foudress.uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [PEqualNP.Outside.V_meta_124869__k14.Foudress.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124869__k14.Foudress.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
