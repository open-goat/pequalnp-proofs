import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_125009__k14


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
def TARGET_FULL : ℕ := 14348256266

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (raw : List ℕ) (M : ℕ) : Finset ℕ := (raw.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (raw : List ℕ) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu ((avM raw) M)

lemma subRefute_cap_k {raw : List ℕ} {M k nu : ℕ} (h : SubRefute raw M k k) : SubRefute raw M k nu :=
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

def mkInpw (raw : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (raw.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (raw : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  raw.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (raw.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {raw : List ℕ} {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute raw p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute raw M K nu := by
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu ((avM raw) p.1) := by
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
  have hinv_l : LaneInv (avM raw) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (avM raw) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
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
lemma hGOAL_eq : enc (allCells.map (fun p => (14348256266 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


end CircP
end PEqualNP.Outside.V_meta_125009__k14

namespace PEqualNP.Outside.V_meta_125009__k14

def stock (bank : Nat) : List Nat :=
  (INP_ALL.zipIdx.filter (fun q => bank.testBit q.2)).map Prod.fst

abbrev available (m b : Nat) := avM (stock b) m
abbrev impossible (m b k : Nat) := SubRefute (stock b) m k 1

theorem projectCase {m b p c k : Nat}
    (sub : p &&& m = p)
    (agree : (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p)
    (proper : TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (coverage : ∀ w ∈ available m b, inAvailM p (available p c) (w &&& p))
    (child : impossible p c k) : impossible m b k := by
  intro h
  obtain ⟨zs, len, s, hs, path⟩ := exists_min_por h
  obtain ⟨n, u, hn, hu, built⟩ := liveTrace_proj_submat sub (agree ▸ proper.1) (agree ▸ proper.2) zs s
    (available p c) (livePor_to_trace path) (fun w hw => coverage w (hs hw))
  rw [agree] at built
  exact child (build_mono (build_mono_u built hu) (by omega))

theorem splitCase {m b p c k : Nat}
    (sub : p &&& m = p)
    (agree : (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p)
    (proper : TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (coverage : ∀ w ∈ available m b, inAvailM p (available p c) (w &&& p))
    (flat : ∀ w ∈ available m b, w ∉ available m c → isFlatOn p w = true)
    (used : impossible p c k) (omitted : impossible m c (k+1)) :
    impossible m b (k+1) := by
  intro h
  obtain ⟨zs, len, s, hs, path⟩ := exists_min_por h
  have tr := livePor_to_trace path
  by_cases incl : s ⊆ available m c
  · exact omitted (build_mono (build_subset (liveTrace_to_build tr) incl) len)
  · obtain ⟨w, hw, absent⟩ := Finset.not_subset.mp incl
    have pos : 0 < (s.filter (fun x => isFlatOn p x = true)).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, flat w (hs hw) absent⟩⟩
    obtain ⟨n, u, hn, hu, built⟩ := liveTrace_proj_submat sub (agree ▸ proper.1) (agree ▸ proper.2) zs s
      (available p c) tr (fun x hx => coverage x (hs hx))
    rw [agree] at built
    exact used (build_mono (build_mono_u built hu) (by omega))

theorem absentCase {m b k i j : Nat}
    (mask : m.testBit i = m.testBit j)
    (goal : (TARGET_FULL &&& m).testBit i ≠ (TARGET_FULL &&& m).testBit j)
    (inputs : ∀ w ∈ available m b, w.testBit i = w.testBit j) : impossible m b k := by
  intro h
  obtain ⟨zs, _, s, hs, path⟩ := exists_min_por h
  obtain ⟨w, hw, diff⟩ := liveTrace_separates (fun v : Nat => v.testBit i ≠ v.testBit j) goal
    (by
      intro a b z hz hd
      by_contra! same
      rcases (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1) with rfl | other
      · exact hd (by simp only [Nat.testBit_and, same.1, same.2])
      · obtain rfl := Finset.mem_singleton.mp other
        exact hd (by simp only [Nat.testBit_or, same.1, same.2]))
    (by
      intro a z hz hd ha
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      exact hd (by simp only [Nat.testBit_xor, mask, ha]))
    (livePor_to_trace path)
  exact diff (inputs w (hs hw))

theorem bankCase {m b c k : Nat} (inc : available m b ⊆ available m c)
    (child : impossible m c k) : impossible m b k :=
  fun h => child (build_subset h inc)

end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
def paramsSep (m t : Nat) := 2 ^ (mkPairs m t (List.range NM)).length - 1

def certData (m b k : Nat) (ls : List (Nat × Nat)) :=
  let t := TARGET_FULL &&& m
  checkNode (stock b) m t (m ^^^ t) (paramsSep m t) (packedGuard ls.length) (packedBInit k ls)
    k ls (mkInpw (stock b) m t ls)

def certEval (m b k : Nat) (ls : List (Nat × Nat)) :=
  let t := TARGET_FULL &&& m
  let sep := paramsSep m t
  let guard := packedGuard ls.length
  let init := packedBInit k ls
  let raw := mkInpw (stock b) m t ls
  let states := (raw.sublists.filter (okRoot sep guard init k)).map (fun l => (⟨0,init - sumC l,l⟩ : St))
  states.all (fun s => !noptF m t (m ^^^ t) sep guard k 1 s.ls s.pz s.ws)

theorem certBound {m b k : Nat} {ls : List (Nat × Nat)}
    (children : ∀ p ∈ ls, impossible p.1 b (p.2 - 1))
    (dataOk : certData m b k ls = true)
    (rootsOk : certEval m b k ls = true) : impossible m b k :=
  prove_submat dataOk children rootsOk

theorem stockProjection {m b p : Nat} (sub : p &&& m = p) :
    ∀ w ∈ available m b, inAvailM p (available p b) (w &&& p) := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
  have he : a &&& m &&& p = a &&& p := by
    rw [Nat.and_assoc, Nat.and_comm m p, sub]
  rw [he]
  by_cases h0 : a &&& p = 0
  · exact Or.inl h0
  by_cases h1 : a &&& p = p
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩), h0, h1⟩))

theorem certRestrict {m b p k : Nat}
    (chk : p &&& m = p ∧ (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p ∧
      TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (sub : impossible p b k) : impossible m b k :=
  projectCase chk.1 chk.2.1 chk.2.2 (stockProjection chk.1) sub

end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
inductive ReplayTree where
  | d
  | s (count : Nat) (head tail : ReplayTree)
  | e (binary unary : ReplayTree)

def noStates (m t z sep guard k nu : Nat) (ss : List St) : Bool :=
  ss.all (fun s => !noptF m t z sep guard k nu s.ls s.pz s.ws)

def Replay (m t z sep guard : Nat) : ReplayTree → Nat → Nat → List St → Prop
  | .d, k, nu, ss => noStates m t z sep guard k nu ss = true
  | .s n a b, k, nu, ss => Replay m t z sep guard a k nu (ss.take n) ∧ Replay m t z sep guard b k nu (ss.drop n)
  | .e a u, k+3, nu, ss => ss.all (fun s => !isGoalW t s.ws) = true ∧
    Replay m t z sep guard a (k+2) nu (ss.flatMap ((if Nat.beq nu 0 then kidsL0 else kidsLB) m sep guard (k+2))) ∧
    (if Nat.beq nu 0 then True else Replay m t z sep guard u (k+2) (nu-1) (ss.flatMap (kidsLU m sep guard (k+2))))
  | .e _ _, _, _, _ => False

theorem replaySound {m t z sep guard : Nat} (tree : ReplayTree) (k nu : Nat) (ss : List St)
    (ok : Replay m t z sep guard tree k nu ss) : noStates m t z sep guard k nu ss = true := by
  induction tree generalizing ss k nu with
  | d => exact ok
  | s n _ _ ia ib =>
    exact all_first ss _ n (ia k nu (ss.take n) ok.1) (ib k nu (ss.drop n) ok.2)
  | e a u ih iu =>
    match k with
    | 0 | 1 | 2 => exact False.elim ok
    | k+3 =>
      apply expand_refute m t z sep guard k nu ss ok.1
      · have hb := ih (k+2) nu _ ok.2.1
        cases h : Nat.beq nu 0 <;> simpa only [h, Bool.false_eq_true, ite_false, ite_true, noStates] using hb
      · have hu := ok.2.2
        cases h : Nat.beq nu 0
        · simp only [h, Bool.false_eq_true, if_false] at hu ⊢
          exact iu (k+2) (nu-1) _ hu
        · simp [h]
def compactW (tt lo hi a b : Nat) : W := ⟨tt,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩

def initialStates (w : List W) (sep guard init k : Nat) : List St :=
  (w.sublists.filter (okRoot sep guard init k)).map (fun l => ⟨0,init - sumC l,l⟩)
end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
def word60 (xs : List Nat) := xs.foldr (fun a b => a ||| (b <<< 60)) 0
def positions (xs : List Nat) := xs.foldl (fun w i => w ||| (1 <<< i)) 0
def rootCode (ws : List W) (init code : Nat) : St :=
  let chosen := (ws.zipIdx.filter (fun q => code.testBit q.2)).map Prod.fst
  ⟨0,init - sumC chosen,chosen⟩
end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x0 : impossible 7454748 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x1 : impossible 469876764 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x2 : impossible 477102108 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x3 : impossible 477216768 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x4 : impossible 477216796 4095 7 :=
  certBound (ls := [(7454748,6),(469876764,6),(477102108,6),(477216768,6)]) (ball_cons h4095x0 (ball_cons h4095x1 (ball_cons h4095x2 (ball_cons h4095x3 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x5 : impossible 221564941 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x6 : impossible 419532825 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x7 : impossible 426086400 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x8 : impossible 409042968 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x9 : impossible 6389784 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x10 : impossible 6656025 4095 3 :=
  certRestrict (by decide +kernel) h4095x9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x11 : impossible 153354249 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x12 : impossible 425984025 4095 3 :=
  certRestrict (by decide +kernel) h4095x11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x13 : impossible 426086425 4095 6 :=
  certBound (ls := [(419532825,6),(426086400,6),(409042968,5),(6656025,4),(425984025,4)]) (ball_cons h4095x6 (ball_cons h4095x7 (ball_cons h4095x8 (ball_cons h4095x10 (ball_cons h4095x12 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x14 : impossible 7720989 4095 5 :=
  certRestrict (by decide +kernel) h4095x0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x15 : impossible 221511693 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x16 : impossible 494260253 4095 8 :=
  certBound (ls := [(477216796,8),(221564941,7),(426086425,7),(7720989,6),(221511693,6),(419532825,6),(426086400,6)]) (ball_cons h4095x4 (ball_cons h4095x5 (ball_cons h4095x13 (ball_cons h4095x14 (ball_cons h4095x15 (ball_cons h4095x6 (ball_cons h4095x7 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x17 : impossible 436314138 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x18 : impossible 443129856 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x19 : impossible 443023386 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x20 : impossible 306782226 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x21 : impossible 443129882 4095 6 :=
  certBound (ls := [(436314138,6),(443129856,6),(443023386,5),(306782226,5)]) (ball_cons h4095x17 (ball_cons h4095x18 (ball_cons h4095x19 (ball_cons h4095x20 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x22 : impossible 503439390 4095 6 :=
  certBound (ls := [(436314138,6)]) (ball_cons h4095x17 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x23 : impossible 503316510 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x24 : impossible 511180830 4095 6 :=
  certBound (ls := [(477102108,6),(443023386,5),(503316510,5)]) (ball_cons h4095x2 (ball_cons h4095x19 (ball_cons h4095x23 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x25 : impossible 5857302 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x26 : impossible 511303710 4095 8 :=
  certBound (ls := [(477216796,8),(443129882,7),(503439390,7),(511180830,7),(5857302,6)]) (ball_cons h4095x4 (ball_cons h4095x21 (ball_cons h4095x22 (ball_cons h4095x24 (ball_cons h4095x25 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x27 : impossible 528347167 4095 9 :=
  certBound (ls := [(494260253,9),(511303710,9)]) (ball_cons h4095x16 (ball_cons h4095x26 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x28 : impossible 7518056455 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x29 : impossible 23628177430 4095 6 :=
  certBound (ls := [(5857302,6)]) (ball_cons h4095x25 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x30 : impossible 24702091287 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x31 : impossible 20406153235 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x32 : impossible 22554169344 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x33 : impossible 22554169365 4095 5 :=
  certRestrict (by decide +kernel) h4095x32

def h4095x34L : List (Nat × Nat) := [(7518056455,7),(23628177430,7),(24702091287,7),(20406153235,6),(22554169365,6)]
def h4095x34W : List W := [compactW 23 1023 7889003452832775 0 0,compactW 94208 1047552 63112027622662200 4096 0,compactW 6029312 1099510579200 216384094706270400 0 0,compactW 24696061952 1152920405095219200 865536378825081600 0 0,compactW 1074008065 1124800395214848 82271036008113225 64 0,compactW 2148016130 1072694271 306544134167216400 16777216 0,compactW 4296032260 1151796703137890304 38318016770902050 262144 0,compactW 17184129040 1047552 725788317660615300 1 0]
def h4095x34T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x34D : checkNode (stock 4095) 24702185495 5370347522 19331837973 1152921504606846975 545392672 579475553 8 h4095x34L h4095x34W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x34R : noStates 24702185495 5370347522 19331837973 1152921504606846975 545392672 8 1 (initialStates h4095x34W 1152921504606846975 545392672 579475553 8) = true := by
  rw [show initialStates h4095x34W 1152921504606846975 545392672 579475553 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h4095x34W 579475553) from rfl]
  apply replaySound h4095x34T
  simp only [h4095x34T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x34 : impossible 24702185495 4095 8 :=
  prove_submat h4095x34D (ball_cons h4095x28 (ball_cons h4095x29 (ball_cons h4095x30 (ball_cons h4095x31 (ball_cons h4095x33 ball_nil))))) h4095x34R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x35 : impossible 7518027783 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x36 : impossible 7633633287 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x37 : impossible 3272343555 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x38 : impossible 3272343552 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x39 : impossible 7635468288 4095 3 :=
  certRestrict (by decide +kernel) h4095x38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x40 : impossible 7635468295 4095 6 :=
  certBound (ls := [(7518027783,6),(7633633287,5),(3272343555,5),(7635468288,4)]) (ball_cons h4095x35 (ball_cons h4095x36 (ball_cons h4095x37 (ball_cons h4095x39 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x41 : impossible 23997186070 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x42 : impossible 20724842515 4095 4 :=
  certRestrict (by decide +kernel) h4095x37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x43 : impossible 25087967255 4095 7 :=
  certBound (ls := [(7635468295,7),(24702091287,7),(23997186070,6),(20724842515,5)]) (ball_cons h4095x40 (ball_cons h4095x30 (ball_cons h4095x41 (ball_cons h4095x42 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x44 : impossible 25082032151 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x45 : impossible 22906490880 4095 6 :=
  certBound (ls := [(22554169344,6)]) (ball_cons h4095x32 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x46 : impossible 23628177408 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x47 : impossible 23997276160 4095 6 :=
  certBound (ls := [(23628177408,6)]) (ball_cons h4095x46 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x48 : impossible 20719939603 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x49L : List (Nat × Nat) := [(24702185495,9),(25087967255,8),(25082032151,7),(7635468295,7),(22906490880,7),(23628177430,7),(23997276160,7),(20406153235,6),(20719939603,6)]
def h4095x49n0 : Nat := word60 [7889003452832775,7523539975]
def h4095x49n1 : Nat := word60 [63112027622662200,60188319800]
def h4095x49n2 : Nat := word60 [216384094706270400,206359953600]
def h4095x49n3 : Nat := word60 [1152920405095219200,1048575]
def h4095x49n4 : Nat := word60 [0,1099510579200]
def h4095x49n5 : Nat := word60 [865536378825081600,825439814400]
def h4095x49n6 : Nat := word60 [1124800395214848,1072693248]
def h4095x49n7 : Nat := word60 [82271036008113225,78459774025]
def h4095x49n8 : Nat := word60 [306544134167216400,292343267600]
def h4095x49n9 : Nat := word60 [1098437885952,1098437886975]
def h4095x49n10 : Nat := word60 [38318016770902050,36542908450]
def h4095x49n11 : Nat := word60 [1047552,1047552]
def h4095x49n12 : Nat := word60 [725788317660615300,692165677700]
def h4095x49n13 : Nat := word60 [1152921504606846975,1099511627775]
def h4095x49W : List W := [compactW 23 1023 h4095x49n0 68736253952 0,compactW 94208 1047552 h4095x49n1 262208 0,compactW 6029312 1099510579200 h4095x49n2 281474976714752 0,compactW 385875968 h4095x49n3 0 4399120252929 0,compactW 24696061952 h4095x49n4 h4095x49n5 0 0,compactW 1090785281 h4095x49n6 h4095x49n7 69793218560 0,compactW 2181570562 1151795605772698623 h4095x49n8 16777216 0,compactW 4363141124 h4095x49n9 h4095x49n10 285873023221760 0,compactW 17452564496 h4095x49n11 h4095x49n12 262144 0]
def h4095x49T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x49D : checkNode (stock 4095) 25088061463 5756223490 19331837973 h4095x49n13 9150170671482912 10007929361672288 9 h4095x49L h4095x49W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x49R : noStates 25088061463 5756223490 19331837973 h4095x49n13 9150170671482912 9 1 (initialStates h4095x49W h4095x49n13 9150170671482912 10007929361672288 9) = true := by
  rw [show initialStates h4095x49W h4095x49n13 9150170671482912 10007929361672288 9 = [247, 375, 439, 471, 503].map (rootCode h4095x49W 10007929361672288) from rfl]
  apply replaySound h4095x49T
  simp only [h4095x49T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x49 : impossible 25088061463 4095 9 :=
  prove_submat h4095x49D (ball_cons h4095x34 (ball_cons h4095x43 (ball_cons h4095x44 (ball_cons h4095x40 (ball_cons h4095x45 (ball_cons h4095x29 (ball_cons h4095x47 (ball_cons h4095x31 (ball_cons h4095x48 ball_nil))))))))) h4095x49R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x50 : impossible 460173339 4095 7 :=
  certBound (ls := [(426086425,7),(443129882,7)]) (ball_cons h4095x13 (ball_cons h4095x21 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x51 : impossible 26843648025 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x52 : impossible 27262976025 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x53 : impossible 27263078400 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x54 : impossible 27263078425 4095 7 :=
  certBound (ls := [(419532825,6),(26843648025,6),(27262976025,6),(27263078400,6)]) (ball_cons h4095x6 (ball_cons h4095x51 (ball_cons h4095x52 (ball_cons h4095x53 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x55 : impossible 26850201600 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x56 : impossible 27269529600 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x57 : impossible 27269632000 4095 7 :=
  certBound (ls := [(426086400,6),(26850201600,6),(27263078400,6),(27269529600,6)]) (ball_cons h4095x7 (ball_cons h4095x55 (ball_cons h4095x53 (ball_cons h4095x56 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x58 : impossible 27917393946 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x59 : impossible 28353495066 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x60 : impossible 28353601536 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x61 : impossible 28353601562 4095 7 :=
  certBound (ls := [(436314138,6),(27917393946,6),(28353495066,6),(28353601536,6)]) (ball_cons h4095x17 (ball_cons h4095x58 (ball_cons h4095x59 (ball_cons h4095x60 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x62 : impossible 11998638091 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x63 : impossible 11814088715 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x64 : impossible 11998593035 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x65L : List (Nat × Nat) := [(460173339,8),(27263078425,8),(27269632000,8),(28353601562,8),(11998638091,7),(443129882,7),(11814088715,6),(11998593035,6),(20406153235,6)]
def h4095x65n0 : Nat := word60 [3381001479785475,3224374275]
def h4095x65n1 : Nat := word60 [31556013811331100,30094159900]
def h4095x65n2 : Nat := word60 [108192047353135200,103179976800]
def h4095x65n3 : Nat := word60 [1151795604700004352,1048575]
def h4095x65n4 : Nat := word60 [144256063137513600,137573302400]
def h4095x65n5 : Nat := word60 [0,1099510579200]
def h4095x65n6 : Nat := word60 [865536378825081600,825439814400]
def h4095x65n7 : Nat := word60 [1151795604700004352,1072693248]
def h4095x65n8 : Nat := word60 [41699018250687525,39767282725]
def h4095x65n9 : Nat := word60 [1098437886975,1023]
def h4095x65n10 : Nat := word60 [297528130221121800,283744936200]
def h4095x65n11 : Nat := word60 [1124800396262400,1098437885952]
def h4095x65n12 : Nat := word60 [162288071029702800,154769965200]
def h4095x65n13 : Nat := word60 [1072693248,1047552]
def h4095x65n14 : Nat := word60 [651406285105334850,621229443650]
def h4095x65n15 : Nat := word60 [1152921504606846975,1099511627775]
def h4095x65W : List W := [compactW 27 1048575 h4095x65n0 4096 0,compactW 110592 1072693248 h4095x65n1 4398046511104 0,compactW 7077888 1125898833100800 h4095x65n2 262208 0,compactW 452984832 h4095x65n3 h4095x65n4 281543696187392 0,compactW 28991029248 h4095x65n5 h4095x65n6 1073741825 0,compactW 1090785281 h4095x65n7 h4095x65n8 1074003968 0,compactW 2181570562 h4095x65n9 h4095x65n10 4160 0,compactW 8726282248 h4095x65n11 h4095x65n12 281474976710656 0,compactW 17452564496 h4095x65n13 h4095x65n14 4466782765056 0]
def h4095x65T : ReplayTree := (.s 4 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x65D : checkNode (stock 4095) 29451202587 9985130506 19466072081 h4095x65n15 9150170671482912 10007998080882785 9 h4095x65L h4095x65W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x65R : noStates 29451202587 9985130506 19466072081 h4095x65n15 9150170671482912 9 1 (initialStates h4095x65W h4095x65n15 9150170671482912 10007998080882785 9) = true := by
  rw [show initialStates h4095x65W h4095x65n15 9150170671482912 10007998080882785 9 = [250, 378, 442, 443, 474, 506].map (rootCode h4095x65W 10007998080882785) from rfl]
  apply replaySound h4095x65T
  simp only [h4095x65T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x65 : impossible 29451202587 4095 9 :=
  prove_submat h4095x65D (ball_cons h4095x50 (ball_cons h4095x54 (ball_cons h4095x57 (ball_cons h4095x61 (ball_cons h4095x62 (ball_cons h4095x21 (ball_cons h4095x63 (ball_cons h4095x64 (ball_cons h4095x31 ball_nil))))))))) h4095x65R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x66 : impossible 30534647808 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x67 : impossible 30541873152 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x68 : impossible 21815705600 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x69 : impossible 30541987840 4095 6 :=
  certBound (ls := [(477216768,6),(30534647808,6),(30541873152,5),(21815705600,5)]) (ball_cons h4095x3 (ball_cons h4095x66 (ball_cons h4095x67 (ball_cons h4095x68 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x70 : impossible 494141440 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x71 : impossible 221511680 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x72 : impossible 14180155392 4095 3 :=
  certRestrict (by decide +kernel) h4095x71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x73 : impossible 31632654336 4095 6 :=
  certBound (ls := [(27269529600,6),(30541873152,5),(494141440,5),(14180155392,4)]) (ball_cons h4095x56 (ball_cons h4095x67 (ball_cons h4095x70 (ball_cons h4095x72 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x74 : impossible 31146233856 4095 5 :=
  certRestrict (by decide +kernel) h4095x32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x75 : impossible 31625170944 4095 5 :=
  certRestrict (by decide +kernel) h4095x53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x76 : impossible 31632773120 4095 8 :=
  certBound (ls := [(27269632000,8),(22906490880,7),(30541987840,7),(31632654336,7),(31146233856,6),(31625170944,6),(477216768,6)]) (ball_cons h4095x57 (ball_cons h4095x45 (ball_cons h4095x69 (ball_cons h4095x73 (ball_cons h4095x74 (ball_cons h4095x75 (ball_cons h4095x3 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x77 : impossible 31632773149 4095 9 :=
  certBound (ls := [(494260253,9),(31632773120,9)]) (ball_cons h4095x16 (ball_cons h4095x76 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x78 : impossible 30064885788 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x79 : impossible 30534533148 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x80 : impossible 30534647836 4095 7 :=
  certBound (ls := [(469876764,6),(30064885788,6),(30534533148,6),(30534647808,6)]) (ball_cons h4095x1 (ball_cons h4095x78 (ball_cons h4095x79 (ball_cons h4095x66 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x81 : impossible 32715694110 4095 8 :=
  certBound (ls := [(28353601562,8),(30534647836,8)]) (ball_cons h4095x61 (ball_cons h4095x80 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x82 : impossible 32723558430 4095 9 :=
  certBound (ls := [(511303710,9),(32715694110,9)]) (ball_cons h4095x26 (ball_cons h4095x81 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x83 : impossible 11814043659 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x84 : impossible 16106127375 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x85 : impossible 16110059535 4095 6 :=
  certBound (ls := [(7518027783,6),(11814043659,5),(16106127375,5)]) (ball_cons h4095x35 (ball_cons h4095x83 (ball_cons h4095x84 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x86 : impossible 16110120975 4095 7 :=
  certBound (ls := [(7518056455,7),(16110059535,7),(11814088715,6)]) (ball_cons h4095x28 (ball_cons h4095x85 (ball_cons h4095x63 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x87 : impossible 26850201625 4095 5 :=
  certRestrict (by decide +kernel) h4095x51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x88 : impossible 31146233885 4095 7 :=
  certBound (ls := [(22554169365,6),(26850201625,6),(7454748,6)]) (ball_cons h4095x33 (ball_cons h4095x87 (ball_cons h4095x0 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x89 : impossible 32212377630 4095 6 :=
  certBound (ls := [(27917393946,6)]) (ball_cons h4095x58 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x90 : impossible 32220241950 4095 7 :=
  certBound (ls := [(23628177430,7),(32212377630,7)]) (ball_cons h4095x29 (ball_cons h4095x89 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x91 : impossible 33294123039 4095 7 :=
  certBound (ls := [(16110059535,7),(24702091287,7)]) (ball_cons h4095x85 (ball_cons h4095x30 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x92 : impossible 24702185472 4095 6 :=
  certBound (ls := [(22554169344,6)]) (ball_cons h4095x32 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x93 : impossible 33294249984 4095 7 :=
  certBound (ls := [(24702185472,7),(31146233856,6)]) (ball_cons h4095x92 (ball_cons h4095x74 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x94 : impossible 6123543 4095 5 :=
  certRestrict (by decide +kernel) h4095x25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x95 : impossible 8253471 4095 6 :=
  certBound (ls := [(6123543,6)]) (ball_cons h4095x94 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x96 : impossible 28991139867 4095 6 :=
  certBound (ls := [(26843648025,6)]) (ball_cons h4095x51 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x97 : impossible 33294250015 4095 9 :=
  certBound (ls := [(24702185495,9),(16110120975,8),(31146233885,8),(32220241950,8),(33294123039,8),(33294249984,8),(8253471,7),(28991139867,7)]) (ball_cons h4095x34 (ball_cons h4095x86 (ball_cons h4095x88 (ball_cons h4095x90 (ball_cons h4095x91 (ball_cons h4095x93 (ball_cons h4095x95 (ball_cons h4095x96 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x98 : impossible 31625170973 4095 7 :=
  certRestrict (by decide +kernel) h4095x54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x99 : impossible 16357847055 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x100 : impossible 520220703 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x101 : impossible 33286123551 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x102 : impossible 33806217216 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x103 : impossible 486658077 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x104 : impossible 16357785615 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x105 : impossible 24696156183 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x106 : impossible 31138631709 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x107 : impossible 31625052189 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x108 : impossible 11995709451 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x109 : impossible 15267266574 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x110 : impossible 251719695 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x111 : impossible 7633661959 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x112 : impossible 16106188815 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x113 : impossible 16357847040 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x114 : impossible 25081937943 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x115 : impossible 25082032128 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x116 : impossible 33285996575 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x117 : impossible 33286123520 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x118 : impossible 33806090240 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x119 : impossible 11995754496 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x120 : impossible 15267323904 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x121 : impossible 22900985856 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x122 : impossible 23622410262 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x123 : impossible 251658255 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x124 : impossible 26172555288 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x125 : impossible 32715571200 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x126 : impossible 127007 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x127 : impossible 218157069 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x128 : impossible 318844947 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x129 : impossible 20719861779 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x130 : impossible 20719939584 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x131 : impossible 23991418902 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x132 : impossible 122910 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x133 : impossible 486539293 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x134 : impossible 3271569411 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x135 : impossible 9814708233 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x136 : impossible 10905231370 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x137 : impossible 13086277644 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x138 : impossible 16357785600 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x139 : impossible 18538893329 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x140L : List (Nat × Nat) := [(31625170973,8),(27263078425,8),(28353601562,8),(16357847055,7),(25082032151,7),(520220703,7),(33286123551,7),(33806217216,7),(486658077,6),(16357785615,6),(20719939603,6),(24696156183,6),(31138631709,6),(31625052189,6),(419532825,6),(436314138,6),(11995709451,6),(15267266574,6),(26843648025,6),(27263078400,6),(28353495066,6),(30064885788,6),(251719695,5),(7633661959,5),(16106188815,5),(16357847040,5),(25081937943,5),(25082032128,5),(33285996575,5),(33286123520,5),(33806090240,5),(7633633287,5),(11995754496,5),(15267323904,5),(22900985856,5),(23622410262,5),(251658255,5),(16106127375,5),(26172555288,5),(32715571200,5),(127007,4),(218157069,4),(318844947,4),(20719861779,4),(20719939584,4),(23991418902,4),(122910,4),(486539293,4),(3271569411,4),(9814708233,4),(10905231370,4),(13086277644,4),(16357785600,4),(18538893329,4)]
def h4095x140n0 : Nat := word60 [7889003452832775,7523539975]
def h4095x140n1 : Nat := positions [42,114,150,162,174,180,192,198,204,234,264,312]
def h4095x140n2 : Nat := word60 [135240059191419000,128974971000]
def h4095x140n3 : Nat := positions [54,78,96,102,120,156,168,180,186,216,222,234,258,270,282,312]
def h4095x140n4 : Nat := word60 [1152921503533105152,1023]
def h4095x140n5 : Nat := word60 [144256063137513600,137573302400]
def h4095x140n6 : Nat := positions [36,66,72,108,126,144,168,174,210,222,240,276]
def h4095x140n7 : Nat := word60 [0,1099511626752]
def h4095x140n8 : Nat := word60 [865536378825081600,825439814400]
def h4095x140n9 : Nat := positions [30,48,84,90,132,216,240,246,252,276,282]
def h4095x140n10 : Nat := word60 [1098437885952,1047552]
def h4095x140n11 : Nat := word60 [10143004439356425,9673122825]
def h4095x140n12 : Nat := positions [12,90,102,120,126,198,210,228,234,270,276,300,306]
def h4095x140n13 : Nat := word60 [306544134167216400,292343267600]
def h4095x140n14 : Nat := positions [0,6,48,72,78,84,108,114,126,204,228,246,282,294,306,318]
def h4095x140n15 : Nat := word60 [1151795604700004352,1072693248]
def h4095x140n16 : Nat := word60 [38318016770902050,36542908450]
def h4095x140n17 : Nat := word60 [4160,18295943296188417,1,281474976714752,18295873503236096,262145]
def h4095x140n18 : Nat := word60 [1047552,1098437885952]
def h4095x140n19 : Nat := word60 [216384094706270400,206359953600]
def h4095x140n20 : Nat := word60 [16777216,65,4466766249984,1090519104,281476067495936,262144]
def h4095x140n21 : Nat := word60 [1072693248,1023]
def h4095x140n22 : Nat := word60 [581532254523101700,554592375300]
def h4095x140n23 : Nat := positions [18,54,96,102,132,138,144,150,186,192,198,216,222,246,288,294,300,306,312]
def h4095x140n24 : Nat := word60 [1152921504606846975,1099511627775]
def h4095x140n25 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,8521760]
def h4095x140n26 : Nat := word60 [640507479147026529,640511947003803875,658812288346769635,658812288346769700,677112629689735525,9853285]
def h4095x140W : List W := [compactW 31 1048575 h4095x140n0 h4095x140n1 0,compactW 126976 1072693248 h4095x140n2 h4095x140n3 0,compactW 520093696 h4095x140n4 h4095x140n5 h4095x140n6 0,compactW 33285996544 h4095x140n7 h4095x140n8 h4095x140n9 0,compactW 1090523137 h4095x140n10 h4095x140n11 h4095x140n12 0,compactW 2181046274 1124800395215871 h4095x140n13 h4095x140n14 0,compactW 4362092548 h4095x140n15 h4095x140n16 h4095x140n17 0,compactW 8724185096 h4095x140n18 h4095x140n19 h4095x140n20 0,compactW 17448370192 h4095x140n21 h4095x140n22 h4095x140n23 0]
def h4095x140T : ReplayTree := (.s 4 (.s 2 .d .d) (.s 1 (.e (.s 23 .d .d) .d) .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x140D : checkNode (stock 4095) 33806217247 14344585226 19461632021 h4095x140n24 h4095x140n25 h4095x140n26 9 h4095x140L h4095x140W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x140R : noStates 33806217247 14344585226 19461632021 h4095x140n24 h4095x140n25 9 1 (initialStates h4095x140W h4095x140n24 h4095x140n25 h4095x140n26 9) = true := by
  rw [show initialStates h4095x140W h4095x140n24 h4095x140n25 h4095x140n26 9 = [423, 427, 429, 430, 431, 439, 443, 445, 446, 447].map (rootCode h4095x140W h4095x140n26) from rfl]
  apply replaySound h4095x140T
  simp only [h4095x140T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x140 : impossible 33806217247 4095 9 :=
  prove_submat h4095x140D (ball_cons h4095x98 (ball_cons h4095x54 (ball_cons h4095x61 (ball_cons h4095x99 (ball_cons h4095x44 (ball_cons h4095x100 (ball_cons h4095x101 (ball_cons h4095x102 (ball_cons h4095x103 (ball_cons h4095x104 (ball_cons h4095x48 (ball_cons h4095x105 (ball_cons h4095x106 (ball_cons h4095x107 (ball_cons h4095x6 (ball_cons h4095x17 (ball_cons h4095x108 (ball_cons h4095x109 (ball_cons h4095x51 (ball_cons h4095x53 (ball_cons h4095x59 (ball_cons h4095x78 (ball_cons h4095x110 (ball_cons h4095x111 (ball_cons h4095x112 (ball_cons h4095x113 (ball_cons h4095x114 (ball_cons h4095x115 (ball_cons h4095x116 (ball_cons h4095x117 (ball_cons h4095x118 (ball_cons h4095x36 (ball_cons h4095x119 (ball_cons h4095x120 (ball_cons h4095x121 (ball_cons h4095x122 (ball_cons h4095x123 (ball_cons h4095x84 (ball_cons h4095x124 (ball_cons h4095x125 (ball_cons h4095x126 (ball_cons h4095x127 (ball_cons h4095x128 (ball_cons h4095x129 (ball_cons h4095x130 (ball_cons h4095x131 (ball_cons h4095x132 (ball_cons h4095x133 (ball_cons h4095x134 (ball_cons h4095x135 (ball_cons h4095x136 (ball_cons h4095x137 (ball_cons h4095x138 (ball_cons h4095x139 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) h4095x140R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x141 : impossible 29444124699 4095 8 :=
  certBound (ls := [(27263078425,8),(28353601562,8)]) (ball_cons h4095x54 (ball_cons h4095x61 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x142 : impossible 27924209664 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x143 : impossible 28360310784 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x144 : impossible 28360417280 4095 7 :=
  certBound (ls := [(443129856,6),(27924209664,6),(28353601536,6),(28360310784,6)]) (ball_cons h4095x18 (ball_cons h4095x142 (ball_cons h4095x60 (ball_cons h4095x143 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x145 : impossible 29451202560 4095 8 :=
  certBound (ls := [(27269632000,8),(28360417280,8)]) (ball_cons h4095x57 (ball_cons h4095x144 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x146 : impossible 187432971 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x147 : impossible 255590415 4095 6 :=
  certBound (ls := [(221511693,6),(187432971,5),(251658255,5)]) (ball_cons h4095x15 (ball_cons h4095x146 (ball_cons h4095x123 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x148 : impossible 187478027 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x149 : impossible 255651855 4095 7 :=
  certBound (ls := [(221564941,7),(255590415,7),(187478027,6)]) (ball_cons h4095x5 (ball_cons h4095x147 (ball_cons h4095x148 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x150 : impossible 25088061440 4095 7 :=
  certBound (ls := [(22906490880,7),(23997276160,7)]) (ball_cons h4095x45 (ball_cons h4095x47 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x151 : impossible 14176747533 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x152 : impossible 9817030665 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x153 : impossible 14180155405 4095 6 :=
  certBound (ls := [(221511693,6),(14176747533,5),(9817030665,5)]) (ball_cons h4095x15 (ball_cons h4095x151 (ball_cons h4095x152 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x154 : impossible 31632654365 4095 7 :=
  certBound (ls := [(14180155405,7),(31632654336,7)]) (ball_cons h4095x153 (ball_cons h4095x73 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x155 : impossible 7635496967 4095 7 :=
  certBound (ls := [(7518056455,7),(7635468295,7)]) (ball_cons h4095x28 (ball_cons h4095x40 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x156 : impossible 391999511 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x157 : impossible 16361779200 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x158 : impossible 28998217755 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x159 : impossible 29451091995 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x160 : impossible 528220191 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x161 : impossible 528347136 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x162 : impossible 15270993934 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x163 : impossible 20724920339 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x164 : impossible 374956054 4095 6 :=
  certBound (ls := [(5857302,6)]) (ball_cons h4095x25 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x165 : impossible 7987230 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x166 : impossible 494141469 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x167 : impossible 511303680 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x168 : impossible 15270936590 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x169 : impossible 16361717760 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x170 : impossible 20724920320 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x171 : impossible 23991509014 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x172 : impossible 27269529625 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x173 : impossible 28360310810 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x174 : impossible 30072225820 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x175 : impossible 30541873180 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x176 : impossible 32220241920 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x177 : impossible 11998593024 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x178 : impossible 238608398 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x179 : impossible 323825683 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x180 : impossible 391999488 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x181 : impossible 460062747 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x182 : impossible 13962104845 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x183 : impossible 14180208640 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x184 : impossible 15036112910 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x185 : impossible 15270993920 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x186 : impossible 22900985877 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x187 : impossible 22906404885 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x188 : impossible 25087967232 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x189 : impossible 28998107163 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x190 : impossible 31146115101 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x191 : impossible 32220119070 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x192 : impossible 8253440 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x193 : impossible 520093727 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x194 : impossible 528220160 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x195 : impossible 3272355843 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x196 : impossible 6544711686 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x197 : impossible 9817067529 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x198 : impossible 10907852810 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x199 : impossible 13089423372 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x200 : impossible 21815705620 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x201 : impossible 26178846744 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x202 : impossible 33294123008 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x203 : impossible 184594443 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x204 : impossible 187478016 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x205 : impossible 221564928 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x206 : impossible 234938382 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x207 : impossible 374956032 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x208 : impossible 7518056448 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x209 : impossible 11811205131 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x210 : impossible 11814088704 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x211 : impossible 15032442894 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x212 : impossible 20401172499 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x213 : impossible 20406153216 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x214 : impossible 23628087318 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x215 : impossible 460062720 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x216 : impossible 26178846720 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x217 : impossible 29444014080 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x218L : List (Nat × Nat) := [(528347167,10),(25088061463,10),(29451202587,10),(31632773149,10),(32723558430,10),(33294250015,10),(33806217247,10),(494260253,9),(511303710,9),(24702185495,9),(29444124699,9),(29451202560,9),(31632773120,9),(255651855,8),(460173339,8),(16110120975,8),(25087967255,8),(25088061440,8),(31146233885,8),(31625170973,8),(31632654365,8),(32220241950,8),(7635496967,8),(33294249984,8),(477216796,8),(27263078425,8),(27269632000,8),(30534647836,8),(391999511,7),(16357847055,7),(16361779200,7),(25082032151,7),(28998217755,7),(29451091995,7),(8253471,7),(520220703,7),(528220191,7),(528347136,7),(11998638091,7),(15270993934,7),(20724920339,7),(33286123551,7),(33806217216,7),(221564941,7),(255590415,7),(374956054,7),(426086425,7),(443129882,7),(503439390,7),(511180830,7),(7518056455,7),(7635468295,7),(14180155405,7),(16110059535,7),(22906490880,7),(23628177430,7),(23997276160,7),(24702091287,7),(24702185472,7),(28991139867,7),(30541987840,7),(31632654336,7),(32212377630,7),(6123543,6),(7987230,6),(187478027,6),(494141469,6),(511303680,6),(11814088715,6),(11998593035,6),(15270936590,6),(16357785615,6),(16361717760,6),(20406153235,6),(20719939603,6),(20724920320,6),(22554169365,6),(23991509014,6),(23997186070,6),(24696156183,6),(26850201625,6),(27269529625,6),(28360310810,6),(30072225820,6),(30541873180,6),(31138631709,6),(31146233856,6),(31625052189,6),(32220241920,6),(7454748,6),(221511693,6),(419532825,6),(436314138,6),(469876764,6),(477102108,6),(477216768,6),(7518027783,6),(11995709451,6),(11998593024,6),(15267266574,6),(22554169344,6),(23628177408,6),(26843648025,6),(26850201600,6),(27262976025,6),(27263078400,6),(27269529600,6),(27917393946,6),(27924209664,6),(28353495066,6),(28353601536,6),(28360310784,6),(30064885788,6),(30534533148,6),(30534647808,6),(238608398,5),(251719695,5),(323825683,5),(391999488,5),(460062747,5),(7633661959,5),(13962104845,5),(14180208640,5),(15036112910,5),(15270993920,5),(16357847040,5),(20724842515,5),(22900985877,5),(22906404885,5),(25081937943,5),(25082032128,5),(25087967232,5),(28998107163,5),(31146115101,5),(32220119070,5),(8253440,5),(520093727,5),(528220160,5),(3272355843,5),(6544711686,5),(9817067529,5),(10907852810,5),(13089423372,5),(21815705620,5),(26178846744,5),(33285996575,5),(33286123520,5),(33294123008,5),(33806090240,5),(184594443,5),(187432971,5),(187478016,5),(221564928,5),(234938382,5),(374956032,5),(7518056448,5),(7633633287,5),(11811205131,5),(11814043659,5),(11814088704,5),(11995754496,5),(14176747533,5),(15032442894,5),(15267323904,5),(20401172499,5),(20406153216,5),(22900985856,5),(23622410262,5),(23628087318,5),(30541873152,5),(306782226,5),(409042968,5),(460062720,5),(494141440,5),(503316510,5),(3272343555,5),(9817030665,5),(16106127375,5),(21815705600,5),(26172555288,5),(26178846720,5),(29444014080,5),(32715571200,5)]
def h4095x218n0 : Nat := word60 [1970805990780935,1970805990780935,117469191]
def h4095x218n1 : Nat := positions [66,72,102,138,156,180,222,252,324,336,348,360,366,402,432,450,516,528,570,588,600,606,618,630,636,648,660,666,684,708,732,744,750,780,786,810,822,876,882,888,906,912,924,930,954,960,978,990,996,1014,1032,1038,1068,1080,1086,1092]
def h4095x218n2 : Nat := word60 [33785245556244600,33785245556244600,2013757560]
def h4095x218n3 : Nat := positions [96,120,198,216,264,294,306,312,318,342,366,396,414,420,426,432,468,486,492,504,522,540,564,576,582,588,594,624,636,654,666,678,714,756,768,774,786,792,798,804,816,822,870,882,888,900,936,948,966,1008,1014,1032,1038,1044,1050,1056,1062,1086,1092]
def h4095x218n4 : Nat := word60 [1152921435887370240,4095]
def h4095x218n5 : Nat := word60 [108112785779982720,108112785779982720,6444024192]
def h4095x218n6 : Nat := positions [36,60,114,150,162,174,186,210,246,252,288,354,372,426,444,462,474,510,522,546,552,558,582,594,612,624,630,642,654,660,672,678,684,696,720,750,762,774,780,816,870,876,888,894,918,936,942,960,966,972,978,984,996,1002,1044,1062,1074,1086,1092]
def h4095x218n7 : Nat := word60 [0,1152921504606842880]
def h4095x218n8 : Nat := positions [9,21,33,45,57,69,81,93,105,117,129,141,153]
def h4095x218n9 : Nat := positions [30,54,90,108,126,138,192,204,246,300,318,330,342,348,354,372,378,384,408,438,456,474,480,498,510,516,528,534,576,600,606,612,618,642,648,672,726,738,792,798,804,810,870,876,882,930,942,948,954,972,984,990,1002,1008,1062]
def h4095x218n10 : Nat := word60 [0,0,68719476735]
def h4095x218n11 : Nat := word60 [864902286239861760,864902286239861760,51552193536]
def h4095x218n12 : Nat := word60 [285873023221761,17039360,281474993487872,4467856506880,18300341342961664,0,4467856769024,0,18014398509481984,1090785345,0,18300341325922304,0,4467839729664,18014398509481984,17043521,0,17043521]
def h4095x218n13 : Nat := word60 [0,16773120,4095]
def h4095x218n14 : Nat := word60 [38571488676712585,38571488676712585,2299039881]
def h4095x218n15 : Nat := positions [24,48,126,144,162,234,270,282,288,294,330,336,360,372,384,402,420,462,468,492,498,504,528,534,552,558,564,570,594,606,642,648,654,660,666,672,678,684,690,738,744,804,834,846,852,858,864,918,924,972,978,1002,1008,1014,1020,1026,1044,1068,1074,1080,1092]
def h4095x218n16 : Nat := word60 [281406257238015,68702699520]
def h4095x218n17 : Nat := word60 [292805461487453200,292805461487453200,17452565520]
def h4095x218n18 : Nat := word60 [4398046773248,18295873486196736,4467856506881,0,68719738880,16781312,68719476801,68719476736,18018866366251073,1090781249,69810262017,17043456,285873023225920,262144,17043457,4096,18014467228958784,18295942205931584,1]
def h4095x218n19 : Nat := word60 [1152640029630136320,281406257233920,16773120]
def h4095x218n20 : Nat := word60 [9572486240935970,9572486240935970,570564642]
def h4095x218n21 : Nat := positions [12,60,66,84,150,156,192,198,228,240,276,282,354,390,408,414,438,444,450,480,486,492,546,552,582,588,612,618,624,630,636,642,648,654,660,666,702,714,756,792,828,840,846,864,894,900,906,942,948,954,960,984,990,1020,1026,1032,1050,1056,1074,1080,1086]
def h4095x218n22 : Nat := word60 [16773120,4095,68702699520]
def h4095x218n23 : Nat := word60 [162169178669974080,162169178669974080,9666036288]
def h4095x218n24 : Nat := positions [6,54,96,102,132,168,186,240,270,300,306,324,330,336,342,348,378,438,444,450,456,462,468,474,576,600,606,702,708,720,756,762,768,774,780,786,828,834,858,924,930,936,984,990,996,1002,1008,1020,1050,1068]
def h4095x218n25 : Nat := word60 [68702699520,1152640029630136320]
def h4095x218n26 : Nat := word60 [649802889531771140,649802889531771140,38731270404]
def h4095x218n27 : Nat := word60 [0,1074003968,18014398509486080,18295873486192641,17039360,266305,18295874559934464,4161,0,18300340252180481,0,69793218560,1090785345,18295873486192640,18014398509486145,18300341326188609,266305,4467839729664]
def h4095x218n28 : Nat := word60 [1152921504606846975,1152921504606846975,68719476735]
def h4095x218n29 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,133152]
def h4095x218n30 : Nat := word60 [622211535850575969,640511947003799714,658807820489996515,658812288346769700,658812288346769700,658812288346769700,677112629689731364,677112629689735525,677112629689735525,677112629689735525,677112629689735525,695412971015657829,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,158118]
def h4095x218W : List W := [compactW 31 16777215 h4095x218n0 h4095x218n1 0,compactW 126976 68702699520 h4095x218n2 h4095x218n3 0,compactW 8126464 h4095x218n4 h4095x218n5 h4095x218n6 0,compactW 520093696 h4095x218n7 h4095x218n8 h4095x218n9 0,compactW 33285996544 h4095x218n10 h4095x218n11 h4095x218n12 0,compactW 1090785281 h4095x218n13 h4095x218n14 h4095x218n15 0,compactW 2181570562 h4095x218n16 h4095x218n17 h4095x218n18 0,compactW 4363141124 h4095x218n19 h4095x218n20 h4095x218n21 0,compactW 8726282248 h4095x218n22 h4095x218n23 h4095x218n24 0,compactW 17452564496 h4095x218n25 h4095x218n26 h4095x218n27 0]
def h4095x218T : ReplayTree := (.s 20 (.s 13 (.s 8 (.s 5 .d (.s 2 .d .d)) (.s 3 (.s 2 .d .d) (.s 1 (.e (.s 13 .d .d) .d) (.e (.s 11 .d .d) .d)))) (.s 3 (.s 1 .d (.s 1 (.e (.s 10 (.s 6 .d .d) (.s 3 .d .d)) .d) .d)) (.s 2 (.s 1 (.e (.s 10 .d .d) .d) (.e (.s 7 (.s 4 .d (.s 1 .d .d)) (.s 1 .d (.s 8 .d .d))) .d)) (.s 1 (.e (.s 6 .d (.s 7 .d .d)) .d) .d)))) (.s 9 (.s 4 (.s 1 (.e (.s 9 .d .d) .d) (.s 2 .d (.e (.s 7 .d (.s 9 .d .d)) .d))) (.s 3 (.s 2 .d (.e (.s 8 .d .d) .d)) (.s 1 .d (.e (.s 9 .d .d) .d)))) (.s 3 (.s 1 (.e (.s 16 (.s 8 .d .d) (.s 7 .d .d)) .d) (.s 1 (.e (.s 16 .d .d) .d) .d)) (.s 2 (.s 1 (.e (.s 8 .d (.s 7 .d .d)) .d) .d) (.s 1 (.e (.s 12 .d .d) .d) (.e (.s 9 .d (.s 16 .d .d)) .d))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x218D : checkNode (stock 4095) 33814343711 14348255242 19466088469 h4095x218n28 h4095x218n29 h4095x218n30 11 h4095x218L h4095x218W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x218R : noStates 33814343711 14348255242 19466088469 h4095x218n28 h4095x218n29 11 1 (initialStates h4095x218W h4095x218n28 h4095x218n29 h4095x218n30 11) = true := by
  rw [show initialStates h4095x218W h4095x218n28 h4095x218n29 h4095x218n30 11 = [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023].map (rootCode h4095x218W h4095x218n30) from rfl]
  apply replaySound h4095x218T
  simp only [h4095x218T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x218 : impossible 33814343711 4095 11 :=
  prove_submat h4095x218D (ball_cons h4095x27 (ball_cons h4095x49 (ball_cons h4095x65 (ball_cons h4095x77 (ball_cons h4095x82 (ball_cons h4095x97 (ball_cons h4095x140 (ball_cons h4095x16 (ball_cons h4095x26 (ball_cons h4095x34 (ball_cons h4095x141 (ball_cons h4095x145 (ball_cons h4095x76 (ball_cons h4095x149 (ball_cons h4095x50 (ball_cons h4095x86 (ball_cons h4095x43 (ball_cons h4095x150 (ball_cons h4095x88 (ball_cons h4095x98 (ball_cons h4095x154 (ball_cons h4095x90 (ball_cons h4095x155 (ball_cons h4095x93 (ball_cons h4095x4 (ball_cons h4095x54 (ball_cons h4095x57 (ball_cons h4095x80 (ball_cons h4095x156 (ball_cons h4095x99 (ball_cons h4095x157 (ball_cons h4095x44 (ball_cons h4095x158 (ball_cons h4095x159 (ball_cons h4095x95 (ball_cons h4095x100 (ball_cons h4095x160 (ball_cons h4095x161 (ball_cons h4095x62 (ball_cons h4095x162 (ball_cons h4095x163 (ball_cons h4095x101 (ball_cons h4095x102 (ball_cons h4095x5 (ball_cons h4095x147 (ball_cons h4095x164 (ball_cons h4095x13 (ball_cons h4095x21 (ball_cons h4095x22 (ball_cons h4095x24 (ball_cons h4095x28 (ball_cons h4095x40 (ball_cons h4095x153 (ball_cons h4095x85 (ball_cons h4095x45 (ball_cons h4095x29 (ball_cons h4095x47 (ball_cons h4095x30 (ball_cons h4095x92 (ball_cons h4095x96 (ball_cons h4095x69 (ball_cons h4095x73 (ball_cons h4095x89 (ball_cons h4095x94 (ball_cons h4095x165 (ball_cons h4095x148 (ball_cons h4095x166 (ball_cons h4095x167 (ball_cons h4095x63 (ball_cons h4095x64 (ball_cons h4095x168 (ball_cons h4095x104 (ball_cons h4095x169 (ball_cons h4095x31 (ball_cons h4095x48 (ball_cons h4095x170 (ball_cons h4095x33 (ball_cons h4095x171 (ball_cons h4095x41 (ball_cons h4095x105 (ball_cons h4095x87 (ball_cons h4095x172 (ball_cons h4095x173 (ball_cons h4095x174 (ball_cons h4095x175 (ball_cons h4095x106 (ball_cons h4095x74 (ball_cons h4095x107 (ball_cons h4095x176 (ball_cons h4095x0 (ball_cons h4095x15 (ball_cons h4095x6 (ball_cons h4095x17 (ball_cons h4095x1 (ball_cons h4095x2 (ball_cons h4095x3 (ball_cons h4095x35 (ball_cons h4095x108 (ball_cons h4095x177 (ball_cons h4095x109 (ball_cons h4095x32 (ball_cons h4095x46 (ball_cons h4095x51 (ball_cons h4095x55 (ball_cons h4095x52 (ball_cons h4095x53 (ball_cons h4095x56 (ball_cons h4095x58 (ball_cons h4095x142 (ball_cons h4095x59 (ball_cons h4095x60 (ball_cons h4095x143 (ball_cons h4095x78 (ball_cons h4095x79 (ball_cons h4095x66 (ball_cons h4095x178 (ball_cons h4095x110 (ball_cons h4095x179 (ball_cons h4095x180 (ball_cons h4095x181 (ball_cons h4095x111 (ball_cons h4095x182 (ball_cons h4095x183 (ball_cons h4095x184 (ball_cons h4095x185 (ball_cons h4095x113 (ball_cons h4095x42 (ball_cons h4095x186 (ball_cons h4095x187 (ball_cons h4095x114 (ball_cons h4095x115 (ball_cons h4095x188 (ball_cons h4095x189 (ball_cons h4095x190 (ball_cons h4095x191 (ball_cons h4095x192 (ball_cons h4095x193 (ball_cons h4095x194 (ball_cons h4095x195 (ball_cons h4095x196 (ball_cons h4095x197 (ball_cons h4095x198 (ball_cons h4095x199 (ball_cons h4095x200 (ball_cons h4095x201 (ball_cons h4095x116 (ball_cons h4095x117 (ball_cons h4095x202 (ball_cons h4095x118 (ball_cons h4095x203 (ball_cons h4095x146 (ball_cons h4095x204 (ball_cons h4095x205 (ball_cons h4095x206 (ball_cons h4095x207 (ball_cons h4095x208 (ball_cons h4095x36 (ball_cons h4095x209 (ball_cons h4095x83 (ball_cons h4095x210 (ball_cons h4095x119 (ball_cons h4095x151 (ball_cons h4095x211 (ball_cons h4095x120 (ball_cons h4095x212 (ball_cons h4095x213 (ball_cons h4095x121 (ball_cons h4095x122 (ball_cons h4095x214 (ball_cons h4095x67 (ball_cons h4095x20 (ball_cons h4095x8 (ball_cons h4095x215 (ball_cons h4095x70 (ball_cons h4095x23 (ball_cons h4095x37 (ball_cons h4095x152 (ball_cons h4095x84 (ball_cons h4095x68 (ball_cons h4095x124 (ball_cons h4095x216 (ball_cons h4095x217 (ball_cons h4095x125 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) h4095x218R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x219 : impossible 869216256 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x220 : impossible 55616679936 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x221 : impossible 55629840384 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x222 : impossible 55630049280 4095 7 :=
  certBound (ls := [(869216256,6),(55616679936,6),(55629840384,6)]) (ball_cons h4095x219 (ball_cons h4095x220 (ball_cons h4095x221 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x223 : impossible 57811619840 4095 7 :=
  certBound (ls := [(22906490880,7)]) (ball_cons h4095x45 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x224 : impossible 58902405120 4095 7 :=
  certBound (ls := [(23997276160,7)]) (ball_cons h4095x47 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x225 : impossible 59070443520 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x226 : impossible 59978772480 4095 6 :=
  certBound (ls := [(55616679936,6)]) (ball_cons h4095x220 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x227 : impossible 59992965120 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x228L : List (Nat × Nat) := [(25088061440,8),(55630049280,8),(57811619840,8),(58902405120,8),(59070443520,7),(59978772480,7),(59992965120,7),(22906490880,7)]
def h4095x228n0 : Nat := word60 [540695966987089935,4028498880]
def h4095x228n1 : Nat := word60 [578432039683063920,30079458307]
def h4095x228n2 : Nat := word60 [1152921496016912384,131071]
def h4095x228n3 : Nat := word60 [2252899862446208,34376523780]
def h4095x228n4 : Nat := word60 [0,549755682816]
def h4095x228n5 : Nat := word60 [31540598074246912,481271332920]
def h4095x228n6 : Nat := word60 [17583596109824,268304384]
def h4095x228n7 : Nat := word60 [612788762585368593,4565632064]
def h4095x228n8 : Nat := word60 [76598595323171074,69290180744]
def h4095x228n9 : Nat := word60 [1116892716173623296,549487378495]
def h4095x228n10 : Nat := positions [2,13,24,35,46,57,68,79,90]
def h4095x228n11 : Nat := word60 [2047,131008]
def h4095x228n12 : Nat := word60 [9574824415396384,146100226065]
def h4095x228n13 : Nat := word60 [309773731086353608,328725508646]
def h4095x228n14 : Nat := word60 [1152921504606846975,549755813887]
def h4095x228W : List W := [compactW 225280 2047 h4095x228n0 68719476736 0,compactW 14417920 8589932544 h4095x228n1 1073741824 0,compactW 922746880 h4095x228n2 h4095x228n3 16777216 0,compactW 59055800320 h4095x228n4 h4095x228n5 0 0,compactW 1090785280 h4095x228n6 h4095x228n7 262144 0,compactW 2181570560 36011204837111808 h4095x228n8 4398046515200 0,compactW 4363141120 h4095x228n9 h4095x228n10 64 0,compactW 17452564480 h4095x228n11 h4095x228n12 0 0,compactW 34905128960 0 h4095x228n13 4398046511105 0]
def h4095x228T : ReplayTree := (.s 15 (.s 5 (.s 3 .d (.s 1 .d (.e (.s 11 .d .d) .d))) (.s 6 .d (.s 1 .d .d))) (.s 7 (.s 2 .d (.s 3 .d .d)) (.s 4 .d (.s 3 .d .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x228D : checkNode (stock 4095) 59993190400 5756223488 54236966912 h4095x228n14 142971416741920 151907130021985 9 h4095x228L h4095x228W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x228R : noStates 59993190400 5756223488 54236966912 h4095x228n14 142971416741920 9 1 (initialStates h4095x228W h4095x228n14 142971416741920 151907130021985 9) = true := by
  rw [show initialStates h4095x228W h4095x228n14 142971416741920 151907130021985 9 = [247, 251, 253, 254, 255, 375, 379, 381, 382, 383, 439, 443, 445, 446, 447, 471, 475, 477, 478, 479, 487, 491, 493, 494, 495, 503, 507, 509, 510, 511].map (rootCode h4095x228W 151907130021985) from rfl]
  apply replaySound h4095x228T
  simp only [h4095x228T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x228 : impossible 59993190400 4095 9 :=
  prove_submat h4095x228D (ball_cons h4095x150 (ball_cons h4095x222 (ball_cons h4095x223 (ball_cons h4095x224 (ball_cons h4095x225 (ball_cons h4095x226 (ball_cons h4095x227 (ball_cons h4095x45 ball_nil)))))))) h4095x228R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x229 : impossible 41886154791 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x230 : impossible 42530242599 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x231 : impossible 664535079 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x232 : impossible 42540466215 4095 7 :=
  certBound (ls := [(7635468295,7),(41886154791,7),(42530242599,6),(664535079,5)]) (ball_cons h4095x40 (ball_cons h4095x229 (ball_cons h4095x230 (ball_cons h4095x231 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x233 : impossible 41886314535 4095 6 :=
  certRestrict (by decide +kernel) h4095x28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x234 : impossible 664694823 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x235 : impossible 42530402343 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x236L : List (Nat × Nat) := [(42540466215,8),(7635496967,8),(41886314535,7),(7518056455,7),(7635468295,7),(41886154791,7),(664694823,6),(42530402343,6)]
def h4095x236n0 : Nat := word60 [1970805990780935,117469191]
def h4095x236n1 : Nat := word60 [33785245556244600,2013757560]
def h4095x236n2 : Nat := word60 [108112785779982720,6444024192]
def h4095x236n3 : Nat := word60 [1152921435887370240,4095]
def h4095x236n4 : Nat := positions [9,21,33,45,57,69,81,93]
def h4095x236n5 : Nat := word60 [0,68719472640]
def h4095x236n6 : Nat := word60 [864902286239861760,51552193536]
def h4095x236n7 : Nat := word60 [281406257233920,16773120]
def h4095x236n8 : Nat := word60 [38571488676712585,2299039881]
def h4095x236n9 : Nat := word60 [292805461487453200,17452565520]
def h4095x236n10 : Nat := word60 [68702699520,68702703615]
def h4095x236n11 : Nat := word60 [9572486240935970,570564642]
def h4095x236n12 : Nat := word60 [811972068201745220,48397306692]
def h4095x236n13 : Nat := word60 [1152921504606846975,68719476735]
def h4095x236W : List W := [compactW 39 4095 h4095x236n0 0 0,compactW 159744 0 h4095x236n1 1090519041 0,compactW 10223616 68719472640 h4095x236n2 4398046511104 0,compactW 654311424 h4095x236n3 h4095x236n4 1074008064 0,compactW 41875931136 h4095x236n5 h4095x236n6 68719476736 0,compactW 1090785281 h4095x236n7 h4095x236n8 0 0,compactW 2181570562 1152640029646913535 h4095x236n9 0 0,compactW 4363141124 h4095x236n10 h4095x236n11 0 0,compactW 34905128992 0 h4095x236n12 17039424 0]
def h4095x236T : ReplayTree := (.e (.s 22 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x236D : checkNode (stock 4095) 42540625959 5487722498 37052903461 h4095x236n13 142971416741920 151906039502880 8 h4095x236L h4095x236W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x236R : noStates 42540625959 5487722498 37052903461 h4095x236n13 142971416741920 8 1 (initialStates h4095x236W h4095x236n13 142971416741920 151906039502880 8) = true := by
  rw [show initialStates h4095x236W h4095x236n13 142971416741920 151906039502880 8 = [253].map (rootCode h4095x236W 151906039502880) from rfl]
  apply replaySound h4095x236T
  simp only [h4095x236T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x236 : impossible 42540625959 4095 8 :=
  prove_submat h4095x236D (ball_cons h4095x232 (ball_cons h4095x155 (ball_cons h4095x233 (ball_cons h4095x28 (ball_cons h4095x40 (ball_cons h4095x229 (ball_cons h4095x234 (ball_cons h4095x235 ball_nil)))))))) h4095x236R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x237 : impossible 855846963 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x238 : impossible 55616471091 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x239 : impossible 55616679987 4095 7 :=
  certBound (ls := [(855846963,6),(55616471091,6),(55616679936,6)]) (ball_cons h4095x237 (ball_cons h4095x238 (ball_cons h4095x220 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x240 : impossible 869216307 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x241 : impossible 54774411315 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x242 : impossible 55629840435 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x243 : impossible 38177484835 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x244 : impossible 54539264050 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x245L : List (Nat × Nat) := [(55616679987,8),(55630049280,8),(20724920339,7),(869216307,6),(54774411315,6),(55629840435,6),(38177484835,6),(54539264050,6)]
def h4095x245n0 : Nat := word60 [31529046152110087,1835232]
def h4095x245n1 : Nat := word60 [252232369216880696,14681856]
def h4095x245n2 : Nat := word60 [864937449128198592,117454849]
def h4095x245n3 : Nat := word60 [1152920954851033088,262143]
def h4095x245n4 : Nat := positions [9,22,35,48,61,74,87]
def h4095x245n5 : Nat := word60 [0,2147221504]
def h4095x245n6 : Nat := word60 [3941130769013760,1879277596]
def h4095x245n7 : Nat := word60 [4503049871556608,2147221504]
def h4095x245n8 : Nat := word60 [328802909872005193,19138848]
def h4095x245n9 : Nat := word60 [1148418454668189695,31]
def h4095x245n10 : Nat := word60 [72629409886110736,272663044]
def h4095x245n11 : Nat := word60 [67100672,262112]
def h4095x245n12 : Nat := word60 [586665465901762690,571019336]
def h4095x245n13 : Nat := word60 [164823718946968356,1284662419]
def h4095x245n14 : Nat := word60 [1152921504606846975,2147483647]
def h4095x245W : List W := [compactW 51 8191 h4095x245n0 64 0,compactW 208896 67100672 h4095x245n1 1073741824 0,compactW 13369344 549688705024 h4095x245n2 1 0,compactW 855638016 h4095x245n3 h4095x245n4 16777216 0,compactW 54760833024 h4095x245n5 h4095x245n6 262144 0,compactW 1090785281 h4095x245n7 h4095x245n8 4398046511104 0,compactW 2181570562 h4095x245n9 h4095x245n10 0 0,compactW 17452564496 h4095x245n11 h4095x245n12 68719476736 0,compactW 34905128992 0 h4095x245n13 4096 0]
def h4095x245T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245D : checkNode (stock 4095) 55630049331 1393098754 54236950577 h4095x245n14 142971416741920 151907130284064 8 h4095x245L h4095x245W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245R : noStates 55630049331 1393098754 54236950577 h4095x245n14 142971416741920 8 1 (initialStates h4095x245W h4095x245n14 142971416741920 151907130284064 8) = true := by
  rw [show initialStates h4095x245W h4095x245n14 142971416741920 151907130284064 8 = [250, 378, 442, 474, 506].map (rootCode h4095x245W 151907130284064) from rfl]
  apply replaySound h4095x245T
  simp only [h4095x245T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245 : impossible 55630049331 4095 8 :=
  prove_submat h4095x245D (ball_cons h4095x239 (ball_cons h4095x222 (ball_cons h4095x163 (ball_cons h4095x240 (ball_cons h4095x241 (ball_cons h4095x242 (ball_cons h4095x243 (ball_cons h4095x244 ball_nil)))))))) h4095x245R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x246 : impossible 59070443575 4095 8 :=
  certRestrict (by decide +kernel) h4095x34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x247 : impossible 906190902 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x248 : impossible 58888028214 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x249 : impossible 58888249398 4095 7 :=
  certBound (ls := [(906190902,6),(23991509014,6),(58888028214,6)]) (ball_cons h4095x247 (ball_cons h4095x171 (ball_cons h4095x248 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x250 : impossible 57797726208 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x251 : impossible 57797726261 4095 5 :=
  certRestrict (by decide +kernel) h4095x250

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x252 : impossible 922972215 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x253 : impossible 59056025655 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x254 : impossible 59978772535 4095 8 :=
  certBound (ls := [(55616679987,8),(58888249398,8),(59978772480,7),(57797726261,6),(24696156183,6),(42530242599,6),(25082032151,7),(42530402343,6),(922972215,6),(59056025655,6)]) (ball_cons h4095x239 (ball_cons h4095x249 (ball_cons h4095x226 (ball_cons h4095x251 (ball_cons h4095x105 (ball_cons h4095x230 (ball_cons h4095x44 (ball_cons h4095x235 (ball_cons h4095x252 (ball_cons h4095x253 ball_nil)))))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x255 : impossible 59992965175 4095 8 :=
  certBound (ls := [(25087967255,8),(42540466215,8)]) (ball_cons h4095x43 (ball_cons h4095x232 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x256 : impossible 14377014 4095 5 :=
  certRestrict (by decide +kernel) h4095x25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x257 : impossible 920346678 4095 7 :=
  certBound (ls := [(374956054,7),(14377014,6)]) (ball_cons h4095x164 (ball_cons h4095x256 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x258 : impossible 59993190455 4095 10 :=
  certBound (ls := [(25088061463,10),(59993190400,10),(42540625959,9),(55630049331,9),(59070443575,9),(59978772535,9),(59992965175,9),(920346678,8)]) (ball_cons h4095x49 (ball_cons h4095x228 (ball_cons h4095x236 (ball_cons h4095x245 (ball_cons h4095x246 (ball_cons h4095x254 (ball_cons h4095x255 (ball_cons h4095x257 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x259 : impossible 62174760960 4095 7 :=
  certRestrict (by decide +kernel) h4095x57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x260 : impossible 988520448 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x261 : impossible 1005563904 4095 7 :=
  certBound (ls := [(988520448,7)]) (ball_cons h4095x260 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x262 : impossible 62159818752 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x263 : impossible 64340865024 4095 7 :=
  certBound (ls := [(62159818752,7)]) (ball_cons h4095x262 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x264 : impossible 46903590912 4095 6 :=
  certBound (ls := [(11998593024,6)]) (ball_cons h4095x177 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x265 : impossible 64356089856 4095 7 :=
  certBound (ls := [(46903590912,7)]) (ball_cons h4095x264 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x266 : impossible 46903767040 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x267 : impossible 63366475776 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x268 : impossible 62174527488 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x269 : impossible 971476992 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x270L : List (Nat × Nat) := [(29451202560,9),(55630049280,8),(62174760960,8),(1005563904,8),(64340865024,8),(64356089856,8),(27269632000,8),(28360417280,8),(46903767040,7),(63366475776,7),(988520448,7),(46903590912,7),(62159818752,7),(62174527488,7),(971476992,6),(55616679936,6),(55629840384,6)]
def h4095x270n0 : Nat := word60 [4223155694530575,251719695]
def h4095x270n1 : Nat := positions [30,66,78,96]
def h4095x270n2 : Nat := word60 [31532895852494960,1879507056]
def h4095x270n3 : Nat := positions [24,72,90]
def h4095x270n4 : Nat := word60 [1152921435887370240,4095]
def h4095x270n5 : Nat := word60 [108112785779982720,6444024192]
def h4095x270n6 : Nat := word60 [0,68719472640]
def h4095x270n7 : Nat := word60 [1009052667279838720,60144225792]
def h4095x270n8 : Nat := positions [18,60,84]
def h4095x270n9 : Nat := word60 [281406257233920,16773120]
def h4095x270n10 : Nat := word60 [4786243120467985,285282321]
def h4095x270n11 : Nat := word60 [144713468465914370,8625594882]
def h4095x270n12 : Nat := positions [12,36,72,78,84]
def h4095x270n13 : Nat := word60 [68702699520,68702699520]
def h4095x270n14 : Nat := word60 [37163770111869060,2215133316]
def h4095x270n15 : Nat := positions [6,90,96]
def h4095x270n16 : Nat := word60 [4095,4095]
def h4095x270n17 : Nat := word60 [297310160894952480,17721066528]
def h4095x270n18 : Nat := positions [48,66]
def h4095x270n19 : Nat := word60 [668947862013643080,39872399688]
def h4095x270n20 : Nat := word60 [1152921504606846975,68719476735]
def h4095x270n21 : Nat := word60 [585610922974906400,2233928386592]
def h4095x270n22 : Nat := word60 [622207137804064864,2443358906530]
def h4095x270W : List W := [compactW 241664 4095 h4095x270n0 h4095x270n1 0,compactW 15466496 68719472640 h4095x270n2 h4095x270n3 0,compactW 989855744 h4095x270n4 h4095x270n5 18014398509481984 0,compactW 63350767616 h4095x270n6 h4095x270n7 h4095x270n8 0,compactW 1090785280 h4095x270n9 h4095x270n10 1152925902653358080 0,compactW 2181570560 1152640029646909440 h4095x270n11 h4095x270n12 0,compactW 8726282240 h4095x270n13 h4095x270n14 h4095x270n15 0,compactW 17452564480 h4095x270n16 h4095x270n17 h4095x270n18 0,compactW 34905128960 0 h4095x270n19 4466765987841 0]
def h4095x270T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x270D : checkNode (stock 4095) 64356331520 9985130496 54371201024 h4095x270n20 h4095x270n21 h4095x270n22 9 h4095x270L h4095x270W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x270R : noStates 64356331520 9985130496 54371201024 h4095x270n20 h4095x270n21 9 1 (initialStates h4095x270W h4095x270n20 h4095x270n21 h4095x270n22 9) = true := by
  rw [show initialStates h4095x270W h4095x270n20 h4095x270n21 h4095x270n22 9 = [247, 251, 253, 254, 255].map (rootCode h4095x270W h4095x270n22) from rfl]
  apply replaySound h4095x270T
  simp only [h4095x270T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x270 : impossible 64356331520 4095 9 :=
  prove_submat h4095x270D (ball_cons h4095x145 (ball_cons h4095x222 (ball_cons h4095x259 (ball_cons h4095x261 (ball_cons h4095x263 (ball_cons h4095x265 (ball_cons h4095x57 (ball_cons h4095x144 (ball_cons h4095x266 (ball_cons h4095x267 (ball_cons h4095x260 (ball_cons h4095x264 (ball_cons h4095x262 (ball_cons h4095x268 (ball_cons h4095x269 (ball_cons h4095x220 (ball_cons h4095x221 ball_nil))))))))))))))))) h4095x270R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x271 : impossible 27924209690 4095 5 :=
  certRestrict (by decide +kernel) h4095x58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x272 : impossible 62292467770 4095 6 :=
  certBound (ls := [(27924209690,6)]) (ball_cons h4095x271 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x273 : impossible 63366475835 4095 7 :=
  certBound (ls := [(62292467770,7)]) (ball_cons h4095x272 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x274 : impossible 973316154 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x275 : impossible 988520506 4095 7 :=
  certBound (ls := [(443129882,7),(973316154,7)]) (ball_cons h4095x21 (ball_cons h4095x274 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x276 : impossible 62159818809 4095 7 :=
  certRestrict (by decide +kernel) h4095x54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x277 : impossible 63265546240 4095 7 :=
  certRestrict (by decide +kernel) h4095x144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x278 : impossible 990097467 4095 7 :=
  certBound (ls := [(973316154,7)]) (ball_cons h4095x274 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x279 : impossible 46892318763 4095 6 :=
  certBound (ls := [(11995709451,6)]) (ball_cons h4095x108 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x280 : impossible 64340623419 4095 7 :=
  certBound (ls := [(46892318763,7)]) (ball_cons h4095x279 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x281 : impossible 46903590955 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x282 : impossible 63265308730 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x283 : impossible 732868651 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x284L : List (Nat × Nat) := [(29451202587,10),(64356331520,10),(55630049331,9),(29451202560,9),(63366475835,8),(460173339,8),(988520506,8),(55616679987,8),(55630049280,8),(62159818809,8),(63265546240,8),(990097467,8),(1005563904,8),(64340623419,8),(64340865024,8),(27263078425,8),(28353601562,8),(28360417280,8),(28998217755,7),(29451091995,7),(46903590955,7),(46903767040,7),(62292467770,7),(63265308730,7),(20724920339,7),(63366475776,7),(426086425,7),(443129882,7),(46892318763,7),(46903590912,7),(62159818752,7),(62174527488,7),(732868651,6)]
def h4095x284n0 : Nat := word60 [246298121043975,246298121043975,229383]
def h4095x284n1 : Nat := positions [6,18,48,60,72,84,102,126,150,174,180,186]
def h4095x284n2 : Nat := word60 [4222253503611000,4222253503611000,3932280]
def h4095x284n3 : Nat := positions [78,114,120,138,168,174,186]
def h4095x284n4 : Nat := word60 [1152886320234758144,32767]
def h4095x284n5 : Nat := word60 [31526159493628800,31526159493628800,29361024]
def h4095x284n6 : Nat := positions [42,54,66,78,84,90,96,168,180]
def h4095x284n7 : Nat := word60 [0,1152921504606814208]
def h4095x284n8 : Nat := word60 [108089689692441600,108089689692441600,100666368]
def h4095x284n9 : Nat := positions [24,108,132,150]
def h4095x284n10 : Nat := word60 [0,0,1073741823]
def h4095x284n11 : Nat := word60 [1008837103796121600,1008837103796121600,939552768]
def h4095x284n12 : Nat := positions [30,36,66,72,156,162,192]
def h4095x284n13 : Nat := word60 [0,1073709056,32767]
def h4095x284n14 : Nat := word60 [4820406083289225,4820406083289225,4489353]
def h4095x284n15 : Nat := positions [36,60,96,102,132,138,162]
def h4095x284n16 : Nat := word60 [1152886320234790911,35183298347008]
def h4095x284n17 : Nat := word60 [144682553390403600,144682553390403600,134746128]
def h4095x284n18 : Nat := positions [54,90,156,180,186]
def h4095x284n19 : Nat := word60 [1073709056,32767,1073709056]
def h4095x284n20 : Nat := word60 [37155830831776800,37155830831776800,34604064]
def h4095x284n21 : Nat := positions [12,42,48,144]
def h4095x284n22 : Nat := word60 [35183298347008,1152886320234758144]
def h4095x284n23 : Nat := word60 [297317017545941250,297317017545941250,276898050]
def h4095x284n24 : Nat := positions [120,126,168,174,192]
def h4095x284n25 : Nat := word60 [668945696755436100,668945696755436100,623004228]
def h4095x284n26 : Nat := positions [0,18,30,90,96,102,108,114,144,156,162]
def h4095x284n27 : Nat := word60 [1152921504606846975,1152921504606846975,1073741823]
def h4095x284n28 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,133152]
def h4095x284n29 : Nat := word60 [622211605660571680,640507479147030690,640511947003803875,149731]
def h4095x284W : List W := [compactW 59 1073741823 h4095x284n0 h4095x284n1 0,compactW 241664 35183298347008 h4095x284n2 h4095x284n3 0,compactW 15466496 h4095x284n4 h4095x284n5 h4095x284n6 0,compactW 989855744 h4095x284n7 h4095x284n8 h4095x284n9 0,compactW 63350767616 h4095x284n10 h4095x284n11 h4095x284n12 0,compactW 1090785281 h4095x284n13 h4095x284n14 h4095x284n15 0,compactW 2181570562 h4095x284n16 h4095x284n17 h4095x284n18 0,compactW 8726282248 h4095x284n19 h4095x284n20 h4095x284n21 0,compactW 17452564496 h4095x284n22 h4095x284n23 h4095x284n24 0,compactW 34905128992 0 h4095x284n25 h4095x284n26 0]
def h4095x284T : ReplayTree := (.s 1 (.e (.s 7 .d .d) .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x284D : checkNode (stock 4095) 64356331579 9985130506 54371201073 h4095x284n27 h4095x284n28 h4095x284n29 10 h4095x284L h4095x284W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x284R : noStates 64356331579 9985130506 54371201073 h4095x284n27 h4095x284n28 10 1 (initialStates h4095x284W h4095x284n27 h4095x284n28 h4095x284n29 10) = true := by
  rw [show initialStates h4095x284W h4095x284n27 h4095x284n28 h4095x284n29 10 = [506, 510].map (rootCode h4095x284W h4095x284n29) from rfl]
  apply replaySound h4095x284T
  simp only [h4095x284T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x284 : impossible 64356331579 4095 10 :=
  prove_submat h4095x284D (ball_cons h4095x65 (ball_cons h4095x270 (ball_cons h4095x245 (ball_cons h4095x145 (ball_cons h4095x273 (ball_cons h4095x50 (ball_cons h4095x275 (ball_cons h4095x239 (ball_cons h4095x222 (ball_cons h4095x276 (ball_cons h4095x277 (ball_cons h4095x278 (ball_cons h4095x261 (ball_cons h4095x280 (ball_cons h4095x263 (ball_cons h4095x54 (ball_cons h4095x61 (ball_cons h4095x144 (ball_cons h4095x158 (ball_cons h4095x159 (ball_cons h4095x281 (ball_cons h4095x266 (ball_cons h4095x272 (ball_cons h4095x282 (ball_cons h4095x163 (ball_cons h4095x267 (ball_cons h4095x13 (ball_cons h4095x21 (ball_cons h4095x279 (ball_cons h4095x264 (ball_cons h4095x262 (ball_cons h4095x268 (ball_cons h4095x283 ball_nil))))))))))))))))))))))))))))))))) h4095x284R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x285 : impossible 1022607360 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x286 : impossible 65447116800 4095 7 :=
  certBound (ls := [(1022607360,7),(30541987840,7)]) (ball_cons h4095x285 (ball_cons h4095x69 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x287 : impossible 1039650816 4095 7 :=
  certBound (ls := [(1022607360,7)]) (ball_cons h4095x285 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x288 : impossible 66537652224 4095 7 :=
  certBound (ls := [(31632654336,7),(62174527488,7)]) (ball_cons h4095x73 (ball_cons h4095x268 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x289 : impossible 66521911296 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x290L : List (Nat × Nat) := [(31632773120,9),(57811619840,8),(62174760960,8),(65447116800,8),(1039650816,8),(66537652224,8),(27269632000,8),(66521911296,7)]
def h4095x290n0 : Nat := word60 [540695966987089935,4028498880]
def h4095x290n1 : Nat := word60 [578432039683063920,30079458307]
def h4095x290n2 : Nat := word60 [1152921496016912384,63]
def h4095x290n3 : Nat := word60 [6758699587338624,103129571340]
def h4095x290n4 : Nat := word60 [0,549755813824]
def h4095x290n5 : Nat := word60 [27034798349354496,412518285360]
def h4095x290n6 : Nat := word60 [17583596109824,131008]
def h4095x290n7 : Nat := word60 [612788762585368593,4565632064]
def h4095x290n8 : Nat := word60 [36011204837111808,268304384]
def h4095x290n9 : Nat := word60 [72092795598278658,537133184]
def h4095x290n10 : Nat := word60 [8585740288,549487378432]
def h4095x290n11 : Nat := word60 [146438491059003524,35450790148]
def h4095x290n12 : Nat := word60 [1116892707587885055,63]
def h4095x290n13 : Nat := word60 [9574824415396384,146100226065]
def h4095x290n14 : Nat := word60 [312026630948799816,363102032426]
def h4095x290n15 : Nat := word60 [1152921504606846975,549755813887]
def h4095x290W : List W := [compactW 249856 2047 h4095x290n0 1073741824 0,compactW 15990784 8589932544 h4095x290n1 4398046511104 0,compactW 1023410176 h4095x290n2 h4095x290n3 0 0,compactW 65498251264 h4095x290n4 h4095x290n5 16777216 0,compactW 1090785280 h4095x290n6 h4095x290n7 262144 0,compactW 4363141120 h4095x290n8 h4095x290n9 68719480832 0,compactW 8726282240 h4095x290n10 h4095x290n11 64 0,compactW 17452564480 h4095x290n12 h4095x290n13 0 0,compactW 34905128960 0 h4095x290n14 68719476737 0]
def h4095x290T : ReplayTree := (.s 4 .d (.e (.s 13 .d .d) .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x290D : checkNode (stock 4095) 66537902080 14314176512 52223725568 h4095x290n15 142971416741920 151837320026208 9 h4095x290L h4095x290W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x290R : noStates 66537902080 14314176512 52223725568 h4095x290n15 142971416741920 9 1 (initialStates h4095x290W h4095x290n15 142971416741920 151837320026208 9) = true := by
  rw [show initialStates h4095x290W h4095x290n15 142971416741920 151837320026208 9 = [247, 251, 253, 254, 255].map (rootCode h4095x290W 151837320026208) from rfl]
  apply replaySound h4095x290T
  simp only [h4095x290T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x290 : impossible 66537902080 4095 9 :=
  prove_submat h4095x290D (ball_cons h4095x76 (ball_cons h4095x223 (ball_cons h4095x259 (ball_cons h4095x286 (ball_cons h4095x287 (ball_cons h4095x288 (ball_cons h4095x57 (ball_cons h4095x289 ball_nil)))))))) h4095x290R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x291 : impossible 1039650877 4095 8 :=
  certRestrict (by decide +kernel) h4095x16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x292 : impossible 766771245 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x293 : impossible 49073356845 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x294 : impossible 49085153325 4095 7 :=
  certBound (ls := [(766771245,7),(14180155405,7),(49073356845,6)]) (ball_cons h4095x292 (ball_cons h4095x153 (ball_cons h4095x293 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x295 : impossible 14180208653 4095 7 :=
  certBound (ls := [(221564941,7),(14180155405,7)]) (ball_cons h4095x5 (ball_cons h4095x153 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x296 : impossible 766955565 4095 6 :=
  certRestrict (by decide +kernel) h4095x5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x297 : impossible 49073541165 4095 5 :=
  certRestrict (by decide +kernel) h4095x293

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x298 : impossible 48330362925 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x299L : List (Nat × Nat) := [(49085153325,8),(14180208653,8),(766955565,7),(49073541165,6),(221564941,7),(766771245,7),(14180155405,7),(48330362925,6)]
def h4095x299n0 : Nat := word60 [1970805990780935,117469191]
def h4095x299n1 : Nat := word60 [33785245556244600,2013757560]
def h4095x299n2 : Nat := word60 [108112785779982720,6444024192]
def h4095x299n3 : Nat := word60 [432451143119930880,25776096768]
def h4095x299n4 : Nat := word60 [0,68719476735]
def h4095x299n5 : Nat := positions [11,23,35,47,59,71,83,95]
def h4095x299n6 : Nat := word60 [281406257233920,4095]
def h4095x299n7 : Nat := word60 [38571488676712585,2299039881]
def h4095x299n8 : Nat := word60 [1152640029646909440,16773120]
def h4095x299n9 : Nat := word60 [5067786833436690,302063634]
def h4095x299n10 : Nat := word60 [68702703615,68702699520]
def h4095x299n11 : Nat := word60 [153159779854975520,9129034272]
def h4095x299n12 : Nat := word60 [956122449241722180,56989338948]
def h4095x299n13 : Nat := word60 [1152921504606846975,68719476735]
def h4095x299W : List W := [compactW 45 4095 h4095x299n0 0 0,compactW 184320 0 h4095x299n1 69793218561 0,compactW 11796480 68719472640 h4095x299n2 262144 0,compactW 754974720 1152921435887370240 h4095x299n3 4398046511104 0,compactW 48318382080 h4095x299n4 h4095x299n5 1090523136 0,compactW 1090785281 h4095x299n6 h4095x299n7 0 0,compactW 4363141124 h4095x299n8 h4095x299n9 0 0,compactW 8726282248 h4095x299n10 h4095x299n11 0 0,compactW 34905128992 0 h4095x299n12 68736254016 0]
def h4095x299T : ReplayTree := (.e (.s 20 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x299D : checkNode (stock 4095) 49085337645 14045675528 35039662117 h4095x299n13 142971416741920 151837320288288 8 h4095x299L h4095x299W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x299R : noStates 49085337645 14045675528 35039662117 h4095x299n13 142971416741920 8 1 (initialStates h4095x299W h4095x299n13 142971416741920 151837320288288 8) = true := by
  rw [show initialStates h4095x299W h4095x299n13 142971416741920 151837320288288 8 = [253].map (rootCode h4095x299W 151837320288288) from rfl]
  apply replaySound h4095x299T
  simp only [h4095x299T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x299 : impossible 49085337645 4095 8 :=
  prove_submat h4095x299D (ball_cons h4095x294 (ball_cons h4095x295 (ball_cons h4095x296 (ball_cons h4095x297 (ball_cons h4095x5 (ball_cons h4095x292 (ball_cons h4095x153 (ball_cons h4095x298 ball_nil)))))))) h4095x299R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x300 : impossible 1022607420 4095 7 :=
  certRestrict (by decide +kernel) h4095x4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x301 : impossible 65447116860 4095 8 :=
  certBound (ls := [(1022607420,8),(65447116800,8)]) (ball_cons h4095x300 (ball_cons h4095x286 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x302 : impossible 15974460 4095 5 :=
  certRestrict (by decide +kernel) h4095x0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x303 : impossible 64440483900 4095 6 :=
  certBound (ls := [(15974460,6)]) (ball_cons h4095x302 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x304 : impossible 56922427392 4095 5 :=
  certRestrict (by decide +kernel) h4095x32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x305 : impossible 61203517497 4095 5 :=
  certRestrict (by decide +kernel) h4095x51

def h4095x306L : List (Nat × Nat) := [(31146233885,8),(64440483900,7),(48330362925,6),(15974460,6),(56922427392,6),(61203517497,6)]
def h4095x306n0 : Nat := word60 [67562241754521615,3932640]
def h4095x306n1 : Nat := word60 [1080995868072345840,62922240]
def h4095x306n2 : Nat := word60 [985282692253440,469819399]
def h4095x306n3 : Nat := word60 [1148417904979476480,2147483647]
def h4095x306n4 : Nat := word60 [3378112087726080,1610809368]
def h4095x306n5 : Nat := word60 [1148417904979476480,31]
def h4095x306n6 : Nat := word60 [76711295325446417,71574049]
def h4095x306n7 : Nat := word60 [549688705024,262112]
def h4095x306n8 : Nat := word60 [153141081310248994,8913984]
def h4095x306n9 : Nat := word60 [4503049871564799,2147221504]
def h4095x306n10 : Nat := positions [6,19,32,45,58,71,84]
def h4095x306n11 : Nat := word60 [19424144504424964,672219274]
def h4095x306n12 : Nat := word60 [615379418647434376,1377997076]
def h4095x306n13 : Nat := word60 [1152921504606846975,2147483647]
def h4095x306W : List W := [compactW 61 8191 h4095x306n0 16777216 0,compactW 249856 67100672 h4095x306n1 0 0,compactW 15990784 4503599560261632 h4095x306n2 1073741824 0,compactW 65498251264 h4095x306n3 h4095x306n4 262144 0,compactW 1074008065 h4095x306n5 h4095x306n6 262208 0,compactW 4296032260 h4095x306n7 h4095x306n8 1073741824 0,compactW 8592064520 h4095x306n9 h4095x306n10 16777216 0,compactW 17184129040 67100672 h4095x306n11 4096 0,compactW 34368258080 0 h4095x306n12 1 0]
def h4095x306T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x306D : checkNode (stock 4095) 65514491965 13961854984 51552636981 h4095x306n13 34905131040 37086701664 8 h4095x306L h4095x306W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x306R : noStates 65514491965 13961854984 51552636981 h4095x306n13 34905131040 8 1 (initialStates h4095x306W h4095x306n13 34905131040 37086701664 8) = true := by
  rw [show initialStates h4095x306W h4095x306n13 34905131040 37086701664 8 = [247, 251, 253, 254, 255].map (rootCode h4095x306W 37086701664) from rfl]
  apply replaySound h4095x306T
  simp only [h4095x306T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x306 : impossible 65514491965 4095 8 :=
  prove_submat h4095x306D (ball_cons h4095x88 (ball_cons h4095x303 (ball_cons h4095x298 (ball_cons h4095x302 (ball_cons h4095x304 (ball_cons h4095x305 ball_nil)))))) h4095x306R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x307 : impossible 66537652285 4095 8 :=
  certBound (ls := [(31632654365,8),(49085153325,8)]) (ball_cons h4095x154 (ball_cons h4095x294 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x308 : impossible 66537902141 4095 10 :=
  certBound (ls := [(31632773149,10),(66537902080,10),(1039650877,9),(49085337645,9),(65447116860,9),(65514491965,9),(66537652285,9),(62159818809,8)]) (ball_cons h4095x77 (ball_cons h4095x290 (ball_cons h4095x291 (ball_cons h4095x299 (ball_cons h4095x301 (ball_cons h4095x306 (ball_cons h4095x307 (ball_cons h4095x276 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x309 : impossible 1040441406 4095 7 :=
  certBound (ls := [(973316154,7)]) (ball_cons h4095x274 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x310 : impossible 1022361660 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x311 : impossible 1056440382 4095 7 :=
  certBound (ls := [(511180830,7),(1022361660,7)]) (ball_cons h4095x24 (ball_cons h4095x310 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x312 : impossible 1056694272 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x313 : impossible 783999022 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x314L : List (Nat × Nat) := [(511303710,9),(920346678,8),(988520506,8),(1022607420,8),(1040441406,8),(1056440382,8),(1056694272,7),(374956054,7),(443129882,7),(503439390,7),(988520448,7),(1022361660,7),(783999022,6),(14377014,6),(15974460,6)]
def h4095x314n0 : Nat := word60 [252324784593975303,1879966144]
def h4095x314n1 : Nat := word60 [866803222076178552,32227991043]
def h4095x314n2 : Nat := positions [30,66]
def h4095x314n3 : Nat := word60 [1152921496016912384,63]
def h4095x314n4 : Nat := word60 [6758699587338624,103129571340]
def h4095x314n5 : Nat := word60 [0,549755813824]
def h4095x314n6 : Nat := word60 [27034798349354496,412518285360]
def h4095x314n7 : Nat := positions [78,84]
def h4095x314n8 : Nat := word60 [17583596111871,131008]
def h4095x314n9 : Nat := positions [3,14,25,36,47,58,69,80,91]
def h4095x314n10 : Nat := positions [18,66,84]
def h4095x314n11 : Nat := word60 [36011204832919552,268304384]
def h4095x314n12 : Nat := word60 [612788762585368593,4565632064]
def h4095x314n13 : Nat := word60 [1116892707592075264,63]
def h4095x314n14 : Nat := word60 [9574824415396384,146100226065]
def h4095x314n15 : Nat := positions [6,42,78]
def h4095x314n16 : Nat := word60 [8585740288,549487378432]
def h4095x314n17 : Nat := word60 [74345695460724866,34913656964]
def h4095x314n18 : Nat := positions [72]
def h4095x314n19 : Nat := word60 [167841039752242500,362027766058]
def h4095x314n20 : Nat := word60 [1152921504606846975,549755813887]
def h4095x314n21 : Nat := word60 [585610922974906400,545392672]
def h4095x314n22 : Nat := word60 [622211604570052704,596523170]
def h4095x314W : List W := [compactW 62 4194303 h4095x314n0 1152921573326323712 0,compactW 253952 8585740288 h4095x314n1 h4095x314n2 0,compactW 16252928 h4095x314n3 h4095x314n4 18014398526259200 0,compactW 1040187392 h4095x314n5 h4095x314n6 h4095x314n7 0,compactW 34086914 h4095x314n8 h4095x314n9 h4095x314n10 0,compactW 68173828 h4095x314n11 h4095x314n12 1153202979583561728 0,compactW 136347656 h4095x314n13 h4095x314n14 h4095x314n15 0,compactW 272695312 h4095x314n16 h4095x314n17 h4095x314n18 0,compactW 545390624 0 h4095x314n19 18300271532703745 0]
def h4095x314T : ReplayTree := (.s 4 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x314D : checkNode (stock 4095) 1056694334 372834314 683860020 h4095x314n20 h4095x314n21 h4095x314n22 9 h4095x314L h4095x314W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x314R : noStates 1056694334 372834314 683860020 h4095x314n20 h4095x314n21 9 1 (initialStates h4095x314W h4095x314n20 h4095x314n21 h4095x314n22 9) = true := by
  rw [show initialStates h4095x314W h4095x314n20 h4095x314n21 h4095x314n22 9 = [247, 251, 253, 254, 255].map (rootCode h4095x314W h4095x314n22) from rfl]
  apply replaySound h4095x314T
  simp only [h4095x314T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x314 : impossible 1056694334 4095 9 :=
  prove_submat h4095x314D (ball_cons h4095x26 (ball_cons h4095x257 (ball_cons h4095x275 (ball_cons h4095x300 (ball_cons h4095x309 (ball_cons h4095x311 (ball_cons h4095x312 (ball_cons h4095x164 (ball_cons h4095x21 (ball_cons h4095x22 (ball_cons h4095x260 (ball_cons h4095x310 (ball_cons h4095x313 (ball_cons h4095x256 (ball_cons h4095x302 ball_nil))))))))))))))) h4095x314R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x315 : impossible 63250341946 4095 7 :=
  certRestrict (by decide +kernel) h4095x61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x316 : impossible 65431388220 4095 7 :=
  certRestrict (by decide +kernel) h4095x80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x317 : impossible 50163875886 4095 6 :=
  certBound (ls := [(15267266574,6)]) (ball_cons h4095x109 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x318 : impossible 67612180542 4095 7 :=
  certBound (ls := [(50163875886,7)]) (ball_cons h4095x317 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x319 : impossible 65431388160 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x320 : impossible 67612434432 4095 7 :=
  certBound (ls := [(65431388160,7)]) (ball_cons h4095x319 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x321 : impossible 50164064302 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x322 : impossible 1006878780 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x323L : List (Nat × Nat) := [(32715694110,9),(58888249398,8),(63250341946,8),(65431388220,8),(1040441406,8),(67612180542,8),(67612434432,8),(28353601562,8),(50164064302,7),(32212377630,7),(50163875886,7),(906190902,6),(1006878780,6),(23991509014,6)]
def h4095x323n0 : Nat := word60 [1970805990780935,117469191]
def h4095x323n1 : Nat := word60 [33785245556244600,2013757560]
def h4095x323n2 : Nat := word60 [1152921435887370240,4095]
def h4095x323n3 : Nat := word60 [108112785779982720,6444024192]
def h4095x323n4 : Nat := word60 [0,68719472640]
def h4095x323n5 : Nat := word60 [1009052667279838720,60144225792]
def h4095x323n6 : Nat := positions [24,66,72]
def h4095x323n7 : Nat := word60 [146402730743726600,8726282760]
def h4095x323n8 : Nat := positions [18,72]
def h4095x323n9 : Nat := word60 [1152640029630136320,16773120]
def h4095x323n10 : Nat := word60 [4786243120467985,285282321]
def h4095x323n11 : Nat := word60 [16773120,68702699520]
def h4095x323n12 : Nat := word60 [45046994074992800,2685010080]
def h4095x323n13 : Nat := word60 [64,262208]
def h4095x323n14 : Nat := word60 [68702699520,4095]
def h4095x323n15 : Nat := word60 [288863849505891330,17217627138]
def h4095x323n16 : Nat := word60 [667821687161768260,39805274436]
def h4095x323n17 : Nat := positions [0,42,54,78]
def h4095x323n18 : Nat := word60 [1152921504606846975,68719476735]
def h4095x323n19 : Nat := word60 [585610922974906400,8521760]
def h4095x323n20 : Nat := word60 [622207137804064864,9320674]
def h4095x323W : List W := [compactW 62 16777215 h4095x323n0 68719476736 0,compactW 253952 68702699520 h4095x323n1 1152921505680588800 0,compactW 1040187392 h4095x323n2 h4095x323n3 18014398509481984 0,compactW 66571993088 h4095x323n4 h4095x323n5 h4095x323n6 0,compactW 2181046274 281406257238015 h4095x323n7 h4095x323n8 0,compactW 4362092548 h4095x323n9 h4095x323n10 4398046515200 0,compactW 8724185096 h4095x323n11 h4095x323n12 h4095x323n13 0,compactW 17448370192 h4095x323n14 h4095x323n15 1153202979583557632 0,compactW 34896740384 0 h4095x323n16 h4095x323n17 0]
def h4095x323T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x323D : checkNode (stock 4095) 67612434494 13254066186 54358368308 h4095x323n18 h4095x323n19 h4095x323n20 9 h4095x323L h4095x323W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x323R : noStates 67612434494 13254066186 54358368308 h4095x323n18 h4095x323n19 9 1 (initialStates h4095x323W h4095x323n18 h4095x323n19 h4095x323n20 9) = true := by
  rw [show initialStates h4095x323W h4095x323n18 h4095x323n19 h4095x323n20 9 = [247, 251, 253, 254, 255].map (rootCode h4095x323W h4095x323n20) from rfl]
  apply replaySound h4095x323T
  simp only [h4095x323T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x323 : impossible 67612434494 4095 9 :=
  prove_submat h4095x323D (ball_cons h4095x81 (ball_cons h4095x249 (ball_cons h4095x315 (ball_cons h4095x316 (ball_cons h4095x309 (ball_cons h4095x318 (ball_cons h4095x320 (ball_cons h4095x61 (ball_cons h4095x321 (ball_cons h4095x89 (ball_cons h4095x317 (ball_cons h4095x247 (ball_cons h4095x322 (ball_cons h4095x171 ball_nil)))))))))))))) h4095x323R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x324 : impossible 67628687422 4095 10 :=
  certBound (ls := [(1056694334,10),(67612434494,10)]) (ball_cons h4095x314 (ball_cons h4095x323 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x325 : impossible 1073737791 4095 10 :=
  certBound (ls := [(528347167,10),(1056694334,10)]) (ball_cons h4095x27 (ball_cons h4095x314 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x326 : impossible 50478186543 4095 7 :=
  certBound (ls := [(16110059535,7),(41886154791,7)]) (ball_cons h4095x85 (ball_cons h4095x229 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x327 : impossible 46182346795 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x328L : List (Nat × Nat) := [(16110120975,8),(50478186543,8),(41886314535,7),(7518056455,7),(46182346795,6),(48330362925,6)]
def h4095x328n0 : Nat := word60 [1970805990780935,117469191]
def h4095x328n1 : Nat := word60 [69822840816238840,4161765624]
def h4095x328n2 : Nat := word60 [216225571559965440,12888048384]
def h4095x328n3 : Nat := word60 [0,68719476735]
def h4095x328n4 : Nat := word60 [864902286239861760,51552193536]
def h4095x328n5 : Nat := word60 [0,4095]
def h4095x328n6 : Nat := word60 [74609083936706825,4447047945]
def h4095x328n7 : Nat := word60 [292805461487453200,17452565520]
def h4095x328n8 : Nat := word60 [281406257233920,16773120]
def h4095x328n9 : Nat := word60 [9572486240935970,570564642]
def h4095x328n10 : Nat := word60 [1152640029646909440,68702699520]
def h4095x328n11 : Nat := positions [6,18,30,42,54,66,78,90]
def h4095x328n12 : Nat := word60 [757915675311753860,45175294596]
def h4095x328n13 : Nat := word60 [1152921504606846975,68719476735]
def h4095x328W : List W := [compactW 47 16777215 h4095x328n0 0 0,compactW 192512 0 h4095x328n1 64 0,compactW 12320768 1152921504590069760 h4095x328n2 0 0,compactW 50465865728 h4095x328n3 h4095x328n4 0 0,compactW 1074008065 h4095x328n5 h4095x328n6 0 0,compactW 2148016130 68702703615 h4095x328n7 1073741824 0,compactW 4296032260 h4095x328n8 h4095x328n9 16777216 0,compactW 8592064520 h4095x328n10 h4095x328n11 266240 0,compactW 34368258080 0 h4095x328n12 262145 0]
def h4095x328T : ReplayTree := (.e (.s 22 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x328D : checkNode (stock 4095) 50478379055 13962313738 36516065317 h4095x328n13 34905131040 37086435360 8 h4095x328L h4095x328W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x328R : noStates 50478379055 13962313738 36516065317 h4095x328n13 34905131040 8 1 (initialStates h4095x328W h4095x328n13 34905131040 37086435360 8) = true := by
  rw [show initialStates h4095x328W h4095x328n13 34905131040 37086435360 8 = [253].map (rootCode h4095x328W 37086435360) from rfl]
  apply replaySound h4095x328T
  simp only [h4095x328T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x328 : impossible 50478379055 4095 8 :=
  prove_submat h4095x328D (ball_cons h4095x86 (ball_cons h4095x326 (ball_cons h4095x233 (ball_cons h4095x28 (ball_cons h4095x327 (ball_cons h4095x298 ball_nil)))))) h4095x328R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x329 : impossible 57996435510 4095 6 :=
  certRestrict (by decide +kernel) h4095x29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x330 : impossible 66572247102 4095 6 :=
  certRestrict (by decide +kernel) h4095x89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x331 : impossible 66588500030 4095 8 :=
  certBound (ls := [(32220241950,8),(57996435510,7),(62292467770,7),(64440483900,7),(66572247102,7)]) (ball_cons h4095x90 (ball_cons h4095x329 (ball_cons h4095x272 (ball_cons h4095x303 (ball_cons h4095x330 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x332 : impossible 16773183 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x333 : impossible 66588499968 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x334 : impossible 49404370990 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x335 : impossible 61218459705 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x336 : impossible 14643255 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x337 : impossible 50466058287 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x338L : List (Nat × Nat) := [(33294250015,10),(50478379055,9),(59070443575,9),(65514491965,9),(66588500030,9),(63366475835,8),(24702185495,9),(31146233885,8),(32220241950,8),(33294123039,8),(33294249984,8),(50478186543,8),(16773183,7),(28998217755,7),(41886314535,7),(62292467770,7),(64440483900,7),(63366475776,7),(66588499968,7),(7518056455,7),(16110059535,7),(23628177430,7),(24702091287,7),(24702185472,7),(28991139867,7),(32212377630,7),(41886154791,7),(48330362925,6),(49404370990,6),(61218459705,6),(14643255,6),(50466058287,6),(59056025655,6)]
def h4095x338n0 : Nat := word60 [527781687951375,527781687951375,15]
def h4095x338n1 : Nat := positions [60,102,108,138]
def h4095x338n2 : Nat := word60 [17451981148258800,17451981148258800,496]
def h4095x338n3 : Nat := positions [54,66,120,132,156]
def h4095x338n4 : Nat := word60 [1152886320234758144,1073741823]
def h4095x338n5 : Nat := word60 [126104637974515200,126104637974515200,3584]
def h4095x338n6 : Nat := positions [144,150,186,192]
def h4095x338n7 : Nat := word60 [0,1152921503533105152,32767]
def h4095x338n8 : Nat := word60 [1008837103796121600,1008837103796121600,28672]
def h4095x338n9 : Nat := positions [72,180]
def h4095x338n10 : Nat := word60 [0,35183298347008]
def h4095x338n11 : Nat := word60 [18613100861751825,18613100861751825,529]
def h4095x338n12 : Nat := positions [24,48,90,96,108,126,150,168]
def h4095x338n13 : Nat := word60 [145245520524218400,145245520524218400,4128]
def h4095x338n14 : Nat := positions [18,42,96,162,174]
def h4095x338n15 : Nat := word60 [0,1152886320234790911]
def h4095x338n16 : Nat := word60 [2322239426986050,2322239426986050,66]
def h4095x338n17 : Nat := positions [30,78,90,102,144,174]
def h4095x338n18 : Nat := word60 [1073709056,1073709056,32767]
def h4095x338n19 : Nat := positions [7,22,37,52,67,82,97,112,127]
def h4095x338n20 : Nat := positions [12,36,84,114,126,132,138,156,180,192]
def h4095x338n21 : Nat := word60 [324409810860778500,324409810860778500,9220]
def h4095x338n22 : Nat := positions [6,66,84,114,120,156,162,168,186]
def h4095x338n23 : Nat := word60 [657827095862593800,657827095862593800,18696]
def h4095x338n24 : Nat := word60 [18300340252180481,18014398509744129,1090785345]
def h4095x338n25 : Nat := word60 [1152921504606846975,1152921504606846975,32767]
def h4095x338n26 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,133152]
def h4095x338n27 : Nat := word60 [622211536924317792,640511947003803810,658812218536507619,149796]
def h4095x338W : List W := [compactW 63 1073741823 h4095x338n0 h4095x338n1 0,compactW 258048 35183298347008 h4095x338n2 h4095x338n3 0,compactW 16515072 h4095x338n4 h4095x338n5 h4095x338n6 0,compactW 67645734912 h4095x338n7 h4095x338n8 h4095x338n9 0,compactW 1074008065 h4095x338n10 h4095x338n11 h4095x338n12 0,compactW 2148016130 1152886320234790911 h4095x338n13 h4095x338n14 0,compactW 4296032260 h4095x338n15 h4095x338n16 h4095x338n17 0,compactW 8592064520 h4095x338n18 h4095x338n19 h4095x338n20 0,compactW 17184129040 35183298347008 h4095x338n21 h4095x338n22 0,compactW 34368258080 0 h4095x338n23 h4095x338n24 0]
def h4095x338T : ReplayTree := (.s 3 (.s 2 .d .d) (.s 1 .d (.e (.s 12 (.s 4 .d (.s 5 .d .d)) (.s 2 .d (.s 7 .d .d))) .d)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x338D : checkNode (stock 4095) 67662508095 13962379274 53700128821 h4095x338n25 h4095x338n26 h4095x338n27 10 h4095x338L h4095x338W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x338R : noStates 67662508095 13962379274 53700128821 h4095x338n25 h4095x338n26 10 1 (initialStates h4095x338W h4095x338n25 h4095x338n26 h4095x338n27 10) = true := by
  rw [show initialStates h4095x338W h4095x338n25 h4095x338n26 h4095x338n27 10 = [503, 507, 509, 510, 511].map (rootCode h4095x338W h4095x338n27) from rfl]
  apply replaySound h4095x338T
  simp only [h4095x338T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x338 : impossible 67662508095 4095 10 :=
  prove_submat h4095x338D (ball_cons h4095x97 (ball_cons h4095x328 (ball_cons h4095x246 (ball_cons h4095x306 (ball_cons h4095x331 (ball_cons h4095x273 (ball_cons h4095x34 (ball_cons h4095x88 (ball_cons h4095x90 (ball_cons h4095x91 (ball_cons h4095x93 (ball_cons h4095x326 (ball_cons h4095x332 (ball_cons h4095x158 (ball_cons h4095x233 (ball_cons h4095x272 (ball_cons h4095x303 (ball_cons h4095x267 (ball_cons h4095x333 (ball_cons h4095x28 (ball_cons h4095x85 (ball_cons h4095x29 (ball_cons h4095x30 (ball_cons h4095x92 (ball_cons h4095x96 (ball_cons h4095x89 (ball_cons h4095x229 (ball_cons h4095x298 (ball_cons h4095x334 (ball_cons h4095x335 (ball_cons h4095x336 (ball_cons h4095x337 (ball_cons h4095x253 ball_nil))))))))))))))))))))))))))))))))) h4095x338R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x339 : impossible 46892494891 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x340 : impossible 63351009339 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x341 : impossible 956534841 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x342L : List (Nat × Nat) := [(29444124699,9),(55616679987,8),(62159818809,8),(63250341946,8),(64340623419,8),(64340865024,8),(46892494891,7),(63351009339,7),(973316154,7),(46892318763,7),(62159818752,7),(855846963,6),(956534841,6),(20719939603,6),(55616679936,6)]
def h4095x342n0 : Nat := word60 [1970805990780935,117469191]
def h4095x342n1 : Nat := positions [30,60,84]
def h4095x342n2 : Nat := word60 [33785245556244600,2013757560]
def h4095x342n3 : Nat := word60 [1152921435887370240,4095]
def h4095x342n4 : Nat := word60 [108112785779982720,6444024192]
def h4095x342n5 : Nat := word60 [0,68719472640]
def h4095x342n6 : Nat := word60 [1009052667279838720,60144225792]
def h4095x342n7 : Nat := positions [48,66,72]
def h4095x342n8 : Nat := word60 [281406257233920,16773120]
def h4095x342n9 : Nat := word60 [2533893416718345,151031817]
def h4095x342n10 : Nat := word60 [148655080447476240,8860533264]
def h4095x342n11 : Nat := word60 [4096,4097]
def h4095x342n12 : Nat := word60 [16773120,68702699520]
def h4095x342n13 : Nat := word60 [45046994074992800,2685010080]
def h4095x342n14 : Nat := word60 [64,17039424]
def h4095x342n15 : Nat := word60 [68702699520,4095]
def h4095x342n16 : Nat := word60 [288863849505891330,17217627138]
def h4095x342n17 : Nat := word60 [667821687161768260,39805274436]
def h4095x342n18 : Nat := positions [0,78]
def h4095x342n19 : Nat := word60 [1152921504606846975,68719476735]
def h4095x342n20 : Nat := word60 [585610922974906400,545392672]
def h4095x342n21 : Nat := word60 [622211604570052704,596523234]
def h4095x342W : List W := [compactW 59 16777215 h4095x342n0 h4095x342n1 0,compactW 241664 68702699520 h4095x342n2 18014398526259200 0,compactW 989855744 h4095x342n3 h4095x342n4 4398046511104 0,compactW 63350767616 h4095x342n5 h4095x342n6 h4095x342n7 0,compactW 1090523137 h4095x342n8 h4095x342n9 281474976972800 0,compactW 2181046274 1152640029630140415 h4095x342n10 h4095x342n11 0,compactW 8724185096 h4095x342n12 h4095x342n13 h4095x342n14 0,compactW 17448370192 h4095x342n15 h4095x342n16 18014467228958720 0,compactW 34896740384 0 h4095x342n17 h4095x342n18 0]
def h4095x342T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x342D : checkNode (stock 4095) 64340865083 9982509066 54358356017 h4095x342n19 h4095x342n20 h4095x342n21 9 h4095x342L h4095x342W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x342R : noStates 64340865083 9982509066 54358356017 h4095x342n19 h4095x342n20 9 1 (initialStates h4095x342W h4095x342n19 h4095x342n20 h4095x342n21 9) = true := by
  rw [show initialStates h4095x342W h4095x342n19 h4095x342n20 h4095x342n21 9 = [247, 251, 253, 254, 255].map (rootCode h4095x342W h4095x342n21) from rfl]
  apply replaySound h4095x342T
  simp only [h4095x342T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x342 : impossible 64340865083 4095 9 :=
  prove_submat h4095x342D (ball_cons h4095x141 (ball_cons h4095x239 (ball_cons h4095x276 (ball_cons h4095x315 (ball_cons h4095x280 (ball_cons h4095x263 (ball_cons h4095x339 (ball_cons h4095x340 (ball_cons h4095x274 (ball_cons h4095x279 (ball_cons h4095x262 (ball_cons h4095x237 (ball_cons h4095x341 (ball_cons h4095x48 (ball_cons h4095x220 ball_nil))))))))))))))) h4095x342R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x343 : impossible 68702957631 4095 10 :=
  certBound (ls := [(33806217247,10),(64340865083,10)]) (ball_cons h4095x140 (ball_cons h4095x342 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x344 : impossible 33814343680 4095 9 :=
  certBound (ls := [(29451202560,9),(31632773120,9)]) (ball_cons h4095x145 (ball_cons h4095x76 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x345 : impossible 68719472640 4095 10 :=
  certBound (ls := [(33814343680,10),(59993190400,10)]) (ball_cons h4095x344 (ball_cons h4095x228 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x346 : impossible 800849967 4095 7 :=
  certBound (ls := [(255590415,7),(766771245,7)]) (ball_cons h4095x147 (ball_cons h4095x292 ball_nil)) (by decide +kernel) (by decide +kernel)

def h4095x347L : List (Nat × Nat) := [(255651855,8),(800849967,8),(766955565,7),(221564941,7),(255590415,7),(766771245,7),(664694823,6),(732868651,6)]
def h4095x347n0 : Nat := word60 [1970805990780935,117469191]
def h4095x347n1 : Nat := word60 [69822840816238840,4161765624]
def h4095x347n2 : Nat := word60 [216225571559965440,12888048384]
def h4095x347n3 : Nat := word60 [0,68719476735]
def h4095x347n4 : Nat := word60 [864902286239861760,51552193536]
def h4095x347n5 : Nat := word60 [0,4095]
def h4095x347n6 : Nat := word60 [74609083936706825,4447047945]
def h4095x347n7 : Nat := word60 [68702703615,16773120]
def h4095x347n8 : Nat := positions [4,16,28,40,52,64,76,88]
def h4095x347n9 : Nat := word60 [281406257233920,68702699520]
def h4095x347n10 : Nat := word60 [9572486240935970,570564642]
def h4095x347n11 : Nat := word60 [306319559709951040,18258068544]
def h4095x347n12 : Nat := word60 [757915675311753860,45175294596]
def h4095x347n13 : Nat := word60 [1152921504606846975,68719476735]
def h4095x347W : List W := [compactW 47 16777215 h4095x347n0 0 0,compactW 192512 0 h4095x347n1 1090519104 0,compactW 12320768 1152921504590069760 h4095x347n2 0 0,compactW 788529152 h4095x347n3 h4095x347n4 0 0,compactW 17043457 h4095x347n5 h4095x347n6 0 0,compactW 34086914 h4095x347n7 h4095x347n8 1074008064 0,compactW 68173828 h4095x347n9 h4095x347n10 4398046511104 0,compactW 136347656 1152640029646909440 h4095x347n11 68719476736 0,compactW 545390624 0 h4095x347n12 17039361 0]
def h4095x347T : ReplayTree := (.e (.s 22 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x347D : checkNode (stock 4095) 801042479 121110538 679931941 h4095x347n13 142971416741920 151906039502880 8 h4095x347L h4095x347W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x347R : noStates 801042479 121110538 679931941 h4095x347n13 142971416741920 8 1 (initialStates h4095x347W h4095x347n13 142971416741920 151906039502880 8) = true := by
  rw [show initialStates h4095x347W h4095x347n13 142971416741920 151906039502880 8 = [253].map (rootCode h4095x347W 151906039502880) from rfl]
  apply replaySound h4095x347T
  simp only [h4095x347T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x347 : impossible 801042479 4095 8 :=
  prove_submat h4095x347D (ball_cons h4095x149 (ball_cons h4095x346 (ball_cons h4095x296 (ball_cons h4095x5 (ball_cons h4095x147 (ball_cons h4095x292 (ball_cons h4095x234 (ball_cons h4095x283 ball_nil)))))))) h4095x347R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x348 : impossible 16361779215 4095 8 :=
  certBound (ls := [(255651855,8),(16110120975,8)]) (ball_cons h4095x149 (ball_cons h4095x86 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x349 : impossible 51266908207 4095 9 :=
  certBound (ls := [(801042479,9),(16361779215,9)]) (ball_cons h4095x347 (ball_cons h4095x348 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x350 : impossible 937390135 4095 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x351 : impossible 50175934510 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x352 : impossible 58902183990 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x353 : impossible 65446871100 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x354 : impossible 1039401021 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x355 : impossible 22906490901 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x356 : impossible 33806090271 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x357 : impossible 51254394927 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x358 : impossible 51266715648 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x359 : impossible 66521661501 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x360 : impossible 903303221 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x361 : impossible 42540625920 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x362 : impossible 49085337600 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x363 : impossible 50176122880 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x364 : impossible 56922427445 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x365 : impossible 57811402805 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x366 : impossible 16240701 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x367 : impossible 788721711 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x368 : impossible 801042432 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x369 : impossible 1005322299 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x370 : impossible 41449840678 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x371 : impossible 44722196521 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x372 : impossible 45812981802 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x373 : impossible 47994552364 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x374 : impossible 50478379008 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x375 : impossible 51254587392 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x376 : impossible 56720834612 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x377 : impossible 66588246078 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x378 : impossible 903303168 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x379 : impossible 920346624 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x380 : impossible 1056964671 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x381 : impossible 1073479680 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x382 : impossible 57996435456 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x383 : impossible 58888249344 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x384 : impossible 61218459648 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x385 : impossible 62277263418 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x386 : impossible 62292467712 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x387 : impossible 63250341888 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x388 : impossible 64424755260 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x389 : impossible 68702699520 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x390L : List (Nat × Nat) := [(33814343711,12),(59993190455,11),(64356331579,11),(66537902141,11),(67628687422,11),(1073737791,11),(67662508095,11),(68702957631,11),(68719472640,11),(51266908207,10),(528347167,10),(1056694334,10),(25088061463,10),(29451202587,10),(31632773149,10),(32723558430,10),(33294250015,10),(33806217247,10),(33814343680,10),(59993190400,10),(64340865083,10),(64356331520,10),(66537902080,10),(67612434494,10),(801042479,9),(1039650877,9),(16361779215,9),(42540625959,9),(49085337645,9),(50478379055,9),(55630049331,9),(59070443575,9),(59978772535,9),(59992965175,9),(65447116860,9),(66537652285,9),(66588500030,9),(494260253,9),(511303710,9),(24702185495,9),(29444124699,9),(29451202560,9),(31632773120,9),(32715694110,9),(937390135,8),(63366475835,8),(255651855,8),(460173339,8),(920346678,8),(988520506,8),(1022607420,8),(16110120975,8),(25087967255,8),(25088061440,8),(31146233885,8),(31625170973,8),(31632654365,8),(32220241950,8),(42540466215,8),(49085153325,8),(55616679987,8),(55630049280,8),(57811619840,8),(58888249398,8),(58902405120,8),(62159818809,8),(62174760960,8),(63250341946,8),(63265546240,8),(65431388220,8),(65447116800,8),(800849967,8),(990097467,8),(1005563904,8),(1039650816,8),(1040441406,8),(1056440382,8),(7635496967,8),(14180208653,8),(33294123039,8),(33294249984,8),(50478186543,8),(64340623419,8),(64340865024,8),(64356089856,8),(66537652224,8),(67612180542,8),(67612434432,8),(477216796,8),(27269632000,8),(28353601562,8),(28360417280,8),(30534647836,8),(16773183,7),(391999511,7),(766955565,7),(16357847055,7),(16361779200,7),(25082032151,7),(28998217755,7),(29451091995,7),(41886314535,7),(46892494891,7),(46903590955,7),(46903767040,7),(50164064302,7),(50175934510,7),(57996435510,7),(58902183990,7),(62292467770,7),(63265308730,7),(64440483900,7),(65446871100,7),(8253471,7),(520220703,7),(528220191,7),(528347136,7),(1039401021,7),(1056694272,7),(11998638091,7),(15270993934,7),(20724920339,7),(22906490901,7),(33286123551,7),(33806090271,7),(33806217216,7),(51254394927,7),(51266715648,7),(59070443520,7),(59978772480,7),(59992965120,7),(63351009339,7),(63366475776,7),(66521661501,7),(66521911296,7),(66572247102,7),(66588499968,7),(221564941,7),(255590415,7),(374956054,7),(426086425,7),(443129882,7),(503439390,7),(511180830,7),(766771245,7),(973316154,7),(988520448,7),(1022361660,7),(1022607360,7),(7518056455,7),(7635468295,7),(14180155405,7),(16110059535,7),(22906490880,7),(23628177430,7),(23997276160,7),(24702091287,7),(24702185472,7),(28991139867,7),(30541987840,7),(31632654336,7),(32212377630,7),(41886154791,7),(46892318763,7),(46903590912,7),(50163875886,7),(62159818752,7),(62174527488,7),(65431388160,7),(664694823,6),(732868651,6),(783999022,6),(869216307,6),(903303221,6),(42530402343,6),(42540625920,6),(46182346795,6),(48330362925,6),(49073541165,6),(49085337600,6),(49404370990,6),(50176122880,6),(55629840435,6),(56922427445,6),(57797726261,6),(57811402805,6),(61218459705,6),(14643255,6),(16240701,6),(788721711,6),(801042432,6),(922972215,6),(1005322299,6),(38177484835,6),(41449840678,6),(44722196521,6),(45812981802,6),(47994552364,6),(50466058287,6),(50478379008,6),(51254587392,6),(54539264050,6),(56720834612,6),(59056025655,6),(66588246078,6),(6123543,6),(7720989,6),(7987230,6),(14377014,6),(15974460,6),(187478027,6),(486658077,6),(494141469,6),(511303680,6),(855846963,6),(869216256,6),(903303168,6),(906190902,6),(920346624,6),(956534841,6),(971476992,6),(1006878780,6),(1056964671,6),(1073479680,6),(11814088715,6),(11998593035,6),(15270936590,6),(16357785615,6),(16361717760,6),(20406153235,6),(20719939603,6),(20724920320,6),(22554169365,6),(23991509014,6),(23997186070,6),(24696156183,6),(26850201625,6),(27269529625,6),(27924209690,6),(28360310810,6),(30072225820,6),(30541873180,6),(31138631709,6),(31146233856,6),(31625052189,6),(31625170944,6),(32220241920,6),(42530242599,6),(49073356845,6),(55616471091,6),(55616679936,6),(55629840384,6),(56922427392,6),(57797726208,6),(57996435456,6),(58888028214,6),(58888249344,6),(61203517497,6),(61218459648,6),(62277263418,6),(62292467712,6),(63250341888,6),(64424755260,6),(68702699520,6),(5857302,6),(7454748,6),(221511693,6),(419532825,6),(426086400,6),(436314138,6),(443129856,6),(469876764,6),(477102108,6),(477216768,6),(7518027783,6),(11995709451,6),(11998593024,6),(22554169344,6),(23628177408,6),(26843648025,6),(26850201600,6),(27262976025,6),(27269529600,6),(27917393946,6),(27924209664,6),(28353495066,6),(28353601536,6),(28360310784,6),(30064885788,6),(30534533148,6)]
def h4095x390n0 : Nat := word60 [33777254905282575,576526723504410368,16888627452641287,251660160]
def h4095x390n1 : Nat := word60 [281474976710656,18295873486192640,4160,0,4160,262144,281543712968768,17039361,18018797646774273,4398046511168,16777216,281543696187392,18300272606445568,68736258049,281543696187392,18018797629997056,285941759475713,18014399583223808,64,18014398509481985,1,281544770191360,281474976972801,64,69793480704,281543713230913,281474976972865,285941742960641,4466782769153]
def h4095x390n2 : Nat := word60 [1116901228868010480,2181447712632832,558450614434005240,8321562624]
def h4095x390n3 : Nat := word60 [0,0,0,1074003968,0,18295942205673472,0,18014467228958784,69809999936,0,281543696449537,4399120257025,4466782765056,281474976972801,4398063550464,68719480897,4399137296385,0,1073745920,4096,16777216,4096,285942816706560,18018796572770304,18300271549481024,1073741888,68719738880,69809999872,18018797629739072]
def h4095x390n4 : Nat := word60 [1150669704793161728,4398046511103]
def h4095x390n5 : Nat := word60 [61573120921088,15762718955798535,576491538863884032,60130000899]
def h4095x390n6 : Nat := positions [42,102,120,138,192,240,258,330,360,378,390,402,414,432,450,492,498,516,522,540,552,576,588,612,630,684,738,744,750,756,774,786,798,804,810,852,870,948,966,978,990,996,1008,1044,1068,1104,1134,1146,1188,1200,1218,1266,1284,1302,1314,1326,1332,1362,1380,1398,1410,1452,1464,1470,1482,1488,1494,1500,1518,1530,1536,1542,1554,1566,1572,1578,1602,1614,1626,1650,1674,1686,1698,1710,1716,1728,1734]
def h4095x390n7 : Nat := word60 [0,1152917106560335872,1125899906842623]
def h4095x390n8 : Nat := word60 [211107843158016,54043607848452120,105553921579008,206160003084]
def h4095x390n9 : Nat := positions [36,96,174,186,216,234,270,306,324,342,474,480,486,558,594,606,642,654,666,678,738,768,786,792,810,816,894,912,924,936,942,948,966,972,1056,1062,1080,1098,1116,1122,1128,1188,1194,1218,1224,1230,1236,1242,1248,1254,1344,1374,1392,1410,1416,1428,1440,1452,1458,1476,1512,1524,1542,1548,1554,1560,1572,1584,1590,1644,1662,1668,1674,1680,1698,1704,1728]
def h4095x390n10 : Nat := word60 [0,0,1151795604700004352,2199023255551]
def h4095x390n11 : Nat := word60 [1970339869474816,504407006585553120,985169934737408,1924160028784]
def h4095x390n12 : Nat := word60 [1073741824,65,1090519040,285873023221760,18300340268957696,1,0,69810262080,281474976710656,1090781184,0,285942833479680,0,18300271532703744,285942833483841,0,18014398509481984,266305,18300271532703744,4161,18300341325922304,18300341342965825,266305,0,0,0,18300341342699520,266305]
def h4095x390n13 : Nat := word60 [0,576456354256912384,1151795604700004352,127]
def h4095x390n14 : Nat := word60 [38289685052785169,578787336658227457,595605594829816072,8875214976]
def h4095x390n15 : Nat := word60 [16777216,1073741888,262144,281543712964608,18295873486454784,4398046511105,18300271549743104,69793218561,285941742698496,4161,18300341325922304,281474976714817,1,18014468302700544,285942816706624,18014399600001024,281476050452544,64,65,4466782765056,18300271549485120,285873023483904,68719476800,18295873503232000,68719476801,18014468319477760,18014399600005185,281474976976961,18300341342961664]
def h4095x390n16 : Nat := word60 [1150669704793292799,576460752303423743,65535]
def h4095x390n17 : Nat := word60 [72339620922146848,72198882360041504,36169810461073424,275416879120]
def h4095x390n18 : Nat := word60 [262144,16777216,281476050456576,4399137030144,4096,18014468319477761,18014468302704640,281474993487873,18295874559934464,1073745920,0,4398046515264,4096,4398063550464,285873039998977,18014398509744192,285941742698497,18300271532965888,281544786968576,4399120252928,18014467228962816,18014467228962880,65,4466765991936,281476067496001,285873023488000,285942816444416,18018796556259392,18295873486196801]
def h4095x390n19 : Nat := word60 [0,33554176,8589869056,16777088]
def h4095x390n20 : Nat := word60 [148619921583243330,290273284342272,74309960791621665,1107304704]
def h4095x390n21 : Nat := word60 [4096,262144,65,1,18018797629734977,0,285942816440385,266240,18014398526525440,18014398509482049,18014398526525441,18014398509481985,64,4160,69793218625,281474976710656,4466783027200,68719480833,68719480832,69793484800,64,18014399600001025,18014399600001025,18300340252180545,18014398509481984,18300271532703809,18300271532703809,18014468302700545,4467856773185]
def h4095x390n22 : Nat := word60 [17179738112,4398012956672,0,2199006478336]
def h4095x390n23 : Nat := word60 [288302944472797312,18577490197905416,144151472236398656,70867501060]
def h4095x390n24 : Nat := positions [6,72,114,162,180,186,192,198,234,264,288,312,318,348,360,366,372,378,384,462,564,588,606,642,648,726,732,768,774,780,834,894,900,918,924,930,936,942,972,1014,1032,1038,1044,1050,1092,1098,1104,1110,1122,1146,1158,1164,1206,1212,1218,1230,1248,1284,1290,1296,1302,1308,1374,1380,1386,1392,1398,1404,1410,1482,1494,1500,1506,1512,1518,1524,1530,1536,1584,1644,1662,1668]
def h4095x390n25 : Nat := word60 [2251782633816064,0,1125891316908032]
def h4095x390n26 : Nat := word60 [9587814543426564,148637513903506498,4793907271713282,567007117857]
def h4095x390n27 : Nat := positions [54,144,156,162,168,174,276,306,348,354,426,462,468,486,570,576,582,606,612,618,624,630,636,714,720,756,762,822,828,864,894,900,906,912,972,978,984,990,1014,1020,1026,1044,1050,1056,1062,1068,1074,1080,1086,1134,1140,1158,1164,1170,1176,1182,1188,1194,1200,1260,1344,1350,1356,1362,1368,1482,1488,1596,1644,1650,1656]
def h4095x390n28 : Nat := word60 [595781518032447752,334430008202823828,297890759016223876,1275749237834]
def h4095x390n29 : Nat := word60 [1,285942833483777,68719476736,18300271532703744,4466766254145,4467856773184,0,18300271532703744,18295873486192641,18300340268961857,1,18014468319739904,1090785345,18300271532703744,18014398509748289,18300341342965825,65,0,0,0,4467839729664,266305,18300341342699520,18300341342965825,69810262081,0,18300341342699520,18300341342965825,18300341342965825]
def h4095x390n30 : Nat := word60 [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]
def h4095x390n31 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400]
def h4095x390n32 : Nat := word60 [621925662827354208,622211605660838050,640511947003537570,640511947003803875,658812288346503395,658812288346769700,658812288346769700,658812288346769700,658812288346769700,677112629689731364,677112629689735525,677112629689735525,677112629689735525,677112629689735525,677112629689735525,677112629689735525,695127028199217509,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350,695412971032701350]
def h4095x390W : List W := [compactW 63 17179869183 h4095x390n0 h4095x390n1 0,compactW 258048 2251782633816064 h4095x390n2 h4095x390n3 0,compactW 16515072 h4095x390n4 h4095x390n5 h4095x390n6 0,compactW 1056964608 h4095x390n7 h4095x390n8 h4095x390n9 0,compactW 67645734912 h4095x390n10 h4095x390n11 h4095x390n12 0,compactW 1090785281 h4095x390n13 h4095x390n14 h4095x390n15 0,compactW 2181570562 h4095x390n16 h4095x390n17 h4095x390n18 0,compactW 4363141124 h4095x390n19 h4095x390n20 h4095x390n21 0,compactW 8726282248 h4095x390n22 h4095x390n23 h4095x390n24 0,compactW 17452564496 h4095x390n25 h4095x390n26 h4095x390n27 0,compactW 34905128992 0 h4095x390n28 h4095x390n29 0]
def h4095x390T : ReplayTree := (.s 3 (.s 2 .d (.e (.s 8 .d .d) .d)) (.s 1 (.e (.s 6 .d .d) .d) (.s 1 .d (.e (.s 9 (.s 1 .d (.s 1 (.e (.s 16 .d .d) .d) .d)) (.s 5 .d (.s 6 .d .d))) .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x390D : checkNode (stock 4095) 68719472703 14348255242 54371217461 h4095x390n30 h4095x390n31 h4095x390n32 12 h4095x390L h4095x390W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x390R : noStates 68719472703 14348255242 54371217461 h4095x390n30 h4095x390n31 12 1 (initialStates h4095x390W h4095x390n30 h4095x390n31 h4095x390n32 12) = true := by
  rw [show initialStates h4095x390W h4095x390n30 h4095x390n31 h4095x390n32 12 = [1007, 1015, 1019, 1021, 1022, 1023].map (rootCode h4095x390W h4095x390n32) from rfl]
  apply replaySound h4095x390T
  simp only [h4095x390T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x390 : impossible 68719472703 4095 12 :=
  prove_submat h4095x390D (ball_cons h4095x218 (ball_cons h4095x258 (ball_cons h4095x284 (ball_cons h4095x308 (ball_cons h4095x324 (ball_cons h4095x325 (ball_cons h4095x338 (ball_cons h4095x343 (ball_cons h4095x345 (ball_cons h4095x349 (ball_cons h4095x27 (ball_cons h4095x314 (ball_cons h4095x49 (ball_cons h4095x65 (ball_cons h4095x77 (ball_cons h4095x82 (ball_cons h4095x97 (ball_cons h4095x140 (ball_cons h4095x344 (ball_cons h4095x228 (ball_cons h4095x342 (ball_cons h4095x270 (ball_cons h4095x290 (ball_cons h4095x323 (ball_cons h4095x347 (ball_cons h4095x291 (ball_cons h4095x348 (ball_cons h4095x236 (ball_cons h4095x299 (ball_cons h4095x328 (ball_cons h4095x245 (ball_cons h4095x246 (ball_cons h4095x254 (ball_cons h4095x255 (ball_cons h4095x301 (ball_cons h4095x307 (ball_cons h4095x331 (ball_cons h4095x16 (ball_cons h4095x26 (ball_cons h4095x34 (ball_cons h4095x141 (ball_cons h4095x145 (ball_cons h4095x76 (ball_cons h4095x81 (ball_cons h4095x350 (ball_cons h4095x273 (ball_cons h4095x149 (ball_cons h4095x50 (ball_cons h4095x257 (ball_cons h4095x275 (ball_cons h4095x300 (ball_cons h4095x86 (ball_cons h4095x43 (ball_cons h4095x150 (ball_cons h4095x88 (ball_cons h4095x98 (ball_cons h4095x154 (ball_cons h4095x90 (ball_cons h4095x232 (ball_cons h4095x294 (ball_cons h4095x239 (ball_cons h4095x222 (ball_cons h4095x223 (ball_cons h4095x249 (ball_cons h4095x224 (ball_cons h4095x276 (ball_cons h4095x259 (ball_cons h4095x315 (ball_cons h4095x277 (ball_cons h4095x316 (ball_cons h4095x286 (ball_cons h4095x346 (ball_cons h4095x278 (ball_cons h4095x261 (ball_cons h4095x287 (ball_cons h4095x309 (ball_cons h4095x311 (ball_cons h4095x155 (ball_cons h4095x295 (ball_cons h4095x91 (ball_cons h4095x93 (ball_cons h4095x326 (ball_cons h4095x280 (ball_cons h4095x263 (ball_cons h4095x265 (ball_cons h4095x288 (ball_cons h4095x318 (ball_cons h4095x320 (ball_cons h4095x4 (ball_cons h4095x57 (ball_cons h4095x61 (ball_cons h4095x144 (ball_cons h4095x80 (ball_cons h4095x332 (ball_cons h4095x156 (ball_cons h4095x296 (ball_cons h4095x99 (ball_cons h4095x157 (ball_cons h4095x44 (ball_cons h4095x158 (ball_cons h4095x159 (ball_cons h4095x233 (ball_cons h4095x339 (ball_cons h4095x281 (ball_cons h4095x266 (ball_cons h4095x321 (ball_cons h4095x351 (ball_cons h4095x329 (ball_cons h4095x352 (ball_cons h4095x272 (ball_cons h4095x282 (ball_cons h4095x303 (ball_cons h4095x353 (ball_cons h4095x95 (ball_cons h4095x100 (ball_cons h4095x160 (ball_cons h4095x161 (ball_cons h4095x354 (ball_cons h4095x312 (ball_cons h4095x62 (ball_cons h4095x162 (ball_cons h4095x163 (ball_cons h4095x355 (ball_cons h4095x101 (ball_cons h4095x356 (ball_cons h4095x102 (ball_cons h4095x357 (ball_cons h4095x358 (ball_cons h4095x225 (ball_cons h4095x226 (ball_cons h4095x227 (ball_cons h4095x340 (ball_cons h4095x267 (ball_cons h4095x359 (ball_cons h4095x289 (ball_cons h4095x330 (ball_cons h4095x333 (ball_cons h4095x5 (ball_cons h4095x147 (ball_cons h4095x164 (ball_cons h4095x13 (ball_cons h4095x21 (ball_cons h4095x22 (ball_cons h4095x24 (ball_cons h4095x292 (ball_cons h4095x274 (ball_cons h4095x260 (ball_cons h4095x310 (ball_cons h4095x285 (ball_cons h4095x28 (ball_cons h4095x40 (ball_cons h4095x153 (ball_cons h4095x85 (ball_cons h4095x45 (ball_cons h4095x29 (ball_cons h4095x47 (ball_cons h4095x30 (ball_cons h4095x92 (ball_cons h4095x96 (ball_cons h4095x69 (ball_cons h4095x73 (ball_cons h4095x89 (ball_cons h4095x229 (ball_cons h4095x279 (ball_cons h4095x264 (ball_cons h4095x317 (ball_cons h4095x262 (ball_cons h4095x268 (ball_cons h4095x319 (ball_cons h4095x234 (ball_cons h4095x283 (ball_cons h4095x313 (ball_cons h4095x240 (ball_cons h4095x360 (ball_cons h4095x235 (ball_cons h4095x361 (ball_cons h4095x327 (ball_cons h4095x298 (ball_cons h4095x297 (ball_cons h4095x362 (ball_cons h4095x334 (ball_cons h4095x363 (ball_cons h4095x242 (ball_cons h4095x364 (ball_cons h4095x251 (ball_cons h4095x365 (ball_cons h4095x335 (ball_cons h4095x336 (ball_cons h4095x366 (ball_cons h4095x367 (ball_cons h4095x368 (ball_cons h4095x252 (ball_cons h4095x369 (ball_cons h4095x243 (ball_cons h4095x370 (ball_cons h4095x371 (ball_cons h4095x372 (ball_cons h4095x373 (ball_cons h4095x337 (ball_cons h4095x374 (ball_cons h4095x375 (ball_cons h4095x244 (ball_cons h4095x376 (ball_cons h4095x253 (ball_cons h4095x377 (ball_cons h4095x94 (ball_cons h4095x14 (ball_cons h4095x165 (ball_cons h4095x256 (ball_cons h4095x302 (ball_cons h4095x148 (ball_cons h4095x103 (ball_cons h4095x166 (ball_cons h4095x167 (ball_cons h4095x237 (ball_cons h4095x219 (ball_cons h4095x378 (ball_cons h4095x247 (ball_cons h4095x379 (ball_cons h4095x341 (ball_cons h4095x269 (ball_cons h4095x322 (ball_cons h4095x380 (ball_cons h4095x381 (ball_cons h4095x63 (ball_cons h4095x64 (ball_cons h4095x168 (ball_cons h4095x104 (ball_cons h4095x169 (ball_cons h4095x31 (ball_cons h4095x48 (ball_cons h4095x170 (ball_cons h4095x33 (ball_cons h4095x171 (ball_cons h4095x41 (ball_cons h4095x105 (ball_cons h4095x87 (ball_cons h4095x172 (ball_cons h4095x271 (ball_cons h4095x173 (ball_cons h4095x174 (ball_cons h4095x175 (ball_cons h4095x106 (ball_cons h4095x74 (ball_cons h4095x107 (ball_cons h4095x75 (ball_cons h4095x176 (ball_cons h4095x230 (ball_cons h4095x293 (ball_cons h4095x238 (ball_cons h4095x220 (ball_cons h4095x221 (ball_cons h4095x304 (ball_cons h4095x250 (ball_cons h4095x382 (ball_cons h4095x248 (ball_cons h4095x383 (ball_cons h4095x305 (ball_cons h4095x384 (ball_cons h4095x385 (ball_cons h4095x386 (ball_cons h4095x387 (ball_cons h4095x388 (ball_cons h4095x389 (ball_cons h4095x25 (ball_cons h4095x0 (ball_cons h4095x15 (ball_cons h4095x6 (ball_cons h4095x7 (ball_cons h4095x17 (ball_cons h4095x18 (ball_cons h4095x1 (ball_cons h4095x2 (ball_cons h4095x3 (ball_cons h4095x35 (ball_cons h4095x108 (ball_cons h4095x177 (ball_cons h4095x32 (ball_cons h4095x46 (ball_cons h4095x51 (ball_cons h4095x55 (ball_cons h4095x52 (ball_cons h4095x56 (ball_cons h4095x58 (ball_cons h4095x142 (ball_cons h4095x59 (ball_cons h4095x60 (ball_cons h4095x143 (ball_cons h4095x78 (ball_cons h4095x79 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) h4095x390R
end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x0 : impossible 5244160 2045 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x1 : impossible 22554084672 2045 6 :=
  certBound (ls := [(5244160,4)]) (ball_cons h2045x0 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x2 : impossible 4719744 2045 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x3 : impossible 23628088704 2045 6 :=
  certBound (ls := [(4719744,4)]) (ball_cons h2045x2 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x4 : impossible 20406076608 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x5 : impossible 7518028224 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x6 : impossible 19332072576 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x7 : impossible 24702092736 2045 8 :=
  certBound (ls := [(22554084672,7),(23628088704,7),(20406076608,6),(7518028224,5),(19332072576,5)]) (ball_cons h2045x1 (ball_cons h2045x3 (ball_cons h2045x4 (ball_cons h2045x5 (ball_cons h2045x6 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x8 : impossible 24702092759 2045 9 :=
  certBound (ls := [(24702092736,9)]) (ball_cons h2045x7 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x9 : impossible 25087968727 2045 10 :=
  certBound (ls := [(24702092759,10)]) (ball_cons h2045x8 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x10 : impossible 1560 2045 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x11 : impossible 26843547225 2045 6 :=
  certBound (ls := [(1560,4)]) (ball_cons h2045x10 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x12 : impossible 26850100825 2045 7 :=
  certBound (ls := [(26843547225,7)]) (ball_cons h2045x11 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x13 : impossible 7341852 2045 6 :=
  certBound (ls := [(1560,4)]) (ball_cons h2045x10 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x14 : impossible 7604061 2045 6 :=
  certRestrict (by decide +kernel) h2045x13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x15 : impossible 6292992 2045 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x16 : impossible 26850100800 2045 6 :=
  certBound (ls := [(6292992,4)]) (ball_cons h2045x15 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x17 : impossible 30064772892 2045 6 :=
  certBound (ls := [(1560,4)]) (ball_cons h2045x10 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x18 : impossible 18258068561 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x19 : impossible 31146116957 2045 9 :=
  certBound (ls := [(26850100825,8),(7341852,7),(22554084672,7),(7604061,7),(26843547225,7),(26850100800,7),(30064772892,7),(18258068561,6)]) (ball_cons h2045x12 (ball_cons h2045x13 (ball_cons h2045x1 (ball_cons h2045x14 (ball_cons h2045x11 (ball_cons h2045x16 (ball_cons h2045x17 (ball_cons h2045x18 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x20 : impossible 31632656221 2045 10 :=
  certBound (ls := [(31146116957,10)]) (ball_cons h2045x19 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x21 : impossible 1170 2045 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x22 : impossible 27917289114 2045 6 :=
  certBound (ls := [(1170,4)]) (ball_cons h2045x21 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x23 : impossible 20401095891 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x24 : impossible 11811160779 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x25 : impossible 1755 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x26 : impossible 28991030976 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x27 : impossible 18253612113 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x28 : impossible 19327354002 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x29 : impossible 28991031003 2045 8 :=
  certBound (ls := [(26843547225,7),(27917289114,7),(20401095891,6),(11811160779,5),(1755,5),(28991030976,5),(18253612113,5),(19327354002,5)]) (ball_cons h2045x11 (ball_cons h2045x22 (ball_cons h2045x23 (ball_cons h2045x24 (ball_cons h2045x25 (ball_cons h2045x26 (ball_cons h2045x27 (ball_cons h2045x28 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x30 : impossible 28998108891 2045 9 :=
  certBound (ls := [(28991031003,9)]) (ball_cons h2045x29 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x31 : impossible 33294125023 2045 10 :=
  certBound (ls := [(24702092759,10),(28998108891,10)]) (ball_cons h2045x8 (ball_cons h2045x30 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x32 : impossible 29444015835 2045 9 :=
  certBound (ls := [(28991031003,9)]) (ball_cons h2045x29 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x33 : impossible 27262977625 2045 7 :=
  certBound (ls := [(26843547225,7)]) (ball_cons h2045x11 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x34 : impossible 486541149 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x35 : impossible 22900901205 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x36 : impossible 31625052189 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x37 : impossible 31625054016 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x38 : impossible 419432025 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x39 : impossible 31625054045 2045 8 :=
  certBound (ls := [(27262977625,8),(26843547225,7),(30064772892,7),(486541149,6),(22900901205,6),(31625052189,6),(31625054016,6),(419432025,6)]) (ball_cons h2045x33 (ball_cons h2045x11 (ball_cons h2045x17 (ball_cons h2045x34 (ball_cons h2045x35 (ball_cons h2045x36 (ball_cons h2045x37 (ball_cons h2045x38 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x40 : impossible 33285998559 2045 8 :=
  certRestrict (by decide +kernel) h2045x29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x41 : impossible 16357786575 2045 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x42 : impossible 24696063447 2045 6 :=
  certBound (ls := [(20401095891,6)]) (ball_cons h2045x23 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x43 : impossible 25081939415 2045 7 :=
  certBound (ls := [(24696063447,7)]) (ball_cons h2045x42 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x44 : impossible 23622321558 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x45 : impossible 15032386446 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x46 : impossible 1950 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x47 : impossible 32212256640 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x48 : impossible 21474837780 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x49 : impossible 32212256670 2045 8 :=
  certBound (ls := [(27917289114,7),(30064772892,7),(23622321558,6),(15032386446,5),(1950,5),(32212256640,5),(19327354002,5),(21474837780,5)]) (ball_cons h2045x22 (ball_cons h2045x17 (ball_cons h2045x44 (ball_cons h2045x45 (ball_cons h2045x46 (ball_cons h2045x47 (ball_cons h2045x28 (ball_cons h2045x48 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

def h2045x50L : List (Nat × Nat) := [(29444015835,10),(31625054045,9),(33285998559,9),(16357786575,8),(25081939415,8),(32212256670,9)]
def h2045x50n0 : Nat := word60 [7889003452832775,7523539975]
def h2045x50n1 : Nat := word60 [1152921503533105152,1023]
def h2045x50n2 : Nat := word60 [144256063137513600,137573302400]
def h2045x50n3 : Nat := word60 [0,1099511626752]
def h2045x50n4 : Nat := word60 [865536378825081600,825439814400]
def h2045x50n5 : Nat := word60 [1098437885952,1047552]
def h2045x50n6 : Nat := word60 [10143004439356425,9673122825]
def h2045x50n7 : Nat := word60 [306544134167216400,292343267600]
def h2045x50n8 : Nat := word60 [1151795604700004352,1072693248]
def h2045x50n9 : Nat := word60 [38318016770902050,36542908450]
def h2045x50n10 : Nat := word60 [1047552,1098437885952]
def h2045x50n11 : Nat := word60 [216384094706270400,206359953600]
def h2045x50n12 : Nat := word60 [1072693248,1023]
def h2045x50n13 : Nat := word60 [581532254523101700,554592375300]
def h2045x50n14 : Nat := word60 [1152921504606846975,1099511627775]
def h2045x50W : List W := [compactW 31 1048575 h2045x50n0 0 0,compactW 520093696 h2045x50n1 h2045x50n2 1073745920 0,compactW 33285996544 h2045x50n3 h2045x50n4 0 0,compactW 1090519105 h2045x50n5 h2045x50n6 1073741824 0,compactW 2181038210 1124800395215871 h2045x50n7 64 0,compactW 4362076420 h2045x50n8 h2045x50n9 1 0,compactW 8724152840 h2045x50n10 h2045x50n11 16777216 0,compactW 17448305680 h2045x50n12 h2045x50n13 262144 0]
def h2045x50T : ReplayTree := (.e (.s 9 (.s 4 .d (.s 2 .d .d)) (.s 5 (.s 1 (.e .d .d) .d) (.s 1 .d .d))) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x50D : checkNode (stock 2045) 33806092255 14344520714 19461571541 h2045x50n14 34905131040 36012955744 10 h2045x50L h2045x50W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x50R : noStates 33806092255 14344520714 19461571541 h2045x50n14 34905131040 10 1 (initialStates h2045x50W h2045x50n14 34905131040 36012955744 10) = true := by
  rw [show initialStates h2045x50W h2045x50n14 34905131040 36012955744 10 = [215].map (rootCode h2045x50W 36012955744) from rfl]
  apply replaySound h2045x50T
  simp only [h2045x50T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x50 : impossible 33806092255 2045 10 :=
  prove_submat h2045x50D (ball_cons h2045x32 (ball_cons h2045x39 (ball_cons h2045x40 (ball_cons h2045x41 (ball_cons h2045x43 (ball_cons h2045x49 ball_nil)))))) h2045x50R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x51 : impossible 25087968704 2045 9 :=
  certBound (ls := [(24702092736,9)]) (ball_cons h2045x7 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x52 : impossible 27924104832 2045 6 :=
  certBound (ls := [(4719744,4)]) (ball_cons h2045x2 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x53 : impossible 11814044352 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x54 : impossible 7079616 2045 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x55 : impossible 28998108864 2045 8 :=
  certBound (ls := [(26850100800,7),(27924104832,7),(20406076608,6),(11814044352,5),(7079616,5)]) (ball_cons h2045x16 (ball_cons h2045x52 (ball_cons h2045x4 (ball_cons h2045x53 (ball_cons h2045x54 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x56 : impossible 29451093696 2045 9 :=
  certBound (ls := [(28998108864,9)]) (ball_cons h2045x55 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x57 : impossible 33814218688 2045 10 :=
  certBound (ls := [(25087968704,10),(29451093696,10)]) (ball_cons h2045x51 (ball_cons h2045x56 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x58 : impossible 391906775 2045 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x59 : impossible 477103900 2045 7 :=
  certBound (ls := [(7341852,7)]) (ball_cons h2045x13 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x60 : impossible 29451091995 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x61 : impossible 528222144 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x62 : impossible 221512525 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x63 : impossible 452986587 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x64 : impossible 460064448 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x65 : impossible 494143296 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x66 : impossible 15267267470 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x67 : impossible 20406076627 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x68 : impossible 20719862995 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x69 : impossible 20724843712 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x70 : impossible 23991420310 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x71 : impossible 29444015808 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x72 : impossible 30541874944 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x73 : impossible 32715573120 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x74 : impossible 21815624980 2045 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x75 : impossible 5768598 2045 6 :=
  certBound (ls := [(1170,4)]) (ball_cons h2045x21 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x76 : impossible 7079643 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x77 : impossible 323749075 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x78 : impossible 511182720 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x79 : impossible 7635468736 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x80 : impossible 11814044363 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x81 : impossible 11998593035 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x82 : impossible 14180156224 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x83 : impossible 15036056462 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x84 : impossible 15270936590 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x85 : impossible 15270937472 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x86 : impossible 16357785615 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x87 : impossible 23997186070 2045 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2045x88L : List (Nat × Nat) := [(25087968727,11),(31632656221,11),(33294125023,11),(33806092255,11),(33814218688,11),(24702092759,10),(25087968704,10),(28998108891,10),(29444015835,10),(29451093696,10),(33285998559,9),(24702092736,9),(28998108864,9),(32212256670,9),(391906775,8),(25081939415,8),(477103900,8),(29451091995,7),(528222144,7),(7604061,7),(221512525,7),(452986587,7),(460064448,7),(494143296,7),(15267267470,7),(20406076627,7),(20719862995,7),(20724843712,7),(23991420310,7),(24696063447,7),(29444015808,7),(30541874944,7),(32715573120,7),(21815624980,7),(5768598,7),(7341852,7),(22554084672,7),(23628088704,7),(26843547225,7),(26850100800,7),(27924104832,7),(7079643,6),(323749075,6),(486541149,6),(511182720,6),(7635468736,6),(11814044363,6),(11998593035,6),(14180156224,6),(15036056462,6),(15270936590,6),(15270937472,6),(16357785615,6),(23997186070,6)]
def h2045x88n0 : Nat := word60 [1970805990780935,1970805990780935,117469191]
def h2045x88n1 : Nat := positions [24,36,54,66,72,108,132,138,162,180,186,192,216,222,234,240,264,270,288,306]
def h2045x88n2 : Nat := word60 [1152921435887370240,4095]
def h2045x88n3 : Nat := word60 [108112785779982720,108112785779982720,6444024192]
def h2045x88n4 : Nat := positions [18,48,60,78,90,126,144,156,168,174,180,192,228,258,312]
def h2045x88n5 : Nat := word60 [0,1152921504606842880]
def h2045x88n6 : Nat := positions [9,21,33,45,57,69,81,93,105,117,129,141,153]
def h2045x88n7 : Nat := positions [12,30,42,60,66,72,78,114,150,174,204,210,216,222,228,234,240,246,276,294]
def h2045x88n8 : Nat := word60 [0,0,68719476735]
def h2045x88n9 : Nat := word60 [864902286239861760,864902286239861760,51552193536]
def h2045x88n10 : Nat := word60 [0,18295942222446592,266305,1090519040,17043520]
def h2045x88n11 : Nat := word60 [0,16773120,4095]
def h2045x88n12 : Nat := word60 [38571488676712585,38571488676712585,2299039881]
def h2045x88n13 : Nat := positions [78,96,144,168,186,192,198,204,210,222,240,264,294,300,306,318]
def h2045x88n14 : Nat := word60 [281406257238015,68702699520]
def h2045x88n15 : Nat := word60 [292805461487453200,292805461487453200,17452565520]
def h2045x88n16 : Nat := positions [6,96,114,120,138,186,198,210,216,228,234,258,288]
def h2045x88n17 : Nat := word60 [1152640029630136320,281406257233920,16773120]
def h2045x88n18 : Nat := word60 [9572486240935970,9572486240935970,570564642]
def h2045x88n19 : Nat := positions [42,48,54,72,102,126,132,150,156,162,180,228,234,240,246,252,276,282]
def h2045x88n20 : Nat := word60 [16773120,4095,68702699520]
def h2045x88n21 : Nat := word60 [162169178669974080,162169178669974080,9666036288]
def h2045x88n22 : Nat := positions [0,30,36,66,84,90,150,156,162,168,174,198,204,216,222,252,270,318]
def h2045x88n23 : Nat := word60 [68702699520,1152640029630136320]
def h2045x88n24 : Nat := word60 [649802889531771140,649802889531771140,38731270404]
def h2045x88n25 : Nat := word60 [0,0,16777217,0,18300341325922304,4161]
def h2045x88n26 : Nat := word60 [1152921504606846975,1152921504606846975,68719476735]
def h2045x88n27 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,8521760]
def h2045x88n28 : Nat := word60 [622211605643794529,677112559879207139,677112629689735525,677112629689735525,695412971032701349,10119590]
def h2045x88W : List W := [compactW 31 16777215 h2045x88n0 h2045x88n1 0,compactW 8126464 h2045x88n2 h2045x88n3 h2045x88n4 0,compactW 520093696 h2045x88n5 h2045x88n6 h2045x88n7 0,compactW 33285996544 h2045x88n8 h2045x88n9 h2045x88n10 0,compactW 1090781249 h2045x88n11 h2045x88n12 h2045x88n13 0,compactW 2181562498 h2045x88n14 h2045x88n15 h2045x88n16 0,compactW 4363124996 h2045x88n17 h2045x88n18 h2045x88n19 0,compactW 8726249992 h2045x88n20 h2045x88n21 h2045x88n22 0,compactW 17452499984 h2045x88n23 h2045x88n24 h2045x88n25 0]
def h2045x88T : ReplayTree := (.s 3 (.s 1 .d (.s 1 (.e (.s 7 .d .d) .d) (.e (.s 5 (.s 1 .d (.s 1 (.e (.s 11 .d .d) .d) .d)) (.s 1 (.e .d .d) (.s 5 .d .d))) .d))) (.s 1 (.e (.s 4 .d (.s 3 .d .d)) .d) (.s 1 (.e (.s 5 (.s 2 .d (.s 2 .d .d)) (.s 5 (.s 1 (.e (.s 11 .d .d) .d) .d) (.s 1 .d .d))) .d) (.e (.s 5 (.s 2 (.s 1 .d (.e (.s 8 .d (.s 9 .d .d)) .d)) (.s 1 (.e (.s 13 .d .d) .d) (.s 1 .d (.e (.s 13 .d .d) .d)))) (.s 4 (.s 2 .d (.s 1 .d .d)) (.s 8 .d (.s 2 .d .d)))) .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x88D : checkNode (stock 2045) 33814218719 14348190730 19466027989 h2045x88n26 h2045x88n27 h2045x88n28 12 h2045x88L h2045x88W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x88R : noStates 33814218719 14348190730 19466027989 h2045x88n26 h2045x88n27 12 1 (initialStates h2045x88W h2045x88n26 h2045x88n27 h2045x88n28 12) = true := by
  rw [show initialStates h2045x88W h2045x88n26 h2045x88n27 h2045x88n28 12 = [255, 383, 447, 479, 495, 511].map (rootCode h2045x88W h2045x88n28) from rfl]
  apply replaySound h2045x88T
  simp only [h2045x88T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x88 : impossible 33814218719 2045 12 :=
  prove_submat h2045x88D (ball_cons h2045x9 (ball_cons h2045x20 (ball_cons h2045x31 (ball_cons h2045x50 (ball_cons h2045x57 (ball_cons h2045x8 (ball_cons h2045x51 (ball_cons h2045x30 (ball_cons h2045x32 (ball_cons h2045x56 (ball_cons h2045x40 (ball_cons h2045x7 (ball_cons h2045x55 (ball_cons h2045x49 (ball_cons h2045x58 (ball_cons h2045x43 (ball_cons h2045x59 (ball_cons h2045x60 (ball_cons h2045x61 (ball_cons h2045x14 (ball_cons h2045x62 (ball_cons h2045x63 (ball_cons h2045x64 (ball_cons h2045x65 (ball_cons h2045x66 (ball_cons h2045x67 (ball_cons h2045x68 (ball_cons h2045x69 (ball_cons h2045x70 (ball_cons h2045x42 (ball_cons h2045x71 (ball_cons h2045x72 (ball_cons h2045x73 (ball_cons h2045x74 (ball_cons h2045x75 (ball_cons h2045x13 (ball_cons h2045x1 (ball_cons h2045x3 (ball_cons h2045x11 (ball_cons h2045x16 (ball_cons h2045x52 (ball_cons h2045x76 (ball_cons h2045x77 (ball_cons h2045x34 (ball_cons h2045x78 (ball_cons h2045x79 (ball_cons h2045x80 (ball_cons h2045x81 (ball_cons h2045x82 (ball_cons h2045x83 (ball_cons h2045x84 (ball_cons h2045x85 (ball_cons h2045x86 (ball_cons h2045x87 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) h2045x88R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2045x89 : impossible 33814345695 2045 12 :=
  certRestrict (by decide +kernel) h2045x88
end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x0 : impossible 1170 2041 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x1 : impossible 5768598 2041 6 :=
  certBound (ls := [(1170,4)]) (ball_cons h2041x0 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x2 : impossible 14159286 2041 6 :=
  certRestrict (by decide +kernel) h2041x1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x3 : impossible 905973174 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x4 : impossible 306709650 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x5 : impossible 851971250 2041 5 :=
  certRestrict (by decide +kernel) h2041x4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x6 : impossible 340788500 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x7 : impossible 886050100 2041 5 :=
  certRestrict (by decide +kernel) h2041x6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x8 : impossible 920128896 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x9 : impossible 647498150 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x10 : impossible 306709632 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x11 : impossible 851971200 2041 4 :=
  certRestrict (by decide +kernel) h2041x10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x12 : impossible 920128950 2041 8 :=
  certBound (ls := [(14159286,7),(905973174,7),(851971250,6),(886050100,6),(920128896,6),(647498150,5),(851971200,5)]) (ball_cons h2041x2 (ball_cons h2041x3 (ball_cons h2041x5 (ball_cons h2041x7 (ball_cons h2041x8 (ball_cons h2041x9 (ball_cons h2041x11 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x13 : impossible 869010675 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x14 : impossible 903089472 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x15 : impossible 903089525 2041 7 :=
  certBound (ls := [(903089472,7)]) (ball_cons h2041x14 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x16 : impossible 391906775 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x17 : impossible 14421495 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x18 : impossible 6030807 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x19 : impossible 855641331 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x20 : impossible 869010624 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x21 : impossible 937164855 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x22 : impossible 323749075 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x23 : impossible 357827925 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x24 : impossible 391906752 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2041x25L : List (Nat × Nat) := [(920128950,9),(869010675,8),(903089525,8),(14159286,7),(391906775,8),(14421495,7),(6030807,7),(855641331,7),(869010624,7),(903089472,7),(905973174,7),(5768598,7),(937164855,6),(323749075,6),(357827925,6),(391906752,6),(851971250,6)]
def h2041x25n0 : Nat := word60 [4223155694530575,251719695]
def h2041x25n1 : Nat := positions [48,54,90]
def h2041x25n2 : Nat := word60 [504526333639919360,30072112896]
def h2041x25n3 : Nat := word60 [1152640029630136320,68719476735]
def h2041x25n4 : Nat := positions [11,23,35,47,59,71,83,95]
def h2041x25n5 : Nat := word60 [69793480704,64]
def h2041x25n6 : Nat := word60 [76861433640456465,4581298449]
def h2041x25n7 : Nat := positions [0,18,60,66,96]
def h2041x25n8 : Nat := word60 [68702703615,4095]
def h2041x25n9 : Nat := positions [5,17,29,41,53,65,77,89]
def h2041x25n10 : Nat := positions [12,54,84]
def h2041x25n11 : Nat := word60 [281406257233920,16773120]
def h2041x25n12 : Nat := word60 [18581885055934530,1107566658]
def h2041x25n13 : Nat := positions [6,42,48,78,96]
def h2041x25n14 : Nat := word60 [16773120,68702699520]
def h2041x25n15 : Nat := word60 [145276555891851780,8659157508]
def h2041x25n16 : Nat := word60 [1152921504606846975,68719476735]
def h2041x25n17 : Nat := word60 [585610922974906400,2233928386592]
def h2041x25n18 : Nat := word60 [640511946987022497,2513169434851]
def h2041x25W : List W := [compactW 55 4095 h2041x25n0 h2041x25n1 0,compactW 14417920 281474959933440 h2041x25n2 1152925902653358080 0,compactW 922746880 h2041x25n3 h2041x25n4 h2041x25n5 0,compactW 17039425 1152640029630136320 h2041x25n6 h2041x25n7 0,compactW 34078850 h2041x25n8 h2041x25n9 h2041x25n10 0,compactW 68157700 h2041x25n11 h2041x25n12 h2041x25n13 0,compactW 272630800 h2041x25n14 h2041x25n15 0 0]
def h2041x25T : ReplayTree := (.e (.s 7 (.s 2 (.s 1 .d (.e (.s 12 .d .d) .d)) (.s 1 (.e (.s 21 .d .d) .d) (.s 3 .d (.e (.s 14 .d .d) .d)))) (.s 10 (.s 2 .d (.s 7 .d (.e (.s 20 .d .d) .d))) (.s 8 .d (.s 4 .d .d)))) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x25D : checkNode (stock 2041) 937168375 387449858 549718517 h2041x25n16 h2041x25n17 h2041x25n18 10 h2041x25L h2041x25W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x25R : noStates 937168375 387449858 549718517 h2041x25n16 h2041x25n17 10 1 (initialStates h2041x25W h2041x25n16 h2041x25n17 h2041x25n18 10) = true := by
  rw [show initialStates h2041x25W h2041x25n16 h2041x25n17 h2041x25n18 10 = [127].map (rootCode h2041x25W h2041x25n18) from rfl]
  apply replaySound h2041x25T
  simp only [h2041x25T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x25 : impossible 937168375 2041 10 :=
  prove_submat h2041x25D (ball_cons h2041x12 (ball_cons h2041x13 (ball_cons h2041x15 (ball_cons h2041x2 (ball_cons h2041x16 (ball_cons h2041x17 (ball_cons h2041x18 (ball_cons h2041x19 (ball_cons h2041x20 (ball_cons h2041x14 (ball_cons h2041x3 (ball_cons h2041x1 (ball_cons h2041x21 (ball_cons h2041x22 (ball_cons h2041x23 (ball_cons h2041x24 (ball_cons h2041x5 ball_nil))))))))))))))))) h2041x25R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x26 : impossible 4719744 2041 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x27 : impossible 23628088704 2041 6 :=
  certBound (ls := [(4719744,4)]) (ball_cons h2041x26 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x28 : impossible 5244180 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x29 : impossible 19327354002 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x30 : impossible 21474837780 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x31 : impossible 23628088726 2041 8 :=
  certBound (ls := [(5768598,7),(23628088704,7),(5244180,5),(19327354002,5),(21474837780,5)]) (ball_cons h2041x1 (ball_cons h2041x27 (ball_cons h2041x28 (ball_cons h2041x29 (ball_cons h2041x30 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x32 : impossible 57996217782 2041 8 :=
  certRestrict (by decide +kernel) h2041x31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x33 : impossible 58888031670 2041 8 :=
  certBound (ls := [(905973174,7)]) (ball_cons h2041x3 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x34 : impossible 57996217728 2041 6 :=
  certRestrict (by decide +kernel) h2041x27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x35 : impossible 58888031616 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x36 : impossible 19634062464 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x37 : impossible 54539062400 2041 5 :=
  certRestrict (by decide +kernel) h2041x36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x38 : impossible 41449687424 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x39 : impossible 340788480 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x40 : impossible 886050048 2041 4 :=
  certRestrict (by decide +kernel) h2041x39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x41 : impossible 58902187392 2041 8 :=
  certBound (ls := [(57996217728,7),(58888031616,7),(54539062400,6),(41449687424,5),(886050048,5)]) (ball_cons h2041x34 (ball_cons h2041x35 (ball_cons h2041x37 (ball_cons h2041x38 (ball_cons h2041x40 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x42 : impossible 58902183990 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2041x43L : List (Nat × Nat) := [(920128950,9),(57996217782,9),(58888031670,9),(58902187392,9),(58902183990,7)]
def h2041x43n0 : Nat := word60 [1970805990780935,117469191]
def h2041x43n1 : Nat := word60 [54056392889991360,3222012096]
def h2041x43n2 : Nat := word60 [1152640029630136320,16777215]
def h2041x43n3 : Nat := positions [8,20,32,44,56,68,80,92]
def h2041x43n4 : Nat := word60 [0,68702699520]
def h2041x43n5 : Nat := word60 [1009052667279838720,60144225792]
def h2041x43n6 : Nat := word60 [146402730743726600,8726282760]
def h2041x43n7 : Nat := word60 [281406257233920,68702703615]
def h2041x43n8 : Nat := word60 [4786243120467985,285282321]
def h2041x43n9 : Nat := word60 [16773120,16773120]
def h2041x43n10 : Nat := word60 [306882647135888450,18291631170]
def h2041x43n11 : Nat := word60 [1152921504606846975,68719476735]
def h2041x43W : List W := [compactW 54 4095 h2041x43n0 262144 0,compactW 14155776 281474959933440 h2041x43n1 4096 0,compactW 905969664 h2041x43n2 h2041x43n3 64 0,compactW 57982058496 h2041x43n4 h2041x43n5 1 0,compactW 2181562498 1152640098332839935 h2041x43n6 0 0,compactW 4363124996 h2041x43n7 h2041x43n8 0 0,compactW 17452499984 h2041x43n9 h2041x43n10 0 0]
def h2041x43T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x43D : checkNode (stock 2041) 58902187446 4665639938 54236547508 h2041x43n11 545392672 595990625 10 h2041x43L h2041x43W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x43R : noStates 58902187446 4665639938 54236547508 h2041x43n11 545392672 10 1 (initialStates h2041x43W h2041x43n11 545392672 595990625 10) = true := by
  rw [show initialStates h2041x43W h2041x43n11 545392672 595990625 10 = [127].map (rootCode h2041x43W 595990625) from rfl]
  apply replaySound h2041x43T
  simp only [h2041x43T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x43 : impossible 58902187446 2041 10 :=
  prove_submat h2041x43D (ball_cons h2041x12 (ball_cons h2041x32 (ball_cons h2041x33 (ball_cons h2041x41 (ball_cons h2041x42 ball_nil))))) h2041x43R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x44 : impossible 5244160 2041 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x45 : impossible 22554084672 2041 6 :=
  certBound (ls := [(5244160,4)]) (ball_cons h2041x44 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x46 : impossible 20406076608 2041 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x47 : impossible 7518028224 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x48 : impossible 19332072576 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x49 : impossible 24702092736 2041 8 :=
  certBound (ls := [(22554084672,7),(23628088704,7),(20406076608,6),(7518028224,5),(19332072576,5)]) (ball_cons h2041x45 (ball_cons h2041x27 (ball_cons h2041x46 (ball_cons h2041x47 (ball_cons h2041x48 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x50 : impossible 59070221760 2041 8 :=
  certRestrict (by decide +kernel) h2041x49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x51 : impossible 20406076627 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x52 : impossible 54774205632 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x53 : impossible 56922213696 2041 6 :=
  certRestrict (by decide +kernel) h2041x45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x54 : impossible 57982062006 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2041x55L : List (Nat × Nat) := [(59070221760,9),(23628088726,9),(14421495,7),(6030807,7),(20406076627,7),(54774205632,7),(56922213696,7),(57982062006,7),(23628088704,7)]
def h2041x55n0 : Nat := word60 [1080929885293363215,15360]
def h2041x55n1 : Nat := word60 [7881780413597440,1835120]
def h2041x55n2 : Nat := word60 [1080863910568919040,16777215]
def h2041x55n3 : Nat := word60 [63054243308779520,14680960]
def h2041x55n4 : Nat := word60 [1080863910568919040,1023]
def h2041x55n5 : Nat := word60 [73258334022811921,279569]
def h2041x55n6 : Nat := word60 [9148495122925600,2130050]
def h2041x55n7 : Nat := word60 [72053195991416832,16776192]
def h2041x55n8 : Nat := word60 [144405476863410242,67588]
def h2041x55n9 : Nat := word60 [308515404760814084,4722976]
def h2041x55n10 : Nat := word60 [1152921504606846975,16777215]
def h2041x55W : List W := [compactW 55 16383 h2041x55n0 281544769929217 0,compactW 14417920 72057593769492480 h2041x55n1 4398046511104 0,compactW 59055800320 h2041x55n2 h2041x55n3 266240 0,compactW 1074004033 h2041x55n4 h2041x55n5 285873023221824 0,compactW 2148008066 4397778092031 h2041x55n6 68719476736 0,compactW 4296016132 h2041x55n7 h2041x55n8 1090519040 0,compactW 17184064528 268419072 h2041x55n9 0 0]
def h2041x55T : ReplayTree := (.e (.s 8 (.s 2 .d (.s 1 (.e (.s 25 .d .d) .d) .d)) (.s 14 (.s 1 .d .d) (.s 6 .d .d))) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x55D : checkNode (stock 2041) 59070221815 5370283010 53699938805 h2041x55n10 9150170671482912 10007999171934305 10 h2041x55L h2041x55W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x55R : noStates 59070221815 5370283010 53699938805 h2041x55n10 9150170671482912 10 1 (initialStates h2041x55W h2041x55n10 9150170671482912 10007999171934305 10) = true := by
  rw [show initialStates h2041x55W h2041x55n10 9150170671482912 10007999171934305 10 = [127].map (rootCode h2041x55W 10007999171934305) from rfl]
  apply replaySound h2041x55T
  simp only [h2041x55T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x55 : impossible 59070221815 2041 10 :=
  prove_submat h2041x55D (ball_cons h2041x50 (ball_cons h2041x31 (ball_cons h2041x17 (ball_cons h2041x18 (ball_cons h2041x51 (ball_cons h2041x52 (ball_cons h2041x53 (ball_cons h2041x54 (ball_cons h2041x27 ball_nil))))))))) h2041x55R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x56 : impossible 55629843648 2041 8 :=
  certBound (ls := [(869010624,7)]) (ball_cons h2041x20 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x57 : impossible 18538824768 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x58 : impossible 53435436096 2041 4 :=
  certRestrict (by decide +kernel) h2041x57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x59 : impossible 21810382080 2041 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x60 : impossible 56706993408 2041 4 :=
  certRestrict (by decide +kernel) h2041x59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x61 : impossible 57811406144 2041 8 :=
  certBound (ls := [(903089472,7),(56922213696,7),(53435436096,5),(56706993408,5)]) (ball_cons h2041x14 (ball_cons h2041x53 (ball_cons h2041x58 (ball_cons h2041x60 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x62 : impossible 937168320 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x63 : impossible 59978550720 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x64 : impossible 42540468672 2041 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2041x65L : List (Nat × Nat) := [(55629843648,9),(57811406144,9),(58902187392,9),(59070221760,9),(937168320,8),(59978550720,8),(42540468672,7),(24702092736,9)]
def h2041x65n0 : Nat := word60 [578432039683063920,30079458307]
def h2041x65n1 : Nat := word60 [1152921496016912384,131071]
def h2041x65n2 : Nat := word60 [2252899862446208,34376523780]
def h2041x65n3 : Nat := word60 [0,549755682816]
def h2041x65n4 : Nat := word60 [31540598074246912,481271332920]
def h2041x65n5 : Nat := word60 [17583596109824,268304384]
def h2041x65n6 : Nat := word60 [612788762585368593,4565632064]
def h2041x65n7 : Nat := word60 [76598595323171074,69290180744]
def h2041x65n8 : Nat := word60 [1116892716173623296,549487378495]
def h2041x65n9 : Nat := positions [2,13,24,35,46,57,68,79,90]
def h2041x65n10 : Nat := word60 [2047,131008]
def h2041x65n11 : Nat := word60 [9574824415396384,146100226065]
def h2041x65n12 : Nat := word60 [1152921504606846975,549755813887]
def h2041x65W : List W := [compactW 14417920 8589932544 h2041x65n0 1073741824 0,compactW 922746880 h2041x65n1 h2041x65n2 4398046773248 0,compactW 59055800320 h2041x65n3 h2041x65n4 16777216 0,compactW 1090781248 h2041x65n5 h2041x65n6 4096 0,compactW 2181562496 36011204837111808 h2041x65n7 64 0,compactW 4363124992 h2041x65n8 h2041x65n9 1 0,compactW 17452499968 h2041x65n10 h2041x65n11 68719476736 0]
def h2041x65T : ReplayTree := (.e (.s 6 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x65D : checkNode (stock 2041) 59992968640 5756158976 54236809664 h2041x65n12 142971416741920 147577802987617 10 h2041x65L h2041x65W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x65R : noStates 59992968640 5756158976 54236809664 h2041x65n12 142971416741920 10 1 (initialStates h2041x65W h2041x65n12 142971416741920 147577802987617 10) = true := by
  rw [show initialStates h2041x65W h2041x65n12 142971416741920 147577802987617 10 = [127].map (rootCode h2041x65W 147577802987617) from rfl]
  apply replaySound h2041x65T
  simp only [h2041x65T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x65 : impossible 59992968640 2041 10 :=
  prove_submat h2041x65D (ball_cons h2041x56 (ball_cons h2041x61 (ball_cons h2041x41 (ball_cons h2041x50 (ball_cons h2041x62 (ball_cons h2041x63 (ball_cons h2041x64 (ball_cons h2041x49 ball_nil)))))))) h2041x65R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x66 : impossible 55616474355 2041 8 :=
  certBound (ls := [(855641331,7)]) (ball_cons h2041x19 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x67 : impossible 54774205683 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x68 : impossible 56922213749 2041 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x69 : impossible 922750455 2041 7 :=
  certBound (ls := [(855641331,7)]) (ball_cons h2041x19 ball_nil) (by decide +kernel) (by decide +kernel)

def h2041x70L : List (Nat × Nat) := [(937168375,11),(58902187446,11),(59070221815,11),(59992968640,11),(55616474355,9),(920128950,9),(55629843648,9),(57811406144,9),(57996217782,9),(58888031670,9),(58902187392,9),(59070221760,9),(23628088726,9),(24702092736,9),(391906775,8),(869010675,8),(903089525,8),(54774205683,8),(56922213749,8),(922750455,8)]
def h2041x70n0 : Nat := word60 [527781687951375,527781687951375,491535]
def h2041x70n1 : Nat := word60 [4466766249984,262209]
def h2041x70n2 : Nat := word60 [63052318987257600,63052318987257600,58722048]
def h2041x70n3 : Nat := positions [24,54,114]
def h2041x70n4 : Nat := word60 [0,1152921504606846975]
def h2041x70n5 : Nat := positions [11,26,41,56,71,86,101,116,131,146]
def h2041x70n6 : Nat := positions [12,48,66,72,78,102,108]
def h2041x70n7 : Nat := word60 [0,0,1073741823]
def h2041x70n8 : Nat := word60 [1008837103796121600,1008837103796121600,939552768]
def h2041x70n9 : Nat := positions [0,30,84,90,96,114]
def h2041x70n10 : Nat := word60 [0,32767,32767]
def h2041x70n11 : Nat := word60 [9605626720715025,9605626720715025,8945937]
def h2041x70n12 : Nat := positions [6,30,48,54,60,72]
def h2041x70n13 : Nat := word60 [35183298379775,1073709056]
def h2041x70n14 : Nat := word60 [145245520524218400,145245520524218400,135270432]
def h2041x70n15 : Nat := positions [42,96,108]
def h2041x70n16 : Nat := word60 [1152886320234758144,35183298347008,1073709056]
def h2041x70n17 : Nat := word60 [2322239426986050,2322239426986050,2162754]
def h2041x70n18 : Nat := positions [24,36,90,102]
def h2041x70n19 : Nat := word60 [1073709056,1152886320234758144]
def h2041x70n20 : Nat := word60 [306394862578704900,306394862578704900,285352452]
def h2041x70n21 : Nat := word60 [1152921504606846975,1152921504606846975,1073741823]
def h2041x70n22 : Nat := word60 [585610922974906400,585610922974906400]
def h2041x70n23 : Nat := word60 [640511947003271265,658812288346503395]
def h2041x70W : List W := [compactW 55 32767 h2041x70n0 h2041x70n1 0,compactW 14417920 1152921503533105152 h2041x70n2 h2041x70n3 0,compactW 922746880 h2041x70n4 h2041x70n5 h2041x70n6 0,compactW 59055800320 h2041x70n7 h2041x70n8 h2041x70n9 0,compactW 1090781249 h2041x70n10 h2041x70n11 h2041x70n12 0,compactW 2181562498 h2041x70n13 h2041x70n14 h2041x70n15 0,compactW 4363124996 h2041x70n16 h2041x70n17 h2041x70n18 0,compactW 17452499984 h2041x70n19 h2041x70n20 0 0]
def h2041x70T : ReplayTree := (.e (.s 9 (.s 4 (.s 2 (.s 1 (.e (.s 11 (.s 5 (.s 2 .d (.s 1 .d .d)) (.s 3 .d (.s 1 (.e (.s 16 .d .d) .d) .d))) (.s 4 (.s 2 .d (.s 1 .d .d)) (.s 2 .d (.s 2 .d .d)))) .d) (.e (.s 5 (.s 2 (.s 1 (.e (.s 15 .d .d) .d) .d) (.s 1 .d (.s 1 .d .d))) (.s 8 (.s 3 .d (.s 4 .d .d)) (.s 1 .d (.s 3 .d .d)))) .d)) (.s 1 (.e (.s 7 (.s 1 .d (.s 1 (.e (.s 19 .d .d) .d) .d)) (.s 2 (.s 1 .d .d) (.s 3 .d .d))) .d) (.e (.s 4 .d .d) .d))) (.s 2 (.s 1 (.e (.s 9 (.s 8 .d .d) (.s 1 .d .d)) .d) .d) (.s 1 (.e (.s 4 (.s 1 (.e (.s 9 .d .d) .d) .d) (.s 3 .d (.s 9 .d .d))) .d) (.s 1 (.e (.s 1 .d (.s 5 .d .d)) .d) (.e (.s 13 .d .d) .d))))) (.s 7 (.s 3 (.s 2 .d (.e (.s 8 .d .d) .d)) (.s 2 .d (.s 1 (.e (.s 12 .d .d) .d) (.e (.s 5 .d (.s 11 .d .d)) .d)))) (.s 2 (.s 1 .d .d) (.s 3 .d (.s 3 .d .d))))) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x70D : checkNode (stock 2041) 59992968695 5756158978 54236809717 h2041x70n21 h2041x70n22 h2041x70n23 12 h2041x70L h2041x70W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x70R : noStates 59992968695 5756158978 54236809717 h2041x70n21 h2041x70n22 12 1 (initialStates h2041x70W h2041x70n21 h2041x70n22 h2041x70n23 12) = true := by
  rw [show initialStates h2041x70W h2041x70n21 h2041x70n22 h2041x70n23 12 = [255].map (rootCode h2041x70W h2041x70n23) from rfl]
  apply replaySound h2041x70T
  simp only [h2041x70T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x70 : impossible 59992968695 2041 12 :=
  prove_submat h2041x70D (ball_cons h2041x25 (ball_cons h2041x43 (ball_cons h2041x55 (ball_cons h2041x65 (ball_cons h2041x66 (ball_cons h2041x12 (ball_cons h2041x56 (ball_cons h2041x61 (ball_cons h2041x32 (ball_cons h2041x33 (ball_cons h2041x41 (ball_cons h2041x50 (ball_cons h2041x31 (ball_cons h2041x49 (ball_cons h2041x16 (ball_cons h2041x13 (ball_cons h2041x15 (ball_cons h2041x67 (ball_cons h2041x68 (ball_cons h2041x69 ball_nil)))))))))))))))))))) h2041x70R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2041x71 : impossible 68719218687 2041 13 :=
  certBound (ls := [(59992968695,13)]) (ball_cons h2041x70 ball_nil) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.V_meta_125009__k14

namespace PEqualNP.Outside.V_meta_125009__k14
open PEqualNP.CircuitLowerBounds

def candidate : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [13, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [16, 24]⟩], 25⟩

theorem upper : ∃ C : Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14348256266 (6 * i.val + j.val)) C := by
  refine ⟨candidate, ?_, ?_, by decide, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, candidate]
  · decide
  · decide +kernel

end PEqualNP.Outside.V_meta_125009__k14
namespace PEqualNP.Outside.V_meta_125009__k14
open PEqualNP.CircuitLowerBounds
theorem assembled
    (r : impossible 68719472703 4095 12)
    (c : impossible 33814345695 2045 12)
    (s : impossible 68719218687 2041 13) : impossible 68719476735 4095 13 := by
  have s12 : impossible 68719218687 2041 12 :=
    fun h => s (build_mono h (by decide : 12 ≤ 13))
  have small : impossible 68719476735 2041 13 :=
    certRestrict (by decide +kernel) s
  have row : impossible 68719476735 2045 13 := by
    apply splitCase (p := 68719218687) (c := 2041) (k := 12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · exact s12
    · exact small
  have col : impossible 68719476735 4093 13 := by
    apply splitCase (p := 33814345695) (c := 2045) (k := 12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · exact c
    · exact row
  apply splitCase (p := 68719472703) (c := 4093) (k := 12)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold inAvailM
    decide +kernel
  · decide +kernel
  · exact bankCase (by decide +kernel) r
  · exact col

theorem refute_core (main_refute : impossible CELL_FULL 4095 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14348256266 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have eq : stock 4095 = INP_ALL := by decide +kernel
  unfold impossible SubRefute at main_refute
  rw [eq] at main_refute
  exact main_refute hb

end PEqualNP.Outside.V_meta_125009__k14

theorem PEqualNP.Outside.V_meta_125009__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14348256266 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14348256266 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125009__k14.upper, ?_⟩
  intro C legal _ hnot represents
  have count : PEqualNP.Outside.V_meta_125009__k14.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_125009__k14.uCount PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases g.op <;> simp [PEqualNP.Outside.V_meta_125009__k14.isNotOp]
  by_contra! h
  exact PEqualNP.Outside.V_meta_125009__k14.refute_core (PEqualNP.Outside.V_meta_125009__k14.assembled PEqualNP.Outside.V_meta_125009__k14.h4095x390 PEqualNP.Outside.V_meta_125009__k14.h2045x89 PEqualNP.Outside.V_meta_125009__k14.h2041x71) C
    (fun g hg => ⟨(legal g hg).1,(legal g hg).2⟩) (by omega) count represents
