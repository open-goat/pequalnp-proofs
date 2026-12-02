import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_127808__k14.Por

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
end PEqualNP.Outside.V_meta_127808__k14.Por

namespace PEqualNP.Outside.V_meta_127808__k14.Front

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization


theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 4294967295
def target : Nat := 185275230
def roots : List Nat := [2863311530,3435973836,4042322160,4278255360,4294901760]
def sample (r : Fin 32) : List Bool := List.ofFn (fun i : Fin 5 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 32 := by
  intro i
  have mask : full = 2^32 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 32, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 32, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
def keepFlags := [false,true]
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def forceN {α : Type u} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem forceN_eq {α : Type u} (n : Nat) (f : Nat → α) : forceN n f = f n := by cases n <;> rfl
def grid (s : Nat) := if s = 64 then 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001 else if s = 63 then 0x200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001 else tile s (fun _ => 1) 32
theorem grid_eq (s : Nat) : grid s = tile s (fun _ => 1) 32 := by
  by_cases a : s = 64
  · subst s
    decide +kernel
  by_cases b : s = 63
  · subst s
    decide +kernel
  simp [grid,a,b]
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 64 * clip w
def diagonal (w : Nat) := (grid 63 * clip w) &&& grid 64
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^32 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<32) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 64 (fun q=> if (clip w).testBit q then 1 else 0) 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/64
  let p:=j % 64
  have hp : p<64 := Nat.mod_lt _ (by decide)
  have pos : 64*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid_eq,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 64 (fun _=>1) (by intro; decide) 32 q p hp,
    tileBit 64 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 32 q p hp]
  by_cases hq : q<32
  · by_cases z : p=0
    · rw [z]
      have align : 64*q+0 = 63*q+q := by omega
      rw [align,tileBit 63 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 32 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 64 (fun _=>clip w) 32 := by simp [rows,grid_eq,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 64 (fun q=> if (clip w).testBit q then full else 0) 32 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<32) (hp : p<64) :
    (rows w).testBit (64*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 64 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 32 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<32) (hp : p<32) :
    (cols w).testBit (64*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 64 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 32 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/64
  let p:=j % 64
  have hp0 : p<64 := Nat.mod_lt _ (by decide)
  have eq : 64*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 64 _ (by intro; exact lt_trans (clipBound _) (by decide)) 32 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<32 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<32) : full.testBit r=true := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    forceN (collapse stride n x) fun a => a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,forceN_eq,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 64 5 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<32 := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<32 at hq
  have atBit (v : Nat) : (rows v).testBit (64*q+r)=v.testBit r ∧ (cols v).testBit (64*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^32 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 64 _ (by intro;exact lt_trans (bound _) (by decide)) 32 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 64 _ (by intro;split <;> decide) 32 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (64*q+r) = true ∧ (except w (difTable ws)).testBit (64*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (64*q+r) <;> cases b : (except w (difTable ws)).testBit (64*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (64*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
end MorningSuffix.Fused
namespace Inherit
open CircuitNormalization SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def Dep (a b z : Nat) : Prop :=
  ∀ r q, full.testBit r = true → full.testBit q = true →
    a.testBit r = a.testBit q → b.testBit r = b.testBit q → z.testBit r = z.testBit q
theorem depUnary (a : Nat) : Dep a a (inverter full a) := by
  intro r q hr hq same _
  simp [inverter,Nat.testBit_and,Nat.testBit_xor,hr,hq,same]
theorem depBinary (a b : Nat) (op : Bool) : Dep a b (gateOut full op a b) := by
  intro r q hr hq ea eb
  cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,hr,hq,ea,eb]
theorem senseLift {ws : List Nat} {z a b w r : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z) (aw : w≠a) (bw : w≠b)
    (sen : Sense full target ws.toFinset w r) : Sense full target (child ws z a b ka kb).toFinset w r := by
  obtain ⟨hr,q,hq,out,quiet⟩ := sen
  refine ⟨hr,q,hq,out,?_⟩
  intro h mem ne
  rcases memChild.mp (List.mem_toFinset.mp mem) with eq | ⟨inside,_,_⟩
  · subst h
    exact dep r q hr hq (quiet _ (List.mem_toFinset.mpr ha) aw.symm) (quiet _ (List.mem_toFinset.mpr hb) bw.symm)
  · exact quiet h (List.mem_toFinset.mpr inside) ne
def labels (ws : List Nat) :=
  let ds := Matrix.difTable ws
  (ws.map (fun w => (w,Matrix.sensitive ds w))).filter (fun p => Matrix.bothSigns p.1 p.2)
theorem labelSpec {ws : List Nat} {p : Nat × Nat} (h : p ∈ labels ws) :
    p.1∈ws ∧ Binate full target ws.toFinset p.1 ∧ p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
  obtain ⟨source,marked⟩ := List.mem_filter.mp h
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp source
  subst p
  exact ⟨mem,Matrix.bothSigns_sound marked,rfl⟩
def apartFrom (a b w : Nat) := w != a && w != b
def score (ws : List Nat) (a b : Nat) : Nat :=
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2
  else if ls.isEmpty then 0 else 1
theorem fits {ws : List Nat} {z a b bin inv : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (child ws z a b ka kb).toFinset.card+score ws a b≤bin+1 := by
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  let W := (child ws z a b ka kb).toFinset
  have base := Fused.possibleCard pos
  change W.card ≤ bin+1 at base
  obtain ⟨n,u,fit,_,run⟩ := pos
  change n ≤ bin at fit
  obtain ⟨m,c,small,apart,positive,total⟩ := run.binRun.markedColor
  change m+W.card≤n+2 at total
  have fact (p : Nat × Nat) (h : p∈ls) : p.1∈W ∧ Binate full target W p.1 ∧
      (∀ r, Sense full target ws.toFinset p.1 r → Sense full target W p.1 r) ∧
      p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
    obtain ⟨label,avoids⟩ := List.mem_filter.mp h
    obtain ⟨used,⟨r,q,sr,sq,eq,diff⟩,value⟩ := labelSpec label
    obtain ⟨wa,wb⟩ : p.1≠a ∧ p.1≠b := by simpa [apartFrom] using avoids
    have lift (r : Nat) := senseLift (ka:=ka) (kb:=kb) (r:=r) ha hb dep wa wb
    exact ⟨List.mem_toFinset.mpr (memChild.mpr (Or.inr ⟨used,Or.inl wa,Or.inl wb⟩)),⟨r,q,lift _ sr,lift _ sq,eq,diff⟩,lift,value⟩
  change W.card+(if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2 else if ls.isEmpty then 0 else 1) ≤ bin+1
  split
  next hit =>
    obtain ⟨p,hp,k⟩ := List.any_eq_true.mp hit
    obtain ⟨q,hq,k⟩ := List.any_eq_true.mp k
    obtain ⟨ord,edge⟩ := Bool.and_eq_true_iff.mp k
    have ne := Nat.ne_of_lt (of_decide_eq_true ord)
    obtain ⟨pm,pmark,pLift,pVal⟩ := fact p hp
    obtain ⟨qm,qmark,qLift,qVal⟩ := fact q hq
    have form : sensorEdge (p.1,Matrix.sensitive (Matrix.difTable ws) p.1) (q.1,Matrix.sensitive (Matrix.difTable ws) q.1) = true := by
      simpa only [←pVal,←qVal,Prod.eta] using edge
    obtain ⟨_,r,s,pr,qr,ps,qs,diff⟩ := Matrix.matrixEdge_sound ne form
    have c1 := small _ pm
    have c2 := small _ qm
    have n1 := positive _ pm pmark
    have n2 := positive _ qm qmark
    have distinct := apart _ pm _ qm ⟨ne,r,s,pLift _ pr,qLift _ qr,pLift _ ps,qLift _ qs,diff⟩
    omega
  next =>
    split
    · omega
    next used =>
      have existsMem : ∃ p, p∈ls := by
        cases h : ls with
        | nil => simp [h] at used
        | cons p ps => exact ⟨p,by simp⟩
      obtain ⟨p,h⟩ := existsMem
      obtain ⟨pm,mark,_⟩ := fact p h
      have hi := small _ pm
      have lo := positive _ pm mark
      omega
end Inherit
namespace MorningSuffix.Fused
open CircuitNormalization SixInputPrefix
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  let score := Inherit.score ws a.1 b.1
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2 + score) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (dep : Inherit.Dep a b z) (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := Inherit.fits ha hb dep pos
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
end SixInputCompact
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def binary (a b : Nat) : Finset Nat :=
  ({gateOut full false a b,gateOut full true a b} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def unary (a : Nat) : Finset Nat :=
  ({inverter full a} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def ordered (ls a b z : Nat) : Prop := ls=0 ∨ ls=a ∨ ls=b ∨ ls<z
inductive Trace : Nat → Nat → Nat → Finset Nat → Prop
  | done (ls) : Trace ls 0 0 {target}
  | unary {ls b u tail} (a : Nat) (ka : Bool)
      (order : ordered ls a a (inverter full a))
      (na : a ∉ tail) (fresh : inverter full a ∉ insert a tail)
      (useful : Nonconstant full (inverter full a))
      (next : Trace (inverter full a) b u (insert (inverter full a) (CircuitNormalization.optional tail ka a))) :
      Trace ls b (u+1) (insert a tail)
  | binary {ls n u tail} (a b : Nat) (op ka kb : Bool)
      (order : ordered ls a b (gateOut full op a b))
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gateOut full op a b ∉ insert a (insert b tail))
      (useful : Nonconstant full (gateOut full op a b))
      (next : Trace (gateOut full op a b) n u (insert (gateOut full op a b) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Trace ls (n+1) u (insert a (insert b tail))
theorem forget {ls n u S} (tr : Trace ls n u S) : TwoRun full target n u S := by
  induction tr with
  | done => exact .done
  | unary a k _ na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb _ ne na nb fresh useful _ ih => exact .binary a b op ka kb ne na nb fresh useful ih
theorem plain {n u S} (tr : TwoRun full target n u S) : Run full target (n+u) S := by
  induction tr with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih => simpa [Nat.succ_add] using Run.binary a b op ka kb ne na nb fresh useful ih
theorem toBuild {n u S} (tr : TwoRun full target n u S) : Por.build binary unary target (n+u) S := by
  induction tr with
  | done => simp [Por.build]
  | unary a k na fresh useful _ ih =>
    apply Or.inr
    apply Or.inr
    refine ⟨a,by simp,inverter full a,by simpa [unary,Nonconstant] using useful,Por.build_subset ih ?_⟩
    apply Finset.insert_subset_insert
    cases k <;> simp [CircuitNormalization.optional]
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    rw [Nat.succ_add]
    apply Or.inr
    apply Or.inl
    refine ⟨a,by simp,b,by simp,ne,gateOut full op a b,?_,Por.build_subset ih ?_⟩
    · cases op <;> simp_all [binary,Nonconstant]
    · apply Finset.insert_subset_insert
      cases ka <;> cases kb <;> simp [CircuitNormalization.optional]
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
theorem choose {ls zs S} (tr : Por.livePor binary unary target ls zs S) :
    ∃ n u, n+u=zs.length ∧ Trace ls n u S := by
  induction zs generalizing ls S with
  | nil =>
    change S={target} at tr
    exact ⟨0,0,rfl,tr ▸ Trace.done ls⟩
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,ord,fresh,old,new⟩,tail⟩ := tr
    obtain ⟨n,u,len,path⟩ := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      have cases : ∃ op, z = gateOut full op a b := by
        rcases Finset.mem_insert.mp written with eq|eq
        · exact ⟨false,eq⟩
        · exact ⟨true,Finset.mem_singleton.mp eq⟩
      obtain ⟨code,rfl⟩ := cases
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      have good : ordered ls a b (gateOut full code a b) := by simpa [ordered,or_assoc] using ord
      refine ⟨n+1,u,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .binary a b code ka kb good ne (by simp [t]) (by simp [t]) (before ▸ fresh) useful (after ▸ path)
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      obtain rfl := Finset.mem_singleton.mp written
      let t := rest.erase a
      let ka := decide (a∈rest)
      have before : S=insert a t := by
        rw [old]
        ext x
        by_cases x=a <;> simp_all [t]
      have after : rest=CircuitNormalization.optional t ka a := by
        ext x
        by_cases x=a <;> by_cases a∈rest <;> simp_all [t,ka,CircuitNormalization.optional]
      have good : ordered ls a a (inverter full a) := by simpa [ordered,or_assoc] using ord
      refine ⟨n,u+1,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .unary a ka good (by simp [t]) (before ▸ fresh) useful (after ▸ path)
theorem schedule {b u : Nat} (tr : TwoRun full target b u roots.toFinset) :
    ∃ n v, n+v≤b+u ∧ Trace 0 n v roots.toFinset := by
  obtain ⟨zs,le,S,sub,h⟩ := Por.exists_min_por (toBuild tr)
  obtain ⟨n,v,len,tr⟩ := choose h
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (plain (forget tr)) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,left⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,left⟩)
  exact ⟨n,v,by omega,eq ▸ tr⟩
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
structure Node where
  core : State
  last : Nat
  deriving BEq, DecidableEq
def Fits (p : Node) : Prop :=
  ∃ b u, b≤p.core.bin ∧ u≤p.core.inv ∧ Trace p.last b u p.core.words.toFinset
theorem possible {p : Node} (fit : Fits p) : Possible full target p.core := by
  obtain ⟨b,u,hb,hu,r⟩ := fit
  exact ⟨b,u,hb,hu,forget r⟩
def keep (ls a b z : Nat) := ls==0 || ls==a || ls==b || decide (ls<z)
theorem keepEq {ls a b z} (h : ordered ls a b z) : keep ls a b z=true := by
  simpa [keep,ordered,or_assoc] using h
def children (p : Node) : List Node :=
  let s := p.core
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=Fused.bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if keep p.last a.1 a.1 z && allowed full s.words z then
        (Fused.flags s.words s.bin u ds a a z Fused.oneFlags).map (fun c => ⟨c,z⟩) else []) ++
  (if s.bin=0 then [] else
    let ds:=Fused.bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if keep p.last a.1 b.1 z && allowed full s.words z then
          (Fused.flags s.words (s.bin-1) s.inv ds a b z Fused.bothFlags).map (fun c => ⟨c,z⟩) else []) else [])
theorem inUnary {p a k} (live : p.core.inv≠0) (ha : a∈p.core.words)
    (ok : allowed full p.core.words (inverter full a)=true) (ord : ordered p.last a a (inverter full a))
    (pos : Possible full target ⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩) :
    (⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩ : Node)∈children p := by
  apply List.mem_append_left
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask ((p.core.inv-1)==0) a), Fused.bank_mem _ ha, ?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  have hk : k ∈ keepFlags := by cases k <;> decide
  exact ⟨_, Fused.emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (Fused.fresh_allowed ok) (Inherit.depUnary a) pos,rfl⟩
theorem inBinaryLt {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (lt : b<a) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  apply List.mem_append_right
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (p.core.inv==0) a),Fused.bank_mem _ ha,List.mem_flatMap.mpr
    ⟨(b,Fused.mask (p.core.inv==0) b),Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  refine ⟨op,flags op,?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  exact ⟨_,Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (Inherit.depBinary a b op) pos,rfl⟩
theorem opSwap (op : Bool) (a b : Nat) : gateOut full op b a=gateOut full op a b := by
  cases op <;> simp [gateOut,Nat.and_comm,Nat.or_comm]
theorem kidsSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) : child l w b a kb ka=child l w a b ka kb := by
  simp only [child,Bool.and_comm]
theorem inBinary {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (ne : a≠b) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have order : ordered p.last b a (gateOut full op b a) := by simpa only [opSwap op a b,ordered,or_left_comm,or_comm,or_assoc] using ord
    have member := inBinaryLt (op:=op) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [opSwap op a b] using ok) order
      (by simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using pos)
    simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using member
  · exact inBinaryLt live ha hb lt ok ord pos
theorem unaryWords {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
theorem binaryWords {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset = insert w (CircuitNormalization.optional (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;> simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
theorem allowedIf {ws : List Nat} {z} (nc : Nonconstant full z) (fresh : z∉ws.toFinset) :
    allowed full ws z=true := by
  have outside : z∉ws := by simpa using fresh
  simp [allowed,outside,nc.1,nc.2]
theorem step {p : Node} {ls b u S} (tr : Trace ls b u S) (repr : p.core.words.toFinset=S)
    (prior : ls=p.last) (bh : b≤p.core.bin) (uh : u≤p.core.inv) :
    doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈p.core.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | unary a k ord na fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩
    have has : Fits q := ⟨_,_,bh,by change _ ≤ p.core.inv-1; omega,(unaryWords repr na).symm ▸ run⟩
    exact ⟨q,inUnary (by omega) ha (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
  | binary a b op ka kb ord ne na nb fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩
    have has : Fits q := ⟨_,_,by change _ ≤ p.core.bin-1; omega,uh,(binaryWords repr ne na nb).symm ▸ run⟩
    exact ⟨q,inBinary (by omega) ha hb ne (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
theorem complete {p : Node} (h : Fits p) : doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  obtain ⟨_,_,bh,uh,tr⟩ := h
  exact step tr rfl rfl bh uh
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace GReport
open SixInputPrefix SixInputCompact MorningSuffix
def sensors (l : List Nat) : List (Nat × Nat) :=
  let ds := Matrix.difTable l
  (l.map fun w => (w,Matrix.sensitive ds w)).filter fun a => Matrix.bothSigns a.1 a.2
def autoCut (s : State) : Bool :=
  decide s.words.Nodup && (let ms := sensors s.words
    if s.bin < s.words.length then !ms.isEmpty
    else if s.bin = s.words.length then
      ms.any fun a => ms.any fun b => decide (a.1 < b.1) && sensorEdge a b
    else false)
theorem memSensors {x : Nat × Nat} {l : List Nat} (h : x ∈ sensors l) :
    x.1 ∈ l ∧ x.2 = Matrix.sensitive (Matrix.difTable l) x.1 ∧ Matrix.bothSigns x.1 x.2 = true := by
  obtain ⟨mapped, marked⟩ := List.mem_filter.mp h
  obtain ⟨w, hw, e⟩ := List.mem_map.mp mapped
  subst x
  exact ⟨hw,rfl,marked⟩
theorem autoSound {s : State} (h : autoCut s = true) : ¬Possible full target s := by
  obtain ⟨nd,pass⟩ := Bool.and_eq_true_iff.mp h
  have nd := of_decide_eq_true nd
  dsimp only at pass
  split at pass
  next hb =>
    obtain ⟨a,ha⟩ : ∃ a, a ∈ sensors s.words := by
      cases eq : sensors s.words with
      | nil => simp [eq] at pass
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨hw,he,mark⟩ := memSensors ha
    rw [he] at mark
    have size : s.bin+1 < s.words.length+1 := by omega
    apply Matrix.binateClique_sound (vs := [a.1])
    simp [Matrix.binateClique,nd,hw,size,mark]
  next =>
    split at pass
    next hb =>
      obtain ⟨a,ha,hb1⟩ := List.any_eq_true.mp pass
      obtain ⟨b,hb2,ab⟩ := List.any_eq_true.mp hb1
      obtain ⟨alt,e⟩ := Bool.and_eq_true_iff.mp ab
      have lt := of_decide_eq_true alt
      obtain ⟨ha',ae,ma⟩ := memSensors ha
      obtain ⟨hb',be,mb⟩ := memSensors hb2
      have edge : sensorEdge (a.1,Matrix.sensitive (Matrix.difTable s.words) a.1) (b.1,Matrix.sensitive (Matrix.difTable s.words) b.1) = true := by
        rw [←ae,←be]
        exact e
      rw [ae] at ma
      rw [be] at mb
      have size : s.bin+1 < s.words.length+2 := by omega
      have ne : a.1 ≠ b.1 := by omega
      apply Matrix.binateClique_sound (vs := [a.1,b.1])
      simp [Matrix.binateClique,nd,ha',hb',size,ma,mb,ne,show a.1 ≤ b.1 by omega,edge]
    next => contradiction
end GReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace OReport
open SixInputPrefix SixInputCompact MorningSuffix Scheduled
theorem relax {ls n u S} (tr : Trace ls n u S) : Trace 0 n u S := by
  cases tr with
  | done => exact .done 0
  | unary a k _ na fresh nc child => exact .unary a k (Or.inl rfl) na fresh nc child
  | binary a b op ka kb _ ne na nb fresh nc child => exact .binary a b op ka kb (Or.inl rfl) ne na nb fresh nc child
def matchNode (out : Option Node) (t : Node) : Bool :=
  match out with
  | none => false
  | some p => if p.last=0 then decide (p.core=t.core) else decide (p=t)
theorem linkSound {next : Nat → Option Node} {i t} (later : ∀ j q, next j=some q → ¬Fits q)
    (link : matchNode (next i) t=true) : ¬Fits t := by
  intro h
  cases out : next i with
  | none => simp [out,matchNode] at link
  | some p =>
    apply later i p out
    by_cases zero : p.last=0
    · have core : p.core=t.core := by simpa [out,matchNode,zero] using link
      obtain ⟨b,u,bh,uh,tr⟩ := h
      exact ⟨b,u,core ▸ bh,core ▸ uh,by rw [zero,core]; exact relax tr⟩
    · have eq : p=t := by simpa [out,matchNode,zero] using link
      exact eq ▸ h
def edges (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) : List Node → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t.core (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        matchNode (next ((data >>> 2) % (2^nw))) t && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t.core && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨linkSound later link, ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def forceWords (ws : List Nat) (f : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => Matrix.forceN w (fun v => next (fun rest => k (v :: rest)))) ws) f
theorem forceWords_eq (ws : List Nat) (f : List Nat → Bool) : forceWords ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change Matrix.forceN w (fun v => forceWords ws (fun r => f (v :: r))) = _
    rw [Matrix.forceN_eq, ih]
def rowOK (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) (s : Node) (data : Nat) :=
  Matrix.forceN s.core.bin fun b => Matrix.forceN s.core.inv fun u => Matrix.forceN s.last fun last => forceWords s.core.words fun ws =>
    let v : Node := ⟨⟨ws,b,u⟩,last⟩
    !doneAt target v.core && edges book next nw hw (Scheduled.children v) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  simp only [rowOK,Matrix.forceN_eq,forceWords_eq] at ok
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases Scheduled.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total z : Nat) : Node :=
  let j:=z%16
  let code:=z>>>4
  let u := code % 8
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  let sorted:=ws.foldr insertWord []
  ⟨⟨sorted,total-u,u⟩,if j=0 then 0 else sorted.getD (j-1) 0⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option Node :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option Node) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option Node) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : Node), (none : Option Node)=some t → ¬Fits t := by
  intro i t h
  contradiction
end OReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix SixInputCompact MorningSuffix Scheduled OReport
namespace TailArchive
def tails : Array (List Nat) := #[[], [0xaaaaaaaa], [0xcccccccc], [0xaaaaaaaa,0xcccccccc], [0xf0f0f0f0], [0xaaaaaaaa,0xf0f0f0f0], [0xcccccccc,0xf0f0f0f0], [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0], [0xff00ff00], [0xaaaaaaaa,0xff00ff00], [0xcccccccc,0xff00ff00], [0xaaaaaaaa,0xcccccccc,0xff00ff00], [0xf0f0f0f0,0xff00ff00], [0xaaaaaaaa,0xf0f0f0f0,0xff00ff00], [0xcccccccc,0xf0f0f0f0,0xff00ff00], [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00], [0xffff0000], [0xaaaaaaaa,0xffff0000], [0xcccccccc,0xffff0000], [0xaaaaaaaa,0xcccccccc,0xffff0000], [0xf0f0f0f0,0xffff0000], [0xaaaaaaaa,0xf0f0f0f0,0xffff0000], [0xcccccccc,0xf0f0f0f0,0xffff0000], [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xffff0000], [0xff00ff00,0xffff0000], [0xaaaaaaaa,0xff00ff00,0xffff0000], [0xcccccccc,0xff00ff00,0xffff0000], [0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffff0000], [0xf0f0f0f0,0xff00ff00,0xffff0000], [0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000], [0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000], [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]]
def words (suffix : List Nat) : Nat → Nat → List Nat
  | 0,_ => suffix
  | n+1,v => if v=0 then suffix else v%4294967296 :: words suffix n (v>>>32)
def packed (total count : Nat) (pages : Array Nat) (i : Nat) : Option Node :=
  if i<count then
    let page:=pages[i/2]?.getD 0
    let width:=page % 512
    let v:=(page >>> (9+width*(i%2)))%(2^width)
    let j:=v%16
    let u:=(v>>>4)%8
    let ws:=words (tails[(v>>>7)%32]?.getD []) 12 (v>>>12)
    some ⟨⟨ws,total-u,u⟩,if j=0 then 0 else ws.getD (j-1) 0⟩
  else none
theorem after {total count pages} (safe : Safe (packed total count pages) 0 count) :
    ∀ i t, packed total count pages i=some t → ¬Fits t := by
  intro i t h
  by_cases inside : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [packed,inside] at h
end TailArchive
def g10u2p0 := TailArchive.packed 12 1 #[0x1f400c]
def g10u2p1 := TailArchive.packed 11 22 #[0x1dddddddd9999999955555555c4600000000000000001e1e1e1ff226c,0x1f5f5f5f5e1e1e1e1999999995555555584800000000000000000000000111111111f428c,0x1f9f9f9f9e1e1e1e1999999995555555584800000000000000000000000141414141f428c,0x1ff55ff55fe01fe01e1e1e1e1999999995555555504a0000000000000000000000018181818155555555e44ac,0x1ff99ff99fe01fe01e1e1e1e1999999995555555504a0000000000000000000000000000000154015401f42ac,0x1ffe1ffe1fe01fe01e1e1e1e1999999995555555504a0000000000000000000000019801980155555555e44ac,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404c000000000000000000000001e001e0019999999955555555c46cc,0x1ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404c000000000000000000000000000000000000000155540001f42cc,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404c000000000000000000000000000000019998000155555555e44cc,0x1fffffe01fffe0001e1e1e1e1999999995555555404a0000000000000001e1e000019999999955555555c46ac,0x1fe000001e1e1e1e19999999955555555849fffffe01fffe0001fe01fe01e1e1e1e1999999995555555404ccc]
def g10u2p2 := TailArchive.packed 10 399 #[0x14141415f235f5f5f5f555555541e1e1e1fe266c,0x19f9f9f9f99999999555555541e1e1e1fc2800000000000000001e1e1e1e14141415f228c,0x1e1e1e1e18181819f22000000018181819f2248,0x1111111101e1e1e1ff25dddddddd99999999555555541e1e1e1fc288c,0x1414141401e1e1e1ff25f5f5f5f5e1e1e1e199999999555555541e1e1e1f82aac,0x181818181555555541e1e1e1fe27f9f9f9f9e1e1e1e199999999555555541e1e1e1f82aac,0x1e1e1e1e1e001e01f23fe1ffe1ffe01fe01e1e1e1e199999999555555541e1e1e1f02ccc,0x1540154001e1e1e1ff25ff55ff55fe01fe01e1e1e1e199999999555555541e1e1e1f02ccc,0x198019801555555541e1e1e1fe27ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1f02ccc,0x1e001e00199999999555555541e1e1e1fc29ffe1ffe1fe01fe01e1e1e1e199999999555555541e1e1e1f02ccc,0x1e1e0001f23fffe1e1ffffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02e00000000000000000000000000000000000000001e1e1e1e1e1e0001f22ec,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02e0000000000000000000000000000000000000001555400001e1e1e1ff24ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02e0000000000000000000000000000000199980001555555541e1e1e1fe26ec,0x1fffffe01fffe0001e1e1e1e199999999555555541e1e1e1e02c0000000000000001e1e0000199999999555555541e1e1e1fc28cc,0x1fe000001e1e1e1e199999999555555541e1e1e1f82bfffffe01fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1f9f9f9f9e1e1e1e1dddddddd55555555849f5f5f5f5e1e1e1e1dddddddd999999995555555584aac,0x1fdfdfdfde1e1e1e19999999955555555849f9f9f9f9e1e1e1e1dddddddd999999995555555584aac,0x1c1c1c1c19999999955555555c47fdfdfdfde1e1e1e1dddddddd999999995555555584aac,0x1ff55ff55fe01fe01e1e1e1e1dddddddd999999995555555504c0000000000000001ddddddddc1c1c1c19999999955555555c46cc,0x1dc01dc019999999955555555c47ffddffddfe01fe01e1e1e1e1999999995555555504aac,0x1ffff5555fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404e00000001ffe1ffe1fe01fe01e1e1e1e1dddddddd999999995555555504cec,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404e00000001ffff9999fffe0001fe01fe01e1e1e1e1dddddddd5555555404cec,0x1ffffddddfffe0001fe01fe01e1e1e1e1dddddddd999999995555555404e00000001ffffddddfffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1dddddddddddc00019999999955555555c4600000001dddc00019999999955555555c468c,0x1e1e00001dddddddd9999999955555555c49ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404eec,0x1fffffe01fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404e00000001fffffe01fffe0001e1e1e1e1dddddddd999999995555555404cec,0x1dddddddd9999999911111111c47dddddddd5555555511111111c466c,0x1f1f1f1f1e1e1e1e19999999955555555849dddddddd999999995555555511111111c488c,0x1f9f9f9f9e1e1e1e199999999555555551111111184a0000000000000000000000000000000101010101f42ac,0x1ff11ff11fe01fe01e1e1e1e199999999555555551111111104c00000001ff11ff11fe01fe01e1e1e1e1999999995555555504acc,0x11111111110011001f420000000110011001f424c,0x15401540111111111f45ff55ff55fe01fe01e1e1e1e199999999555555551111111104ccc,0x1980198015555555511111111e47ff99ff99fe01fe01e1e1e1e199999999555555551111111104ccc,0x1ffff1111fffe0001fe01fe01e1e1e1e1999999995555555404dffe1ffe1fe01fe01e1e1e1e199999999555555551111111104ccc,0x111100001f43ffff1111fffe0001fe01fe01e1e1e1e199999999555555551111111004eec,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999991111111004c000000000000000000000000000000011111111111100001f42cc,0x15554000111111111f45ffff5555fffe0001fe01fe01e1e1e1e199999999555555551111111004eec,0x1999800015555555511111111e47ffff9999fffe0001fe01fe01e1e1e1e199999999555555551111111004eec,0x1fffffe01fffe0001e1e1e1e199999999555555551111111004dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555551111111004eec,0x1fe000001e1e1e1e199999999555555551111111184bfffffe01fffe0001fe01fe01e1e1e1e199999999555555551111111004eec,0x1fdfdfdfdf5f5f5f5e1e1e1e1999999995555555584bf9f9f9f9f5f5f5f5e1e1e1e1999999995555555584aac,0x1ff55ff55fe01fe01f5f5f5f5e1e1e1e1999999995555555504c000000000000000000000000000000019191919155555555e44cc,0x1ffe1ffe1fe01fe01f5f5f5f5e1e1e1e1999999995555555504dff99ff99fe01fe01f5f5f5f5e1e1e1e1999999995555555504ccc,0x1fff5fff5fe01fe01f5f5f5f5e1e1e1e1999999995555555504c00000001fff5fff5fe01fe01e1e1e1e1999999995555555504acc,0x1f5f5f5f5f401f401e1e1e1e1999999995555555584800000001f401f401e1e1e1e19999999955555555848ac,0x1ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404e00000001ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804cec,0x1ffffe1e1fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404fffff9999fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404eec,0x1f5f40001e1e1e1e19999999955555555849fffff5f5fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001f5f5f5f5e1e1e1e1999999995555555404c00000001f5f5f5f5f5f40001e1e1e1e19999999955555555848cc,0x1fe000001f5f5f5f5e1e1e1e1999999995555555584bfffffe01fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404eec,0x141414140bebebebff2200000000bebebebff224c,0x1d9d9d9d95555555541414141c4600000001d9d9d9d955555555c446c,0x1d9d9d9d9999999995555555541414141c4800000001d9d9d9d99999999955555555c468c,0x1f5f5f5f5999999995555555541414141849dddddddd999999995555555541414141c488c,0x1f9f9f9f9999999995555555541414141849f5f5f5f5e1e1e1e199999999414141418488c,0x1ff41ff41e1e1e1e19999999955555555049f9f9f9f9e1e1e1e199999999555555554141414184aac,0x1ff41ff41fe01fe01e1e1e1e1999999995555555504bff41ff41e1e1e1e199999999555555554141414104aac,0x140014001f43ff41ff41fe01fe01e1e1e1e199999999555555554141414104ccc,0x15401540141414141f45ff55ff55fe01fe01e1e1e1e199999999555555554141414104ccc,0x1980198015555555541414141e47ff99ff99fe01fe01e1e1e1e199999999555555554141414104ccc,0x1ffff4141fe01fe01e1e1e1e1999999995555555404bffe1ffe1fe01fe01e1e1e1e199999999555555554141414104ccc,0x1ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404dffff4141fe01fe01e1e1e1e199999999555555554141414004ccc,0x141400001f43ffff4141fffe0001fe01fe01e1e1e1e199999999555555554141414004eec,0x15554000141414141f45ffff5555fffe0001fe01fe01e1e1e1e199999999555555554141414004eec,0x1999800015555555541414141e47ffff9999fffe0001fe01fe01e1e1e1e199999999555555554141414004eec,0x1fffffe01fffe0001e1e1e1e199999999555555554141414004dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555554141414004eec,0x1fe000001e1e1e1e199999999555555554141414184bfffffe01fffe0001fe01fe01e1e1e1e199999999555555554141414004eec,0x151515151f43fdfdfdfdf9f9f9f9e1e1e1e1999999995555555584aac,0x1ff55ff55fe01fe01f9f9f9f9e1e1e1e1999999995555555504c00000001f9f9f9f9e1e1e1e1999999995555555551515151842cc,0x1ffe1ffe1fe01fe01f9f9f9f9e1e1e1e1999999995555555504dff99ff99fe01fe01f9f9f9f9e1e1e1e1999999995555555504ccc,0x1fff9fff9fe01fe01f9f9f9f9e1e1e1e1999999995555555504c00000001fff9fff9fe01fe01e1e1e1e1999999995555555504acc,0x1f9f9f9f9f801f801e1e1e1e1999999995555555584800000001f801f801e1e1e1e19999999955555555848ac,0x1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404dffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404eec,0x1ffffe1e1fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404fffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404eec,0x1fffff9f9fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001fffff9f9fffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1f9f9f9f9f9f80001e1e1e1e1999999995555555584800000001f9f80001e1e1e1e19999999955555555848ac,0x1fffffe01fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001fffffe01fffe0001f9f9f9f9e1e1e1e1999999995555555404cec,0x7e7e7e7ff23fe000001f9f9f9f9e1e1e1e1999999995555555584aac,0x1d5d5d5d59999999955555555c4781818181555555547e7e7e7fe226c,0x1f9f9f9f9999999998181818155555555849dddddddd999999998181818155555555c488c,0x1f9f9f9f9e1e1e1e199999999818181815555555584a00000001f9f9f9f9e1e1e1e18181818155555555848ac,0x1ff81ff81fe01fe01e1e1e1e1999999995555555504bff55ff55fe01fe01e1e1e1e199999999818181815555555504ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999818181815555555404e00000000000000000000000000000000000000018001800155555555e44ec,0x1ffff8181fffe0001fe01fe01e1e1e1e199999999818181815555555404e00000001ffff8181fffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999818181815555555404e00000000000000000000000000000000000000018180000155555555e44ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999818181815555555404e00000000000000000000000000000001999800018181818155555555e46ec,0x1fffffe01fffe0001fe01fe01e1e1e1e199999999818181815555555404e00000001fffffe01fffe0001e1e1e1e199999999818181815555555404cec,0x19911991155555555e45ffe1ffe1ff55ff55e1e1e1e1999999995555555504aac,0x1ffff5555fffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404e00000000000000000000000000000001e141e1419999999955555555c46ec,0x1ffffe1e1fffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404fffff9999fffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff55fffe0001fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001ff55ff55e1e1e1e1999999995555555404ccc,0x1ff55ff55ff540001fe01fe01e1e1e1e1999999995555555504a00000001ff540001fe01fe01e1e1e1e1999999995555555504acc,0x1f5e1f5e1e1e1e1e1999999995555555584800000001dd99dd999999999955555555c468c,0x1f9f9f9f9e1e1e1e199999999555555555401540184bf5f5f5f5e1e1e1e199999999555555555401540184aac,0x1ff55ff55fe01fe01e1e1e1e1999999995401540104bff55ff55e1e1e1e199999999555555555401540104aac,0x1ffff5401fffe0001fe01fe01e1e1e1e1999999995555555404dff55ff55fe01fe01e1e1e1e199999999555555555401540104ccc,0x154000001f43ffff5401fffe0001fe01fe01e1e1e1e199999999555555555401540004eec,0x15554000154015401f45ffff5555fffe0001fe01fe01e1e1e1e199999999555555555401540004eec,0x1999800015555555554015401e47ffff9999fffe0001fe01fe01e1e1e1e199999999555555555401540004eec,0x1fffffe01fffe0001e1e1e1e199999999555555555401540004dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555555401540004eec,0x1ffe1ffe1ff99ff99fe01fe01e1e1e1e1999999995555555504dfffffe01fffe0001fe01fe01e1e1e1e199999999555555555401540004eec,0x1ff99ff99fe01fe01e1e1e1e1999999995555555555115511042000000000000000000000000000000000000000155115511f42cc,0x1e181e1819999999955555555c47fff9fff9ff99ff99fe01fe01e1e1e1e1999999995555555504ccc,0x1ffff9999fffe0001ff99ff99fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001ff99ff99fe01fe01e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001ff99ff99e1e1e1e1999999995555555404dffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e1999999995555555404eec,0x1ff980001fe01fe01e1e1e1e1999999995555555504bffffff99fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1dd55dd559999999955555555c47ff99ff99ff980001fe01fe01e1e1e1e1999999995555555504acc,0x1dddddddd9801980155555555c47dd55dd55999999999801980155555555c488c,0x1f9e1f9e1e1e1e1e19999999955555555849f5f5f5f5e1e1e1e199999999980198015555555584aac,0x1f9f9f9f9e1e1e1e199999999980198015555555584a00000001f9f9f9f9e1e1e1e19801980155555555848ac,0x1ff99ff99e1e1e1e199999999980198015555555504bff55ff55e1e1e1e199999999980198015555555504aac,0x1ffe1ffe1e1e1e1e199999999980198015555555504bff99ff99fe01fe01e1e1e1e1980198015555555504aac,0x1ffff9801fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e199999999980198015555555404eec,0x19800000155555555e45ffff9801fffe0001fe01fe01e1e1e1e199999999980198015555555404eec,0x1999800019801980155555555e47ffff9999fffe0001fe01fe01e1e1e1e199999999980198015555555404eec,0x1fffffe01fffe0001e1e1e1e199999999980198015555555404dffffe1e1fffe0001fe01fe01e1e1e1e199999999980198015555555404eec,0x1ffe1ffe1fe01fe01e1e1e1e1999999995555555555415541042000000000000000000000000000000000000000155415541f42cc,0x19981998155555555e45fff9fff9ffe1ffe1fe01fe01e1e1e1e1999999995555555504ccc,0x1ffff9999fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001ffe1ffe1e1e1e1e1999999995555555404dffffe1e1fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995555555404eec,0x1ffe00001fe01fe01e1e1e1e1999999995555555504bffffffe1fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1f999f999e1e1e1e19999999955555555849f555f555e1e1e1e199999999555555558488c,0x1ffff5555fffe0001fe01fe01e1e1e1e1e001e001999999995555555404e0000000000000001f9f9f9f9e1e1e1e1e001e001999999995555555584aec,0x1ffffe001fffe0001fe01fe01e1e1e1e1999999995555555404dffff9999fffe0001fe01fe01e1e1e1e1e001e001999999995555555404eec,0x1e00000019999999955555555c47ffffe001fffe0001fe01fe01e1e1e1e1e001e001999999995555555404eec,0x1fffffe01fffe0001e1e1e1e1e001e001999999995555555404dffffe1e1fffe0001fe01fe01e1e1e1e1e001e001999999995555555404eec,0x1ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404dffff9999ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1fffffe01ffff5555fffe0001e1e1e1e1999999995555555404dffffe1e1ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffffddddffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999999911115555555404400000000000000000000000000000000000000019999111155555555e44ec,0x1e1e141419999999955555555c47fffff5f5ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001fe01fe01e1e1e1e1e1e141419999999955555554046ec,0x1ffff5555fffe0001fe01fe01fe015401e1e1e1e19999999955555554048000000000000000000000001fe015401e1e1e1e19999999955555555848ec,0x155540000aaabfffff2200000000aaabfffff224c,0x1dddd99995555555555540001c4600000001dddd999955555555c446c,0x1dddd9999999999995555555555540001c4800000001dddd99999999999955555555c468c,0x1dddddddd999999995555555555540001c4800000000000000015554000111100001f428c,0x1f5f5e1e1e1e1e1e199999999555555555554000184a00000001f5f5e1e1e1e1e1e19999999955555555848ac,0x1f5f5f5f5e1e1e1e199999999555555555554000184a0000000000000000000000015554000141400001f42ac,0x1818181815555555555540001e47f9f9f9f9e1e1e1e199999999555555555554000184aac,0x1ff55fe01e1e1e1e199999999555555555554000104a00000001ff55fe01e1e1e1e19999999955555555048ac,0x1ff55fe01fe01fe01e1e1e1e199999999555555555554000104c00000001ff55fe01fe01fe01e1e1e1e1999999995555555504acc,0x1ff55ff55fe01fe01e1e1e1e199999999555555555554000104c000000000000000000000000000000015554000154000001f42cc,0x1980198015555555555540001e47ff99ff99fe01fe01e1e1e1e199999999555555555554000104ccc,0x1e001e001999999995555555555540001c49ffe1ffe1fe01fe01e1e1e1e199999999555555555554000104ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999995554000004dffff5555fe01fe01e1e1e1e199999999555555555554000004ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555555554000004fffff5555fffe0001fe01fe01e1e1e1e199999999555555555554000004eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555555554000004e00000000000000000000000000000001999800015555555555540001e46ec,0x1fffffe01fffe0001e1e1e1e199999999555555555554000004c0000000000000001e1e00001999999995555555555540001c48cc,0x1fe000001e1e1e1e199999999555555555554000184bfffffe01fffe0001fe01fe01e1e1e1e199999999555555555554000004eec,0x1fffffe01ffff9999fffe0001e1e1e1e1999999995555555404dffffe1e1ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffffddddffff9999fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555555555111004200000000000000000000000000000000000000000000000155551111f42ec,0x1e1e181819999999955555555c47fffff9f9ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff99ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404fffff9999fffe0001fe01fe01e1e1e1e1e1e181819999999955555554046ec,0x1ffff9999fffe0001fe01fe01fe019801e1e1e1e19999999955555554048000000000000000000000001fe019801e1e1e1e19999999955555555848ec,0x199980001555555546667ffffe2200000000000000006667fffff226c,0x1dddd5555999999999998000155555555c4800000001dddd55559999999955555555c468c,0x1dddddddd999999999998000155555555c4800000001999800015555555511100001e428c,0x1f9f9e1e1e1e1e1e19999999955555555849f5f5f5f5e1e1e1e199999999999800015555555584aac,0x1999800018180000155555555e45f9f9e1e1e1e1e1e199999999999800015555555584aac,0x1ff55ff55fe01fe01e1e1e1e199999999999800015555555504c00000001f9f9f9f9e1e1e1e199999999999800015555555584acc,0x1ff99fe01e1e1e1e199999999999800015555555504a00000001ff99fe01e1e1e1e19999999955555555048ac,0x1ff99fe01fe01fe01e1e1e1e199999999999800015555555504c00000001ff99fe01fe01fe01e1e1e1e1999999995555555504acc,0x1ff99ff99fe01fe01e1e1e1e199999999999800015555555504c000000000000000000000001999800019800000155555555e44cc,0x1e001e001999999999998000155555555c49ffe1ffe1fe01fe01e1e1e1e199999999999800015555555504ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999999800015555555404e00000001ffff5555fe01fe01e1e1e1e199999999999800015555555404cec,0x1ffff9999fffe0001fe01fe01e1e1e1e1999800015555555404dffff9999fe01fe01e1e1e1e199999999999800015555555404ccc,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999999800015555555404fffff9999fffe0001fe01fe01e1e1e1e199999999999800015555555404eec,0x1fffffe01fffe0001e1e1e1e199999999999800015555555404c0000000000000001e1e00001999999999998000155555555c48cc,0x1fe000001e1e1e1e199999999999800015555555584bfffffe01fffe0001fe01fe01e1e1e1e199999999999800015555555404eec,0x1fffffe01ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404e00000001fffffe01ffffe1e1fffe0001e1e1e1e1999999995555555404cec,0x155554141f43fffff5f5ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1fffff9f9ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404fffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555555554140042ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999999981815555555404400000000000000000000000000000000000000019999818155555555e44ec,0x1fe01e001e1e1e1e19999999955555555849ffffffe1ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1e1ffffff23ffffe1e1fffe0001fe01fe01fe01e001e1e1e1e19999999955555554048ec,0x1f5f55555e1e1e1e199999999847e1e0000199999999555555541e1fffffc228c,0x1f5f55555e1e1e1e1e1e0000199999999849f5f55555e1e1e1e199999999555555558488c,0x1f9f99999e1e1e1e1999999995555555584800000001f9f99999e1e1e1e1555555558468c,0x1f9f99999e1e1e1e1e1e00001999999995555555584a00000001f9f99999e1e1e1e1e1e0000155555555848ac,0x1ff55ff55fe01fe01e1e1e1e1e1e00001999999995555555504c00000001f9f9f9f9e1e1e1e1e1e00001999999995555555584acc,0x1ffe1fe01e1e1e1e19999999955555555049ff99ff99fe01fe01e1e1e1e1e1e00001999999995555555504ccc,0x1ffe1fe01fe01fe01e1e1e1e1999999995555555504bffe1fe01e1e1e1e1e1e00001999999995555555504aac,0x1ffff9999fffe0001fe01fe01e1e1e1e1e1e00001999999995555555404fffff5555fffe0001fe01fe01e1e1e1e1e1e00001999999995555555404eec,0x1ffffe1e1fffe0001fe01fe01e1e00001999999995555555404dffffe1e1fe01fe01e1e1e1e1e1e00001999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1e1e00001999999995555555404dffffe1e1fffe0001fe01fe01e1e1e1e1e1e00001999999995555555404eec,0x1ffffff55fffffe01fffe0001e1e1e1e1999999995555555404dfffffe01fffe0001fe01fe01e1e1e1e1e1e00001999999995555555404eec,0x1ffffff99fffffe01fffe0001e1e1e1e1999999995555555404dfffffe01fffe0001e1e1e1e1999999995555555555555400042cc,0x1ffffffe1fffffe01fffe0001e1e1e1e1999999995555555404dfffffe01fffe0001e1e1e1e1999999999999980155555554044cc,0x155555401f43fffffe01fffe0001e1e1e1e1e1e1e0019999999955555554046cc,0x19999980155555555e45fffffe01fffe0001fe01fe01e1e1e1e1999999995555555555555400042ec,0x1ff555555fe01fe01e1e1e1e1999999995555555504a0000000000000001e1e1e0019999999955555555c46ac,0x1ff999999fe01fe01e1e1e1e1999999995555555504bff555555fe01fe01fe000001e1e1e1e1999999995555555504ccc,0x1ff55ff55fe01fe01fe000001e1e1e1e1999999995555555504c00000001ffe1e1e1fe01fe01e1e1e1e1999999995555555504acc,0x1ffff5555fffe0001fe01fe01fe000001e1e1e1e1999999995555555404e00000001ffff5555fe01fe01fe000001e1e1e1e1999999995555555404cec,0x1ffffe1e1fffe0001fe01fe01fe000001e1e1e1e1999999995555555404fffff9999fffe0001fe01fe01fe000001e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001fe000001e1e1e1e1999999995555555404dfffffe01fe01fe01fe000001e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001fe01fe01fe000001e1e1e1e1999999995555555404eec]
def g10u2p3 := TailArchive.packed 9 1478 #[0x1ff99ff99fe01fe01e1e1e1e1999999995f5f5f5f555555541e1e1e1f02e0000000000000000000000000000000000000001191919181e1e1e1ff24ec,0x1fffffe01fffe0001e1e1e1e1999999995f5f5f5f555555541e1e1e1e02e000000000000000000000000000000015f5e0001555555541e1e1e1fe26ec,0x10101011f239d9d9d9d999999995555555414141415c288c,0x14141414014141415e21dddddddd999999995555555414141415c288c,0x1fe15fe15fe01fe01e1e1e1e199999999555555541414141502c00000001f9f9f9f9e1e1e1e199999999555555541414141582acc,0x1ff55ff55fe01fe01e1e1e1e199999999555555541414141502c000000000000000000000000000000001414141414001401f22cc,0x1ff99ff99fe01fe01e1e1e1e199999999555555541414141502c000000000000000000000000000000015401540014141415f24cc,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555541414141502c000000000000000000000001980198015555555414141415e26cc,0x14140001f23fffe1415fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999981414141402c000000000000000000000000000000001414141414140001f22cc,0x15554000014141415f25ffff5555fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x1999800015555555414141415e27ffff9999fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x1fffffe01fffe0001e1e1e1e199999999555555541414141402dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x1fe000001e1e1e1e199999999555555541414141582bfffffe01fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x19d9d9d9d99999999555555541e1e1e1fc2800000000000000015f5f5f5e14141415e248c,0x1e001e0014141415f25818181814141415f2448,0x1fffe1415fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02fff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e1414141502eec,0x1e1e000014141415f25e1e1e1e14140001f2248,0x1fffffe01fffe0001e1e1e1e199999999555555541e1e1e1e1414141402fffff5555fffe0001fe01fe01e1e1e1e1999999981e1e1e1e1414141402eec,0x19f9e000199999999555555541e1e1e1fc299e019e0199999999555555541e1e1e1f4288c,0x15d5d5d5d5555555418181819e27fffffe01fffe0001e1e1e1e19f9f9f9f99999999555555541e1e1e1e02eec,0x1dddddddd5555555418181819c26000000001818181810101011f226c,0x11111111018181819f25dddddddd999999995555555418181819c288c,0x1f5f5f5f5e1e1e1e199999999555555541818181982bf9f9f9f9e1e1e1e1999999995555555418181819820ac,0x1818181815555555418181819c20000000014141414018181819f246c,0x1980198015555555418181819c27ff55ff55fe01fe01e1e1e1e199999999555555541818181902ccc,0x1fffe1819fffe0001fe01fe01e1e1e1e199999999555555541818181802e00000001ffe1ffe1fe01fe01e1e1e1e199999999555555541818181902cec,0x1818181818180001f22000000018180001f2248,0x15554000018181819f25ffff5555fffe0001fe01fe01e1e1e1e199999999555555541818181802eec,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555541818181802e00000001ffff9999fffe0001fe01fe01e1e1e1e1555555541818181802cec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541818181802e00000000000000000000000000000001999800015555555418181819e26ec,0x1fffffe01fffe0001e1e1e1e199999999555555541818181802c0000000000000001e1e00001999999995555555418181819c28cc,0x15d5d5d5d555555541e1e1e1fe27fffffe01fffe0001fe01fe01e1e1e1e199999999555555541818181802eec,0x19f9f9f9f5555555418181819c275f5f5f5f5555555418181819e266c,0x1dddddddd555555541e1e1e1e18181819c299f9f9f9f999999995555555418181819c288c,0x1fe19fe19fe01fe01e1e1e1e199999999555555541e1e1e1f02c00000001f9f9f9f9e1e1e1e199999999555555541e1e1e1f82acc,0x1fffe1819fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02e00000001fe1ffe1ffe01fe01e1e1e1e199999999555555541818181902cec,0x1e1e1e1e1818181818180001f2200000001e1e1e1e18180001f2268,0x1e1e000018181819f25fffe1e1ffffe0001fe01fe01e1e1e1e199999999555555541818181802eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e1818181803000000000000000000000000000000000000000001e1e1e1e1e1e000018181819f250c,0x1ffff9999fffe0001fe01fe01e1e1e1e1555555541e1e1e1e1818181802e00000000000000000000000000000001555400001e1e1e1e18181819f26ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e181818180300000000000000000000000000000000199980001555555541e1e1e1e18181819e290c,0x1c1c1c1df23fffffe01fffe0001e1e1e1e199999999555555541e1e1e1e1818181802eec,0x1dddddddd99999999555555541c1c1c1dc2200000000000000001e1e1e1e1c1c1c1df228c,0x1fdfdfdfde1e1e1e199999999555555541e1e1e1f82bf9f9f9f9e1e1e1e1dddddddd555555541e1e1e1f82aac,0x1ffddffddfe01fe01e1e1e1e199999999555555541e1e1e1f02dff55ff55fe01fe01e1e1e1e1dddddddd99999999555555541e1e1e1f02eec,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd555555541e1e1e1e02fffff5555fffe0001fe01fe01e1e1e1e1dddddddd99999999555555541e1e1e1e0310c,0x1dddc000199999999555555541e1e1e1fc29ffffddddfffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd99999999555555541e1e1e1e030000000000000000000000001dddddddddddc000199999999555555541e1e1e1fc290c,0x1fffffe01fffe0001fe01fe01e1e1e1e1dddddddd99999999555555541e1e1e1e03000000001fffffe01fffe0001e1e1e1e1dddddddd99999999555555541e1e1e1e02f0c,0x1ffff1111fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02fff99ff99fe01fe01e1e1e1e19999999955555555111111101e1e1e1f02eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999111111101e1e1e1e02e0000000000000000000000000000000000000001111000001e1e1e1ff24ec,0x1fffffe01fffe0001fe01fe01e1e1e1e19999999955555555111111101e1e1e1e03000000001fffffe01fffe0001e1e1e1e19999999955555555111111101e1e1e1e02f0c,0x1ff99ff99fe01fe01f5f5f5f5e1e1e1e199999999555555541e1e1e1f02e00000000000000000000000000000000000000000000000014141415f22ec,0x1ffffe1e1fffe0001fe01fe01f5f5f5f599999999555555541e1e1e1e02fffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1999999981e1e1e1e02eec,0x1fffffe01fffe0001f5f5f5f5e1e1e1e199999999555555541e1e1e1e02e0000000000000001f5f40001e1e1e1e199999999555555541e1e1e1f82aec,0x1d9d9d9d999999999555555541e1e1e1fc2800000001d9d9d9d9555555541e1e1e1fc268c,0x1f9f9f9f99999999955555555414141401e1e1e1f82a00000001f5f5f5f599999999414141401e1e1e1f828ac,0x1ff99ff99fe01fe01e1e1e1e19999999955555555414141401e1e1e1f02e0000000000000001ff41ff41e1e1e1e199999999555555541e1e1e1f02aec,0x1ffff4141fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02e00000001ffff4141fe01fe01e1e1e1e199999999555555541e1e1e1e02cec,0x18181819f23fffffe01fffe0001e1e1e1e19999999955555555414141401e1e1e1e02eec,0x1ffe1ffe1fe01fe01f9f9f9f999999999555555541e1e1e1f02c000000000000000000000000000000001e1e1e1e18181819f22cc,0x1ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e199999999555555541e1e1e1e0300000000000000001fff9fff9fe01fe01e1e1e1e199999999555555541e1e1e1f02d0c,0x1ffffe1e1fffe0001fe01fe01f9f9f9f999999999555555541e1e1e1e02fffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1555555541e1e1e1e02eec,0x1fffff9f9fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02fffffe1e1fffe0001fe01fe01f9f9f9f9e1e1e1e199999999555555541e1e1e1e0310c,0x1f9f9f9f9f9f80001e1e1e1e199999999555555541e1e1e1f82a00000001f9f80001e1e1e1e199999999555555541e1e1e1f82acc,0x1ffff8181fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02ffffffe01fffe0001f9f9f9f9e1e1e1e199999999555555541e1e1e1e02eec,0x198199819555555541e1e1e1fc27fffffe01fffe0001e1e1e1e19999999981818181555555541e1e1e1e02eec,0x1fe1e0001fe01fe01e1e1e1e199999999555555541e1e1e1f02c00000000000000000000000198199819555555541e1e1e1fe26cc,0x19f999f9999999999555555541e1e1e1fc28000000015f555f55555555541e1e1e1fe268c,0x1e1e00001e001e01f25fffe1e01fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x199980001555555541e1e1e1e1e001e01e29ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e1e001e000310c,0x199119911555555541e1e1e1fe2600000000000000001e141e15f226c,0x1ffff9999fffe0001ff55ff55fe01fe01e1e1e1e199999999555555541e1e1e1e031ffff5555fffe0001ff55ff55fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1dd99dd9999999999555555541e1e1e1fc29ff540001fe01fe01e1e1e1e199999999555555541e1e1e1f02ccc,0x1fffffe01fffe0001e1e1e1e19999999955555555540154001e1e1e1e02fffff5401fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1e1e1e1e1e181e19f2200000001e181e19f2248,0x1ffff5555fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e03000000001ff99ff99fe01fe01e1e1e1e19999999955555555551155101e1e1e1f0250c,0x1fffffe01fffe0001ff99ff99e1e1e1e199999999555555541e1e1e1e02fffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1ff980001fe01fe01e1e1e1e199999999555555541e1e1e1f02dffffff99fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1dddddddd98019801555555541e1e1e1fc29ff99ff99ff980001fe01fe01e1e1e1e199999999555555541e1e1e1f02cec,0x1ff55ff55e1e1e1e19999999998019801555555541e1e1e1f02c0000000000000001f9e1f9e199999999555555541e1e1e1f828cc,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999998019801555555541e1e1e1e0300000000000000001ff99ff99e1e1e1e19999999998019801555555541e1e1e1f02d0c,0x19998000198019801555555541e1e1e1fe29ffff9801fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1554155401e1e1e1ff25fffffe01fffe0001e1e1e1e19999999998019801555555541e1e1e1e02eec,0x1f999f999e1e1e1e199999999555555541e1e1e1f82bffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1fffffe01fffe1e1ffffe0001e1e1e1e199999999555555541e1e1e1e02fffffe001fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x15f5f5555555555541e1e0001e2799981819555555541e1e1e1fe266c,0x19f9f999999999999555555541e1e0001c2800000000000000001e1e000014140001f228c,0x1dddddddd99999999555555541e1e0001c2800000000000000001e1e000018180001f228c,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e00000200000000000000000000000000000000000000001111111101e1e0001f24ec,0x1414141401e1e0001f25f5f5f5f5e1e1e1e199999999555555541e1e000182aac,0x181818181555555541e1e0001e27f9f9f9f9e1e1e1e199999999555555541e1e000182aac,0x1fe1ffe01fe01fe01e1e1e1e199999999555555541e1e000102c00000001fe1ffe01e1e1e1e199999999555555541e1e000102acc,0x1ff55ff55fe01fe01e1e1e1e199999999555555541e1e000102c000000000000000000000000000000001e1e00001e000001f22cc,0x1ff99ff99fe01fe01e1e1e1e199999999555555541e1e000102c00000000000000000000000000000001540154001e1e0001f24cc,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555541e1e000102c00000000000000000000000198019801555555541e1e0001e26cc,0x1ffff5555fe01fe01e1e1e1e199999999555555541e1e000002c0000000000000001e001e00199999999555555541e1e0001c28cc,0x1555400001e1e0001f25ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e000002eec,0x199980001555555541e1e0001e27ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1e1e0000199999999555555541e1e0001c21e1e0000199999999555555541e1e0000c208c,0x1fffffe01fffe0001fe01fe01e1e1e1e199999999555555541e1e000002e00000001fffffe01fffe0001e1e1e1e199999999555555541e1e000002cec,0x15f5f5f5f555555541e1e0001e27fe000001e1e1e1e199999999555555541e1e000182aac,0x19f9f999999999999555555541e1e1e1e1e1e0001c2a000000019f9f999999999999555555541e1e1e1fc28ac,0x1dddddddd99999999555555541e1e1e1e1e1e0001c2a000000019f9f9f9f99999999555555541e1e0001c28ac,0x1f9f9f9f9e1e1e1e199999999555555541e1e1e1e1e1e000182dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1fe1ffe01e1e1e1e199999999555555541e1e1e1e1e1e000102c00000001fe1ffe01e1e1e1e199999999555555541e1e1e1f02acc,0x1ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e1e1e000102e00000001fe1ffe1ffe01fe01e1e1e1e199999999555555541e1e000102cec,0x1fffe1e1ffffe0001fe01fe01e1e1e1e199999999555555541e1e000002e00000001fffe1e1ffe01fe01e1e1e1e199999999555555541e1e000002cec,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e1e1e000003000000001ffff5555fe01fe01e1e1e1e199999999555555541e1e1e1e1e1e000002f0c,0x1ffff9999ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e03000000001fffffe01fffe0001e1e1e1e199999999555555541e1e1e1e1e1e000002f0c,0x1fffffe01ffff5555fffe0001e1e1e1e199999999555555541e1e1e1e02fffffe1e1ffff5555fe01fe01e1e1e1e199999999555555541e1e1e1e02eec,0x1e1e1415f23fffffe01ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1ffffddddffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e03000000001ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e14140230c,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e030000000000000000000000000000000000000000199991111555555541e1e1e1fe270c,0x1dddd9999555555541e1e1e1fc26000000015554000014140001f226c,0x1dddd999999999999555555541e1e1e1fc29dddd999955555555555400001e1e1e1fc288c,0x1dddddddd9999999955555555555400001e1e1e1fc2bdddd99999999999955555555555400001e1e1e1fc2aac,0x1f5f5e1e19999999955555555555400001e1e1e1f82a00000001f5f5e1e199999999555555541e1e1e1f828ac,0x1f9f9f9f9e1e1e1e19999999955555555555400001e1e1e1f82c00000001f5f5e1e1e1e1e1e199999999555555541e1e1e1f82acc,0x1ff55fe01e1e1e1e19999999955555555555400001e1e1e1f02c00000001ff55fe01e1e1e1e199999999555555541e1e1e1f02acc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555400001e1e1e1e02fff99ff99fe01fe01e1e1e1e19999999955555555555400001e1e1e1f02eec,0x1fffffe01fffe0001e1e1e1e19999999955555555555400001e1e1e1e02fffff9999fffe0001fe01fe01e1e1e1e19999999955555555555400001e1e1e1e0310c,0x1ffffe1e1ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e031fffffe01fffe0001fe01fe01e1e1e1e19999999955555555555400001e1e1e1e0310c,0x1fffffe01ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e03000000001fffffe01ffff9999fffe0001e1e1e1e199999999555555541e1e1e1e02f0c,0x1e1e1e1e1e1e1819f2200000001e1e1819f2248,0x1999800015555555418180001e23ffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e1818022ec,0x1f9f9e1e199999999555555541e1e1e1f829dddddddd9999999999980001555555541e1e1e1fc2aac,0x1f9f9e1e1e1e1e1e199999999555555541e1e1e1f82bf9f9e1e19999999999980001555555541e1e1e1f82aac,0x1ff55ff55fe01fe01e1e1e1e19999999999980001555555541e1e1e1f02e00000001f9f9f9f9e1e1e1e19999999999980001555555541e1e1e1f82cec,0x1ff99fe01e1e1e1e19999999999980001555555541e1e1e1f02c00000001ff99fe01e1e1e1e199999999555555541e1e1e1f02acc,0x1ff99ff99fe01fe01e1e1e1e19999999999980001555555541e1e1e1f02fff99fe01fe01fe01e1e1e1e19999999999980001555555541e1e1e1f02eec,0x1ffff5555fe01fe01e1e1e1e19999999999980001555555541e1e1e1e02fffe1ffe1fe01fe01e1e1e1e19999999999980001555555541e1e1e1f02eec,0x1fffffe01fffe0001e1e1e1e19999999999980001555555541e1e1e1e02fffff9999fffe0001fe01fe01e1e1e1e19999999999980001555555541e1e1e1e0310c,0x1fffffe01ffffe1e1fffe0001e1e1e1e199999999555555541e1e1e1e02ffffffe01fffe0001fe01fe01e1e1e1e19999999999980001555555541e1e1e1e0310c,0x1e1e1e1e1e1e0001f2200000001e1e0001f2248,0x1fffff9f9ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e030000000000000000000000000000000000000000000000001555541401e1e1e1ff250c,0x1f5f55555e1e1e1e1999999981e1e1e1f8280000000199998181555555541e1e1e1fe268c,0x1f9f99999e1e1e1e199999999555555541e1e1e1f82a00000001f9f99999e1e1e1e1555555541e1e1e1f828ac,0x1ffffe1e1fe01fe01e1e0000199999999555555541e1e1e1e02c00000001ffe1fe01e1e1e1e199999999555555541e1e1e1f02acc,0x1fffffe01fffe0001e1e1e1e1e1e0000199999999555555541e1e1e1e02fffffe1e1fffe0001fe01fe01e1e0000199999999555555541e1e1e1e02eec,0x1fffffe01fffe0001e1e1e1e19999999955555555555554001e1e1e1e02400000001fffffe01fffe0001e1e1e1e199999999555555541e1e1e00022ec,0x1fffffe01fffe0001e1e1e1e19999999999999801555555541e1e1e1e027ffffff99fffffe01fffe0001e1e1e1e199999999555555541e1e1e1e02eec,0x1555554001e1e1e1ff24000000001e1e1e01f224c,0x1ff999999fe01fe01e1e1e1e199999999555555541e1e1e1f02c00000000000000000000000199999801555555541e1e1e1fe26cc,0x1fdfdfdfde1e1e1e19999999955555555849ffff9999fffe0001fe01fe01fe000001e1e1e1e199999999555555541e1e1e1e0310c,0x1ffddffddfe01fe01f5f5f5f5e1e1e1e1999999995555555504dff55ff55fe01fe01f5f5f5f5e1e1e1e1dddddddd9999999904ccc,0x1f5f40001e1e1e1e1dddddddd999999995555555584bffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1dddddddd9999999804eec,0x1f9f9f9f9e1e1e1e1dddddddd51515151841fffffe01fffe0001f5f5f5f5e1e1e1e1dddddddd999999995555555404eec,0x1f9f9f9f9e1e1e1e1d9d9d9d9555555558400000000000000001d9d9d9d955555555c448c,0x1ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1dddddddd5555555404e00000001ff55ff55fe01fe01f9f9f9f9e1e1e1e1dddddddd5555555504cec,0x1ffffe1e1fffe0001fe01fe01f9f9f9f9e1e1e1e1dddddddd5555555404e00000001ffffddddfffe0001fe01fe01f9f9f9f9e1e1e1e15555555404cec,0x1f9f9f9f9f9f80001e1e1e1e1dddddddd55555555849fffff9f9fffe0001fe01fe01e1e1e1e1dddddddd5555555404ccc,0x1fffffe01fffe0001fe01fe01f9f9f9f9e1e1e1e1dddddddd5555555404e00000001fffffe01fffe0001f9f9f9f9e1e1e1e1dddddddd5555555404cec,0x1fffdfffdfe01fe01e1e1e1e1999999995555555504bfffffe01fffe0001f9f9f9f9e1e1e1e1dddddddd999999995555555404eec,0x1ffff9999fffe0001fe01fe01fdfdfdfde1e1e1e15555555404dffff5555fffe0001fe01fe01fdfdfdfde1e1e1e1999999995555555404eec,0x1fffffdfdfffe0001fe01fe01e1e1e1e1999999995555555404dffffe1e1fffe0001fe01fe01fdfdfdfde1e1e1e1999999995555555404eec,0x1fdfdfdfdfdfc0001e1e1e1e1999999995555555584800000001fdfc0001e1e1e1e19999999955555555848ac,0x1fffffe01fffe0001fdfdfdfde1e1e1e1dddddddd999999995555555404e00000001fffffe01fffe0001fdfdfdfde1e1e1e1999999995555555404cec,0x1f9f9f9f9c1c1c1c199999999555555558480000000000000000000000003e3e3e3ff228c,0x1fffffe01fffe0001e1e1e1e1c1c1c1c1999999995555555404dffffc1c1fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fdfdfdfdc1c1c1c19999999955555555849dddddddd99999999555555543e3e3e3fc228c,0x1fffffe01fffe0001e1e1e1e1ddddddddc1c1c1c1999999995555555404fffffc1c1fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404eec,0x1ffff9999fffe0001ff55ff55fe01fe01e1e1e1e1dddddddd5555555404e00000001ffe1ffe1ff55ff55e1e1e1e1dddddddd999999995555555504cec,0x1ffffe1e1fffe0001ff55ff55fe01fe01e1e1e1e1dddddddd999999995555555405000000001ffffddddfffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404f0c,0x1ffffe1e1fffe0001ffddffddfe01fe01e1e1e1e1999999995555555404fffff5555fffe0001ffddffddfe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01e1e1e1e1dc01dc01999999995555555404e0000000000000001ffdc0001fe01fe01e1e1e1e1999999995555555504aec,0x1fffffe01fffe0001e1e1e1e1dc01dc01999999995555555404dffffdc01fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e1dddddddd99999999555555540500000000000000000000000000000000000000001dddddddd9981998155555555c410c,0x1ffff9999ffff5555fffe0001fe01fe01e1e1e1e1dddddddd5555555404ffffffe01fffe0001ffe1ffe1e1e1e1e1dddddddd999999995555555404eec,0x1ffffe1e1ffff5555fe01fe01e1e1e1e1dddddddd999999995555555404fffffddddffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1dddddddd9999111155555555c41fffffe01ffff5555fffe0001e1e1e1e1dddddddd999999995555555404eec,0x1ffffe1e1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd5555555404e00000001ffffddddfffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd55551110041fffffe01ffff9999fffe0001e1e1e1e1dddddddd5555555404ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddd99995555555404000000000000000000000000000000001dddd999955555555c44cc,0x1fffffe01ffffddddfffe0001e1e1e1e1999999995555555404dffffe1e1ffffddddfffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1dddc000199999999555555542223ffffc220000000000000000000000002223fffff228c,0x1dddd9999dddc000155555555c40000000000000000155540001f426c,0x1f9f9f9f9e1e1e1e1dddc0001999999995555555584a0000000000000000000000019998000155555555e44ac,0x1ffddfe01e1e1e1e19999999955555555049fdfde1e1e1e1e1e199999999555555558488c,0x1ffe1ffe1fe01fe01e1e1e1e1dddc0001999999995555555504c00000001ffddfe01e1e1e1e1dddc0001999999995555555504acc,0x1ffff9999fe01fe01e1e1e1e1dddc0001999999995555555404dffff5555fe01fe01e1e1e1e1dddc0001999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1dddc0001999999995555555404dffff9999fffe0001fe01fe01e1e1e1e1dddc00015555555404ccc,0x1f9f9f9f9e1e1e1e1dddddddddddc00015555555584a00000001dddddddd99999999555555542223ffffc22ac,0x1fdfdfdfde1e1e1e1dddc0001999999995555555584bfdfde1e1e1e1e1e1dddddddd999999995555555584aac,0x1ffff9999fe01fe01e1e1e1e1dddddddddddc00015555555404c00000001ffddfe01e1e1e1e1dddddddd999999995555555504acc,0x1fffffe01ffffe1e1fffe0001e1e1e1e1dddddddd999999995555555404e00000001ffffddddfe01fe01e1e1e1e1dddc0001999999995555555404cec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd999999995555414004000000000000000000000000000000001dddddddd9999999955554141c40ec,0x1fffffdfdffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404ffffff9f9ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd5555555404eec,0x1dddddddd99999999555555541e1fffffc2000000001ddddc1c19999999955555555c468c,0x1fffffe01fffe0001e1e1e1e1dddddddd9999980155555554041fffffe01fffe0001e1e1e1e1e1e00001dddddddd999999995555555404eec,0x1ffffffe1fffffe01fffe0001e1e1e1e1dddddddd999999995555555404e00000001fffffe01fffe0001e1e1e1e1dddddc019999999955555554046ec,0x1dddddddd9999980155555555c41fffffe01fffe0001e1e1e1e1e1e1e001dddddddd9999999955555554048ec,0x1fffffe01fffe0001e1e1e1e1dddddddd555555551111111004dffff1111fffe0001fe01fe01e1e1e1e1dddddddd5555555404ccc,0x1ffff1111fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404e00000001fffffe01fffe0001e1e1e1e1dddddddd999999991111111004cec,0x1f9f9f9f9e1e1e1e19999999955555555849ffff5555fffe0001fe01fe01e1e1e1e1dddddddd999999991111111004eec,0x1ffff5555fffe0001fe01fe01f1f1f1f1e1e1e1e19999999804dff99ff99fe01fe01f1f1f1f1e1e1e1e1999999995555555504ccc,0x1f1f00001e1e1e1e19999999955555555849fffff1f1fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001fe01fe01f1f1f1f1e1e1e1e1999999995555555404e00000001fffffe01fffe0001f1f1f1f1e1e1e1e1999999995555555404cec,0x1ff01ff01e1e1e1e19999999955555555048000000000000000000000000fefefefff228c,0x1ffff0101fffe0001fe01fe01e1e1e1e1999999995555555404c00000001ffff0101fe01fe01e1e1e1e1999999995555555404acc,0x1ffff1111fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001fff9fff9fe01fe01e1e1e1e199999999555555551111111104cec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555551111111004fffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999991111111004eec,0x1ff100001fe01fe01e1e1e1e1999999995555555504bffff5555fffe0001ff11ff11fe01fe01e1e1e1e1999999995555555404eec,0x1ffff1001fffe0001fe01fe01e1e1e1e1999999995555555404c00000001ff55ff55e1e1e1e199999999555555551001100104acc,0x1ffff5555fffe0001ff55ff55fe01fe01e1e1e1e1999999991111111004e00000001fffffe01fffe0001e1e1e1e199999999555555551001100004cec,0x1ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e1999999991111111004e00000000000000000000000000000001dd55dd559999999911111111c46ec,0x1ffffffe1fffe0001fe01fe01e1e1e1e199999999555555551111111004ffffffe01fffe0001ffe1ffe1e1e1e1e199999999555555551111111004eec,0x1fffffe01ffff1111fffe0001e1e1e1e1999999995555555404dffffe1e1ffff1111fe01fe01e1e1e1e1999999995555555404ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0xeeeffffff23ffff5555fffe0001fe01fe01e1e1e1e19999999911111110040cc,0x1f1f1e1e1e1e1e1e19999999955555555848000000000000000111100000eeeffffff228c,0x1ff11fe01e1e1e1e19999999955555555049f9f9f9f9e1e1e1e199999999555555551110000184aac,0x1ffff5555fe01fe01e1e1e1e199999999555555551110000004c00000001ff11fe01e1e1e1e199999999555555551110000104acc,0x1fffffe01fffe0001e1e1e1e199999999555555551110000004dffff5555fffe0001fe01fe01e1e1e1e1999999991110000004ccc,0x1ffff5555fe01fe01e1e1e1e199999999111111111110000004c0000000000000000000000000000000111111110eeeffffff22cc,0x1fffffe01ffff5555fffe0001e1e1e1e1999999991111111004dffffe1e1ffff5555fe01fe01e1e1e1e1999999991111111004ccc,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e1999999991111111004fffffddddffff5555fffe0001fe01fe01e1e1e1e1999999991111111004eec,0x111100001f4311111110aaabfffff204c,0x1111111106667fffff21ffff5555fe01fe01e1e1e1e199999999555400011111111004ccc,0x1ff99fe01e1e1e1e199999999555555551111111104a0000000000000001dddd55559999999911111111c46ac,0x1ffff5555fe01fe01e1e1e1e199999999999800011111111004dffff1111fe01fe01e1e1e1e199999999999800015555555404ccc,0x1fffffe01fffe0001e1e1e1e1999999995555555511111000042000000000000000000000000000000000000000111110101f42cc,0x111111001f43ffffffe1fffffe01fffe0001e1e1e1e199999999555555551111111004eec,0x1fff9fff9fe01fe01f5f5f5f5e1e1e1e1999999995555555504dffff5555fe01fe01fe000001e1e1e1e1999999991111111004ccc,0x1fffffe01fffe0001f9f9f9f9f5f5f5f5e1e1e1e1999999995555555404fffff5555fffe0001fe01fe01f9f9f9f9f5f5f5f5e1e1e1e19999999804eec,0x1ffff5555fffe0001fe01fe01fdfdfdfdf5f5f5f5e1e1e1e19999999804e00000001fffdfffdfe01fe01f5f5f5f5e1e1e1e1999999995555555504cec,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999999191919004dfffffe01fffe0001fdfdfdfdf5f5f5f5e1e1e1e1999999995555555404eec,0x19190000155555555e45ffff9191fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1ffff5555fffe0001ff55ff55fe01fe01f5f5f5f5e1e1e1e19999999804e00000001fffffe01fffe0001e1e1e1e199999999919191915555555404cec,0x1ffff5555fffe0001ff99ff99fe01fe01f5f5f5f5e1e1e1e1999999995555555405000000001ffff5555fffe0001ff99ff99fe01fe01f5f5f5f5e1e1e1e19999999804f0c,0x1fffffe01fffe0001ff99ff99f5f5f5f5e1e1e1e1999999995555555404fffffe1e1fffe0001ff99ff99fe01fe01f5f5f5f5e1e1e1e199999999555555540510c,0x1f5f5f5f5e1e1e1e19999999955415541841ffffff99fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fff5fff5fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001ffe1ffe1fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1ffff5555fffe0001fff5fff5fe01fe01f5f5f5f5e1e1e1e19999999804e0000000000000001fff40001fe01fe01e1e1e1e1999999995555555504aec,0x1fffffe01fffe0001f401f401e1e1e1e1999999995555555404c00000001ff55ff55f401f401e1e1e1e1999999995555555504acc,0x1ffffe1e1ffff5555fe01fe01f5f5f5f5e1e1e1e19999999804dffff9999ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1fffffe01ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804e00000001fffffe01ffff5555fffe0001f5f5f5f5e1e1e1e19999999804cec,0x1f5f5f5f5e1e1414199999999841ffffddddffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1f5f55555e1e1e1e199999999847ffff5555fffe0001fe01fe01f5f5f5f5e1e1414199999998040cc,0x1ffffff55ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804e00000001ffff5555fffe0001fe01fe01f5f55555e1e1e1e199999998040ec,0x1fffffe01ffff9999fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555405000000001fffffe01ffff9999fffe0001f5f5f5f5e1e1e1e1999999995555555404f0c,0x1f5f5e1e1e1e1e1e19999999955555555849f5f5f5f5e1e1e1e199999999555541418408c,0x1f5f40001e1e1e1e199999999555555540a0bffff822000000000000000000000000000000000a0bfffff22ac,0x1f5f55555f5f40001e1e1e1e199999999841f9f9f9f9f5f40001e1e1e1e1999999995555555584aac,0x1fdfd9999f5f40001e1e1e1e15555555584800000001fdfd9999e1e1e1e1555555558468c,0x1fff5fe01f5f40001e1e1e1e1999999995555555504a00000001fff5fe01e1e1e1e19999999955555555048ac,0x1ffff5555fffe0001fe01fe01f5f40001e1e1e1e19999999804dffff5555fe01fe01f5f40001e1e1e1e1999999995555555404ccc,0x1fffffe01f5f40001e1e1e1e1999999995555555404bffffe1e1fe01fe01f5f40001e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001f5f40001e1e1e1e1999999995555555404dfffffe01fe01fe01f5f40001e1e1e1e1999999995555555404ccc,0x1fdfdfdfdf5f40001e1e1e1e1999999995555555584bf5f5f5f5e1e1e1e199999999555555540a0bffff822ac,0x1fffffe01f5f5f5f5f5f40001e1e1e1e1999999995555555404dffff5555fe01fe01f5f5f5f5f5f40001e1e1e1e19999999804ccc,0x1fffffe01fffe0001f5f5f5f5e1e1e1e1999999999999980155555554041ffffff99fffffe01fffe0001f5f5f5f5e1e1e1e1999999995555555404eec,0x1f5f5f5f5e1e1e1e1999999999999980155555555841fffffe01fffe0001f5f5f401e1e1e1e19999999955555554048cc,0x1ffff5555fe01fe01fe000001f5f5f5f5e1e1e1e19999999804c0000000000000001f5f5f401e1e1e1e19999999955555555848cc,0x4c4c4c4ce91bebebebe14141415e224b,0x4c4c4c4cf91bebebebe98989899d224b,0x1dddddddd9999999955555554bebebebfc280000000000000000bebebebe98989899f228c,0x1f5f5f5f59999999955555554bebebebf8280000000000000000bebebebea0a0a0a1b228c,0x1f9f9f9f9e1e1e1e19999999955555554bebebebf82a00000001f9f9f9f99999999955555554bebebebf828ac,0x5f5f5f5f5f005f00f91bebebebebe00be017224b,0x154015400bebebebff25ff55ff55fe01fe01e1e1e1e19999999955555554bebebebf02ccc,0x19801980155555554bebebebfe27ff99ff99fe01fe01e1e1e1e19999999955555554bebebebf02ccc,0xbebe0000f23ffe1ffe1fe01fe01e1e1e1e19999999955555554bebebebf02ccc,0x5f5f0000f91bebebebebebe0000f224b,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02e0000000000000000000000000000000000000000bebebebebebe0001f22ec,0x1ffff9999fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02e000000000000000000000000000000000000000155540000bebebebff24ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02e000000000000000000000000000000019998000155555554bebebebfe26ec,0x1fffffe01fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02e00000001fffffe01fffe0001e1e1e1e19999999955555554bebebebe02cec,0x14141414098989899d23fe000001e1e1e1e19999999955555554bebebebf82aac,0x1d9d9d9d955555554bebebebfc26000000014141414098989899f226c,0x1f9f9f9f9999999995555555541414140bebebebf82a00000001d9d9d9d99999999955555554bebebebfc28ac,0x1ff41ff41fe01fe01e1e1e1e19999999955555554bebebebf02c00000001ff41ff41e1e1e1e19999999955555554bebebebf02acc,0x141414140bebe0001f2341414140bebe0000f224c,0x1ffff4141fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02e00000001ffff4141fe01fe01e1e1e1e19999999955555554bebebebe02cec,0x1ff55ff55fe01fe01e1e1e1e1d9d9d9d95555555504bfffffe01fffe0001e1e1e1e1999999995555555541414140bebebebe02eec,0x1ffffd9d9fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404dffff5555fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404ccc,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404c000000000000000000000001d9d9d9d9d9d8000155555555c44cc,0x1fffffe01fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404c00000001fffffe01fffe0001e1e1e1e1d9d9d9d95555555404acc,0x1ff41ff41e1e1e1e1d9d9d9d955555555049f9f9f9f9d9d9d9d955555555414141418488c,0x1ffff4141fe01fe01e1e1e1e1d9d9d9d95555555404bff41ff41fe01fe01e1e1e1e1d9d9d9d95555555504aac,0x1fffffe01fffe0001e1e1e1e1d9d9d9d9555555554141414004dffff4141fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e1d9d9d9d95555555404dffff5555fffe0001fe01fe01e1e1e1e1d9d9d9d9999999995555555404eec,0x1d9d800019999999955555555c47ffffd9d9fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1d9d9d9d9999999995555555404dffffe1e1fffe0001fe01fe01e1e1e1e1d9d9d9d9999999995555555404eec,0x1ff41ff41e1e1e1e1d9d9d9d9999999995555555504a00000001f9f9f9f9999999995555555541414141840ac,0x1ffff4141fffe0001fe01fe01e1e1e1e1d9d9d9d9999999995555555404e00000001ffff4141fe01fe01e1e1e1e1d9d9d9d9999999995555555404cec,0x1fdfdfdfd999999995555555541414141849fffffe01fffe0001e1e1e1e1d9d9d9d999999999555555554141414004eec,0x1ffff4141fe01fe01e1e1e1e1dddddddd999999995555555404c00000001ff41ff41e1e1e1e1dddddddd999999995555555504acc,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999555555554141414004fffff4141fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404eec,0x1ff99ff99fe01fe01f5f5f5f5e1e1e1e1999999994141414104dfffffe01fffe0001f5f5f5f599999999555555554141414004ccc,0x1ffff4141fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804c00000001ffff4141fe01fe01f5f5f5f5e1e1e1e19999999804acc,0x1ff41ff41f9f9f9f999999999555555554141414104bfffffe01fffe0001f5f5f5f5e1e1e1e1999999994141414004ccc,0x1ffff4141fe01fe01f9f9f9f999999999555555554141414004dfff9fff9fe01fe01f9f9f9f999999999555555554141414104ccc,0x1ffff5555fffe0001fe01fe01f9f9f9f999999999555555554141414004fffff4141fffe0001fe01fe01f9f9f9f999999999555555554141414004eec,0x1f9f9f9f9f9f80001999999995555555541414141849ffff9999fffe0001fe01fe01f9f9f9f9555555554141414004ccc,0x1fffffe01fffe0001fe01fe01f9f9f9f999999999555555554141414004e00000001fffffe01fffe0001f9f9f9f999999999555555554141414004cec,0x1ffe1ffe1fe01fe01f9f9f9f999999999555555554141414104c00000001ff41ff41f9f9f9f9e1e1e1e1999999995555555504acc,0x1ffff4141fe01fe01f9f9f9f9e1e1e1e1999999995555555404dfff9fff9fe01fe01e1e1e1e199999999555555554141414104ccc,0x1ffffe1e1fffe0001fe01fe01f9f9f9f999999999555555554141414004fffff4141fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404eec,0x1ff41ff41e1e1e1e1999999995555555555415541041fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555554141414004eec,0x1ffff9999fffe0001ff41ff41e1e1e1e1999999995555555404dffff5555fffe0001ff41ff41e1e1e1e1999999995555555404ccc,0x1ffffff41fffe0001e1e1e1e1999999995555555404bffffe1e1fffe0001ff41ff41e1e1e1e1999999995555555404ccc,0x1ffff4141fffe0001ff41ff41e1e1e1e1999999995555555404c00000001ffff4141ff41ff41e1e1e1e1999999995555555404acc,0x155415541f43ffffff41fffe0001e1e1e1e199999999555555554141414004ccc,0x1ffff4141ff41ff41fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001ff41ff41fe01fe01e1e1e1e1999999995555555404eec,0x1d999d99955555555c45ffff4141fffe0001ff41ff41fe01fe01e1e1e1e1999999995555555404eec,0x1ffff4001fffe0001fe01fe01e1e1e1e1999999995555555404c00000001ffff4001fe01fe01e1e1e1e1999999995555555404acc,0x1ffff4141ff55ff55fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001e1e1e1e199999999555555554001400004ccc,0x1f5e1f5e1999999995555555541414141849ffff4141fffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404eec,0x1ffff4141ff99ff99fe01fe01e1e1e1e1999999995555555404dffff4141fe01fe01e1e1e1e199999999555555555401540004ccc,0x1ffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e199999999555555554141414005000000001ffff4141fffe0001ff99ff99fe01fe01e1e1e1e1999999995555555404f0c,0x1ffffff99fffe0001fe01fe01e1e1e1e199999999555555554141414004ffffffe01fffe0001ff99ff99e1e1e1e199999999555555554141414004eec,0x1f9e1f9e199999999555555554141414184800000001d941d9419999999955555555c468c,0x1ffff4141fe01fe01e1e1e1e199999999980198015555555404c0000000000000001f9f9f9f9980198015555555541414141848cc,0x1ffff9801fffe0001fe01fe01e1e1e1e199999999555555554141414004fffff4141fffe0001fe01fe01e1e1e1e199999999980198015555555404eec,0x1ffff4141ffe1ffe1fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001e1e1e1e19999999998019801555555554141414004eec,0x1ffff5555ffff4141fe01fe01e1e1e1e19999999955555554041ffff4141fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995555555404eec,0x1ffffd9d9ffff4141fe01fe01e1e1e1e1999999995555555404dffff4141fe01fe01e1e1e1e1999999995555555555554140040cc,0x1ffffe1e1ffff4141fe01fe01e1e1e1e19999999955555554041ffff4141fe01fe01e1e1e1e1999999999999010155555554044cc,0x1ffffff41ffff4141fe01fe01e1e1e1e1999999995555555404c00000001ffffff41ffff4141e1e1e1e1999999995555555404acc,0x1ffffff41ffff4141e1e1e1e199999999555555554141414004dffff4141fe01fe01fe014001e1e1e1e19999999955555554048cc,0x1ffff9999ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404e00000001ffff9999ffff4141fe01fe01e1e1e1e1999999995555555404cec,0x1fffffe01ffff4141fe01fe01e1e1e1e1999999995555555404c00000001fffffe01ffff4141e1e1e1e1999999995555555404acc,0x1fffffe01ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404e00000001fffffe01ffff4141fffe0001e1e1e1e1999999995555555404cec,0x1ffffd9d9ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404e00000000000000000000000000000000000000000000000155554141f42ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404c000000000000000000000000000000019999010155555555e44cc,0x1ffffff41ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404e00000001ffffff41ffff4141fffe0001e1e1e1e1999999995555555404cec,0xbebffffff23fffffe01ffff4141e1e1e1e199999999555555554141414004ccc,0x1ff41fe01e1e1e1e199999999555555550480000000000000001d9d9999955555555c448c,0x1d9d9d9d95555555555540001c460000000141414140aaabfffff206c,0x1f5f5f5f5999999995554000141414141849f5f5e1e19999999955555555414141418488c,0x1ffff4141fe01fe01e1e1e1e199999999555555555554000004c00000001ff41ff41e1e1e1e199999999555555555554000104acc,0x1414141406667fffff21fffffe01ffff9999fffe0001e1e1e1e199999999555555554141414004eec,0x1d9d9d9d99998000155555555c47d9d941419999999955555555c466c,0x1ff41ff41e1e1e1e199999999999800015555555504a00000001f9f9e1e1999999995555555541414141848ac,0x1fffffe01fffe0001e1e1e1e1999999995555555541414000043ffff4141fe01fe01e1e1e1e199999999999800015555555404ccc,0x1fffffe01fffe0001e1e1e1e199999999999998015555555541414140047ffffff99fffffe01fffe0001e1e1e1e199999999555555554141414004eec,0x1ffff4141fe01fe01fe000001e1e1e1e1999999995555555404c00000001ff414141fe01fe01e1e1e1e1999999995555555504acc,0x1ffff5151fffe0001fe01fe01e1e1e1e1999999995555555404c00000001fdfc0001f9f9f9f9e1e1e1e1999999995555555584acc,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999995151515004c000000000000000000000000000000000000000151500001f42cc,0x1fdfdfdfde1e1e1e19999999951515151849fffffe01fffe0001e1e1e1e199999999555555555151515004ccc,0x1ffff5151fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001fff9fff9fe01fe01e1e1e1e199999999555555555151515104cec,0x1ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995151515004e0000000000000001f9f9f9f9e1e1e1e1999999995555555551500001842ec,0x1f9f9f9f9e1e1e1e19911991155555555841fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555555151515004eec,0x1ffff5555fffe0001ff55ff55fe01fe01f9f9f9f9e1e1e1e1999999995555555405000000000000000000000000000000001f9f9f9f9e141e14199999999555555558410c,0x1ff540001fe01fe01f9f9f9f9e1e1e1e1999999995555555504dffff9999fffe0001ff55ff55fe01fe01f9f9f9f9e1e1e1e15555555404eec,0x1ffff5555fffe0001ff99ff99fe01fe01f9f9f9f9e1e1e1e19999999955555554050000000000000000000000001fff9fff9fe01fe01e1e1e1e1999999995555555504b0c,0x1f9f9f9f9e1e1e1e1999999995555555555415541841ff980001fe01fe01f9f9f9f9e1e1e1e1999999995555555504ccc,0x1fff9fff9fe01fe01e1e1e1e1999999995555555555515551043ffff5555fffe0001ffe1ffe1fe01fe01f9f9f9f9e1e1e1e199999999555555540510c,0x1ffffe1e1fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404eec,0x1fffffff9fffe0001fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001fff9fff9e1e1e1e1999999995555555404ccc,0x1fff9fff9fff80001fe01fe01e1e1e1e1999999995555555504a00000001fff80001fe01fe01e1e1e1e1999999995555555504acc,0x1fff80001fe01fe01f9f9f9f9e1e1e1e1999999995555555504dffff5555fffe0001fff9fff9fe01fe01f9f9f9f9e1e1e1e199999999555555540510c,0x1ffff5555fffe0001fe01fe01f801f801e1e1e1e1999999995555555404e0000000000000001ff55ff55f801f801e1e1e1e1999999995555555504aec,0x1fff9fff9f801f801e1e1e1e1999999995555555504bfffffe01fffe0001f801f801e1e1e1e1999999995555555404ccc,0x1ffff9999ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404fffff5555fffe0001fe01fe01f9f9f9f9f801f801e1e1e1e199999999555555540510c,0x1fffff9f9ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404fffffe1e1ffff5555fe01fe01f9f9f9f9e1e1e1e1999999995555555404eec,0x1fffffe01ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555405000000001fffffe01ffff5555fffe0001f9f9f9f9e1e1e1e1999999995555555404f0c,0x1f9f9f9f9e1e141419999999955555555841ffffddddffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404eec,0x1fffffdfdffff5555fffe0001fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001fe01fe01f9f9f9f9e1e141419999999955555554040ec,0x1f9f9f9f9f9f95151e1e1e1e1999999995555555584800000001f9f95151e1e1e1e19999999955555555848ac,0x1ffffe1e1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404fffffff55ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e199999999555555540510c,0x1fffffe01ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404e00000001fffffe01ffff9999fffe0001f9f9f9f9e1e1e1e15555555404cec,0x1f9f99999e1e1e1e155555555847ffff9999fffe0001fe01fe01f9f9f9f9e1e1818155555554040cc,0x1ffff9999fffe0001fe01fe01f9f99999e1e1e1e1555555540400000000000000001f9f9f9f9f9f99999e1e1e1e155555555840cc,0x1f9f9f9f9e1e181819999999955555555841fffffe01ffff9999fffe0001f9f9f9f9e1e1e1e1999999995555555404eec,0x1fffff9f9ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404e00000001fffff9f9fffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1f9f9f9f9e1e1e1e1999999995555555555554141841fffffe01ffffe1e1fffe0001f9f9f9f9e1e1e1e1999999995555555404eec,0x1f9f9f9f9e1e1e1e199999999999981815555555584000000001f9f9f9f9e1e1e1e19999818155555555840ac,0x1f9f9f9f9f9f9e1e1e1e1e1e1999999995555555584000000001f9f9e1e1e1e1e1e19999999955555555848ac,0x607fffff23fffffe01fffff9f9fffe0001e1e1e1e1999999995555555404ccc,0x1f9f9f9f9f9f80001e1e1e1e1999999995555555584bf9f80001e1e1e1e199999999555555540607ffff822ac,0x1f9f99999f9f80001e1e1e1e155555555841fdfd5555e1e1e1e199999999555555558488c,0x1fff9fe01e1e1e1e19999999955555555049ffe1ffe1fe01fe01f9f80001e1e1e1e1999999995555555504ccc,0x1ffff5555fe01fe01f9f80001e1e1e1e1999999995555555404c00000001fff9fe01f9f80001e1e1e1e1999999995555555504acc,0x1ffff9999fffe0001fe01fe01f9f80001e1e1e1e15555555404dffff9999fe01fe01f9f80001e1e1e1e1999999995555555404ccc,0x1fffffe01f9f80001e1e1e1e1999999995555555404bffffe1e1fe01fe01f9f80001e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001f9f80001e1e1e1e1999999995555555404dfffffe01fe01fe01f9f80001e1e1e1e1999999995555555404ccc,0x1f9f9f9f9f9f80001e1e1e1e199999999555555540607ffff82200000001f9f9f9f9e1e1e1e199999999555555540607ffff822cc,0x1f9f9f9f9f9f99999f9f80001e1e1e1e155555555849fdfd5555f9f9f9f9e1e1e1e1999999995555555584aac,0x1fdfdfdfdf9f80001e1e1e1e1999999995555555584bf9f9f9f9e1e1e1e1999999999998000155555555840ac,0x1fff9fe01f9f9f9f9f9f80001e1e1e1e1999999995555555504c00000001fff9fe01f9f9f9f9e1e1e1e1999999995555555504acc,0x1ffff5555fe01fe01f9f9f9f9f9f80001e1e1e1e1999999995555555404e00000001fff9fff9fe01fe01f9f80001e1e1e1e1999999995555555504cec,0x1ffff9999fffe0001fe01fe01f9f9f9f9f9f80001e1e1e1e15555555404e00000001ffff9999fe01fe01f9f9f9f9f9f80001e1e1e1e15555555404cec,0x1fffff9f9fe01fe01f9f80001e1e1e1e1999999995555555404dffffe1e1fe01fe01f9f9f9f9f9f80001e1e1e1e1999999995555555404eec,0x1fffffe01f9f9f9f9f9f80001e1e1e1e1999999995555555404dfffff9f9fffe0001fe01fe01f9f80001e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e1999999995555555555555400041fffffe01fffe0001f9f9f9f9f9f80001e1e1e1e1999999995555555404eec,0x1fffffff9fffffe01fffe0001e1e1e1e1999999995555555404dfffffe01fffe0001f9f9f9f9e1e1e1e19999980155555554040cc,0x1f9f9f9f9e1e1e1e1999999995555555555555401841fffffe01fffe0001f9f9f801e1e1e1e19999999955555554048cc,0x1ff999999fe01fe01f9f9f9f9e1e1e1e15555555504a00000001f9f9f9f9e1e1e1e19999980155555555840ac,0x1ffff5555fe01fe01fe000001f9f9f9f9e1e1e1e1999999995555555404e0000000000000001fff9f9f9fe01fe01e1e1e1e1999999995555555504aec,0x1fffff9f9fffe0001fe01fe01fe000001e1e1e1e1999999995555555404fffff9999fffe0001fe01fe01fe000001f9f9f9f9e1e1e1e15555555404eec,0x1dddddddd99999999555555547e7e7e7fc2800000000000000000000000054545455f228c,0x1ff55ff55fe01fe01e1e1e1e199999999555555547e7e7e7f02c00000001f9f9f9f9e1e1e1e199999999555555547e7e7e7f82acc,0x1f9f9f9f9f9f80007c8800000007e7e0001f224a,0x1555400007e7e7e7ff21ffff5555fffe0001fe01fe01e1e1e1e199999999555555547e7e7e7e02eec,0x199980001555555547e7e7e7fe27ffff9999fffe0001fe01fe01e1e1e1e199999999555555547e7e7e7e02eec,0x1fffffe01fffe0001e1e1e1e199999999555555547e7e7e7e02dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555547e7e7e7e02eec,0x181818181555555547e7e0001e23fffffe01fffe0001fe01fe01e1e1e1e199999999555555547e7e7e7e02eec,0x1fffffe01fffe0001e1e1e1e19999999981818181555555547e7e7e7e02fffff8181fffe0001fe01fe01e1e1e1e199999999555555547e7e7e7e02eec,0x1ffffd5d5fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e1d5d5d5d59999999804ccc,0x1fffffe01fffe0001e1e1e1e1d5d5d5d5999999995555555404c000000000000000000000001d5d400019999999955555555c46cc,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999818181815555555404fffff8181fffe0001fe01fe01e1e1e1e1dddddddd999999995555555404eec,0x1ffff8181fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001ffff8181fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404cec,0x1ffff5555fffe0001ff81ff81fe01fe01e1e1e1e1999999995555555404fffffe1e1fffe0001fe01fe01f9f9f9f999999999818181815555555404eec,0x1ffff8001fe01fe01e1e1e1e1999999995555555404a000000000000000000000001d555d55599999999c44ac,0x1ffff8181ffff5555fe01fe01e1e1e1e1999999995555555404dffff8001fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fffffe01ffff8181fffe0001e1e1e1e1999999995555555404c00000001fffffe01ffff8181e1e1e1e1999999995555555404acc,0x19999818155555555e440000000155550101f424c,0x7e7ffffff23fffffe01ffff8181e1e1e1e199999999818181815555555404ccc,0x1ff81fe01e1e1e1e199999999555555550480000000000000001d5d5555599999999c448c,0x1fffffe01fffe0001e1e1e1e199999999818180015555555404400000000000000000000000181818181555555546667ffffe20cc,0x1ff41ff41e1e1e1e19999999955555555049ff55ff55e1e1e1e1999999995555555555415541040ac,0x1ffff9999fffe0001ffe1ffe1ff55ff55e1e1e1e1999999995555555404fffff5555fffe0001ffe1ffe1ff55ff55e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999991199115555555404e0000000000000001ffe1ffe1e1e1e1e199999999991199115555555504aec,0x19910000155555555e45ffff9911fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1ebe1ebff23ffffe1e1fffe0001fe01fe01e1e1e1e199999999991199115555555404eec,0x1ffffe1e1ffff5555ff55ff55fe01fe01e1e1e1e1999999995555555404e00000001ffffe141fffe0001fe01fe01e1e1e1e1999999995555555404cec,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff5555fffe0001ff55ff55e1e1e1e1999999995555555404eec,0x1ff55ff55fe019801e1e1e1e19999999955555555041ff55ff55fe015401e1e1e1e19999999955555555040ac,0x1ff55e141fe01fe01e1e1e1e1999999995555555504bff55ff55fe01fe01e1e1e1e19999999955554141040ac,0x1ff55fe01e1e1e1e19999999955555555049ff55ff55e1e1e1e1999999995555555555555401040ac,0x1ff55fe01ff540001e1e1e1e19999999955555555041fff5e1e1fe01fe01e1e1e1e1999999995555555504aac,0x1fffffe01fffe0001ff540001e1e1e1e1999999995555555404dffff5555ff540001fe01fe01e1e1e1e1999999995555555404ccc,0x1fdf9fdf9e1e1e1e19999999955555555849f9f9f9f9e1e1e1e1dd99dd99555555558488c,0x1ffff9999fffe0001fe01fe01e1e1e1e1dd99dd995555555404dffff5555fffe0001fe01fe01e1e1e1e1dd99dd99999999995555555404eec,0x1dd9800019999999955555555c47ffffdd99fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1dd99dd99999999995555555404dffffe1e1fffe0001fe01fe01e1e1e1e1dd99dd99999999995555555404eec,0x1fffffe01fffe0001f5e1f5e1e1e1e1e1999999995555555404c00000001ff55ff55f5e1f5e1e1e1e1e1999999995555555504acc,0x1ffff5401fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001ff55ff55f9f9f9f9e1e1e1e199999999555555555401540104cec,0x1ffff5401fffe0001ff55ff55e1e1e1e1999999995555555404dfffffe01fffe0001f9f9f9f9e1e1e1e199999999555555555401540004eec,0x1ffff5401fffe0001ff55ff55fe01fe01e1e1e1e1999999995555555404e00000001ffffff55fffe0001e1e1e1e199999999555555555401540004cec,0x1ffffe1e1ffff5401fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001ff55ff55fe01fe01e1e1e1e1999999995401540004eec,0x155555401f43fffffe01ffff5401fffe0001e1e1e1e19999999955555554040cc,0x1fffffe01fffe0001e1e1e1e199999999555555555401540004000000001fffffe01fffe0001e1e1e1e1999999995555555404acc,0x1ffff5555fe01fe01e1e1e1e199999999555555555400000004c00000000000000000000000000000001dd99999955555555c44cc,0x1ff55fe01e1e1e1e199999999555555555401540104a00000000000000000000000154015400aaabfffff20ac,0x1540154006667fffff21ffff5401fe01fe01e1e1e1e199999999555555555554000004ccc,0x1ffff5401fe01fe01e1e1e1e199999999999800015555555404c00000001ff99fe01e1e1e1e199999999555555555401540104acc,0x1ffff5511fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001ffe1ffe1ff99ff99fe01fe01e1e1e1e199999999555555540510c,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999995511551004c000000000000000000000000000000000000000155100001f42cc,0x1ff99ff99fe01fe01f5f1f5f1e1e1e1e19999999955555555049fffffe01fffe0001e1e1e1e199999999555555555511551004ccc,0x1ffff5555fffe0001fff9fff9ff99ff99fe01fe01e1e1e1e199999999555555540500000000000000001fff9fff9fe01fe01e1e1e1e199999999555555555511551104d0c,0x1ffffe181fffe0001fe01fe01e1e1e1e1999999995555555404c00000000000000000000000000000000000000001e7e1e7ff22cc,0x1ffffe1e1ffff5555fffe0001ff99ff99fe01fe01e1e1e1e1999999995555555405000000001ffffe1e1ffff5555ff99ff99fe01fe01e1e1e1e1999999995555555404f0c,0x1ffffff99ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff5555fffe0001ff99ff99e1e1e1e1999999995555555404eec,0x1ff99ff99fe01fe01e1e1e1e1e1e141419999999955555555041fffff5f5ffff5555fffe0001ff99ff99fe01fe01e1e1e1e199999999555555540510c,0x1ffffffddffff5555fffe0001fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001ff99ff99fe01fe01e1e1e1e1e1e1414199999999555555540410c,0x1ffffff99ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffffe1e1fffe0001ff99ff99e1e1e1e1999999995555555404eec,0x1fffffff9ffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555404fffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e19999999955555555555541400410c,0x1ff99ff99e1e1e1e19999980155555555041ff99e181fe01fe01e1e1e1e1999999995555555504aac,0x1fff9e1e1fe01fe01e1e1e1e1999999995555555504a00000001ff99fe01e1e1e1e19999999955555555048ac,0x1ffff5555ff980001fe01fe01e1e1e1e1999999995555555404c00000001ff99fe01ff980001e1e1e1e19999999955555555040cc,0x1fffffe01fffe0001ff980001e1e1e1e1999999995555555404dffff9999ff980001fe01fe01e1e1e1e1999999995555555404ccc,0x1fff9fff9ff980001fe01fe01e1e1e1e1999999995555555504dfff9e1e1ff99ff99fe01fe01e1e1e1e1999999995555555504ccc,0x1ffffdd55fffe0001fe01fe01e1e1e1e1999999995555555404dffff9999fffe0001fe01fe01e1e1e1e1dd55dd55999999995555555404eec,0x1fffffe01fffe0001e1e1e1e1dd55dd55999999995555555404c000000000000000000000001dd5400019999999955555555c46cc,0x1ffffdd55fffe0001fe01fe01e1e1e1e199999999980198015555555404fffff9801fffe0001fe01fe01e1e1e1e1dd55dd55999999995555555404eec,0x1fdfdfdfde1e1e1e19801980155555555849f9e1f9e1e1e1e1e1dddddddd555555558488c,0x1ffe1ffe1e1e1e1e1dddddddd980198015555555504bff55ff55e1e1e1e1dddddddd980198015555555504aac,0x1ffff9801fffe0001fe01fe01e1e1e1e1dddddddd5555555404dffff5555fffe0001fe01fe01e1e1e1e1dddddddd980198015555555404eec,0x1fffffe01fffe0001e1e1e1e1dddddddd980198015555555404dffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd980198015555555404eec,0x1fff5fff5e1e1e1e199999999980198015555555504bff99ff99f5f5f5f5e1e1e1e199999999980198015555555504ccc,0x1ffff9801fffe0001fe01fe01f5f5f5f5e1e1e1e1999999995555555404fffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1999999999801980004eec,0x61e061ff23fffffe01fffe0001f5f5f5f5e1e1e1e199999999980198015555555404eec,0x1ff55ff55f9e1f9e1e1e1e1e1999999995555555504a0000000000000000000000000000000151415141f42ac,0x1fffffe01fffe0001f9e1f9e1e1e1e1e1999999995555555404dfffff9e1fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1fff9fff9f9f9f9f9e1e1e1e1980198015555555504bff55ff55f9f9f9f9e1e1e1e1980198015555555504aac,0x1ffff9801fffe0001fe01fe01f9f9f9f9e1e1e1e15555555404dffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1980198015555555404eec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e1980198015555555404c00000001f9f9f9f9f9f80001e1e1e1e19801980155555555848cc,0x1fff9fff9e1e1e1e199999999980198015555555504bff99ff99f9f9f9f9e1e1e1e1980198015555555504aac,0x1ffff9801fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404fffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e19999999998019801555555540510c,0x1ffff9801fffe0001ff55ff55e1e1e1e1999999995555555404dffff5555fffe0001ff55ff55e1e1e1e199999999980198015555555404eec,0x1ffff5555fffe0001ff99ff99e1e1e1e199999999980198015555555404fffffe1e1fffe0001ff55ff55e1e1e1e199999999980198015555555404eec,0x1ffffe1e1fffe0001ff99ff99e1e1e1e199999999980198015555555404e00000001ffff9801fffe0001ff99ff99e1e1e1e1999999995555555404cec,0x1ffff5555fffe0001ffe1ffe1e1e1e1e199999999980198015555555404fffff5555fffe0001ff99ff99fe01fe01e1e1e1e1980198015555555404eec,0x1ffffffe1fffe0001e1e1e1e199999999980198015555555404dffff9801fffe0001ffe1ffe1e1e1e1e1999999995555555404ccc,0x1ffffe1e1ffff5555fe01fe01e1e1e1e199999999980198015555555404fffff9801ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff55ffff5555fffe0001e1e1e1e199999999980198015555555404ffffffe01ffff5555fffe0001e1e1e1e199999999980198015555555404eec,0x1fffffe01ffff9801fffe0001e1e1e1e19999999955555554041ffffe1e1ffff9801fe01fe01e1e1e1e1999999995555555404ccc,0x155551001f43ffffdd55ffff9801fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x198019801555555546667ffffe21ffff5555fe01fe01e1e1e1e199999999980000015555555404ccc,0x1f9f9f9f9e1e1e1e199980001980198015555555584bf9f9e1e1e1e1e1e199999999980198015555555584aac,0x1ffe1ffe1e1e1e1e19999999999980001980198015555555504c00000001ff99ff99e1e1e1e199980001980198015555555504acc,0x1ffff5541fffe0001fe01fe01e1e1e1e1999999995555555404dffff9801fe01fe01e1e1e1e199999999999800015555555404ccc,0x1fffffe01fffe0001e1e1e1e199999999555555555541554004dffff9999fffe0001fe01fe01e1e1e1e199999999555555555541554004eec,0x1ffff5541fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995555555404e00000001fff9fff9fe01fe01e1e1e1e199999999555555555541554104cec,0x667e667ff23ffff5555fffe0001fff9fff9ffe1ffe1fe01fe01e1e1e1e199999999555555540510c,0x1ffff9981fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e199999999998199815555555404eec,0x1ffffe1e1ffff5555ffe1ffe1fe01fe01e1e1e1e1999999995555555404fffff9999ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e199999999555555540510c,0x1ffffffe1ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff5555fffe0001ffe1ffe1e1e1e1e1999999995555555404eec,0x1ffe1ffe1fe01fe01e1e141419999999955555555041ffffddddffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e199999999555555540510c,0x1ffffff55ffff5555fffe0001ffe1ffe1e1e1e1e1999999995555555404fffff5555fffe0001ffe1ffe1fe01fe01e1e141419999999955555554040ec,0x1ffe15541fe01fe01e1e1e1e1999999995555555504bfffffff5ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffe1ffe1fe01fe01e1e1e1e1999999999999818155555555041fffffe01ffff9999fffe0001ffe1ffe1e1e1e1e1999999995555555404eec,0x1ffe1fe01e1e1e1e19999999955555555049ffe1ffe1e1e1e1e1999999999999980155555555040ac,0x1ffff5555ffe00001fe01fe01e1e1e1e1999999995555555404c000000000000000000000000000000000000000155555541f42cc,0x1ffff5555fffe0001fe01fe01f555f555e1e1e1e19999999804dfffffe01fffe0001ffe00001e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001f555f555e1e1e1e1999999995555555404c0000000000000001f5540001e1e1e1e19999999955555555848cc,0x1ffff9999fffe0001fe01fe01f999f999e1e1e1e15555555404dffff5555fffe0001fe01fe01f999f999e1e1e1e1999999995555555404eec,0x1f9980001e1e1e1e19999999955555555849ffffe1e1fffe0001fe01fe01f999f999e1e1e1e1999999995555555404eec,0x1ffffe001fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995555555404e00000001fffffe01fffe0001f999f999e1e1e1e1999999995555555404cec,0x1ffffe001ffff9999fe01fe01e1e1e1e1999999995555555404dffffe001ffff5555fe01fe01e1e1e1e1999999995555555404ccc,0x155554001f43fffffe01ffffe001fffe0001e1e1e1e19999999955555554040cc,0x1f5555555e1e1e1e199999999846000000019999800155555555e446c,0x1ffffe1e1ffff9999ffff5555fe01fe01e1e1e1e1999999995555555404e00000000000000000000000000000001f9999999e1e1e1e155555555846ec,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955551110041fffffe01ffff9999ffff5555fffe0001e1e1e1e1999999995555555404eec,0x1ffff1111fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01fe019801e1e1e1e19999999955555554040ec,0x1ffff5555fe01fe01e1e1e1e1999999995555555555554140041ffffff55ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404eec,0x1fffff9f9ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404e00000001ffffe1e1ffff5555fe01fe01e1e1e1e19999999955554140040ec,0x1ffffffe1ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404e00000001ffff5555fe01fe01e1e1e1e1999999999999818155555554040ec,0x1ffff4141fe01fe01e1e1e1e1999999995555555404bffff5555fe01fe01fe01e001e1e1e1e19999999955555554040cc,0x1fffffe01ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404e00000001fffffe01ffffe1e1ffff5555e1e1e1e1999999995555555404cec,0x1ffff4141fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e19999999955554140040cc,0x1fffffe01ffff5555fffe0001e1e1e1e19999999955555400041ffffff55fffffe01ffff5555fffe0001e1e1e1e1999999995555555404eec,0x1fffffe01ffff5555fffe0001e1e1e1e1999999999999980155555554041ffffff99fffffe01ffff5555fffe0001e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955555400041ffffffe1fffffe01ffff5555fffe0001e1e1e1e1999999995555555404eec,0x1ffff5401fffe0001fe01fe01e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e1999999999999980155555554040ec,0x1fffffe01ffffddddffff5555fffe0001e1e1e1e1999999995555555404fffffe1e1ffffddddffff5555fe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01fe01dc01e1e1e1e19999999955555554049ffffff55ffffddddfffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffff9999fffe0001fe01fe01e1e1e1e1999911115555555404c0000000000000001f9f9f1f1e1e1e1e19999999955555555848cc,0x1ffff5555fe01fe01e1e1e1e1999999999998000155555554041ffff5555fffe0001ff99ff11fe01fe01e1e1e1e1999999995555555404aec,0x1e1ebebff23ffffddddfffe0001fe01fe01e1e1e1e199999999999911115555555404eec,0x1ffe1ff41e1e1e1e1999999995555555504800000001f9f9d9d9e1e1e1e1555555558468c,0x1fffffe01fffe0001e1e1e1e1e1e14141999999995555555404dffffe1e1fffe0001fe01fe01e1e14141999999995555555404ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1ebebe023fffffe01fffe0001fe01fe01e1e1e1e1e1e14141999999995555555404eec,0x1ffff5555fffe0001fe01fe01f9f9d9d9e1e1e1e1999999995555555404800000001ffff5555fffe0001fe01fe01f9f9d9d9e1e1e1e155555554046ec,0x1ffff5555fffe0001ffe1ff41fe01fe01e1e1e1e1999999995555555404a00000001ffff5555fffe0001ffe1ff41e1e1e1e19999999955555554048ec,0x1ffffff55fffe0001fe01fe01e1e1e1e1e1e14141999999995555555404e00000001ffffe1e1ffff5555fe01fe01e1e14141999999995555555404cec,0x1fffffe01fffe0001fe015401e1e1e1e1999999995555555404dffff5555fffe0001fe01fe01e1e1e1e1999999999999991155555554044ec,0x1ffff5555fe01fe01fe000001e1e1e1e19999999955555554041ffff5555fffe0001ff99dd99fe01fe01e1e1e1e1999999995555555404aec,0xaaabfffe00015555e23ffffff55fffe0001fe01fe01fe015401e1e1e1e1999999995555555404eec,0x1bbbbffff9999999955555554aaabffffc280000000000000000aaabfffe00015555f228c,0x5555ffff4444cccce910000000088899999d224b,0x5555ffff4444ccccf910000000088899999f224b,0x1ebebffffe1e1e1e19999999955555555829dddddddd9999999955555554aaabffffc288c,0xaaabfffea0a1e1e1f23ebebffffe1e1e1e19999999955555554aaabffff82aac,0x1f9f9f9f9e1e1e1e19999999955555554aaabffff82bf5f5f5f5e1e1e1e19999999955555554aaabffff82aac,0x1feabfffffe01fe01e1e1e1e19999999955555554aaabffff02c0000000000000000000000018181818155555554aaabffffe26cc,0x5555ffff5500ff00f91aaabfffeaa01fe017224b,0x1ff99ff99fe01fe01e1e1e1e19999999955555554aaabffff02dff55ff55fe01fe01e1e1e1e19999999955555554aaabffff02ccc,0x1ffe1ffe1fe01fe01e1e1e1e19999999955555554aaabffff02c0000000000000000000000019801980155555554aaabffffe26cc,0xaaabfffeaaaa0000f23e001e0019999999955555554aaabffffc288c,0x1ffff5555fffe0001fe01fe01e1e1e1e199999998aaabfffe02c00000000000000000000000000000000aaabfffeaaaa0001f22cc,0x155540000aaabfffff25ffff5555fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x19998000155555554aaabffffe27ffff9999fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1e1e000019999999955555554aaabffffc29ffffe1e1fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1fffffe01fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02e00000001fffffe01fffe0001e1e1e1e19999999955555554aaabfffe02cec,0x155540000aaabfffe00015555e23fe000001e1e1e1e19999999955555554aaabffff82aac,0x155540000aaabfffe88899999d22000000015554000088899999d226c,0x1dddd999955555554aaabffffc26000000015554000088899999f226c,0x1dddd99999999999955555554aaabffffc29dddd99995555555555540000aaabffffc288c,0x1ebebffffe1e1e1e199999999555555555554000182a00000000000000000000000111100000aaabfffff24ac,0x141400000aaabfffff25f5f5e1e1e1e1e1e19999999955555554aaabffff82aac,0x155540000aaabfffeaa01fe01723f9f9f9f9e1e1e1e1999999995555555555540000aaabffff82ccc,0x1ff55fe01e1e1e1e1999999995555555555540000aaabffff02c00000001ff55fe01e1e1e1e19999999955555554aaabffff02acc,0x154000000aaabfffff25ff55fe01fe01fe01e1e1e1e19999999955555554aaabffff02ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955540000aaabfffe02e0000000000000000000000000000000155540000aaabfffeaaaa0000f22ec,0x1fdfdf9f9e1e1e1e1dddd999955555555849fffffe01fffe0001e1e1e1e1999999995555555555540000aaabfffe02eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1dddd99995555555404dffff5555fffe0001fe01fe01e1e1e1e1dddd99995555555404ccc,0x1f5f5e1e1e1e1e1e1dddd999955555555849fffffe01fffe0001e1e1e1e1dddd99995555555404aac,0x1ff55fe01e1e1e1e1dddd999955555555049fdfdf9f9e1e1e1e1dddd9999555555555554000184aac,0x1ffff5555fe01fe01e1e1e1e1dddd9999555555555554000004c00000001ff55fe01e1e1e1e1dddd9999555555555554000104acc,0x1fffffe01fffe0001e1e1e1e1dddd9999555555555554000004dffff5555fffe0001fe01fe01e1e1e1e1dddd99995554000004ccc,0x1fdfdf9f9e1e1e1e19999999955555555849f9f9f9f9e1e1e1e1dddd9999555555558488c,0x1dddc00019999999955555555c47ffff5555fffe0001fe01fe01e1e1e1e1dddd9999999999995555555404eec,0x1f5f5e1e1e1e1e1e1dddd9999999999995555555584bffffe1e1fffe0001fe01fe01e1e1e1e1dddd9999999999995555555404eec,0x1fdfdf9f9e1e1e1e199999999555555555554000184bf9f9f9f9e1e1e1e1dddd9999555555555554000184aac,0x1ff11fe01e1e1e1e199999999555555555554000104a00000000000000000000000155540000eeeffffff22ac,0x1f5f5e1e1e1e1e1e1dddddddd999999995555555584bff55fe01e1e1e1e199999999555555551110000104aac,0x1fdfdfdfde1e1e1e199999999555555555554000184bf9f9f9f9e1e1e1e1dddddddd555555555554000184aac,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd555555555554000004fffff5555fffe0001fe01fe01e1e1e1e1dddddddd999999995554000004eec,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999555555555554000004fffffddddfffe0001fe01fe01e1e1e1e199999999555555555554000004eec,0x1f5f5e1e1e1e1e1e199999999555555540a0a1e1f822000000000000000000000000000000000a0a1e1ff22ac,0x1fdfdf9f9f5f5e1e1e1e1e1e1999999995555555584bf9f9f9f9f5f5e1e1e1e1e1e1999999995555555584aac,0x1ff99ff99fe01fe01f5f5e1e1e1e1e1e1999999995555555504c000000000000000000000000000000019191818155555555e44cc,0x1ffff5555fffe0001fe01fe01f5f5e1e1e1e1e1e19999999804dffff5555fe01fe01f5f5e1e1e1e1e1e1999999995555555404ccc,0x1f5f40001e1e1e1e19999999955555555849ffff9999fffe0001fe01fe01f5f5e1e1e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001fe01fe01f5f5e1e1e1e1e1e1999999995555555404e00000001fffffe01fffe0001f5f5e1e1e1e1e1e1999999995555555404cec,0x1ff55fe01f5f5e1e1e1e1e1e1999999995555555504a000000000000000000000001555400000a0a1e1ff22ac,0x1d9d999995555555555540001c460000000155540000bebffffff226c,0x1ffff5555fe01fe01f5f5f5f5e1e1e1e1999999995554000004c00000001ff41fe01e1e1e1e199999999555555555554000104acc,0x1ff55fe01f9f9f9f9e1e1e1e199999999555555555554000104c00000001ff55fe01f9f9f9f9e1e1e1e1999999995555555504acc,0x1ffff5555fe01fe01f9f9f9f9e1e1e1e199999999555555555554000004e00000001fff9fff9fe01fe01e1e1e1e199999999555555555554000104cec,0x1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1555555555554000004fffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999995554000004eec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555555554000004ffffff9f9fffe0001fe01fe01e1e1e1e199999999555555555554000004eec,0x1ff55fe01e1e1e1e19999999955555555555554010400000000000000001d5d581819999999955555555c46ac,0x1ffff9999fffe0001ff55fe01e1e1e1e1999999995555555404dffff5555fffe0001ff55fe01e1e1e1e1999999995555555404ccc,0x1ffff5555ff55fe01e1e1e1e199999999555555555554000004dffffe1e1fffe0001ff55fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1999999995555555555540000041ffff5555fffe0001ff55fe01e1e1e1e1999999995554000004ccc,0x1ff540001fe01fe01e1e1e1e1999999995555555504bffff5555fffe0001ff55fe01fe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555ff55ff55fe01fe01e1e1e1e1999999995554000004c000000000000000000000001dd9999995555555555540001c46cc,0x1fffffe01fffe0001ff55ff55e1e1e1e199999999555555555554000004fffff5555fffe0001ff55ff55fe01fe01e1e1e1e1999999995554000004eec,0x1dd55dd559999999955540001c47ffffff55fffe0001fe01fe01e1e1e1e199999999555555555554000004eec,0x1ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e1999999995554000004e00000001ffff9801fe01fe01e1e1e1e199999999555555555554000004cec,0x1ffffffe1fffe0001fe01fe01e1e1e1e199999999555555555554000004ffffffe01fffe0001ffe1ffe1e1e1e1e199999999555555555554000004eec,0x1ffffddddffff5555fe01fe01e1e1e1e199999999555555555554000004e000000000000000000000001f555e001e1e1e1e19999999955555555848ec,0x1ffffe1e1ffff5555fe01fe01e1e1e1e1999999995554000004dffffff55ffff5555fe01fe01e1e1e1e199999999555555555554000004eec,0x1fffffe01ffff5555fe01fe01e1e1e1e1999999995554000004c00000001fffffe01ffff5555e1e1e1e1999999995554000004acc,0x1ffffddddffff5555fffe0001fe01fe01e1e1e1e1999999995554000004e00000001fffffe01ffff5555fffe0001e1e1e1e1999999995554000004cec,0x1ffff9999ffff5555fe01fe01e1e1e1e199999999555555555554000004fffffff55ffff5555fffe0001fe01fe01e1e1e1e1999999995554000004eec,0x1fffffe01ffff5555fe01fe01e1e1e1e199999999555555555554000004e00000001fffffe01ffff5555e1e1e1e199999999555555555554000004cec,0x1555400006667fffff21fffffe01ffff9999e1e1e1e199999999555555555554000004ccc,0x1ff55fe01e1e1e1e199999999999800015555555504a0000000000000001dddd55559999999955540001c46ac,0x1ffff5555fe01fe01e1e1e1e199999999999800015554000004c00000001ff99fe01e1e1e1e199999999555555555554000104acc,0x1f5f55555e1e1e1e199999999555400018480000000000000001555400001e1ffffff208c,0x1ffe1fe01e1e1e1e199999999555555555554000104a00000001f9f99999e1e1e1e15555555555540001848ac,0x1ffffff55fffffe01fffe0001e1e1e1e199999999555555555554000004e00000001fffffe01e1e1e1e1e1e0000199999999555555555554000004cec,0x1ff555555fe01fe01e1e1e1e1999999995554000104bffffffe1fffffe01fffe0001e1e1e1e199999999555555555554000004eec,0x1fffffe01ffffe1e1ffff9999fe01fe01e1e1e1e1999999995555555404e00000001fffffe01ffffe1e1ffff9999e1e1e1e1999999995555555404cec,0x1ffff9999fffe0001fe01fe01e1e1e1e1999999995555555555554140041fffffe01ffffe1e1ffff9999fffe0001e1e1e1e1999999995555555404eec,0x1ffff8181fffe0001fe01fe01e1e1e1e1999999995555555404dffff9999fffe0001fe01fe01e1e1e1e19999818155555554040cc,0x1ffffffe1fffffe01ffff9999fffe0001e1e1e1e1999999995555555404e00000001fffffe01ffff9999fffe0001e1e1e1e19999980155555554040ec,0x1fffffe01fffe0001e1e1e1e199999999555555555555111004dffff9801fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1e1e7e7ff23fffffe01fffff9f9ffff9999fffe0001e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001e1e1e1e1e1e18181999999995555555404dffffe1e1fffe0001fe01fe01e1e18181999999995555555404ccc,0x1ffff9999fffe0001ff55dd55fe01fe01e1e1e1e1999999995555555404bffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1e7e7e022ec,0x6667fffe44455555f237777ffff555555546667ffffe266c,0x1999ffff800066667c8e667fffe00019999d224a,0x1e7e7ffffe1e1e1e19999999955555555829dddddddd99999999555555546667ffffc288c,0x6667fffe6061e1e1f23e7e7ffffe1e1e1e199999999555555546667ffff82aac,0x1f9f9f9f9e1e1e1e199999999555555546667ffff82bf5f5f5f5e1e1e1e199999999555555546667ffff82aac,0x6667fffe6601fe01723fe67fffffe01fe01e1e1e1e199999999555555546667ffff02ccc,0x1ff55ff55fe01fe01e1e1e1e199999999555555546667ffff02c000000000000000000000000000000006667fffe6601fe01f22cc,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555546667ffff02dff99ff99fe01fe01e1e1e1e199999999555555546667ffff02ccc,0x6667fffe66660000f23e001e00199999999555555546667ffffc288c,0x1ffff5555fe01fe01e1e1e1e199999999555555546667fffe02c000000000000000000000000000000006667fffe66660001f22cc,0x1ffff9999fffe0001fe01fe01e1e1e1e199999999555555546667fffe02fffff5555fffe0001fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555546667fffe02e0000000000000000000000000000000199980001555555546667ffffe26ec,0x1fffffe01fffe0001e1e1e1e199999999555555546667fffe02c0000000000000001e1e0000199999999555555546667ffffc28cc,0x1fe000001e1e1e1e199999999555555546667ffff82bfffffe01fffe0001fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1111000006667fffff25dddd555599999999555555546667ffffc288c,0x1e7e7ffffe1e1e1e199999999999800015555555582a0000000199980001555555546667fffe00019999c22ac,0x181800001555555546667ffffe27f9f9e1e1e1e1e1e199999999555555546667ffff82aac,0x199980001555555546667fffe6601fe01623f9f9f9f9e1e1e1e19999999999980001555555546667ffff82ccc,0x1ff99fe01e1e1e1e19999999999980001555555546667ffff02c00000001ff99fe01e1e1e1e199999999555555546667ffff02acc,0x198000001555555546667ffffe27ff99fe01fe01fe01e1e1e1e199999999555555546667ffff02ccc,0x199980001555555546667fffe66660000e23ffe1ffe1fe01fe01e1e1e1e19999999999980001555555546667ffff02eec,0x1fffffe01fffe0001e1e1e1e19999999999980001555555546667fffe02fffff5555fe01fe01e1e1e1e19999999999980001555555546667fffe02eec,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddd5555999999995555555404e00000001ffff9999fffe0001fe01fe01e1e1e1e1dddd55555555555404cec,0x19998000155555554eeefffffe23fffffe01fffe0001e1e1e1e1dddd5555999999995555555404ccc,0x1ff11fe01e1e1e1e199999999999800015555555504a0000000000000001dddd55559999999911100001c46ac,0x1ffff5555fe01fe01e1e1e1e199999999999800011110000004c00000001ff99fe01e1e1e1e199999999555555551110000104acc,0x1f9f9f9f9e1e1e1e1dddddddd999800015555555584bf9f9e1e1e1e1e1e1dddddddd999999995555555584aac,0x1ff99fe01e1e1e1e1dddddddd999999995555555504bfdfdfdfde1e1e1e199999999999800015555555584aac,0x1fff5fff5fe01fe01e1e1e1e199999999999800015555555504dffffddddfe01fe01e1e1e1e199999999999800015555555404ccc,0x6061e1ff23ffff5555fe01fe01f5f5f5f5e1e1e1e1999999999998000004ccc,0x151514141f43f9f9e1e1e1e1e1e1999999995555555406061e1f822ac,0x1ff99ff99fe01fe01f9f9e1e1e1e1e1e1999999995555555504dff55ff55fe01fe01f9f9e1e1e1e1e1e1999999995555555504ccc,0x1fff9ffe1fe01fe01f9f9e1e1e1e1e1e1999999995555555504dffe1ffe1fe01fe01f9f9e1e1e1e1e1e1999999995555555504ccc,0x1ffff9999fffe0001fe01fe01f9f9e1e1e1e1e1e15555555404dffff5555fe01fe01f9f9e1e1e1e1e1e1999999995555555404ccc,0x1f9f80001e1e1e1e19999999955555555849ffff9999fffe0001fe01fe01f9f9e1e1e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001fe01fe01f9f9e1e1e1e1e1e1999999995555555404e00000001fffffe01fffe0001f9f9e1e1e1e1e1e1999999995555555404cec,0x1ff99fe01f9f9e1e1e1e1e1e1999999995555555504a0000000000000001999800015555555406061e1fe22ac,0x1fff9ffe1fe01fe01e1e1e1e199999999999800015555555504dff99fe01fe01fe01f9f9e1e1e1e1e1e1999999995555555504ccc,0x1d5d555559999999999980001c4799980001555555547e7fffffe226c,0x1ff99fe01f9f9f9f9e1e1e1e1999999995555555504bff81fe01e1e1e1e199999999999800015555555504aac,0x1fff9fff9fe01fe01e1e1e1e199999999999800015555555504dff99fe01f9f9f9f9e1e1e1e199999999999800015555555504ccc,0x1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1999800015555555404fffff5555fe01fe01f9f9f9f9e1e1e1e199999999999800015555555404eec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999999800015555555404ffffff9f9fffe0001fe01fe01e1e1e1e199999999999800015555555404eec,0x1ff99fe01e1e1e1e1999999995555555555115401043ffe1ffe1ff55ff55e1e1e1e199999999999800015555555504ccc,0x1ffff9999fffe0001ff99fe01e1e1e1e1999999995555555404dffff5555fffe0001ff99fe01e1e1e1e1999999995555555404ccc,0x1fff9ffe1ff99fe01e1e1e1e199999999999800015555555504dffffe1e1fffe0001ff99fe01e1e1e1e1999999995555555404ccc,0x1ffff9999ff99fe01e1e1e1e199999999999800015555555404dffff5555ff99fe01e1e1e1e199999999999800015555555404ccc,0x1fffffe01fffe0001e1e1e1e1999999999998000155555554041ffff9999fffe0001ff99fe01e1e1e1e1999800015555555404ccc,0x1ffff5555fffe0001ff99fe01fe01fe01e1e1e1e1999999995555555404e00000000000000000000000000000000000000000000000155115401f42ec,0x1ffe1ffe1ff99fe01e1e1e1e199999999999800015555555504c00000001ff980001fe01fe01e1e1e1e1999999995555555504acc,0x1ffff9999fffe0001ffe1ffe1fe01fe01e1e1e1e1999800015555555404fffff5555ffe1ffe1fe01fe01e1e1e1e199999999999800015555555404eec,0x1ffffffe1fffe0001fe01fe01e1e1e1e199999999999800015555555404ffffffe01fffe0001ffe1ffe1e1e1e1e199999999999800015555555404eec,0x1ffffddddffff5555fe01fe01e1e1e1e199999999999800015555555404e000000000000000000000001f999e001e1e1e1e19999999955555555848ec,0x1ffff9999ffff5555fe01fe01e1e1e1e199999999999800015555555404fffffff55ffff5555fe01fe01e1e1e1e199999999999800015555555404eec,0x1fffffe01ffff5555fe01fe01e1e1e1e199999999999800015555555404e00000001fffffe01ffff5555e1e1e1e199999999999800015555555404cec,0x1ffffe1e1ffff9999fe01fe01e1e1e1e199999999999800015555555404e00000001fffffe01ffff9999fffe0001e1e1e1e1999800015555555404cec,0x199980001555555541e1fffffe21fffffe01ffff9999e1e1e1e199999999999800015555555404ccc,0x1f9f99999e1e1e1e19998000155555555849f5f55555e1e1e1e199999999999800018488c,0x1ffe1fe01e1e1e1e199999999999800015555555504bff99fe01e1e1e1e1e1e00001999999995555555504aac,0x1ffffffe1fffffe01fffe0001e1e1e1e199999999999800015555555404e00000001fffffe01e1e1e1e1e1e0000199999999999800015555555404cec,0x1fffffe01ffffe1e1fffe0001e1e1e1e1999999999999980155555554041ffffff99fffffe01ffffe1e1fffe0001e1e1e1e1999999995555555404eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999999998015555555404000000001fffffe01ffffe1e1fffe0001e1e1e0019999999955555554040ec,0xaaaabebff23ffffe001fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1ddddd9d955555555c4555554140aaaabebff224c,0x1ff55ff41e1e1e1e1999999995555555504800000001ddddd9d95555555555554141c468c,0x1fffffe01fffe0001e1e1e1e199999999555555555555414004c00000001ff55ff41e1e1e1e199999999555555555555414104acc,0x1ffffe1e1fffe0001fe01fe01e1e1e1e19999999955555554aaaabebe023fffffe01fffe0001fe01fe01e1e1e1e199999999555555555555414004eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1ddddd9d9999999995555555404600000001ffffe1e1fffe0001fe01fe01e1e1e1e1ddddd9d955555554044ec,0x1fffff5f5fffe0001fe01fe01e1e1e1e1999999995555414004dffffe1e1fffe0001ff55ff41e1e1e1e19999999955555554048cc,0x1ffffffe1fffe0001fe01fe01e1e1e1e199999999555555555555414004ffffff9f9fffe0001fe01fe01e1e1e1e199999999555555555555414004eec,0x66667e7ff23fffffe01fffff9f9ffffe1e1fffe0001e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001e1e1e1e199999999999981815555555404c000000000000000000000001999981815555555466667e7fe22cc,0x1fffff9f9fffe0001fe01fe01e1e1e1e199999999999981815555555404fffffe1e1fffe0001fe01fe01e1e1e1e1999999995555555466667e7e022ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1999999999999998155555554045ffffffe1fffe0001fe01fe01e1e1e1e199999999999981815555555404eec,0x14155555e23ffffe1e1fffe0001ff99f999fe01fe01e1e1e1e1999999995555555404aec,0x14155555f23e1ffffe14155555e2248,0x1e1ffffe18199999d22000000018199999d2248,0x1e1ffffe18199999f22000000018199999f2248,0x1f9f9f9f9e1e1e1e199999999555555541e1fffff82a0000000000000000000000001e1ffffe0001e1e1b22ac,0x1ff55ff55fe01fe01e1e1e1e199999999555555541e1fffff02c000000000000000000000000000000001e1ffffe1e01fe01722cc,0x1e1ffffe1e1e0000f23ff99ff99fe01fe01e1e1e1e199999999555555541e1fffff02ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1ffffe02e00000000000000000000000000000000000000001e1ffffe1e1e0001f22ec,0x1ffffe1e1fffe0001fe01fe0199999999555555541e1ffffe02dffff9999fffe0001fe01fe01e1e1e1e199999999555555541e1ffffe02eec,0x1fffffe01fffe0001e1e1e1e199999999555555541e1ffffe02dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1ffffe02eec,0x1e1e000019999999814155555c23fffffe01fffe0001fe01fe01e1e1e1e199999999555555541e1ffffe02eec,0x1e1e00001999999995555555418199999c2200000001e1e000015555555418199999c228c,0x1f9f99999e1e1e1e1555555541e1fffff829f5f55555e1e1e1e1999999981e1fffff8288c,0x1ffe1fe01e1e1e1e199999999555555541e1fffff02bf9f99999e1e1e1e199999999555555541e1fffff82aac,0x1fffffe01fffe0001e1e1e1e1e1e0000199999999555555541e1ffffe02fffffe1e1fffe0001fe01fe01e1e0000199999999555555541e1ffffe02eec,0x1fff5ff55fe01fe01f5f55555e1e1e1e19999999904a00000001f9f9f9f9f5f55555e1e1e1e199999999848ac,0x1ffffe1e1fe01fe01f5f55555e1e1e1e19999999804bffff9999fffe0001fe01fe01f5f55555e1e1e1e19999999804ccc,0x1fffffe01fffe0001f5f55555e1e1e1e19999999804bffffe1e1fffe0001fe01fe01f5f55555e1e1e1e19999999804ccc,0x1ff55ff55fe01fe01f5f55555e1e1e1e19999999904bfffffe01fffe0001fe01fe01f5f55555e1e1e1e19999999804ccc,0x1fffffe01fffe0001fe01fe01f5f55555e1e1e1e1999999995555555404e00000001fffffe01fffe0001f5f55555e1e1e1e1999999995555555404cec,0x1ffe1fe01f5f55555e1e1e1e19999999904800000001f9f99999f5f55555e1e1e1e18468c,0x1fffffe01fffe0001f5f55555e1e1e1e1e1e000019999999804dffffe1e1fffe0001fe01fe01f5f55555e1e000019999999804ccc,0x1ffff5555fffe0001fe01fe01f9f99999e1e1e1e15555555404c00000001ff55ff55fe01fe01f9f99999e1e1e1e15555555504acc,0x1fffffe01fffe0001f9f99999e1e1e1e15555555404bffffe1e1fffe0001fe01fe01f9f99999e1e1e1e15555555404ccc,0x1ffff5555fffe0001fe01fe01f9f99999e1e1e1e1999999995555555404e00000001fffffe01fffe0001fe01fe01f9f99999e1e1e1e15555555404cec,0x1fffffe01fffe0001f9f99999e1e1e1e1999999995555555404dffffe1e1fffe0001fe01fe01f9f99999e1e1e1e1999999995555555404eec,0x1ffffe1e1fffe0001fe01fe01f9f99999e1e000015555555404c0000000000000001ffe1fe01f9f99999e1e1e1e155555555048cc,0x1ffe1fe01f9f9f9f9e1e1e1e1999999995555555504bfffffe01fffe0001f9f99999e1e1e1e1e1e000015555555404ccc,0x1ffff5555fffe0001ffe1fe01e1e1e1e1999999995555555404dfffffe01fffe0001f9f9f9f9e1e1e1e1e1e00001999999995555555404eec,0x1ffffe1e1fffe0001ffe1fe01e1e1e1e1999999995555555404dffff9999fffe0001ffe1fe01e1e1e1e1999999995555555404ccc,0x1fffffe01fffe0001e1e1e1e1e1e000019999999955555554041ffffe1e1fffe0001ffe1fe01e1e00001999999995555555404ccc,0x1fffffe01ffffe1e1fffe0001e1e00001999999995555555404dffff5555fffe0001ffe1fe01fe01fe01e1e1e1e1999999995555555404eec,0x1fffffe01fffe0001e1e1e1e1dddddd999999999955555554047fffffe01ffffe1e1e1e1e1e1e1e00001999999995555555404ccc,0x1ffffff55fffe0001e1e1e1e199999999555555555555540004dfffffe01fffe0001f5f5f5e1e1e1e1e19999999955555554048cc,0x1fffffe01fffe0001e1e1e1e19999999955555554666667fe023fffffe01fffe0001e1e1e1e1999999995555555555555510042cc,0x1fffffe01fffe0001f9f9f9e1e1e1e1e19999999955555554049fffffe01fffe0001e1e1e1e1dddddd559999999955555554046cc,0x1ffffffe1fffe0001e1e1e1e199999999999998015555555404c00000001ffffff99fffe0001e1e1e1e1999998015555555404acc,0x1fffffe01fffe0001e1e1e1e199999999555555541e1e1ffe023fffffe01fffe0001e1e1e1e1999999995555555555555540042cc,0x1fffffe01fffe0001f9f9f999e1e1e1e19999999955555554049fffffe01fffe0001f5f5f555e1e1e1e19999999955555554048cc,0x1fffffe01fffe0001e1e1e1e199999999555555555555540004c0000000000000001f5f5f5e1e1e1e1e19999999955555555848cc,0x1f9f9f9e1e1e1e1e19999999955555555848000000000000000000000000666667fff228c,0x1fffffe01fffe0001ff555555e1e1e1e1999999995555555404c00000000000000000000000000000000000000001e1e1ffff22cc,0x1ffff5555fffe0001ff999999fe01fe01e1e1e1e1999999995555555404ffffffe01fffe0001ff555555fe01fe01e1e1e1e1999999995555555404eec,0x155414141f43ffffe1e1fffe0001ff999999fe01fe01e1e1e1e1999999995555555404eec,0x1ffff9999fffe0001ffe1e1e1fe01fe01e1e1e1e1999999995555555404e00000001ffff5555ffe1e1e1fe01fe01e1e1e1e1999999995555555404cec,0x1ffffff55ffff5555fe01fe01fe000001e1e1e1e1999999995555555404fffffddddffff5555fe01fe01fe000001e1e1e1e1999999995555555404eec,0x1fffffe01ffff5555fe01fe01fe000001e1e1e1e1999999995555555404fffff9999ffff5555fe01fe01fe000001e1e1e1e1999999995555555404eec]
def g10u2p4 := TailArchive.packed 8 1372 #[0x1e1e0001f215f5f5f5f555555541e181e19e206c,0x1fffffe01fffe0001e1e1e1e19d9d9d9d99999999555555541414141402fffff5555fffe0001fe01fe01e1e1e1e19d9d9d9d999999981414141402eec,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999981010101002c000000000000000000000000000000000000000010100001f22cc,0x1ffff5555fffe0001fe01fe01e1e1e1e1dddddddd999999981414141402e00000001fffffe01fffe0001e1e1e1e199999999555555541010101002cec,0x1f9f9f9f9999999994141414014141415829fffffe01fffe0001e1e1e1e1dddddddd99999999555555541414141402eec,0x1ffff4141fffe0001fe01fe01e1e1e1e1999999981414141402c00000001ffff4141fe01fe01e1e1e1e1999999981414141402acc,0x1ffe1ffe1fe01fe01f9f9f9f999999999555555541414141502dfffffe01fffe0001e1e1e1e199999999414141401414141402ccc,0x1ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e1999999981414141402e00000001fff9fff9fe01fe01e1e1e1e199999999555555541414141502cec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555541414141402fffffe1e1fffe0001fe01fe01f9f9f9f999999999555555541414141402eec,0x1ffff5555fffe0001ff55ff55fe01fe01e1e1e1e1999999981414141402fffff5555fffe0001fe15fe15fe01fe01e1e1e1e1999999981414141402eec,0x1ffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541414141403000000001ffff5555fffe0001ff99ff99fe01fe01e1e1e1e1999999981414141402f0c,0x1ffffff99fffe0001fe01fe01e1e1e1e199999999555555541414141402ffffffe01fffe0001ff99ff99e1e1e1e199999999555555541414141402eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999980198001414141402e000000000000000000000001f9e1f9e1999999995555555414141415828ec,0x1fffffe01fffe0001e1e1e1e19999999998019801555555541414141402fffff9801fffe0001fe01fe01e1e1e1e199999999555555541414141402eec,0x1ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e1999999981414141402e00000000000000000000000000000000000000015541554014141415e24ec,0x19d9d99995555555414140001c27ffff5555fffe0001fe01fe01e1e1e1e19999999814141414020cc,0x1f9f9f9f9e1e1e1e199999999555555541414000182a00000001f5f5e1e1999999995555555414140001820ac,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999981414000002c00000001fe15fe01e1e1e1e199999999555555541414000102acc,0x1f5f5e1e1999999995555555414141415829fffffe01fffe0001e1e1e1e199999999555555541414000002ccc,0x1ffffe1e1ffff5555fe01fe01e1e1e1e1999999981414141402dffff9999ffff5555fffe0001fe01fe01e1e1e1e1999999981414141402eec,0x1fffffe01ffff5555fffe0001fe01fe01e1e1e1e1999999981414141402e00000001fffffe01ffff5555fffe0001e1e1e1e1999999981414141402cec,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e1999999981414141402fffffddddffff5555fffe0001fe01fe01e1e1e1e1999999981414141402eec,0x1fffffe01ffff9999fffe0001e1e1e1e199999999555555541414141402e00000000000000000000000000000000000000000000000014140001f22ec,0x1ffff5555fe01fe01e1e1e1e199999999999800001414141402c0000000000000001f9f9e1e1999999995555555414141415828cc,0x1fffffe01fffe0001e1e1e1e1999999995555555414141400022000000000000000000000000000000015555414014141415e24cc,0x1fffffe01fffe0001e1e1e1e199999999999998015555555414141414027ffffff99fffffe01fffe0001e1e1e1e199999999555555541414141402eec,0x1ff99ff99fe01fe01e1e1e1e1999999995f5f5f5e1414141502c000000000000000000000000000000000000000014141401f22cc,0x1c1c1c1df23fffffe01fffe0001e1e1e1e1999999995f5f5f5e1414141402ccc,0x1fffe1415fffe0001fe01fe01e1e1e1e199999999555555541818181802e00000000000000000000000000000000000000015d5d5d5c14141415e24ec,0x1fffffe01fffe0001e1e1e1e19999999955555554181818181414141402fffff5555fffe0001fe01fe01e1e1e1e199999998181818181414141402eec,0x1fffe1e01fffe0001fe01fe01e1e1e1e199999999555555541414141402e00000000000000000000000000000000000000015f555f5414141415e24ec,0x1ffff5555fffe0001ff99ff99fe01fe01e1e1e1e1999999981e1e1e1e1414141403000000001ffff5555fffe0001fe01fe01e1e1e1e1999999981e001e001414141402f0c,0x1ff99ff99fe01fe01e1e1e1e199999999555555541e1e00001414141502e000000000000000000000001f5f5e1e199999999555555541e1e1e1f828ec,0x1ffff5555fe01fe01e1e1e1e1999999981e1e00001414141402dfffe1415fe01fe01e1e1e1e199999999555555541e1e000002ccc,0x19f9f9e0199999999555555541e1e1e1f429ffff9e01fffe0001e1e1e1e199999999555555541e1e1e1e02ccc,0x1fffffe01fffe0001e1e1e1e1999999995d5d5d5d555555541818181802e00000000000000000000000000000001dddddddd5555555418181819c20ec,0x1ffff5555fffe0001fe01fe01e1e1e1e1dddddddd555555541818181802e00000000000000000000000000000000000000015d5d5d5c10101011e24ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd555555541818181802e00000001ffffddddfffe0001fe01fe01e1e1e1e1555555541818181802cec,0x1fffffe01fffe0001fe01fe01e1e1e1e1dddddddd555555541818181802e00000001fffffe01fffe0001e1e1e1e1dddddddd555555541818181802cec,0x1f9f9f9f9e1e1e1e1999999995555555418180001821fffffe01fffe0001e1e1e1e1dddddddd99999999555555541818181802eec,0x1ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1999999981818181802fffffe1e1fffe0001fe01fe01f9f9f9f999999999555555541818181802eec,0x1d9d9d9d95555555418181819c21fffffe01fffe0001f5f5f5f5e1e1e1e199999999555555541818181802eec,0x1ffff4141fffe0001fe01fe01e1e1e1e199999999555555541818181802e00000001ffff4141fe01fe01e1e1e1e199999999555555541818181802cec,0x1ffff8181fffe0001fe01fe01e1e1e1e1555555541818181802dfffffe01fffe0001e1e1e1e19999999955555555414141401818181802eec,0x1ffff9999fffe0001ff55ff55fe01fe01e1e1e1e1555555541818181802e00000001fffffe01fffe0001e1e1e1e181818181555555541818181802cec,0x1ffff5555fffe0001fe01fe01e1e1e1e198019801555555541818181802e0000000000000001ff55ff55e1e1e1e198019801555555541818181902aec,0x1fffffe01fffe0001e1e1e1e198019801555555541818181802dffff9801fffe0001fe01fe01e1e1e1e1555555541818181802ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e15555555418181818021ffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e19999999955555554181818180310c,0x1fe19fe01e1e1e1e199999999555555541818000102a00000001f9f9e1e1999999995555555418180001820ac,0x1ffff5555fe01fe01e1e1e1e199999999555555541818000002dffe1ffe1fe01fe01e1e1e1e199999999555555541818000102ccc,0x1f9f9e1e1999999995555555418181819829fffffe01fffe0001e1e1e1e199999999555555541818000002ccc,0x1fffe1819fe01fe01e1e1e1e199999999555555541818000002c00000001f9f9e1e1e1e1e1e199999999555555541818181982acc,0x1ffffe1e1ffff5555fe01fe01e1e1e1e199999999555555541818181802fffff9999ffff5555fffe0001fe01fe01e1e1e1e1555555541818181802eec,0x1ffffddddffff5555fffe0001fe01fe01e1e1e1e1555555541818181802ffffffe01ffff5555fffe0001e1e1e1e199999999555555541818181802eec,0x1ffffe1e1ffff9999fffe0001fe01fe01e1e1e1e1555555541818181802e0000000000000001f5f5e1e1e1e1e1e199999999555555541818181982aec,0x18180001f23fffffe01ffff9999fffe0001e1e1e1e1555555541818181802ccc,0x1999981815555555418181819c27fffffe01ffffe1e1fffe0001e1e1e1e199999999555555541818181802eec,0x1f9f99999e1e1e1e15555555418181819821f5f55555e1e1e1e199999998181818198288c,0x1fffffe01fffe0001e1e1e1e1999998015555555418181818027fffffe01fffe0001e1e1e1e1999999995555555418181800022cc,0x1fffffe01fffe0001e1e1e1e1999999995f5f5f5f555555541818181802ffffffe01fffe0001e1e1e1e1999999995d5d5d5d555555541e1e1e1e02eec,0x1fffffe01fffe0001e1e1e1e19f9f9f9f555555541818181802c0000000000000000000000019e019e015555555418181819426cc,0x1ffffe1e1fffe0001fe01fe01f9f9f9f999999999555555541e1e1e1e02ffffffe01fffe0001e1e1e1e1dddddddd555555541e1e1e1e1818181802eec,0x1fffffe01fffe1819fffe0001e1e1e1e199999999555555541e1e1e1e02fffff5555fffe0001fe19fe19fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1f9f9e1e199999999555555541e1e1e1f8280000000000000000000000001e1e1819f228c,0x1fffffe01fffe1e1ffffe0001e1e1e1e199999999555555541818181802e0000000000000001f9f9e1e199999999555555541e1e1e1e1818181982aec,0x1dddddddd555555541e1e000018181819c28000000015d5d5d5d555555541e1e0001e268c,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541818181802e0000000000000001f9f9f9f9e1e1e1e199999999555555541e1e0001820ec,0x1ffff5555fe01fe01e1e1e1e199999999555555541e1e00001818181802e00000001fffe1819fe01fe01e1e1e1e199999999555555541e1e000002cec,0x1f5f5e1e199999999555555541e1e1e1e1818181982a00000000000000015d5d5d5d555400001e1e1e1fe26ac,0x198019801555555541c1c1c1dc21fffffe01ffff9999fffe0001e1e1e1e1555555541e1e1e1e1818181802eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541c1c1c1c02e0000000000000000000000000000000000000000000000001c1c0001f22ec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541c1c1c1c02e00000001ffff9999fffe0001fe01fe01e1e1e1e1555555541c1c1c1c02cec,0x1e1e00001c1c1c1df21fffffe01fffe0001e1e1e1e199999999555555541c1c1c1c02ccc,0x1ffffe1e1fffe0001fe01fe01f9f9f9f9dddddddd555555541e1e1e1e02ffffffe01fffe0001e1e1e1e1dddddddd99999999555555541c1c1c1c02eec,0x1ffffe1e1fffe0001fe01fe01fdfdfdfd99999999555555541e1e1e1e02ffffffe01fffe0001f9f9f9f9e1e1e1e1dddddddd555555541e1e1e1e02eec,0x1ffff5555fffe0001ffddffddfe01fe01e1e1e1e199999999555555541e1e1e1e030000000000000000000000000000000000000000000000000000000001e1c1e1df230c,0x1dddddddd555555541e1e1819c21fffffe01ffff9999fffe0001e1e1e1e1dddddddd555555541e1e1e1e02eec,0x1e1e1c1df23fffffe01ffffddddfffe0001e1e1e1e199999999555555541e1e1e1e02eec,0x1fdfde1e1dddddddd99999999555555541e1e1e1f82a00000001fdfde1e199999999555555541e1e1e1f828ac,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999555555541e1e1e00020000000000000000000000001dddddddd99999999555555541e1e0001c20ec,0x1fffffe01fffe0001e1e1e1e1dddddc0199999999555555541e1e1e1e029fffffe01fffe0001e1e1e1e1dddddddd99999801555555541e1e1e1e020ec,0x1e1e1011f23dddddddd99999801555555541e1e1e1fc208c,0x1fffffe01fffe0001e1e1e1e199999999555555541414141402c0000000000000001f1f1e1e199999999555555541e1e1e1f828cc,0x1ffff5555fffe0001ff99ff99fe01fe01f5f5f5f5e1e1e1e1999999981e1e1e1e030000000000000000000000001f5f5f5f5e1e1e1e199999999555555541e181e198210c,0x1ffffe1e1ffff5555fe01fe01f5f5f5f5999999981e1e1e1e02dffffe1e1fffe0001ff99ff99fe01fe01f5f5f5f599999999555555541e1e1e1e0310c,0x1ffffe1e1fe01fe01f5f4000199999999555555541e1e1e1e02c0000000000000001f5f5f5f599999999555541401e1e1e1f820cc,0x1fffffe01fffe0001e1e1e1e1d9d9d9d9555555541e1e1e1e02dfffffe01f5f40001e1e1e1e199999999555555541e1e1e1e02ccc,0x1ff99ff99fe01fe01f5f5f5f599999999414141401e1e1e1f02dfffffe01fffe0001e1e1e1e1d9d9d9d999999999555555541e1e1e1e02eec,0x1ffff4141fffe0001fe01fe01f5f5f5f5999999981e1e1e1e02c00000001ffff4141fe01fe01f5f5f5f5999999981e1e1e1e02acc,0x1ff41ff41f9f9f9f999999999555555541e1e1e1f02bfffffe01fffe0001f5f5f5f599999999414141401e1e1e1e02ccc,0x1ffff4141fffe0001fe01fe01f9f9f9f999999999555555541e1e1e1e02e00000001ffff4141fe01fe01f9f9f9f999999999555555541e1e1e1e02cec,0x1ffff4141ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e02ffffffe01fffe0001f9f9f9f99999999955555555414141401e1e1e1e02eec,0x1ffff4141fe01fe01e1e1e1e199999999555555541e1e0000021ffff4141fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1fffffe01ffff4141e1e1e1e199999999555555541e1e1e1e02dffffff41ffff4141e1e1e1e199999999555555541e1e1e1e02ccc,0x1fffffe01fffe0001e1e1e1e199999999555555541818181802dffff5555fffe0001fe01fe01e1e1e1e199999999555555541818181802eec,0x1ffff5555fffe0001ffe1ffe1fe01fe01f9f9f9f999999999555555541e1e1e1e030000000000000000000000001f9f9f9f99999999955555555554155401e1e1e1f8210c,0x1ffffe1e1ffff5555fe01fe01f9f9f9f999999999555555541e1e1e1e02fffff5555fffe0001fff9fff9fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1fffffe01ffff9999fffe0001f9f9f9f9e1e1e1e1555555541e1e1e1e02fffffe1e1ffff9999fffe0001fe01fe01f9f9f9f9555555541e1e1e1e02eec,0x1ffffe1e1fffe0001fe01fe01f9f9f9f999999999555555541e1e0000021fffffe01ffffe1e1fffe0001f9f9f9f999999999555555541e1e1e1e02eec,0x1f9f9f9f9f9f9e1e199999999555555541e1e1e1f821f9f9f9f99999999955555555555541401e1e1e1f820ac,0x1fffffe01f9f80001e1e1e1e199999999555555541e1e1e1e02dffffe1e1fe01fe01f9f8000199999999555555541e1e1e1e02ccc,0x1fffffe01ffff8181e1e1e1e199999999555555541e1e1e1e02dffffe1e1fe01fe01f9f9f9f9f9f8000199999999555555541e1e1e1e02eec,0x1ffff5555fffe0001fe01fe01e1e1e1e19f999f9999999999555555541e1e1e1e03000000001ffff5f55fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e02f0c,0x1fffe1e01fe01fe01e1e1e1e199999999555555541e1e000002c0000000000000000000000015f555f55555555541e1e0001e26cc,0x1f9f9e1e199999999555555541e1e1e1e1e001e0182bffff5555fe01fe01e1e1e1e199999999555555541e1e00001e001e0002eec,0x198019801555555541e141e15621fffe1e01fe01fe01e1e1e1e19999999999980001555555541e1e1e1e02eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e141e1402e0000000000000000000000000000000000000000000000001e140001f22ec,0x1e180001f23fffffe01fffe0001e1e1e1e1dd99dd9999999999555555541e1e1e1e02eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e181e1802fffff5555fffe0001fe01fe01e1e1e1e199999999555555541e181e1802eec,0x15f5d5f5d555555541e1e1e1fe27fffffe01fffe0001e1e1e1e199999999555555541e181e1802ccc,0x1ffffe1e1ffff5555ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e031ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e1e181e180310c,0x1ffffff99ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e031fffffe01ffff5555fffe0001ff99ff99e1e1e1e199999999555555541e1e1e1e0310c,0x1ffffffddffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e031ffff5555fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541e1e14140210c,0x1e1e1e19f23ff99ff99e1e1e1e199999801555555541e1e1e1f020ac,0x1ffff9801fffe0001fe01fe01e1e1e1e1dddddddd555555541e1e1e1e02e000000000000000000000001f9e1f9e1dddddddd555555541e1e1e1f828ec,0x1ff55ff55f9e1f9e199999999555555541e1e1e1f02bfffffe01fffe0001e1e1e1e1dddddddd98019801555555541e1e1e1e02eec,0x1ffff9801fffe0001ff55ff55e1e1e1e199999999555555541e1e1e1e02e00000001fffffe01fffe0001f9e1f9e199999999555555541e1e1e1e02cec,0x1ffff9801fffe0001ff99ff99e1e1e1e199999999555555541e1e1e1e02fffff5555fffe0001ff99ff99e1e1e1e19999999998019801555555541e1e1e1e0310c,0x1f9f9e1e19999999998019801555555541e1e1e1f82a000000000000000000000000000000001e1e1801f22ac,0x1ffff9801fe01fe01e1e1e1e19999999999980001555555541e1e1e1e02e00000001ff99ff99e1e1e1e19998000198019801555555541e1e1e1f02cec,0x1dfdfdddd99999999555555541e1e0001c280000000198019801555555541e1e1e016208c,0x15f5f555414140001e25ffff5555fe01fe01e1e1e1e199999999555555541e1e0000020cc,0x1f5f5e1e199999999555555541e1e0001828000000019d9d9999555555541e1e0001c268c,0x1fe1ffe01e1e1e1e199999999555555541414000102bfe15fe01e1e1e1e199999999555555541e1e000102aac,0x1dddddddd9f9f9999555555541e1e0001c29ffff5555fe01fe01e1e1e1e1999999981e1e00001414000002ccc,0x1fffff9f9fffe0001fe01fe01e1e1e1e199999999555555541e1e000002e0000000000000001f9f9f9f9e1e1e1e19f9f9999555555541e1e000182aec,0x1f9f9e1e199999999555555541e1e0001829ffff5555fe01fe01e1e1e1e19f9f999999999999555555541e1e000002eec,0x1fe1ffe01e1e1e1e199999999555555541818000102bfe19fe01e1e1e1e199999999555555541e1e000102aac,0x1fdfdfdfde1e1e1e199999999555555541e1e000182bf9f9f9f9e1e1e1e1dddddddd555555541e1e000182aac,0x1ffddffddfe01fe01e1e1e1e199999999555555541e1e000102dfe1ffe01e1e1e1e1dddddddd99999999555555541e1e000102ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd555555541e1e000002fffff5555fe01fe01e1e1e1e1dddddddd99999999555555541e1e000002eec,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999555555541e1e000002fffffddddfffe0001fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1ffff5555fe01fe01e1e1e1e199999999111111101e1e000002dffff1111fe01fe01e1e1e1e199999999555555541e1e000002ccc,0x1ff99ff99fe01fe01f5f5f5f5e1e1e1e199999999555555541e1e000102e00000001ffffe1e1fe01fe01e1e0000199999999555555541e1e0000020ec,0x1f5f40001e1e1e1e199999999555555541e1e000082bffff5555fe01fe01f5f5f5f5e1e1e1e1999999981e1e000002ccc,0x1f5f5f5f599999999414141401e1e000182800000001d9d9d9d9555555541e1e0001c268c,0x1ff41ff41e1e1e1e199999999555555541e1e000102bf9f9f9f99999999955555555414141401e1e000182aac,0x1fe1ffe01f9f9f9f9e1e1e1e199999999555555541e1e000102dff99ff99fe01fe01e1e1e1e19999999955555555414141401e1e000102eec,0x1fff9fff9fe01fe01e1e1e1e199999999555555541e1e000102dffe1ffe1fe01fe01f9f9f9f999999999555555541e1e000102ccc,0x1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1555555541e1e000002fffff5555fe01fe01f9f9f9f9e1e1e1e199999999555555541e1e000002eec,0x1f9f9f9f9f9f80001e1e1e1e199999999555555541e1e000082a00000001f9f80001e1e1e1e199999999555555541e1e000082acc,0x1ffff5555fe1ffe01e1e1e1e199999999555555541e1e000002dfffffe01fffe0001f9f9f9f9e1e1e1e199999999555555541e1e000002eec,0x1ffff5555fe1ffe01fe01fe01e1e1e1e199999999555555541e1e000002e00000001fffffe01fffe0001e1e1e1e199999999555555541e1e0000020ec,0x1ffff5401fe01fe01e1e1e1e199999999555555541e1e000002dffff5555ff55ff55fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1dddddddd98019801555555541e1e0001c29ffff5555ff99ff99fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1ff55ff55e1e1e1e19999999998019801555555541e1e000102c0000000000000001f9e1f9e199999999555555541e1e0001828cc,0x1ffff9801fe01fe01e1e1e1e199999999555555541e1e000002dffff5555fe01fe01e1e1e1e19999999998019801555555541e1e000002eec,0x1ffffddddffff5555fe01fe01e1e1e1e199999999555555541e1e000002fffff5555ffe1ffe1fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1ffff9999ffff5555fe01fe01e1e1e1e199999999555555541e1e000002fffffff55ffff5555fe01fe01e1e1e1e199999999555555541e1e000002eec,0x1fffffe01ffff5555fe01fe01e1e1e1e199999999555555541e1e000002e00000001fffffe01ffff5555e1e1e1e199999999555555541e1e000002cec,0x1ff55fe01e1e1e1e199999999555555541e1e000102a0000000000000001dddd9999555555541e1e0001c26ac,0x1fffffe01ffff9999e1e1e1e199999999555555541e1e000002dffff5555fe01fe01e1e1e1e199999999555400001e1e000002ccc,0x1f5f55555e1e1e1e1999999981e1e0000829ff99fe01e1e1e1e199999999555555541e1e000102aac,0x1f5f55555e1e1e1e1999999981e1e0001829fe1ffe01e1e1e1e1e1e0000199999999555555541e1e000002ccc,0x1ffe1fe01e1e1e1e199999999555555541e1e000102a00000001f9f99999e1e1e1e1555555541e1e0001828ac,0x1ff99ff99fe01fe01e1e1e1e1999999995f5f5f5f555555541e1e000102e00000001fffffe01e1e1e1e1e1e0000199999999555555541e1e000002cec,0x1fffe1e1ffe1ffe01e1e1e1e199999999555555541e1e000002c00000000000000019e019e0199999999555555541e1e0001428cc,0x1ffff5555ff99ff99fe01fe01e1e1e1e199999999555555541e1e1e1e1e1e0000030000000000000000000000000000000000000000198199819555555541e1e0001c270c,0x1fffffe01ffff9999e1e1e1e199999999555555541e1e1e1e1e1e000002e00000001fffffe01fffe1e1fe1e1e1e199999999555555541e1e000002cec,0x1fffffe01ffff5555fffe0001e1e1e1e199999999555555541e1e1e00021ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1818020ec,0x1fffffe01ffff5555fffe0001e1e1e1e19999999999999801555555541e1e1e1e021ffffff99fffffe01ffff5555fffe0001e1e1e1e199999999555555541e1e1e1e0310c,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999999999801555555541e1e1e1e02000000001ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e000210c,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1c1c023ffffff55ffffddddfffe0001fe01fe01e1e1e1e199999999555555541e1e1e1e0310c,0x1dddd99995555555414140001c27ffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e14022ec,0x1f5f5e1e1dddd9999555555541e1e1e1f829ff55fe01e1e1e1e199999999555555541414000102aac,0x1f5f5e1e1dddddddd99999999555555541e1e1e1f82bf5f5e1e1dddd999999999999555555541e1e1e1f82aac,0x1ff99ff99fe01fe01f5f5e1e199999999555555541e1e1e1f02c00000001fdfdf9f9f5f5e1e199999999555555541e1e1e1f82acc,0x1ffff9999fffe0001fe01fe01f5f5e1e199999999555555541e1e1e1e02e00000001ffff5555fffe0001fe01fe01f5f5e1e1999999981e1e1e1e02cec,0x1fffffe01fffe0001fe01fe01f5f5e1e199999999555555541e1e1e1e02e00000001fffffe01fffe0001f5f5e1e199999999555555541e1e1e1e02cec,0x1f9f9f9f9f5f5e1e199999999555555541e1e1e1f82bff55fe01f5f5e1e199999999555555541e1e1e1f02aac,0x1fffffe01ffff5555fe01fe01e1e1e1e199999999555400001e1e1e1e02e00000001fffffe01ffff5555e1e1e1e199999999555400001e1e1e1e02cec,0x1fffffe01ffffe1e1ffff9999e1e1e1e199999999555555541e1e1e1e02ffffffe01ffff9999e1e1e1e19999999955555555555400001e1e1e1e02eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541e1e1818021fffffe01ffff9999fffe0001e1e1e1e199999801555555541e1e1e1e020ec,0x1ff99fe01e1e1e1e199999999555555541818000102bfffffe01fffe0001e1e1e1e199999999555555541e1e181802ccc,0x1ff55ff55fe01fe01f9f9e1e199999999555555541e1e1e1f02c00000001f9f9e1e1dddddddd99999999555555541e1e1e1f82acc,0x1fff9ffe1fe01fe01f9f9e1e199999999555555541e1e1e1f02dff99ff99fe01fe01f9f9e1e199999999555555541e1e1e1f02ccc,0x1ffff9999fffe0001fe01fe01f9f9e1e199999999555555541e1e1e1e02e00000001ffff5555fe01fe01f9f9e1e199999999555555541e1e1e1e02cec,0x1fffffe01fffe0001fe01fe01f9f9e1e199999999555555541e1e1e1e02e00000001fffffe01fffe0001f9f9e1e199999999555555541e1e1e1e02cec,0x1ff99fe01fe01fe01f9f9e1e199999999555555541e1e1e1f02c00000001ff99fe01f9f9e1e199999999555555541e1e1e1f02acc,0x1ffff9999fffe0001ff99fe01e1e1e1e199999999555555541e1e1e1e02e00000001ffe1ffe1fe01fe01f9f9e1e199999999555555541e1e1e1f02cec,0x1fe1ffe01e1e1e1e199999999555555541e1e000102bfffffe01ffff9999e1e1e1e19999999999980001555555541e1e1e1e02eec,0x1ffffe1e1fffe0001fe01fe01f5f55555999999981e1e1e1e02c00000001ffffe1e1fe01fe01f5f55555999999981e1e1e1e02acc,0x1ffffe1e1fffe0001fe01fe01f9f99999555555541e1e1e1e02dfffffe01fffe0001f5f55555e1e1e1e1999999981e1e1e1e02ccc,0x1ffffe1e1fffe0001fe01fe01f9f9999999999999555555541e1e1e1e02e00000001fffffe01fffe0001f9f99999e1e1e1e1555555541e1e1e1e02cec,0x1fffffe01ffffe1e1e1e0000199999999555555541e1e1e1e02dfffffe01fffe0001f9f99999e1e1e1e199999999555555541e1e1e1e02eec,0x1fffffe01fffe0001e1e1e1e1dddddd9999999999555555541e1e1e1e0280000000000000000000000000000000199999801555555541e1e1e01626ec,0x1fffffe01fffe0001f9f9f9e199999999555555541e1e1e1e029fffffe01fffe0001e1e1e1e199999999555555541e1e1e18022cc,0x1f9f9f9e199999999555555541e1e1e1f829ffffff99fffe0001e1e1e1e199999801555555541e1e1e1e02ccc,0x1dddddddd99999999555555540a0bffffc21ffff5555fffe0001ffddffddfe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1fffffe01fffe0001e1e1e1e1d9d9d9d95555555404bfffffe01f5f40001e1e1e1e1dddddddd999999995555555404ccc,0x1fffffe01ffffddddfffe0001f9f9f9f9e1e1e1e15555555404dfffffe01fffe0001f9f9f9f9e1e1e1e1d9d9d9d95555555404ccc,0x1f9f9f9f9e1e1e1e1dddddddd555555540607ffff821fffffe01fffff9f9fffe0001e1e1e1e1dddddddd5555555404ccc,0x1fffffe01fffe0001f9f9f9f9e1e1e1e1dddddc0155555554041fffffe01f9f9f9f9f9f80001e1e1e1e1dddddddd5555555404ccc,0x1fffffe01ffff9999fffe0001fdfdfdfde1e1e1e15555555404dffff5555fffe0001fffdfffdfe01fe01e1e1e1e1999999995555555404eec,0x1fffffe01fdfc0001e1e1e1e1999999995555555404a000000000000000000000000000000000203fffff22ac,0x3e3e0001f23fdfdfdfde1e1e1e199999999555555540203ffff822ac,0x1fffffe01fffe0001f9f9f9f9c1c1c1c1999999995555555404dfffffe01fffe0001e1e1e1e199999999555555543e3e3e3e02ccc,0x1dddddddd99999999555555543e3e0001c23fffffe01ffffc1c1e1e1e1e1999999995555555404aac,0x1ffffe1e1ffff5555ffddffddfe01fe01e1e1e1e1999999995555555404ffffffe01fffe0001e1e1e1e1dddddddd99999999555555543e3e3e3e02eec,0x1fffffe01ffffe1e1ffff9999e1e1e1e1dddddddd5555555404c00000001ffe1ffe1e1e1e1e1dddddddd9999980155555555040cc,0x1fffffe01ffffe1e1ffffdddde1e1e1e1999999995555555404dffff9999fffe0001fe01fe01e1e1e1e1dddddddd55554140040cc,0x2223fffe00019999d23ffffddddfffe0001fe01fe01e1e1e1e19999999955554140040cc,0x1f9f9f9f9e1e1e1e199999999555555542223ffff82a00000001e3e3ffffe1e1e1e19999999955555555828ac,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555542223ffff02c000000000000000000000000000000002223fffe2201fe01722cc,0x1ffff5555fe01fe01e1e1e1e199999999555555542223fffe02c000000000000000000000000000000002223fffe22220000f22cc,0x1dddd9999555555542223ffffc21fffffe01fffe0001e1e1e1e199999999555555542223fffe02ccc,0xaaabfffff21ffddfe01e1e1e1e199999999555555542223ffff02aac,0x808787fc8e667fffff202a,0x1fdfdfdfde1e1e1e199999999555555542223ffff82bf9f9f9f9e1e1e1e1dddddddd555555542223ffff82aac,0x1dddddddd99999998aaaabebfc21dddddddd999999995555555402021e1fc228c,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1dddddddd99999998aaaabebe02000000001fffffe01fffe0001e1e1e1e1dddddddd999999995555414004cec,0x1dddddddd9999999814155555c20000000000000000022223e3ff226c,0x1c1dddddf23dddddddd5555555418199999c206c,0x1fffffe01fffe0001e1e1e1e1dddddddd55555554666667fe021fffffe01fffe0001e1e1e1e1dddddddd99999999555555541e1ffffe02eec,0x1fffffe01fffe0001e1e1e1e1dddddddd99999999555555541e1e1ffe02000000001ffffffe1fffe0001e1e1e1e1dddddddd999998015555555404cec,0xe0ffffff23dddddddd55555554666667ffc206c,0x98989899d23fffffe01f1f00001e1e1e1e1999999995555555404aac,0x7f7f0000f91fefe0000f222b,0x4444cccce91eeeffffe44455555e224b,0x4444ccccf91eeeffffe88899999d224b,0x1f9f9f9f9e1e1e1e19999999955555554eeefffff82a00000001efefffffe1e1e1e19999999955555555828ac,0x7777ffff77770000791eeeffffeee01fe017224b,0x1fffffe01fffe0001e1e1e1e19999999955555554eeeffffe02dffff5555fffe0001fe01fe01e1e1e1e199999998eeeffffe02ccc,0x1ff11fe01e1e1e1e19999999955555554eeefffff02a0000000000000000000000011110000088899999d20ac,0x1fffffe01ffff5555e1e1e1e1999999991110000004a000000000000000000000000000000000e0e1e1ff22ac,0xeeeffffff231111111088899999d204c,0x1ffff5555fe01fe01e1e1e1e199999999111111106667fffe02dffff1111fe01fe01e1e1e1e199999999555555546667fffe02ccc,0x1fffffe01fffe0001e1e1e1e19999999955555554eeeeeffe0220000000000000000000000000000000000000000eeeefefff22cc,0x1ffff5555fffe0001fff9fff9fe01fe01f5f5f5f5e1e1e1e19999999804e000000000000000000000000000000000000000000000000eeeeeffff22ec,0x6e6ffffff23ffff5555fffe0001fffdfffdfe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1fffffe01ffff5555fffe0001ff99ff99f5f5f5f5e1e1e1e19999999804fffffe1e1ffff5555ff99ff99fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1ff99ff99fe01fe01f5f5f5f5e1e1414199999999041ffffff99ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1ffffffddffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999804fffff5555fffe0001ff99ff99fe01fe01f5f5f5f5e1e1414199999998040ec,0x1ffffff99fffffe01ffff5555fffe0001f5f5f5f5e1e1e1e19999999804e0000000000000001ff99ff99f5f5f5f5e1e1e1e19999980155555555040ec,0x1ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e19999999999999800041fffffe01ffff5555fffe0001f5f5f5f5e1e1e1e19999999999999800040ec,0x1f5f5f5f5999999981e1ebebf821ffffff55ffffddddfffe0001fe01fe01f5f5f5f5e1e1e1e19999999804eec,0x1fffffe01fffe0001fe01fe01f5f5f5f5e1e141419999999804c00000001fffffe01fffe0001f5f5f5f5e1e141419999999804acc,0x1ffffff55fffe0001fe01fe01f5f5f5f5e1e141419999999804dffff5555fffe0001fe01fe01f5f5f5f5999999981e1ebebe020cc,0x1fffffe01ffff9999fffe0001f5f5f5f5e1e1e1e199999801555555540400000000000000001fffffe01fffe0001f5f55555e1e1e1e199999998040ec,0xa0a1e1ff23f5f5f5f5e1e1e1e199999998aaaabebf8208c,0x404cccce91a0bfffe00015555e2247,0x404ccccf91a0bfffe08099999d2247,0x1f9f9f9f9e1e1e1e199999999555555540a0bffff82a00000001ebebffffe1e1e1e19999999955555555828ac,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999980a0bfffe02c000000000000000000000000000000000a0bfffe0a01fe01722cc,0x1fffffe01fe01fe01e1e1e1e199999999555555540a0bfffe02c00000001fffffe01e1e1e1e199999999555555540a0bfffe02acc,0x1f5f40001e1e1e1e15555555408099999823fffffe01fffe0001e1e1e1e199999999555555540a0bfffe02ccc,0x1fdfd9999e1e1e1e1555555540a0bffff829f5f55555e1e1e1e1999999980a0bffff8208c,0x1fffffe01f5f40001e1e1e1e199999999555555540a0bfffe02c00000001fff5fe01e1e1e1e199999999555555540a0bffff02acc,0x1fffffe01f5f55555f5f40001e1e1e1e19999999804bfffffe01f9f9f9f9f5f40001e1e1e1e1999999995555555404ccc,0x1fffffe01fdfd9999f5f40001e1e1e1e15555555404bfffffe01fffe0001fdfd9999e1e1e1e15555555404aac,0x1fffffe01ffff5555f5f40001e1e1e1e19999999804bfffffe01f5f40001e1e1e1e19999999955555554040ac,0x1f5f5f5f5e1e1e1e199999999555555540809999982200000001f5f5f5f5e1e1e1e15555555408099999822ac,0x1fffffe01f5f5f5f5e1e1e1e199999999555555540a0bfffe02c00000001fdfdfdfde1e1e1e199999999555555540a0bffff82acc,0x1fffffe01fffe0001f5f5f5f5e1e1e1e19999999955555554666667fe02000000001fffffe01fdfdfdfdf5f40001e1e1e1e1999999995555555404cec,0x1f5f5f5f5e1e1e1e19999999955555554666667ff821ffffff99fffe0001f5f5f5f5e1e1e1e1999998015555555404ccc,0x1fffffe01fffe0001e1e1e1e199999998bebebebe1414141402c0000000000000001f9f9f9f999999998bebebebe14141415828cc,0x1f9f9f9f9e1e1e1e1555555549898989982800000001dddddddd5555555498989899c268c,0x9898989898980001d23fffe9899fffe0001fe01fe01e1e1e1e1555555549898989802ccc,0x15554000098989899d25ffff5555fffe0001fe01fe01e1e1e1e1555555549898989802ccc,0x1fffffe01fffe0001e1e1e1e1555555549898989802bffffe1e1fffe0001fe01fe01e1e1e1e1555555549898989802ccc,0xbe00be0098989899525f9f9f9f955555554bebebebe989898998288c,0x5f5f00004c4c4c4ce92bebe000098989898d244b,0x98980001f23fffffe01fffe0001e1e1e1e155555554bebebebe9898989802ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e1555555549898989802dffff5555fffe0001fe01fe01e1e1e1e199999999555555549898989802eec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555549898989802e00000000000000000000000000000001999800015555555498989899c26ec,0x1f9f9f9f99999999955555554bebebebf821fffffe01fffe0001e1e1e1e199999999555555549898989802ccc,0x9c9c9c9df23fffffe01fffe0001e1e1e1e19999999955555554bebebebe9898989802eec,0x1fffffe01fffe0001e1e1e1e1dddddddd9999999955555554bebebebe02e000000000000000000000001fdfdfdfd9999999955555554bebebebf828ec,0x1fffffe01fffe00019999999955555554bebebebea0a0a0a002c0000000000000001b9b9b9b99999999955555554bebebebf828cc,0xbebebebeb8b8b8b9b23fffffe01fffe0001f5f5f5f59999999955555554bebebebe02ccc,0x1ffff5555fffe0001fe01fe01f9f9f9f99999999955555554bebebebe02e00000001fff9fff9fe01fe01f9f9f9f99999999955555554bebebebf02cec,0x1f9f9f9f9f9f800019999999955555554bebebebf829ffff9999fffe0001fe01fe01f9f9f9f955555554bebebebe02ccc,0x1fffffe01fffe0001fe01fe01f9f9f9f99999999955555554bebebebe02e00000001fffffe01fffe0001f9f9f9f99999999955555554bebebebe02cec,0x1ffe1ffe1fe01fe01f9f9f9f99999999955555554bebebebf02c0000000000000000000000000000000000000000b8b8b8b9f22cc,0x1ffffe1e1fffe0001fe01fe01f9f9f9f99999999955555554bebebebe02e00000001fff9fff9fe01fe01e1e1e1e19999999955555554bebebebf02cec,0x1f9f9f9f99999999955555554bebebebebe00be0102bfffffe01fffe0001f9f9f9f9e1e1e1e19999999955555554bebebebe02eec,0xbebe0000be00be00725fffebe01fffe0001e1e1e1e19999999955555554bebebebe02ccc,0x5f0a5f0af91bebe0000be00be017244b,0x1ffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e19999999955555554bebebebe03000000000000000000000000000000001f5e1f5e19999999955555554bebebebf8290c,0x1ffffff99fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02ffffffe01fffe0001ff99ff99e1e1e1e19999999955555554bebebebe02eec,0x1f9f9f9f99801980155555554bebebebf829f9e1f9e19999999955555554bebebebf8288c,0x1fffffe01fffe0001e1e1e1e1999999999801980155555554bebebebe02fffff9801fffe0001fe01fe01e1e1e1e19999999955555554bebebebe02eec,0xbebe000014140000f23ffff5555fe01fe01e1e1e1e19999999955555554bebe000002ccc,0xbebe000098980000f23bfbf99999999999955555554bebe0000c288c,0x1ffffe1e1fe01fe01e1e1e1e19999999955555554bebe000002c0000000000000001dddddddd9999999955555554bebe0000c28cc,0x1febffe01e1e1e1e19999999955555554bebe000002bf9f9f9f9e1e1e1e19999999955555554bebe000082aac,0x1febffe01e1e1e1e19999999955555554bebebebebebe000002c00000001f9f9f9f99999999955555554bebebebebebe000082acc,0x1f9f9f9f9e1e1e1e19999999955555554bebe000182a00000001dddddddd9999999955555554bebe0001c28ac,0x155540000bebe0000f21febffe01e1e1e1e19999999955555554bebe000102aac,0x19998000155555554bebe0000e27ffff9999fe01fe01e1e1e1e19999999955555554bebe000002ccc,0x1fffffe01fffe0001e1e1e1e19999999955555554bebe000002c00000001fffffe01e1e1e1e19999999955555554bebe000002acc,0x1febffe01e1e1e1e19999999955555554bebebebf02bf9f9f9f99999999955555554bebebebebebe000182aac,0xbebe1415f23fffffe01e1e1e1e19999999955555554bebebebebebe000002ccc,0x1f5f5f5f59999999955540000bebebebf829f5f5e1e19999999955555554bebebebf8288c,0xbebe9899f23fffffe01ffff9999fffe0001e1e1e1e19999999955555554bebebebe02eec,0xbebea0a1f23f9f9e1e19999999955555554bebebebf8288c,0x5f5f5f5f5f5f5f00b9100000000bebebe017224b,0x1ffffff99fffffe01fffe0001e1e1e1e19999999955555554bebebebe02e00000001fffffe01fffe0001e1e1e1e19999999955555554bebebe00022ec,0xbebebe01f23fffffe01fffe0001e1e1e1e1999999999999980155555554bebebebe026ec,0x1f9f9f9f955555555414141409898989982800000001d9d9d9d95555555498989899c208c,0x1ffff4141fe01fe01e1e1e1e1555555549898989802a00000001ff41ff41e1e1e1e15555555498989899028ac,0x1fffffe01fffe0001e1e1e1e155555555414141409898989802dffff4141fffe0001fe01fe01e1e1e1e1555555549898989802ccc,0x1ffff4141fffe0001fe01fe01e1e1e1e199999999555555549898989802e00000001ffff4141fe01fe01e1e1e1e199999999555555549898989802cec,0x1f9f9f9f9d9d9d9d955555554bebebebf829fffffe01fffe0001e1e1e1e19999999955555555414141409898989802eec,0x1fffffe01fffe0001e1e1e1e1d9d9d9d99999999955555554bebebebe02e00000001fffffe01fffe0001e1e1e1e1d9d9d9d955555554bebebebe02cec,0x1ff41ff41f9f9f9f99999999955555554bebebebf02a00000000000000000000000141414140b8b8b8b9b22ac,0x1ffff4141fffe0001fe01fe01f9f9f9f99999999955555554bebebebe02e00000001ffff4141fe01fe01f9f9f9f99999999955555554bebebebe02cec,0x1ffffff41fffe0001e1e1e1e19999999955555554bebebebe02dfffffe01fffe0001f9f9f9f9999999995555555541414140bebebebe02eec,0x1d9d9d9d955555554bebe0000c27ffff4141fe01fe01e1e1e1e19999999955555554bebe0000020cc,0x1febffe01e1e1e1e1999999995555555541414140bebe000002c00000001f9f9f9f9999999995555555541414140bebe000082acc,0x1d9d9d9d955555554bebe0001c27ff41ff41e1e1e1e19999999955555554bebe000002aac,0x1ff41ff41e1e1e1e19999999955555554bebe000102bf9f9f9f9999999995555555541414140bebe000182aac,0xbebe0000f23fffffe01e1e1e1e1999999995555555541414140bebe000002ccc,0x1fffffe01ffff4141e1e1e1e19999999955555554bebebebe02dffffff41ffff4141e1e1e1e19999999955555554bebebebe02ccc,0x141414140bebebe0172200000000bebe0001f224c,0x1fffffe01fffe0001f9f9f9f9d9d9d9d9555555554141414004c000000000000000000000001d9d9d9d9555555542627ffffc22cc,0x1ffffff41ffff4141e1e1e1e1d9d9d9d95555555404bffffff41fffe0001e1e1e1e1d9d9d9d95555555404aac,0x2627fffff23fffffe01ffff4141e1e1e1e1d9d9d9d95555555404aac,0x1fffffe01fffe0001fdfdfdfd99999999555555554141414004dfffffe01fffe0001f9f9f9f999999999555555554141414004ccc,0x1ffff4141fffe0001ff99ff99fe01fe01f5f5f5f5e1e1e1e19999999804e00000001ffff4141ff99ff99fe01fe01f5f5f5f5e1e1e1e19999999804cec,0x1ffffff41fffe0001f9f9f9f999999999555555554141414004c00000001ffffff41ffff4141f5f5f5f5e1e1e1e19999999804acc,0x1fffffe01ffff4141f9f9f9f999999999555555554141414004dffffff41ffff4141f9f9f9f999999999555555554141414004ccc,0x1f9f9f9f99999999955555555414141400607ffff821fffffe01ffff9999fffe0001f9f9f9f9555555554141414004ccc,0x1fffffe01f9f9f9f9f9f8000199999999555555554141414004dfff9fff9fe01fe01f9f8000199999999555555554141414104ccc,0x1ffff4141fff9fff9fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001f9f9f9f9999998015555555541414140040cc,0x1ffffff41ffff4141f9f9f9f9e1e1e1e1999999995555555404dffff4141fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff41ffff4141e1e1e1e1999999995555555404bfffffe01ffff4141f9f9f9f9e1e1e1e1999999995555555404ccc,0x1fffffe01ffff4001e1e1e1e19999999955555554041fffffe01fffe0001e1e1e1e1d999d9995555555404aac,0x26be26bff23ffffe1e1ffff4141ff99ff99fe01fe01e1e1e1e19999999955555554040ec,0x1fff9fff9f9f9f9f998019801555555554141414104bffffd941fffe0001fe01fe01e1e1e1e1999999995555555404ccc,0x1f9f9f9f9f9f80001980198015555555541414141849ffff9801fffe0001fe01fe01f9f9f9f9555555554141414004ccc,0x1ffffd941ffff4141fe01fe01e1e1e1e1999999995555555404dfffffe01fffe0001f9f9f9f998019801555555554141414004ccc,0x1ffff4141fe01fe01e1e1e1e19999999955555554aaaabebe021ffff9801ffff4141fe01fe01e1e1e1e1999999995555555404ccc,0x1ffff4141fe01fe01e1e1e1e199999999555555546666fefe023ffffff41ffffd9d9ffff4141e1e1e1e1999999995555555404ccc,0x1fffffe01ffff9999ffff4141e1e1e1e1999999995555555404dffffff41ffff9999ffff4141e1e1e1e1999999995555555404ccc,0x1fffffe01ffffd9d9ffff4141e1e1e1e1999999995555555404c0000000000000000000000000000000000000000aaaabebff22cc,0x6666fefff23ffffff41ffffd9d9fffe0001e1e1e1e1999999995555555404ccc,0x4c4ccccce9114155555e222b,0x1d9d9d9d955555554aaabffffc26000000014141414088899999d206c,0x1ff41ff41e1e1e1e19999999955555554aaabffff02a00000001f5f5f5f59999999941414140aaabffff828ac,0x16767ffff55555555e25ffff4141fe01fe01e1e1e1e19999999955555554aaabfffe02ccc,0x1ff41ff41e1e1e1e199999999555555546667ffff02a0000000000000001d9d9d9d9555555546667ffffc26ac,0x2626bebff23ffff4141fe01fe01e1e1e1e199999999555555546667fffe02ccc,0x1fffffe01fffe0001e1e1e1e1d9d9d99955555554045fffffe01fffe0001e1e1e1e19999999955555554bebebffe022cc,0x1ffffff99fffe0001e1e1e1e199999801555555554141414004dfffffe01fffe0001e1e1e1e1999999995555555541414140666667fe020ec,0xaeaffffff23f9f9f9f9e1e1e1e199999999555555540203ffff822ac,0x1ffff5555fffe0001fff9fff9fe01fe01e1e1e1e1999999995151515004fffff5151fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404eec,0x1f9f9f9f999999999555555541ebe1ebf821f9f9f9f9e1e1e1e19999999955555554aeafffff822ac,0x1ffff5551fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404eec,0x1ffffe1e1ffff5555fff9fff9fe01fe01e1e1e1e1999999995555555404fffff5555fffe0001fff9fff9fe01fe01e1e1e1e1999999995551555004eec,0x1fffffff9ffff5555fffe0001fe01fe01e1e1e1e1999999995555555404ffffffe01ffff5555fffe0001fff9fff9e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fff9fff9fe01fe01e1e1414199999999555555540400000000000000001fff9fff9fe01fe01e1e141419999999955555555040ec,0x1fff9fff9e1e1e1e19999980155555555041fffffffdffff5555fffe0001fe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555fff9fff9fff80001fe01fe01e1e1e1e1999999995555555404e00000001fffd5555fff9fff9fe01fe01e1e1e1e1999999995555555504cec,0x1fffffe01ffff5555fffe0001f9f9f9f9e1e1e1e19999980155555554041ffff5555fffe0001fff9fff9f801f801e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e19999980155555554041fffffff9fffffe01ffff5555fffe0001e1e1e1e1999999995555555404eec,0x1f9f9f9f999999999555555541e1ebebf821ffffff55ffffddddfffe0001fe01fe01f9f9f9f9e1e1e1e15555555404eec,0x1fffffe01fffe0001fe01fe01f9f9f9f9e1e14141999999995555555404e00000001fffffe01fffe0001f9f9f9f9e1e14141999999995555555404cec,0x1ffffff55fffe0001fe01fe01f9f9f9f9e1e14141999999995555555404fffff5555fffe0001fe01fe01f9f9f9f999999999555555541e1ebebe020ec,0x1fffffe01fffe0001f9f99999e1e1e1e155555554041fffffe01ffffe1e1ffff9999f9f9f9f9e1e1e1e15555555404ccc,0x1f9f9f9f9e1e1e1e19999999955555554aaaabebf821fffffe01fffe0001f9f9f9f9f9f99999e1e1e1e15555555404ccc,0x6061e1ff23f9f9f9f9e1e1e1e1999999995555555466667e7f820ac,0x607fffe00019999d23f9f9f9f9e1e1e1e1999999995555555406061e1f820ac,0x1f9f9f9f9e1e1e1e199999999555555540607ffff82a00000001e7e7ffffe1e1e1e19999999955555555828ac,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555540607ffff02c000000000000000000000000000000000607fffe0601fe01722cc,0x1ffff9999fe01fe01e1e1e1e199999999555555540607fffe02dffff5555fe01fe01e1e1e1e199999999555555540607fffe02ccc,0x1ffffe1e1fe01fe01e1e1e1e199999999555555540607fffe02dffff9999fffe0001fe01fe01e1e1e1e1555555540607fffe02ccc,0x1fffffe01fe01fe01e1e1e1e199999999555555540607fffe02c00000001fffffe01e1e1e1e199999999555555540607fffe02acc,0x1f9f99999e1e1e1e1555555540607ffff821fffffe01fffe0001e1e1e1e199999999555555540607fffe02ccc,0x1fffffe01f9f80001e1e1e1e199999999555555540607fffe02c00000001fff9fe01e1e1e1e199999999555555540607ffff02acc,0x1fffffe01f9f99999f9f80001e1e1e1e15555555404a00000001fff9fe01f9f99999e1e1e1e155555555048ac,0x1f9f9f9f9e1e1e1e1555555540607fffe00019999823fffffe01f9f80001e1e1e1e19999999955555554040ac,0x607fffe0001f9f9f23f9f9f9f9e7e7ffffe1e1e1e19999999955555555820ac,0x1f9f9f9f9e1e1e1e199999999555555540607fffe0601fe0102200000001fdfdfdfde1e1e1e199999999555555540607ffff82acc,0x1fff9fff9fe01fe01e1e1e1e199999999555555540607ffff02c00000001f9f9f9f9e1e1e1e198019801555555540607ffff820cc,0x1ffff9999fe01fe01f9f9f9f9e1e1e1e1555555540607fffe02dffff5555fe01fe01f9f9f9f9e1e1e1e199999999555555540607fffe02eec,0x1ffffe1e1fe01fe01f9f9f9f9e1e1e1e199999999555555540607fffe02fffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1555555540607fffe02eec,0x1fffff9f9fffe0001fe01fe01e1e1e1e199999999555555540607fffe02e00000001fffff9f9fe01fe01e1e1e1e199999999555555540607fffe02cec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555540607fffe02e00000001fffffe01f9f9f9f9e1e1e1e199999999555555540607fffe02cec,0x1fff9fe01f9f9f9f9e1e1e1e199999999555555540607ffff02c00000001f9f9f9f9f9f99999e1e1e1e1555555540607ffff828cc,0x1fffffe01f9f9f9f9f9f80001e1e1e1e199999999555555540607fffe02ffffff9f9fe01fe01f9f80001e1e1e1e199999999555555540607fffe02eec,0x1fff9fe01f9f9f9f9f9f99999e1e1e1e15555555504bfff9fff9fe01fe01fdfd5555e1e1e1e1999999995555555504ccc,0x1f9f9f9f9e1e1e1e199999999555555546667ffff821fffffe01f9f9f9f9f9f99999f9f80001e1e1e1e15555555404ccc,0x1ffff5555fff9fff9fe01fe01f9f80001e1e1e1e1999999995555555404e00000001ffff9999fffe0001fff9fe01f9f9f9f9e1e1e1e15555555404cec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e1dddddd9955555554041fffffe01ffff9999f9f9f9f9f9f80001e1e1e1e15555555404ccc,0x1fffffff9fffe0001e1e1e1e1999998015555555404bfffffe01fffe0001f9f9f9f9e1e1e1e155555554666667fe020cc,0x1f9f9f9f9e1e1e1e155555554666667ff821fffffe01fffe0001e1e1e1e19999999955555554060607fe022cc,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999985454545402c000000000000000000000000000000000000000054540001f22cc,0x5c5c5c5df23fffffe01fffe0001e1e1e1e199999999555555545454545402ccc,0x78787879f23fffffe01fffe0001e1e1e1e1dddddddd99999999555555547e7e7e7e02eec,0x7e547e55f23ffffe1e1fffe0001fe01fe01f9f9f9f999999999555555547e7e7e7e02eec,0x1f9f9f9f9e1e1e1e199999999555555547e7e000182a00000001dddddddd99999999555555547e7e0001c28ac,0x1ffff5555fe01fe01e1e1e1e199999999555555547e7e000002c00000001fe7ffe01e1e1e1e199999999555555547e7e000102acc,0x1fffffe01e1e1e1e199999999555555547e7e000002a000000000000000199980001555555547e7e0000e20ac,0x1fe7ffe01e1e1e1e199999999555555547e7e7e7f02bfffffe01fffe0001e1e1e1e199999999555555547e7e000002ccc,0x7e7e5455f23fffffe01e1e1e1e199999999555555547e7e7e7e7e7e000002ccc,0x1f9f98187c8fe7e1819f222a,0x7e7e7e01f23fffffe01fffe0001e1e1e1e199999999555555547e7e7e00022cc,0x1fffffe01ffff8181e1e1e1e199999999555555547e7e7e7e02dfffffe01e1e1e1e19999999981818181555555547e7e000002ccc,0xa8afffffc8fe7e0001f222a,0x33333f3ff91aaaafefff222b,0x6066666748d4555555e222a,0x66effffff23fffffe01fffe0001e1e1e1e199999999555555547e7e7ffe022cc,0x1ff55ff55fe01fe01e1e1e1e199999998aaaabebf020000000000000000000000000000000001ebe0001f22ac,0x2267fffff23fffffe01fffe0001f9f9f9f9e1e1e1e1dd99dd995555555404ccc,0x1ffff5401fe01fe01e1e1e1e19999999955555554aaabfffe02c000000000000000000000000000000015401540088899999d20cc,0xaaeffffff23ffff5401fe01fe01e1e1e1e199999999555555546667fffe02ccc,0x1ffffffddffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404e0000000000000000000000000000000000000000000000001e7e0001f22ec,0x1fffffe01ffffe1e1ffff5555ff99ff99e1e1e1e1999999995555555404ffffffff9ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001ff99ff99e1e1e1e19999980155555554041ffffff99ffffe1e1ffff5555fe01fe01e1e1e1e1999999995555555404eec,0x1ffffe1e1fffe0001ff99ff99fe01fe01e1e14141999999995555555404e00000001ff99ff99fe01fe01e1e1e1e199999999555555541e1ebebf020ec,0x1ffff5555fffe0001ff99ff99fe01fe01e1e1e1e199999999555555541e1ebebe02000000001fffffe01fffe0001ff99ff99e1e1e1e1e1e14141999999995555555404f0c,0x1ffffe1e1fffe0001ff99ff99e1e1e1e19999980155555554041ffffe1e1ffff5555ff99ff99fe01fe01e1e14141999999995555555404eec,0x1ff99ff99e1e1e1e155555554666667ff021ffffe1e1fffe0001ff99ff99fe01fe01e1e1e1e19999999955555554aaaabebe0210c,0x1dddddddd55555554061e061fc20000000000000000022abfffff226c,0x1ffff9801fffe0001ff55ff55e1e1e1e1dddddddd5555555404dffff9801fffe0001fe01fe01fdfdfdfde1e1e1e15555555404ccc,0x1ffffe1e1ffff9801fe01fe01e1e1e1e1dddddddd5555555404dffff9801fffe0001ffe1ffe1e1e1e1e1dddddddd5555555404ccc,0x1ffff9801fffe0001ff99ff99f5f5f5f5e1e1e1e1999999995555555404fffff5555fffe0001ff99ff99f5f5f5f5e1e1e1e1999999999801980004eec,0x1ff55ff55e1e1e1e19999999955555554061e061f02bffff9801fffe0001fff5fff5e1e1e1e1999999995555555404ccc,0xaebeaebff23fffffe01fffe0001e1e1e1e19999999955555554061e061e02ccc,0x1ffff5555fffe0001fff9fff9f9f9f9f9e1e1e1e1980198015555555404e00000001ffff9801fffe0001ff55ff55f9f9f9f9e1e1e1e15555555404cec,0x1f9f9f9f9f9f99801e1e1e1e155555555847ffff9801fffe0001fff9fff9f9f9f9f9e1e1e1e15555555404ccc,0x1fff9fff9f9f80001e1e1e1e1980198015555555504bfdfd5555f9f9f9f9e1e1e1e1980198015555555584aac,0x1ffff9801fe01fe01f9f9f9f9f9f80001e1e1e1e15555555404dffff5555fe01fe01f9f9f9f9f9f80001e1e1e1e1980198015555555404eec,0x1ffff9801fffe0001ff99ff99f9f9f9f9e1e1e1e15555555404dffff5555fffe0001ff99ff99f9f9f9f9e1e1e1e1980198015555555404eec,0x1ffff9801fffe0001fff9fff9e1e1e1e1999999995555555404dffff5555fffe0001fff9fff9e1e1e1e199999999980198015555555404eec,0x1ffffe1e1ffff5555ff99ff99e1e1e1e199999999980198015555555404e00000001ffffe1e1ffff9801ff55ff55e1e1e1e1999999995555555404cec,0xaaaaeffff23ffffe1e1ffff9801ff99ff99e1e1e1e1999999995555555404ccc,0x1ff99ff99e1e1e1e198019801555555546667ffff02bf9f9f9f9e1e1e1e198019801555555546667ffff82aac,0x1ffff9801fe01fe01e1e1e1e199999999555555546667fffe02dffe1ffe1e1e1e1e19999999998019801555555546667ffff02ccc,0x1ff99ff99f9f9e1e1e1e1e1e1980198015555555504a0000000000000001980198015555555406061e1fe20ac,0x1fff9fff9e1e1e1e199980001980198015555555504bffff9801fe01fe01f9f9e1e1e1e1e1e1999999995555555404ccc,0x1ffff9801ffe1ffe1e1e1e1e199999999999800015555555404dffff9801fe01fe01f9f9f9f9e1e1e1e1999800015555555404ccc,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955555554667e667e02fffff5541fffe0001fff9fff9fe01fe01e1e1e1e1999999995555555404eec,0x1ffffff55ffffddddfffe0001ffe1ffe1e1e1e1e1999999995555555404fffff5555fffe0001ffe1ffe1e1e1e1e1999999999999980155555554040ec,0x1fffffe01fffe0001ffe1ffe1e1e14141999999995555555404c00000001ffe1ffe1fe01fe0199999999555555541e1ebebf020cc,0x1ffe1ffe1fe01fe01e1e1e1e1999999995555555466667e7f021ffff5555fffe0001ffe1ffe1fe01fe0199999999555555541e1ebebe020ec,0xaabfffff23ffe1ffe1e1e1e1e19999999955555554666667ff020ac,0x55555ffff910667fffff222b,0x1ffffe1e1ffff5555fe01fe01e1e1e1e199999998aaaabebe020000000000000000000000000000000000000000066667ffff22cc,0x1ffff5555fe01fe01e1e1e1e1999999995555555466667e7e021ffffffe1ffff5555fe01fe01e1e1e1e1999999995555414004ccc,0x1fffffe01ffffe1e1ffff5555e1e1e1e1999999999999980155555554041ffffff99fffffe01ffffe1e1ffff5555e1e1e1e1999999995555555404eec,0x1ffff5555fffe0001fe01fe01e1e1e1e199999998aaaabebe021ffffe1e1ffff5555fe01fe01e1e1e1e1999999999999980155555554040ec,0x1fffffe01ffff4141e1e1e1e1999999995555555404bfffffe01ffff5555e1e1e1e1999999995555414004aac,0x1fffffe01ffff5555fffe0001e1e1e1e19999999955555554666667fe0200000000000000001fffffe01ffff5555e1e1e1e19999999955540000040ec,0x1ffffff99ffff5555fffe0001e1e1e1e1999998015555555404dfffffe01fffe0001e1e1e1e1e1e14141999999999999980155555554040ec,0x1ffff5555fffe0001fe01fe01e1e1e1e19999999955555554666667fe021ffffffe1ffff5555fffe0001e1e1e1e199999999999998015555555404eec,0x1ffff5555fe01fe01e1e1e1e199999999555555546667fffe021ffffff55ffffe1e1ffffddddfe01fe01e1e1e1e1999999995555555404eec,0x1ffffe1e1fffe0001fe01fe0199999999555555541e1ebebe02c000000000000000000000000000000000000000018189899d22cc,0x1fffffe01fffe0001fe01fe01e1e1e1e199999999555555541e1ebebe02e00000001fffffe01fffe0001e1e1e1e199999999555555541e1ebebe02cec,0x1ffffff99fffffe01fffe0001e1e1e1e1e1e14141999999995555555404e0000000000000001fffffe01fffe0001f9f9d9d9e1e1e1e15555555404aec,0x1ffff5555fffe0001fe01fe01e1e1e1e15555555418189898023ffffffe1fffffe01fffe0001e1e14141999999995555555404ccc,0x1ffffe1e1ffff5555fe01fe0199999999555555541e1ebebe02dffff5555fffe0001fe01fe01e1e1e1e1999999995555555418189898022ec,0x1ffffff55fffe0001fe01fe01f9f9d9d9e1e1e1e15555555404dffffff55fffe0001fe01fe01e1e1e1e199999999555555541e1ebebe02eec,0x8889999800015555c25ffffff55ffffe1e1fe01fe01e1e14141999999995555555404ccc,0x4444cccc0000aaaaf12aaabfffe8889999800015555c246b,0x1f9f9f9f9e1e1e1e199999998aaabfffe0001555582a00000001ebebffffe1e1e1e19999999800015555828ac,0x1ffff5555fffe0001fe01fe01e1e1e1e199999998aaabfffe02c000000000000000000000000aaabfffeaa01fe0000015555624cc,0x8889999800015555d25fffffe01fffe0001e1e1e1e199999998aaabfffe0001555402ccc,0x1ba01fe019999999955555554aaabffff428000000000000000111115554aaabffffe248c,0x1dddddddd5555555488899999c27bbba00019999999955555554aaabfffec288c,0x1e9e9f9f9e1e1e1e1555555548889999982800000000000000008889999800011111d228c,0x1f5f5f5f5e1e1e1e1555555548889999982800000000000000008889999880818181d228c,0x8889999888019801d23fe89ff99fe01fe01e1e1e1e1555555548889999902aac,0x1ffe1ffe1fe01fe01e1e1e1e1555555548889999902bff55ff55fe01fe01e1e1e1e1555555548889999902aac,0x1ffff9999fffe0001fe01fe01e1e1e1e1555555548889999802c000000000000000000000001e001e0015555555488899999c26cc,0x1ffff5555fffe0001fe01fe01e1e1e1e08889999802a0000000000000000000000008889999888880001d22ac,0x15554000088899999d21ffff5555fffe0001fe01fe01e1e1e1e1555555548889999802ccc,0x1e1e000015555555488899999c27ffffe1e1fffe0001fe01fe01e1e1e1e1555555548889999802ccc,0x1fffffe01fffe0001fe01fe01e1e1e1e1555555548889999802c00000001fffffe01fffe0001e1e1e1e1555555548889999802acc,0x1e9e9f9f9e1e1e1e155555554aaabfffe8889999982a00000001fe000001e1e1e1e15555555488899999828ac,0xa0a1e1e088899999d25ebebffffe1e1e1e155555554888999998288c,0xaa01fe0088899999525feabfffffe01fe01e1e1e1e1555555548889999902aac,0x5500ff004444cccce92aaabfffeaa01fe00888999995246b,0x5555ffff555500004444cccc69200000000aaaa000088899998d246b,0x1ffff5555fffe0001fe01fe01e1e1e1e0aaabfffe8889999802c00000000000000000000000000000000aaaa000088899999d24cc,0x1e9e9f9f9e1e1e1e19999999955555555829fffffe01fffe0001e1e1e1e155555554aaabfffe8889999802ccc,0x1f5f5f5f5e1e1e1e199999999555555548889999982be9e9f9f9e1e1e1e199999999555555548889999982aac,0x1f9f9f9f9e1e1e1e199999999555555548889999982a00000001f9f9f9f9e1e1e1e15555555488899999828ac,0x1ff99ff99fe01fe01e1e1e1e1555555548889999902a0000000000000001818181815555555488899999c26ac,0x1ffe1ffe1fe01fe01e1e1e1e199999999555555548889999902c000000000000000000000001980198015555555488899999c26cc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555548889999802e00000001ffff5555fffe0001fe01fe01e1e1e1e1999999988889999802cec,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555548889999802e00000000000000000000000000000001999800015555555488899999c20ec,0x1bbbbffff5555555488899999c27fffffe01fffe0001e1e1e1e199999999555555548889999802ccc,0xa0a1e1e088899999f25e9e9f9f9e1e1e1e19999999955555554aaabffff82aac,0xaa01fe0088899999725f9f9f9f9e1e1e1e155555554aaabfffe8889999982aac,0x4444eeeef91aaaa000088899998f244b,0x1fdfdfdfde1e1e1e19999999955555554aaabffff82bf9f9f9f9e1e1e1e1dddddddd55555554aaabffff82aac,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddd55555554aaabfffe02fffff5555fffe0001fe01fe01e1e1e1e1dddddddd99999998aaabfffe02eec,0x1fffffe01fffe0001e1e1e1e1dddddddd9999999955555554aaabfffe02fffffddddfffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1ebebffffe1e1e1e19999999941415555823f9f9f9f9ebebffffe1e1e1e1999999995555555582aac,0x18989999955555555e258989999955555555c244c,0x1ebebffffea01fe01e1e1e1e1999999995555555502800000001ebebffffe1e1e1e18989999955555555824ac,0x1ebebffffebea0001e1e1e1e19999999955555554829ffff5555fffe0001fe01fe01ebebffffe1e1e1e19999999802ccc,0x141415554aaabffffe25fffffe01fffe0001ebebffffe1e1e1e1999999995555555402ccc,0x1ea01fe01e1e1e1e19999999955555554aaabffff02a00000000000000018989999955555554aaabffffc26ac,0x1b9b9f9f99999999955555554aaabffffc29ebea0001e1e1e1e19999999955555554aaabfffe82aac,0x5555ffff5454fcfcf9100000000a8a9f9f9f224b,0x1fff9fff9fe01fe01e1e1e1e19999999955555554aaabffff02c00000001f9f9f9f9e1e1e1e19999999955555554a8a9f9f9822cc,0x1ffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e155555554aaabfffe02fffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e199999998aaabfffe02eec,0x1fffffe01fffe0001f9f9f9f9e1e1e1e19999999955555554aaabfffe02ffffff9f9fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x154015554aaabffffe25ababffff9999999955555555c266c,0x1feaa0001fe01fe01e1e1e1e19999999955555554aaabfffe02c0000000000000000000000019889999955555554aaabffffc26cc,0x1f9f9f9f9e1e1e1e19999999955555554aaabfffeaa01fe0102c00000001ebebffffe1e1e1e19999999955555554aa01fe0102acc,0xaaaa0000aa01fe00725fffffe01fffe0001e1e1e1e19999999955555554aaabfffe020cc,0x555500005500ff00b92aaabfffeaaaa0000aa01fe007246b,0xaaaa0000aa01fe00f25ffff5555fffe0001e1e1e1e199999998aaabfffeaa01fe0002ccc,0x1fffffe01fffe0001ff55ff55e1e1e1e19999999955555554aaabfffe02fffff5555fffe0001ff55ff55fe01fe01e1e1e1e199999998aaabfffe02eec,0xaa89ff99f23ffffff55fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1ffff9801fe01fe01e1e1e1e19999999955555554aaabfffe02c000000000000000000000001dd55dd5599999998aaabffffc26cc,0x1fffffe01fffe0001ffe1ffe1e1e1e1e19999999955555554aaabfffe02fffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e199999998aaabfffe02eec,0x1eaabffffe1e1e1e19999999955555555829ffffffe1fffe0001fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1ebebffffe1e1e1e19999999955555554aaaa000082bffff5555fe01fe01e1e1e1e199999998aaabfffeaaaa000002ccc,0x1feabfe01e1e1e1e19999999955555554aaabfffeaaaa000002df9f9f9f9e1e1e1e19999999955555554aaabfffeaaaa000082ccc,0x1fffffe01e1e1e1e19999999955555554aaabfffeaaaa000002c00000001feabfe01e1e1e1e19999999955555554aaabffff02acc,0x1fffffe01ffff5555e1e1e1e199999998aaabfffe02bffffe1e1ffff5555fe01fe01e1e1e1e199999998aaabfffe02ccc,0x1fffffe01ffff5555fffe0001e1e1e1e199999998aaabfffe02dfffffe01ffff5555fe01fe01e1e1e1e199999998aaabfffe02ccc,0x1ffffddddffff5555fffe0001fe01fe01e1e1e1e199999998aaabfffe02e0000000000000000000000000000000000000000aaabfffeaaab5555e22ec,0x1fffffe01ffff5555e1e1e1e19999999955555554aaabfffe02dffffff55ffff5555fffe0001fe01fe01e1e1e1e199999998aaabfffe02eec,0x1dddd999955555554aaabffffc27fffffe01ffff5555fe01fe01e1e1e1e19999999955555554aaabfffe02eec,0x1fffffe01ffff9999e1e1e1e19999999955555554aaabfffe02c00000001ff55fe01e1e1e1e19999999955555554aaabffff02acc,0x1dddd555599999998aaabffffc260000000000000000aaab9999f226c,0x1ffff5555fe01fe01e1e1e1e19999999999980000aaabfffe02c00000001ff99fe01e1e1e1e19999999955555554aaabffff02acc,0x1f9f99999e1e1e1e155555554aaabffff829f5f55555e1e1e1e199999998aaabffff8288c,0x1fffffe01e1e1e1e1e1e000019999999955555554aaabfffe02c00000001ffe1fe01e1e1e1e19999999955555554aaabffff02acc,0x5555ffff5555ff00b9100000000aaabfe017224b,0x1ffffff55fffffe01fffe0001e1e1e1e19999999955555554aaabfffe02e00000001fffffe01fffe0001e1e1e1e19999999955555554aaabfe00022ec,0xaaabfe01f23ffffffe1fffffe01fffe0001e1e1e1e19999999955555554aaabfffe02eec,0x1555400008889999800015555c25ff555555fe01fe01e1e1e1e199999998aaabffff02aac,0x1ff55fe01e1e1e1e199999998aaabfffe0001555502a0000000000000001dddd9998aaabfffe00015555c26ac,0x1e9e9f9f9e1e1e1e155555555555400008889999982a0000000000000001dddd99995555555488899999c20ac,0x14140000088899999d25f5f5e1e1e1e1e1e155555554888999998288c,0x1ff55fe01e1e1e1e155555555555400008889999902a00000001ff55fe01e1e1e1e15555555488899999028ac,0x15400000088899999d25ff55fe01fe01fe01e1e1e1e1555555548889999902aac,0x1fffffe01fffe0001e1e1e1e155555555555400008889999802dffff5555fffe0001fe01fe01e1e1e1e1555400008889999802ccc,0x1ff55fe01e1e1e1e155555554aaabfffe8889999902a000000000000000155540000aa01fe0088899999524ac,0x1e9e9f9f9e1e1e1e199999999555555555554000182a000000000000000155540000aaaa000088899998d24ac,0x1f9f9f9f9e1e1e1e155555555555400008889999982bf5f5e1e1e1e1e1e199999999555555548889999982aac,0xaaabfffe88899999d23ff55fe01e1e1e1e199999999555555548889999902aac,0x1fdfdf9f9e1e1e1e1dddd999955555554aaabffff82a00000001ebebffffe1e1e1e1dddd999955555555828ac,0x1fffffe01fffe0001e1e1e1e1dddd999955555554aaabfffe02dffff5555fffe0001fe01fe01e1e1e1e1dddd9998aaabfffe02ccc,0x1f9f9f9f9e1e1e1e1dddd999955555554aaabffff82bff55fe01e1e1e1e1dddd999955555554aaabffff02aac,0x1ff11fe01e1e1e1e19999999955555554aaabffff02bfdfdf9f9e1e1e1e19999999955555554aaabffff82aac,0x1898999995555555555540001c27f5f5e1e1ebebffff99999999555555558208c,0x1d9d9999955555554aaabffffc27ff55fe01ebebffffe1e1e1e1999999995555555502aac,0x155540000a8a9f9f9f23ff41fe01e1e1e1e19999999955555554aaabffff02aac,0x1dddd999955555554aaabfffeaa01fe01429ff55fe01f9f9f9f9e1e1e1e19999999955555554aaabffff02ccc,0xaaabfffeaa01fe0172355540000aaaa0000aa01fe007246c,0x1dd99999955555554aaabffffc27ffff5555fffe0001ff55fe01e1e1e1e199999998aaabfffe02ccc,0x1ff55fe01e1e1e1e19999999955555554aaabfffeaaaa000002c0000000000000001dddd999955555554aaabfffeaaaa0000c28cc,0x155540000aaabfe01723fffffe01ffff5555e1e1e1e19999999955540000aaabfffe02ccc,0x1fffffe01ffff5555e1e1e1e1dddd99995554000004a0000000000000001dddd9999555555540a0a1e1fc20ac,0x1dddd999999999999555555540a0a1e1fc200000000000000000000000002223fffff228c,0x1dddddddd99999999555555540a0a1e1fc21ff55fe01e1e1e1e19999999955555554eeefffff02aac,0x1fffffe01ffff9999e1e1e1e1dddddddd555555555554000004dfffffe01ffff5555e1e1e1e1dddddddd999999995554000004ccc,0x8081819f23fffffe01ffffdddde1e1e1e199999999555555555554000004ccc,0x1f9f9f9f9e1e1e1e199999999555555540a0a1e1f82a0000000000000000000000000a0a1e1e08081819f22ac,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999980a0a1e1e02dff99ff99fe01fe01e1e1e1e199999999555555540a0a1e1f02ccc,0x1fffffe01fffe0001e1e1e1e199999999555555540a0a1e1e02dffff9999fffe0001fe01fe01e1e1e1e199999999555555540a0a1e1e02eec,0x1f5f5e1e1e1e1e1e1999999995555555408081819823fffffe01fffe0001fe01fe01e1e1e1e199999999555555540a0a1e1e02eec,0x6e6e7e7ff23fdfdf9f9e1e1e1e199999999555555540a0a1e1f82aac,0x1fffffe01ffff5555fe01fe01f5f5e1e1e1e1e1e19999999804c00000001fffffe01ffff5555f5f5e1e1e1e1e1e19999999804acc,0xa0bfffff23fffffe01ffff9999f5f5e1e1e1e1e1e1999999995555555404ccc,0x15554000014155555e21ff55fe01e1e1e1e199999999555555540a0a1e1f02aac,0x1fffffe01ffff5555f9f9f9f9e1e1e1e1999999995554000004c000000000000000000000000000000015554000098999999d22cc,0x2a2a7e7ff23fffffe01ffff9999f9f9f9f9e1e1e1e1555555555554000004ccc,0x1fffffe01ffff5555ffe1ffe1e1e1e1e1999999995554000004dfffffe01ffff5555ff55ff55e1e1e1e1999999995554000004ccc,0xaaa1ffff23ffffffe1ffff5555fe01fe01e1e1e1e1999999995554000004ccc,0x1ffffff55fffffe01ffff5555e1e1e1e1999999995554000004dffffffe1fffffe01ffff5555e1e1e1e1999999995554000004ccc,0x1ff55fe01e1e1e1e199999999555555546667ffff02bfffffe01ffffddddffff5555e1e1e1e1999999995554000004ccc,0x1ffff5555ff99fe01e1e1e1e1999999995554000004bffff5555fe01fe01e1e1e1e199999999555400006667fffe02ccc,0x1fffffe01e1e1e1e19999999955555555555400001e1ffffe02c000000000000000000000000000000015554000018199999d20cc,0x1fffffe01f9f99999e1e1e1e1555555555554000004bfffffe01f5f55555e1e1e1e1999999995554000004aac,0x1fffffe01ffff9999e1e1e1e199999999555555555555414004dffff9999fffe0001fe01fe01e1e1e1e19999999955555554aaaabebe020ec,0x1ffffe1e1fffe0001fe01fe0199999999555555541e1e7e7e02dfffffe01ffff9999fffe0001e1e1e1e155555554666667fe020cc,0x1111199986667ffffd25fffffe01fffe0001e1e1e1e199999999555555541e1e7e7e02ccc,0x17601fe01555555546667ffff6276161e1e1555555546667ffffa266c,0x177760001555555546667fffee27ffff5555fe01fe01e1e1e1e1999999997777fffe6667fffe02ccc,0x1e1e1f9f9e1e1e1e1555555546667fffe0001999982a00000000000000017777ffff5555555400019999c26ac,0x6667fffe6601fe0000019999525e7e7ffffe1e1e1e155555554000199998288c,0x6667fffe6666000000019998d25ffe1ffe1fe01fe01e1e1e1e1555555546667fffe0001999902ccc,0x1fffffe01fffe0001e1e1e1e1555555546667fffe0001999802dffff5555fe01fe01e1e1e1e1555555546667fffe0001999802ccc,0x1f9f9f9f9e1e1e1e1555555546667fffe0001999982be1e1f9f9e1e1e1e199999999555555546667ffff82aac,0x1fdfdfdfde1e1e1e199999999555555546667ffff82bf9f9f9f9e1e1e1e1dddddddd555555546667ffff82aac,0x1ffe1ffe1fe01fe01e7e7ffffe1e1e1e1999999995555555502c0000000000000001e7e7ffffe1e1e1e18181999955555555824cc,0x1ffff5555fe01fe01e7e7ffffe1e1e1e1999999995555555402c00000001e7e7ffffe601fe01e1e1e1e19999999955555555028cc,0x1fffffe01fffe0001e7e7ffffe1e1e1e1999999995555555402c00000001e7e7ffffe7e60001e1e1e1e19999999955555554828cc,0x1e601fe01e1e1e1e199999999555555546667ffff02a000000000000000181819999555555546667ffffc26ac,0x1e7e7ffff99999999555555546061e1e1829e7e60001e1e1e1e199999999555555546667fffe82aac,0x1fff5fff5fe01fe01e1e1e1e199999999555555546667ffff02dfe61ffe1fe01fe01e1e1e1e199999999555555546667ffff02ccc,0x6667fffe6061f9f9f23ffff5555fe01fe01f5f5f5f5e1e1e1e1999999986667fffe02ccc,0x1ffff5555fe01fe01f9f9f9f9e1e1e1e199999999555555546667fffe02e00000001fff9fff9fe01fe01e1e1e1e199999999555555546667ffff02cec,0x1fffff9f9fffe0001fe01fe01e1e1e1e199999999555555546667fffe02fffff9999fffe0001fe01fe01f9f9f9f9e1e1e1e1555555546667fffe02eec,0x198019999555555546667ffffc27fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555546667fffe02eec,0x17777ffff555555546601fe01627fe660001fe01fe01e1e1e1e199999999555555546667fffe02ccc,0x1e7e7ffffe1e1e1e199999999555555546601fe0102be7e1ffe1e1e1e1e199999999555555546667fffe6601fe0102ccc,0x1fffffe01fffe0001e1e1e1e199999999555555546667fffe021f9f9f9f9e1e1e1e199999999555555546667fffe6601fe0102ccc,0x1ffff5555e1e1e1e199999999555555546667fffe6601fe0002c0000000000000000000000006667fffe666600006601fe00724cc,0x1ffe1ffe1e1e1e1e199999999555555546667fffe6601fe0102c00000001e7e1ffe1e1e1e1e199999999555555546667ffff82acc,0x6667fffe6661ffe1f23ffe1ffe1ff55ff55e1e1e1e199999999555555546667ffff02ccc,0x1fffffe01fffe0001ffe1ffe1e1e1e1e199999999555555546667fffe02fffff5555ffe1ffe1fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1e667ffffe1e1e1e19999999955555555829ffffffe1fffe0001fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1777755546667fffe66660000e2600000001777755546667fffee246c,0x1fe67fe01e1e1e1e199999999555555546667fffe6666000002c00000000000000000000000177775555555555546667fffee26cc,0x1fe67fe01e1e1e1e199999999555555546667ffff02a000000000000000000000001777755546667ffffe24ac,0x6667fffe66675554f23fffffe01e1e1e1e199999999555555546667fffe6666000002ccc,0x1ffffff55ffff5555fe01fe01e1e1e1e199999999555555546667fffe02fffffddddffff5555fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1fffffe01ffff5555e1e1e1e199999999555555546667fffe02dffff9999ffff5555fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1fffffe01ffff9999e1e1e1e199999999555555546667fffe02dfffffe01ffff5555fe01fe01e1e1e1e199999999555555546667fffe02eec,0x1f5f55555e1e1e1e1999999986667ffff829ff99fe01e1e1e1e199999999555555546667ffff02aac,0x1ffe1fe01e1e1e1e199999999555555546667ffff02a00000001f9f99999e1e1e1e1555555546667ffff828ac,0x6667fffe6667fe01723fffffe01e1e1e1e1e1e0000199999999555555546667fffe02ccc,0x1ff11fe01e1e1e1e199999999555555546667ffff02bffffffe1fffffe01fffe0001e1e1e1e199999999555555546667fffe02eec,0x1ff99fe01e1e1e1e1555555546667fffe0001999902bffff5555fe01fe01e1e1e1e199999999111000006667fffe02ccc,0x1ff99fe01e7e7ffffe1e1e1e1999999995555555502a00000001f9f9e1e1e7e7ffff9999999955555555820ac,0x1d5d55555999999986667ffffc27fff9ffe1fe01fe01e1e1e1e199999999555555546667ffff02ccc,0x1ff99fe01f9f9f9f9e1e1e1e199999999555555546667ffff02c00000001ff81fe01e1e1e1e199999999555555546667ffff02acc,0x1fff9ffe1ff99fe01e1e1e1e199999999555555546667ffff02c000000000000000000000000000000006667fffe6601fe01722cc,0x1ffe1ffe1ff99fe01e1e1e1e199999999555555546667ffff02dffff5555ff99fe01e1e1e1e199999999555555546667fffe02ccc,0x1ff99fe01e1e1e1e199999999555555546667fffe6666000002c00000000000000000000000199980001777755546667fffee24cc,0x1ff99fe01e1e1e1e19999999955555554eeefffff02a0000000000000001dddd555599999998eeefffffc26ac,0x1ffff5555ff99fe01e1e1e1e1999999991110000004bffff5555fe01fe01e1e1e1e19999999999980000eeeffffe02ccc,0x6061e1e00001819f23dddddddd999999995555555406061e1fc208c,0x1ff55ff55fe01fe01e1e1e1e1999999995555555406061e1f02c0000000000000000000000000000000006061e1e06001e01f22cc,0x1ffe1ffe1fe01fe01e1e1e1e1999999995555555406061e1f02dff99ff99fe01fe01e1e1e1e1999999995555555406061e1f02ccc,0x1ffff9999fffe0001fe01fe01e1e1e1e15555555406061e1e02dffff5555fe01fe01e1e1e1e1999999995555555406061e1e02ccc,0x1fffffe01fffe0001e1e1e1e1999999995555555406061e1e02dffff9999fffe0001fe01fe01e1e1e1e1999999995555555406061e1e02eec,0x1fff9ffe1fe01fe01e1e1e1e1999999995555555406061e1f02dfffffe01fffe0001fe01fe01e1e1e1e1999999995555555406061e1e02eec,0x1fffffe01ffff9999f9f9e1e1e1e1e1e1999999995555555404c0000000000000000000000000000000000000000aeaebebff22cc,0x1ff99fe01e1e1e1e1999999995555555406061e1f02a000000000000000000000000000000000607fffff22ac,0x19998000054555555e23ff99fe01fe01fe01e1e1e1e1999999995555555406061e1f02ccc,0x1fffffe01ffff9999f9f9f9f9e1e1e1e1999800015555555404c000000000000000000000001999800015555555418199999c20cc,0x6661ffff23ffffe1e1ffff9999ff99fe01e1e1e1e1999999995555555404ccc,0x1ff99fe01e1e1e1e199999999555555541e1fffff02a0000000000000000000000019998000014155555e20ac,0x1ff99fe01f5f55555e1e1e1e199999999049fffffe01e1e1e1e19999999999980001555555541e1ffffe02ccc,0x1fffffe01f9f99999e1e1e1e1999800015555555404bfffffe01f5f55555e1e1e1e1999999999998000004aac,0x1ffffff99ffffe1e1fffe0001e1e1e1e1999998015555555404dfffffe01ffffe1e1fffe0001e1e1e1e19999999955555554666667fe020ec,0x88889899d23ffffe1e1fffe0001fe01fe01e1e1e1e19999999955555554666667fe020ec,0x44444c4cf91aaaabebe88889899d224b,0x55555f5f55550000791aaaabebeaa00be017224b,0x1fffffe01fffe0001fe01fe01e1e1e1e19999999955555554aaaabebe02e00000001fffffe01fffe0001e1e1e1e19999999955555554aaaabebe02cec,0x1ddddd9d955555554aaaabebfc26000000015555414088889899d226c,0x1fffffe01fffe0001e1e1e1e1ddddd9d95555555404bff55ff41e1e1e1e19999999955555554aaaabebf02aac,0x1ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555548888989802200000001ffffe1e1fffe0001fe01fe01e1e1e1e15555555488889898022ec,0x1fffff9f9fffe0001fe01fe01e1e1e1e19999999955555554aaaabebe02e00000001fffff5f5fffe0001fe01fe01e1e1e1e199999998aaaabebe02cec,0x1fffffe01fffe0001e1e1e1e1999999995555555466667e7e02dffffffe1fffe0001fe01fe01e1e1e1e19999999955555554aaaabebe02eec,0x1ffffffe1fffe0001fe01fe01e1e1e1e1999999995555555466667e7e02ffffff9f9fffe0001fe01fe01e1e1e1e1999999995555555466667e7e02eec,0x19d9ddddd9999999814155555c27ffffe1e1fffe0001fe01fe01e1e1e1e199999999555555546666667e022ec,0x1ffff5555fffe0001fe01fe01e1e1e1e1999999981415555402c0000000000000001f9f9f9f9e1e1e1e19999999814155555828cc,0x1ffff9999fffe0001fe01fe01e1e1e1e1999999981415555402c000000000000000000000000000000001415555414140001e22cc,0x1fffffe01fffe0001e1e1e1e1999999981415555402bffffe1e1fffe0001fe01fe01e1e1e1e1999999981415555402ccc,0x1e01fe0014155555625819999814155555c2448,0x1ffffe1e1fffe0001fe01fe01999999981e1ffffe1415555402c000000000000000000000000000000001e1e000014155555e24cc,0x1fffffe01fffe0001e1e1e1e199999999555555541415555402dfffffe01fffe0001e1e1e1e1999999981e1ffffe1415555402ccc,0x1f9f9f9f9e1e1e1e15555555418199999828000000015d5ddddd5555555418199999c268c,0x1819999818180001d23ffff9999fffe0001fe01fe01e1e1e1e1555555541819999802ccc,0x1ffffe1e1fffe0001fe01fe01e1e1e1e1555555541819999802dffff5555fffe0001fe01fe01e1e1e1e1555555541819999802ccc,0x1e01fe0018199999525fffffe01fffe0001e1e1e1e1555555541819999802aac,0x1ffffe1e1fffe0001fe01fe01555555541e1ffffe1819999802c000000000000000000000000000000001e1e000018199999d24cc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999999555555541819999802e00000001fffffe01fffe0001e1e1e1e1555555541e1ffffe1819999802cec,0x1fffffe01fffe0001e1e1e1e199999999555555541819999802dffffe1e1fffe0001fe01fe01e1e1e1e199999999555555541819999802eec,0x1fffffe01fffe000199999999555555541e1ffffe0001e1e002dffffe1e1fffe0001fe01fe0199999999555555541e1ffffe02ccc,0x1fffffe01fffe0001f9f9f9f9e1e1e1e199999999555555541e1ffffe02e0000000000000000000000000000000000000000000000001819f9f9f22ec,0x1e1e00001e01fe01725fffffe01fffe0001e1e1e1e199999999555555541e1ffffe020cc,0x1e15ff55f23ffffe1e1fffe000199999999555555541e1ffffe1e01fe0002ccc,0x1fe1ffe01e1e1e1e199999999555555541e1ffffe1e1e000002dffffe1e1fe01fe0199999999555555541e1ffffe1e1e000002ccc,0x1fffffe01e1e1e1e199999999555555541e1ffffe1e1e000002c00000001fe1ffe01e1e1e1e199999999555555541e1fffff02acc,0x1fffffe01ffffe1e1fffe000199999999555555541e1ffffe02c00000000000000000000000000000000000000001e1f9999f22cc,0x1e1fe1e1f23e1ffffe1e1fe1e1b2248,0x1e1ffffe1e1ffe0172200000001e1ffe0172248,0x1e1ffe01f23fffffe01fffe0001e1e1e1e199999999555555541e1ffe00022cc,0x1f9f99999e1e1e1e1999999981415555582800000001f9f99999e1e1e1e0141555558268c,0x1ffffe1e1fffe0001fe01fe01e1e00001999999981415555402c0000000000000001ffe1fe01e1e1e1e19999999814155555028cc,0x1f9f99999e1e1e1e15555555418199999821fffffe01fffe0001e1e1e1e1e1e00001999999981415555402ccc,0x1ffe1fe01e1e1e1e1555555541819999902800000001f5f55555e1e1e1e0181999998268c,0x1f5f55555e1e1e1e19999999818199999829fffffe01fffe0001e1e1e1e1e1e00001555555541819999802ccc,0x1fffffe01fffe0001f5f55555e1e1e1e1999999981e1ffffe02dffffe1e1fffe0001fe01fe01f5f55555999999981e1ffffe02ccc,0x1fffffe01fffe0001f9f99999e1e1e1e1555555541e1ffffe02dffffe1e1fffe0001fe01fe01f9f99999555555541e1ffffe02ccc,0x1e1e0000199999999555555541e1fe1e1823ffffe1e1fffe0001ffe1fe0199999999555555541e1ffffe02ccc,0x1fffffe01fffe0001f9f9f9f9f5f55555e1e1e1e19999999804c0000000000000001e1e0000199999999555555541e1ffe01422cc,0x1fffffe01fffe0001f9f99999f5f55555e1e1e1e004bfffffe01ffffe1e1f5f55555e1e1e1e19999999804aac,0x1fffffe01ffffe1e1f9f99999e1e1e1e1999999995555555404c00000001fffffe01ffffe1e1f9f99999e1e1e1e15555555404acc,0x1ffffff99fffe0001e1e1e1e155555554666667fe02bfffffe01fffe0001e7e7e7ffe1e1e1e19999999955555554028cc,0x1fffffe01fffe0001e1e1e1e199999999555555540606061e023ffffffe1fffe0001e1e1e1e19999999955555554666667fe02ccc,0x1fffffe01fffe0001e1e1e1e1999999995555555418181998023fffffe01fffe0001e1e1e1e1999999995555555414141554022cc,0x555f5f5ff910606061ff222b]
def g10u2p5 := TailArchive.packed 7 524 #[0x1ffff4141fffe0001fe01fe01f9f9f9f9999999981414141402c00000001ffff4141fe01fe01f9f9f9f9999999981414141402acc,0x1ffffff41ffff4141e1e1e1e1999999981414141402bfffffe01fffe0001f9f9f9f999999999414141401414141402ccc,0x1ffff5555fffe0001fff9fff9fe01fe01e1e1e1e1999999981414141402fffff5555fffe0001ffe1ffe1fe01fe01f9f9f9f9999999981414141402eec,0x1ffffe1e1ffff5555ff99ff99fe01fe01e1e1e1e1999999981414141402e00000001ffffe1e1ffff5555fe01fe01f9f9f9f9999999981414141402cec,0x1ffffff99fffe0001e1e1e1e199999801555555541414141402c00000001fffffe01ffff5555e1e1e1e1999999981414000002acc,0x1ffff5f55fffe0001fe01fe01e1e1e1e1999999981414141402dfffffe01fffe0001e1e1e1e1999999995d5d5d5c1414141402ccc,0x1fffffe01fffe0001e1e1e1e1dddddddd555555541818181802dffff5555ff99ff99fe01fe01e1e1e1e1999999981e1e00001414141402eec,0x1fffffe01fffe0001e1e1e1e1d9d9d9d9555555541818181802dfffffe01ffffddddfffe0001e1e1e1e1555555541818181802ccc,0x1fffffe01ffff4141e1e1e1e199999999555555541818181802dffffff41ffff4141e1e1e1e199999999555555541818181802ccc,0x1ffff9801fffe0001ff55ff55e1e1e1e1555555541818181802c00000001fffffe01ffff8181e1e1e1e1555555541818181802acc,0x1ffff9e01fffe0001e1e1e1e1555555541818181802bfffffe01ffffe1e1ffff9999e1e1e1e1555555541818181802ccc,0x1f5f5e1e1999999995d5d5d5c1e1e1e1f828000000019f9f9e0155555554181818194268c,0x1fffffe01ffff9999fffe0001e1e1e1e1555555541c1c1c1c02dffff9801fffe0001fe01fe01e1e1e1e1555555541c1c1c1c02ccc,0x1dddddddd99999801555555541e1e1e01421fffffe01fffe0001e1e1e1e1dddddddd555555541e1e181802ccc,0x1ffffe1e1ffff5555ff99ff99fe01fe01f5f5f5f5999999981e1e1e1e02fffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e1999999981e181e1802eec,0x1ffff4141fffe0001ff99ff99fe01fe01f5f5f5f5999999981e1e1e1e02e00000001ffff4141ff99ff99fe01fe01f5f5f5f5999999981e1e1e1e02cec,0x1ffffff41ffff4141f5f5f5f5999999981e1e1e1e02bffff4141fe01fe01f5f5f5f5999999981e1e0000020ac,0x1ffffff41ffff4141f9f9f9f999999999555555541e1e1e1e02dffff4141fe01fe01f9f9f9f999999999555555541e1e0000020cc,0x1ffff4141ff99ff99fe01fe01e1e1e1e199999999555555541e1e000002000000001fffffe01ffff4141f9f9f9f999999999555555541e1e1e1e02cec,0x1ffff5f55fe01fe01e1e1e1e199999999555555541e1e000002dfffffe01ffffe1e1ffff9999f9f9f9f9555555541e1e1e1e02ccc,0x1ffff9801fffe0001e1e1e1e199999999555555541e141e1402dfffe1e01fe01fe01f9f9e1e199999999555555541e1e1e1e02ccc,0x1ffff5555fffe0001ff99ff99e1e1e1e199999801555555541e1e1e1e021ffffe1e1ffff5555fe01fe01e1e1e1e199999999555555541e181e1802eec,0x1ff99ff99f9f9e1e198019801555555541e1e1e1f02bffff5555fffe0001fe01fe01e1e1e1e199999999555555541e1e1e1c022ec,0x1ffff5555fe01fe01f5f5e1e1999999981e1e000002bffff9801fe01fe01f9f9e1e199999999555555541e1e1e1e02ccc,0x1fffffe01ffff9999e1e1e1e1dddddddd555555541e1e000002c00000001ffff5555fe1ffe01e1e1e1e1999999981414000002acc,0x1ffffe1e1fe01fe01f5f55555999999981e1e0000021fffffe01ffffdddde1e1e1e199999999555555541e1e000002ccc,0x1ff99ff99fe01fe01f5f5f5f599999999414141401e1e000102dffff5555ff99ff99fe01fe01f5f5f5f5e1e1e1e1999999981e1e000002eec,0x1ffff5555fff9fff9fe01fe01e1e1e1e199999999555555541e1e000002fffff5555ffe1ffe1fe01fe01f9f9f9f999999999555555541e1e000002eec,0x1ffff9801fe01fe01e1e1e1e1dddddddd555555541e1e000002dfffffe01ffff9999f9f9f9f9e1e1e1e1555555541e1e000002ccc,0x1fe1ffe01f5f55555e1e1e1e1999999981e1e000002bffff9801ff55ff55e1e1e1e199999999555555541e1e000002ccc,0x1fffffe01f9f99999e1e1e1e1555555541e1e000002bfffffe01f5f55555e1e1e1e1999999981e1e000002aac,0x1ffffff99ffff5555fffe0001e1e1e1e199999801555555541e1e1e1e02e0000000000000001ffff9e01e1e1e1e199999999555555541e1e000002aec,0x1fffffe01ffff5555fe01fe01f5f5e1e1999999981e1e1e1e02c00000001fffffe01ffff5555f5f5e1e1999999981e1e1e1e02acc,0x1fffffe01ffff9999f9f9e1e199999999555555541e1e1e1e02dfffffe01ffff9999f5f5e1e199999999555555541e1e1e1e02ccc,0x1fffffe01ffffe1e1f9f99999555555541e1e1e1e02bfffffe01ffffe1e1f5f55555999999981e1e1e1e02aac,0x199999801555555541e1e1e19421fffffe01ffffe1e1f9f9999999999999555555541e1e1e1e02ccc,0x1fffffe01f9f9f9f9e1e1e1e1dddddddd555555540607fffe02dfffffe01e1e1e1e1dddddddd99999999555555540a0bfffe02ccc,0x1fffffe01e1e1e1e1dddddddd99999999555555543e3e000002c00000001fffffe01e1e1e1e199999999555555540203fffe02acc,0x1ffff9999fffe0001fe01fe01e1e1e1e1dddddddcaaaabebe02000000001ffe1ffe1e1e1e1e1dddddddd55555554666667ff020cc,0x1777755542223fffee25ffffddddfffe0001fe01fe01e1e1e1e199999998aaaabebe020cc,0x1fffffe01fffe0001e1e1e1e1dddddddd99999998aaaabebe02c000000000000000000000000000000000000000088899999d20cc,0x1fffffe01fffe0001e1e1e1e1dddddddd555555541819999802dfffffe01fffe0001e1e1e1e1dddddddd999999981415555402ccc,0x1ffffffe1fffe0001e1e1e1e1dddddddd55555554666667fe02dfffffe01fffe0001e1e1e1e199999999555555541c1ddddc02ccc,0x1fffffe01fffe0001e1e1e1e1dddddddd5555555418181998021fffffe01fffe0001e1e1e1e1dddddddd9999999814141554020cc,0x1fffffe01e1e1e1e199999999555555540e0ffffe02a0000000000000000000000000000000008099999d22ac,0x1e9e9f9f9e1e1e1e1555555548889999982800000000000000008889999844455555c248c,0x1fffffe01fffe0001e1e1e1e15555555488899998021ffff5555fffe0001fe01fe01e1e1e1e08889999802aac,0x777700004444cccc692ee01fe00888999995244b,0x1f9f9f9f9e1e1e1e15555555488899999821e9e9f9f9e1e1e1e199999999555555558288c,0xe8e9f9f9f238989999955555555c244c,0x1fffffe01ffff5555e1e1e1e199999998eeeffffe02a000000000000000000000000eeee0000ee01fe00724ac,0x1ff11fe01e1e1e1e15555555488899999028000000000000000000000000eeeffe017228c,0x1ffff5555fffe0001ff99ff99f5f5f5f5e1e1e1e199999800040000000000000000000000000000000000000000088889899d22cc,0x1fffffe01fffe0001ff99ff99f5f5f5f5e1e141419999999804c00000001ff99ff99fe01fe01f5f5f5f5999999981e1ebebf020cc,0x1ff99ff99f5f5f5f5e1e1e1e155555554666667ff021ffff5555fffe0001ff99ff99fe01fe01f5f5f5f5999999981e1ebebe020ec,0x1fffffe01fffe0001f5f5f5f5e1e141419999999999999800041fffffe01ffff5555fffe0001f5f5f5f5e1e1e1e199999998666667fe020ec,0x1ffff5555fffe0001fe01fe01f5f5f5f5e1e1e1e199999998666667fe02000000001ffffff99ffff5555fffe0001f5f5f5f5e1e1e1e19999980004cec,0x1fffffe01fffe0001fe01fe01f5f5f5f5999999981e1ebebe02c00000001fffffe01fffe0001f5f5f5f5999999981e1ebebe02acc,0x1ffffff55fffe0001fe01fe01f5f5f5f5999999981e1ebebe02dffffff99fffffe01fffe0001f5f5f5f5e1e141419999999804ccc,0x809999800015555c25fffffe01ffff9999fffe0001f5f5f5f5e1e1e1e155555554666667fe020ec,0x1ffff5555fffe0001fe01fe01e1e1e1e00809999802a00000001e9e9f9f9e1e1e1e15555555408099999828ac,0xa01fe0008099999525fffffe01fffe0001e1e1e1e1555555540809999802aac,0x1f9f9f9f9e1e1e1e15555555408099999829fffffe01e1e1e1e1555555540a0bfffe0809999802aac,0x1fffffe01f9f9f9f9e1e1e1e199999999555555540a0bfffe02c00000000000000000000000000000000000000000809f9f9f22cc,0x1fffffe01ffff5555e1e1e1e1999999980a0bfffe02bfffffe01e1e1e1e199999999555555540a0bfffe020ac,0x505ff00b91a0bfffe0a0bfe0072247,0x1fff5fe01e1e1e1e1555555540809999902800000001f5f55555e1e1e1e0080999998208c,0x1fffffe01f5f55555e1e1e1e1999999980a0bfffe02bfffffe01f5f40001e1e1e1e1555555540809999802aac,0x1f5f40001e1e1e1e199999999555555540a0bfe00023fffffe01fdfd9999e1e1e1e1555555540a0bfffe02aac,0x809fdfdf23fdfdfdfde1e1e1e155555554080999998288c,0x1ffffff99fffe0001f5f5f5f5e1e1e1e155555554666667fe02dfffffe01fdfdfdfde1e1e1e199999999555555540a0bfffe02ccc,0x1fffffe01fffe0001e1e1e1e1dddddddd555555549898989802dfffffe01fffe0001f9f9f9f999999998bebebebe1414141402ccc,0x1fffebe01fffe0001e1e1e1e1555555549898989802bfffffe01fffe0001f9f9f9f955555554bebebebe9898989802ccc,0x1fffffe01fffe0001f9f9f9f99999999955555554bebebebe02c00000000000000000000000000000000bebebe0098989899524cc,0x1dddddddd9999999955555554bebebe01421fffffe01fffe0001fdfdfdfd9999999955555554bebebebe02ccc,0x1fffffe01fffe00019999999955555554bebebebeb8b8b8b802dfffffe01fffe0001b9b9b9b99999999955555554bebebebe02ccc,0x1fff9fff9fe01fe01f9f800019999999955555554bebebebf02dfffffe01ffff9999fffe0001f9f9f9f955555554bebebebe02ccc,0x1f9f9f9f99999999955555554bebebebebebebe01021fffffe01f9f9f9f9f9f800019999999955555554bebebebe02ccc,0x1fffffe01fffe0001e1e1e1e19999999955555554b8b8b8b802dfffffe01fffe0001f9f9f9f99999980155555554bebebebe020cc,0x1f9f9f9f9e1e1e1e19999999955555554bebebe0102000000000000000000000000000000000beb8beb9f22ac,0xbebebe01723fffebe01fffe0001f9f9f9f99999999955555554bebebebe02ccc,0x1ff99ff99fe01fe01e1e1e1e19999999955555554bebea0a102000000000000000000000000000000000bebebe00bebe0000720cc,0x1ffff9801fffe0001fe01fe01f9f9f9f955555554bebebebe02c00000001fff9fff9f9f9f9f99801980155555554bebebebf02acc,0x1fffffe01fffe0001f9f9f9f99801980155555554bebebebe02c00000001f9f9f9f9f9f800019801980155555554bebebebf828cc,0x1febffe01f9f9f9f99999999955555554bebebebebebe000002dfebffe01e1e1e1e1dddddddd9999999955555554bebe000002ccc,0x1febffe01f9f9f9f99999999955555554bebebebf02bfffffe01e1e1e1e1dddddddd9999999955555554bebe000002ccc,0x1ffffff99fffe0001e1e1e1e19999980155555554bebebebe02dfffffe01f9f9f9f99999999955555554bebebebebebe000002ccc,0x1ffff4141fe01fe01f9f9f9f9555555549898989802bfffffe01fffe0001e1e1e1e1d9d9d9d9555555549898989802ccc,0x1fffffe01fffe0001f9f9f9f955555555414141409898989802dffff4141fffe0001fe01fe01f9f9f9f9555555549898989802ccc,0x1fffffe01ffff4141e1e1e1e1555555549898989802bffffff41ffff4141e1e1e1e1555555549898989802aac,0x1fffffe01ffff4141e1e1e1e199999999555555549898989802dffffff41ffff4141e1e1e1e199999999555555549898989802ccc,0x1d9d9d9d955555554bebebe01421fffffe01fffe0001f9f9f9f9d9d9d9d955555554bebebebe02ccc,0x1ffffff41fffe0001f9f9f9f99999999955555554bebebebe02dfffffe01fffe0001999999995555555541414140b8b8b8b802ccc,0x1ffffff41ffff4141f9f9f9f99999999955555554bebebebe02dffff4141fe01fe01f9f9f9f99999999955555554bebe0000020cc,0x1f9f9f9f9999999995555555541414140bebebe01021fffffe01ffff4141f9f9f9f99999999955555554bebebebe02ccc,0x1febffe01f9f9f9f9999999995555555541414140bebe000002c00000001febffe01e1e1e1e1d9d9d9d955555554bebe000002acc,0x1fffffe01f9f9f9f9999999995555555541414140bebe000002c00000001fffffe01e1e1e1e1d9d9d9d955555554bebe000002acc,0x1f9f9f9f99801980155555555414141400607ffff821ffff4141e1e1e1e19999999955555554bebebe00020ac,0x1fffffe01f9f9f9f99999999955555555414141400607fffe02dfff9fff9fe01fe019999999955555555414141400607ffff02ccc,0x1ffff9801fffe0001fff9fff9f9f9f9f9555555554141414004dfffffe01fffe0001f9f9f9f95555555541414140666667fe020cc,0x1ffff4141fe01fe01e1e1e1e15555555488889898021fff9fff9f9f8000198019801555555554141414104aac,0x1ff41ff41e1e1e1e155555554888999990280000000000000001c9c9d9d955555555c248c,0x8889d9d9d23ffff4141fe01fe01e1e1e1e1555555548889999802aac,0xa8a9f9f9f23ffffff99fffe0001e1e1e1e15555555541414140666667fe02ccc,0x1fff9fff9fe01fe0199999999555555541e1ebebf021ffff5555fffe0001fff9fff9e1e1e1e19999980155555554040cc,0x1ffff5555fffe0001fff9fff9fe01fe0199999999555555541e1ebebe02000000001fffffe01fffe0001fff9fff9e1e14141999999995555555404cec,0x1fffffe01ffff5555fffe0001f9f9f9f9e1e1e1e155555554666667fe020000000000000000000000001fff9fff9e1e1e1e155555554666667ff020ec,0x1fffffff9ffff5555fffe0001e1e1e1e1999998015555555404dfffffe01fffe0001f9f9f9f9e1e141419999980155555554040cc,0x1fffffe01fffe0001f9f9f9f999999999555555541e1ebebe02dffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e155555554666667fe020ec,0x1fffffff9fffffe01fffe0001e1e14141999999995555555404dfffffe01fffe0001fe01fe01f9f9f9f999999999555555541e1ebebe02eec,0x1f9f9f9f9e1e1e1e15555555488889899821ffffff55fffe0001fe01fe01f9f9f9f999999999555555541e1ebebe02eec,0x1fffffe01e1e1e1e1555555540607fffe0001999802a00000000000000000000000000000000a8a8b8b9f22ac,0x607fffe0607fe00723fffffe01e1e1e1e199999999555555540607fffe020ac,0x1fffff9f9fe01fe01e1e1e1e1555555540607fffe0001999802c00000001fffffe01f9f99999e1e1e1e1555555540607fffe02acc,0x1fffffe01e1e1e1e199999999555555540607fffe0001f9f802dfffffe01f9f9f9f9e1e1e1e1555555540607fffe0001999802ccc,0x1fff9fff9e1e1e1e198019801555555540607ffff02bfffff9f9e1e1e1e199999999555555540607fffe0601fe0002ccc,0x1ffff9801fe01fe01f9f9f9f9e1e1e1e1555555540607fffe02dffff5555fe01fe01f9f9f9f9e1e1e1e198019801555555540607fffe02eec,0x1fffffe01ffff9999f9f9f9f9e1e1e1e1555555540607fffe02dffff5555fff9fff9fe01fe01e1e1e1e199999999555555540607fffe02eec,0x1f9f9f9f9e1e1e1e199999999555555540607fffe0607fe00022000000000000000000000000000000000607fffe0607f9f8f22cc,0x1fffffff9fffe0001e1e1e1e155555554666667fe02bfffffe01f9f9f9f9f9f99999e1e1e1e1555555540607fffe02ccc,0x1fffffe01e1e1e1e1dddddddd99999999555555547e7e000002dfffffe01fffe0001e1e1e1e199999999555555545c5c5c5c02ccc,0x1ffffe1e1ffff5555ff99ff99e1e1e1e1999998015555555404000000001ffff5401fe01fe01e1e1e1e1555555548889999802acc,0x1ffffe1e1fffe0001ff99ff99fe01fe0199999999555555541e1ebebe02e00000001ffff5555fffe0001ff99ff99e1e1e1e155555554666667fe020ec,0x1ffffe1e1ffff5555ff99ff99fe01fe0199999999555555541e1ebebe02ffffffe01fffe0001ff99ff99e1e1e1e199999999555555541e1ebebe02eec,0x1fff9fff9f9f99801e1e1e1e155555555041ffffe1e1fffe0001ff99ff99e1e1e1e155555554666667fe020cc,0x1fff9fff9fdfd5555e1e1e1e1980198015555555504a00000001f9f9f9f9e1e1e1e155555554060667ff822ac,0x1ffff9801fe01fe01f9f9f9f9e1e1e1e1555555546667fffe02c00000001fff9fff9e1e1e1e198019801555555546667ffff02acc,0x1ff99ff99e1e1e1e1980198015555555406061e1f02bffff9801ffe1ffe1e1e1e1e199999999555555546667fffe02ccc,0x1ffff5555fffe0001ffe1ffe1e1e1e1e19999999955555554666667fe02000000001ffff9801fe01fe01e1e1e1e1999999995555555406061e1e02cec,0x8899999d23fffffe01fffe0001ffe1ffe199999999555555541e1ebebe02ccc,0x1ffffe1e1ffff5555fe01fe01e1e1e1e0888898980200000000000000000000000000000000088889999d22ac,0x1ffffffe1ffff5555fe01fe01e1e1e1e199999998aaaabebe02dffffe1e1ffff5555fe01fe01e1e1e1e19999999888889898020cc,0x1ffffff99ffffe1e1ffff5555e1e1e1e1999998015555555404dfffffe01ffffe1e1ffff5555e1e1e1e19999999955555554666667fe020ec,0x1ffff5555fffe0001fe01fe01e1e1e1e088889898021ffffe1e1ffff5555fe01fe01e1e1e1e19999999955555554666667fe020ec,0x1fffffe01ffff5555e1e1e1e199999998aaabfffe021fffffe01ffff5555e1e1e1e199999998aaaabebe02aac,0x1ffffff99ffff5555fffe0001e1e1e1e155555554666667fe02dfffffe01fffe0001e1e1e1e1e1e141419999999955555554666667fe020ec,0x1fffffe01fffe0001e1e1e1e19999999999999801555555541e1ebebe021ffffffe1ffff5555fffe0001e1e1e1e19999999955555554666667fe02eec,0x1ffffffe1fffe0001e1e1414199999999999998015555555404dffffff99fffe0001e1e1e1e1e1e14141999998015555555404ccc,0x1ffffff99fffffe01fffe0001e1e1e1e199999999555555541e1ebebe02e0000000000000000000000000000000000000000000000001e1ebe01722ec,0x1ffffff55ffffe1e1fe01fe0199999999555555541e1ebebe02dffffffe1fffffe01fffe000199999999555555541e1ebebe02ccc,0x1fffffe01fffe0001e1e1e1e0888999980001555402a00000001e9e9f9f9e1e1e1e08889999800015555828ac,0x1e9e9f9f9e1e1e1e1999999980001555582800000000aa01fe0088899998000155554268c,0x18989999800015555c25f9f9f9f9e1e1e1e088899998000155558288c,0x5555ff000000aaaab12a8a9f9f800015555e244b,0x1fdfdfdfde1e1e1e15555555488899999829e9e9f9f9e1e1e1e1dddddddd555555558288c,0x1ffffddddfffe0001fe01fe01e1e1e1e1555555548889999802dffff5555fffe0001fe01fe01e1e1e1e1dddddddc8889999802ccc,0x1ffe1ffe1fe01fe01e9e9f9f9555555548889999902bfffffe01fffe0001e1e1e1e1dddddddd555555548889999802ccc,0x1ffff9999fffe0001fe01fe01e9e9f9f9e1e1e1e15555555402c00000001ffe9fff9fe01fe01e1e1e1e1555555548889999902acc,0x1ffffe1e1fffe0001fe01fe01e9e9f9f9555555548889999802dffff5555fffe0001fe01fe01e9e9f9f9e1e1e1e08889999802ccc,0x1fffffe01fffe0001e9e9f9f9e1e1e1e1555555548889999802dfffff9f9fffe0001fe01fe01e1e1e1e1555555548889999802ccc,0x1e9e1f9e1555555548889999982600000001dd55dd5488899999c246c,0x1ffff5555fffe0001ff55ff55fe01fe01e1e1e1e08889999802c00000001ffff9801fe01fe01e1e1e1e1555555548889999802acc,0x1ffffff55fffe0001fe01fe01e1e1e1e1555555548889999802dfffffe01fffe0001ff55ff55e1e1e1e1555555548889999802ccc,0x1fffffe01fffe0001ffe1ffe1e1e1e1e1555555548889999802dffff5555fffe0001ffe1ffe1fe01fe01e1e1e1e08889999802ccc,0x1fffffe01ffff9999e1e1e1e1555555548889999802bffffffe1fffe0001fe01fe01e1e1e1e1555555548889999802ccc,0x1e9e9e1e1555555548889999982600000001dddd555488899999c246c,0x1ffff5555fe01fe01e1e1e1e0888999988888000002a00000001fe89fe01e1e1e1e15555555488899999028ac,0x1fffffe01ffff5555e1e1e1e088899998029ffffe1e1ffff5555fe01fe01e1e1e1e08889999802aac,0x1fffffe01ffff5555fffe0001e1e1e1e08889999802bfffffe01ffff5555fe01fe01e1e1e1e08889999802aac,0x1ffffff55ffff5555fffe0001fe01fe01e1e1e1e08889999802dffffddddffff5555fffe0001fe01fe01e1e1e1e08889999802ccc,0x1fffffe01ffff5555fe01fe01e1e1e1e1555555548889999802c00000001fffffe01ffff5555e1e1e1e1555555548889999802acc,0x1e9e99999e1e1e1e155555555827ff55fe01e1e1e1e155555554888999990288c,0x1ffe1fe01e1e1e1e1555555548889999902800000001f5f55555e1e1e1e0888999998268c,0x1ffffff55fffffe01fffe0001e1e1e1e1555555548889999802c00000001fffffe01e1e1e1e1e1e00001555555548889999802acc,0x1ff555555fe01fe01e1e1e1e088899999029ffffffe1fffffe01fffe0001e1e1e1e1555555548889999802ccc,0x14141555488899999c24a8a9f9f888899999d204c,0x1ebea0001e1e1e1e15555555488899998829ea01fe01e1e1e1e155555554888999990288c,0x15401555488899999c25e9e9f9f955555554a0a1e1e0888999998288c,0x1e9e9f9f9e1e1e1e155555554aa01fe008889999902bfeaa0001fe01fe01e1e1e1e1555555548889999802aac,0xaaaa0000aa01fe0088899998527ffff5555fffe0001e1e1e1e0aa01fe008889999802aac,0x1e9e9f9f9e1e1e1e155555554aaaa00008889999882bffff5555fe01fe01e1e1e1e0aaaa00008889999802aac,0x1feabfe01e1e1e1e15555555488899999029feabfe01e1e1e1e155555554aaaa00008889999802aac,0x1fffffe01ffff5555e1e1e1e0aaabfffe8889999802bfffffe01e1e1e1e155555554aaaa00008889999802aac,0x5555ff004444cccca92aaab555488899999c244b,0x1ffe1ffe1fe01fe01e9e9f9f9999999995555555502a00000001e9e9f9f9e1e1e1e18989999955555555820ac,0x1ffffe1e1fffe0001fe01fe01e9e9f9f99999999955555554021ffff5555fffe0001fe01fe01e9e9f9f9e1e1e1e19999999802ccc,0x1fff9fff9fe01fe01e1e1e1e1555555548889999902bfffffe01fffe0001e9e9f9f9e1e1e1e1999999995555555402ccc,0x1fffffe01fffe0001f9f9f9f9e1e1e1e1555555548889999802dffff5555fffe0001fe01fe01f9f9f9f9e1e1e1e08889999802ccc,0x1fffffe01ffff5555e1e1e1e1999999988889999802bffffe1e1ffff5555fe01fe01e1e1e1e1999999988889999802ccc,0x1ff99fe01e1e1e1e15555555488899999029fffffe01ffff5555e1e1e1e199999999555555548889999802ccc,0x11111555488899999c25ffff5555fe01fe01e1e1e1e1999800008889999802aac,0x1bbba00015555555488899998c27ba01fe0155555554888999994266c,0x1e9e9f9f99999999955555554a0a1e1e182800000001b9b9f9f95555555488899999c268c,0x1f9f9f9f9e1e1e1e155555554aa01fe008889999902be9e9f9f9e1e1e1e19999999955555554aa01fe0102aac,0x1f9f9f9f9e1e1e1e155555554aaaa00008889999882be9e9f9f9e1e1e1e19999999955555554aaaa000082aac,0x1f9f9f9f9e1e1e1e1555555548889dddd829e9e9fdfde1e1e1e199999999555555558288c,0x1ffff9999fffe0001fe01fe01e1e1e1e1555555548889dddc02dffff5555fffe0001fe01fe01e1e1e1e1999999988889dddc02ccc,0x1dddddddd55555554a8a9f9f9c21fffffe01fffe0001e1e1e1e199999999555555548889dddc02ccc,0x1fffffe01ffff5555e1e1e1e1dddddddd99999998aaabfffe02c0000000000000000000000000000000000000000a8a9fdfdf22cc,0x1dddddddd55555554aaab9999c21fffffe01ffff9999e1e1e1e1dddddddd55555554aaabfffe02ccc,0xaaabddddf23fffffe01ffffdddde1e1e1e19999999955555554aaabfffe02ccc,0x18989999941415555c25dddddddd9999999955555554aaabfe014208c,0x1fffffe01fffe0001e1e1e1e1898999995555555402bffff5555fffe0001fe01fe01e1e1e1e18989999802aac,0x1ea01fe01e1e1e1e18989999955555555029f9f9f9f9e1e1e1e189899999555555558288c,0x1ebea0001ea01fe01e1e1e1e1999999995555555402a00000001ebea0001e1e1e1e18989999955555554828ac,0x1ebebfe01e1e1e1e19999999955555555029fffffe01ffff5555ebebffffe1e1e1e19999999802aac,0x1ffff9999fffe0001fe01fe01e1e1e1e155555554a8a9f9f802dffff5555fffe0001fe01fe01e1e1e1e199999998a8a9f9f802ccc,0xaa01fe00a8a9f9f9721fffffe01fffe0001e1e1e1e19999999955555554a8a9f9f802ccc,0x5554fffcf91aaaa0000a8a9f9f8f204b,0x1fffffe01ffff9999f9f9f9f9e1e1e1e155555554aaabfffe02dfffffe01ffff5555f9f9f9f9e1e1e1e199999998aaabfffe02ccc,0xaaabf9f9f23f9f9f9f9e1e1e1e155555554aaab99998208c,0x18989999955555554aa01fe01427f9f9f9f9e1e1e1e19999999955555554aaabfe01020ac,0xaaabfe01723ebea0001e1e1e1e19999999955555554aa01fe0002aac,0x1ffff5555e1e1e1e199999998aaaa0000aa01fe0002a000000000000000000000000aaabfe00aaaa0000720ac,0x1fffffe01ffff5555ff55ff55e1e1e1e199999998aaabfffe02df9f9f9f9e1e1e1e19999999955555554aaaa0000aa01fe0002ccc,0xaaabff55f23ff55ff55e1e1e1e19999999955555554aaabfe01020ac,0xaaab9800f23ebe9fff9e1e1e1e199999999555555558288c,0x1ffffffe1ffff5555fe01fe01e1e1e1e199999998aaabfffe02dfffffe01ffff5555ffe1ffe1e1e1e1e199999998aaabfffe02ccc,0xaaabffe1f23ffe1ffe1e1e1e1e19999999955555554aaabfe01020ac,0x18989999955555554aaaa0000c26000000018889999955555555c246c,0x1ffff5555feabfe01e1e1e1e199999998aaabfffe02bea01fe01e1e1e1e19999999955555554aaaa000002aac,0x1ffff5555e1e1e1e199999998aaabfffeaaabfe0002000000001ffff5555e1e1e1e199999998aaabfe00020ac,0x1ffffffe1fffffe01ffff5555e1e1e1e199999998aaabfffe02c00000001fffffe01ffff5555e1e1e1e199999998aaabfe00020cc,0x1ffff5555fe01fe01e1e1e1e199999998aaabfe00021ffffff55fffffe01ffff5555e1e1e1e199999998aaabfffe02ccc,0x1fffffe01ffffddddffff5555e1e1e1e199999998aaabfffe02c00000001ffff5555fffe0001e1e1e1e199999998aaabfe00020cc,0x1ffff5555fffe0001fe01fe01e1e1e1e199999998aaabff54023ffff5555fffe0001fe01fe01e1e1e1e199999998aaabdddc022cc,0x1fffffe01ffff5555e1e1e1e19999999955555554aaabfe0002000000001ffff5555e1e1e1e19999999955555554aaabfe00020cc,0x1ffff9999e1e1e1e19999999955555554aaabfe00021ffff5555fe01fe01e1e1e1e19999999955555554aaabfe00020cc,0x1fffffe01e1e1e1e19999999955555554aaab999802a00000001ebebf9f9e1e1e1e19999999955555555828ac,0x1ffff5555ff99fe01e1e1e1e199999998aaabfffe02a00000000000000000000000000000000aa89fe01722ac,0xa8a99999d23fffffe01f5f55555e1e1e1e199999998aaabfffe02aac,0x1e1e000019999999955555554aaabfe00421fffffe01f9f99999e1e1e1e155555554aaabfffe02aac,0x1ebebffe1e1e1e1e19999999955555554aaabfe0102bffffff55fffe0001e1e1e1e19999999955555554aaabfe0002ccc,0x1ffffffe1fffe0001e1e1e1e19999999955555554aaabfe0002dfffffe01fffe0001ebebffe1e1e1e1e19999999955555554028cc,0x1fffffe01fffe0001e1e1e1e19999999955555554aaabffe0023fffffe01fffe0001e1e1e1e19999999955555554aaabff54022cc,0x1ff55fe01e1e1e1e08889999800015555029ebebffe1e1e1e1e199999999555555558288c,0x1e9e9f9f9e1e1e1e1dddd99995555555582800000000000000008889999800015555c248c,0x1f5f5e1e1e9e9f9f95555555488899999829fdfdf9f9e1e1e1e155555554888999998288c,0x1c9c9999955555555c25ff55fe01e9e9f9f9e1e1e1e1555555548889999902aac,0x1ffff5555fffe0001ff55fe01e1e1e1e08889999802a00000001ff41fe01e1e1e1e15555555488899999028ac,0xaa01fe0088899999521fffffe01ffff5555e1e1e1e1555400008889999802aac,0x1f5f5e1e1e9e9f9f99999999955555555821ff55fe01e1e1e1e155555554aaaa00008889999802aac,0x1ff55fe01f9f9f9f9e1e1e1e1555555548889999902bff55fe01e9e9f9f9e1e1e1e1999999995555555502aac,0x1dddd999955555554a8a9f9f9c2000000000aaaa000088899998d206c,0x1dddd999955555554aaabfe01421fffffe01ffff5555e1e1e1e1dddd9998aaabfffe02aac,0x1ff55fe01e1e1e1e19999999955555554a8a9f9f902a00000001ff55fe01e1e1e1e18989999955555555028ac,0xaaaa0000aa01fe00721dddd999955555554aaaa0000aa01fe004288c,0x15d5d5d5c0a0a1e1fe25ffff5555e1e1e1e19999999955540000aaabfe00020ac,0x1fffffe01ffff5555fe01fe01e1e1e1e1999999980a0a1e1e02c00000001fffffe01ffff5555e1e1e1e1999999980a0a1e1e02acc,0x1fffffe01ffff9999e1e1e1e19999999955555554aaaabebe02dfffffe01ffff9999e1e1e1e199999999555555540a0a1e1e02ccc,0x1ffff5555fe01fe01e1e1e1e17777fffe0001999802a000000000000000000000001777755546667fffee24ac,0x6667fe0000019999525777755546667fffe00019998c266c,0x1f7f75555e1e1e1e1999999986667fffe829f7f75555e7e7ffffe1e1e1e1999999988288c,0x1ffff5555e1e1e1e1999999997777fffe6601fe0002bfffffe01ffff9999f9f9f9f9e1e1e1e1555555546667fffe02ccc,0x1fe67fe01e1e1e1e199999999777755546667fffe02a0000000000000001777755546667fffe6601fe00626ac,0x1fffffe01f5f55555e1e1e1e1999999986667fffe02bfffffe01e1e1e1e199999999777755546667fffe02aac,0x1ff99fe01e1e1e1e199999999777755546667fffe02bfffffe01f9f99999e1e1e1e1555555546667fffe02aac,0x1ffff5555ff99fe01e1e1e1e199999998eeeffffe02a00000000000000000000000000000000ee89fe01722ac,0x157555f5406061e1fe2555555d5c06061e1fe244c,0x1fffffe01ffff9999e1e1e1e1999999995555555406061e1e02dfffe1e01fe01fe01e1e1e1e1999999995555555406061e1e02ccc,0x1e9e9f9f9e1e1e1e15555555488889899829ffffff99ffffe1e1fffe0001e1e1e1e155555554666667fe02ccc,0xaa00be0088889899525fffffe01fffe0001e1e1e1e1555555548888989802aac,0x5555000055005f00392aaaa000088889898d244b,0x1ff55ff41e1e1e1e15555555488889899028000000000000000000000000aaaabe017228c,0x1fffff9f9fffe0001fe01fe01e1e1e1e1555555548888989802dffffe1e1fffe0001fe01fe01e9e9f9f95555555488889898026cc,0xaaaab8b9f23ffffffe1fffe0001fe01fe01e1e1e1e1555555548888989802ccc,0x1fffffe01fffe0001e1e1e1e19d9ddddd999999981415555402c0000000000000000000000000000000000000000aaaabea1f22cc,0x1fffffe01fffe0001e1e1e1e15d5ddddd555555541819999802c000000000000000000000000000000001e1ffe0014155555624cc,0x1fffffe01fffe0001e1e1e1e199999999555555541819f9f802c000000000000000000000000000000001e1ffe0018199999524cc,0x1ffffe1e1fffe0001fe01fe01f9f999981415555402a000000000000000000000000000000001e1ffe01722ac,0x1fffffe01fffe0001f5f55555e1e1e1e01819999802bfffffe01fffe0001f9f99999e1e1e1e01415555402aac,0x1f9f99999e1e1e1e1555555541e1ffe01021f5f55555e1e1e1e1999999981e1ffe010208c]
def g10u2p6 := TailArchive.packed 6 94 #[0x1ffff4141ff99ff99fe01fe01f5f5f5f5999999981e1e000002000000001ffffff41ffff4141f9f9f9f9999999981414141402acc,0x1ffff5555e1e1e1e199999998eeeffe00021fffffe01ffff5555e1e1e1e0888999980208c,0x1fffffe01fffe0001ff99ff99f5f5f5f5999999981e1ebebe02dffff5555fffe0001ff99ff99f5f5f5f5e1e1e1e0666667fe020cc,0x1ffffff99ffff5555fffe0001f5f5f5f5e1e1e1e0666667fe02dfffffe01fffe0001f5f5f5f5e1e1414199999998666667fe020cc,0x1ffffff99fffe0001f5f5f5f5e1e141419999980004bfffffe01fffe0001f5f5f5f599999999999998001e1ebebe020cc,0x1fffffe01ffff5555e1e1e1e008099998029ffffff99fffffe01fffe0001f5f5f5f5999999981e1ebebe02ccc,0x1fffffe01f5f55555e1e1e1e008099998029ffff5555e1e1e1e1999999980a0bfe000208c,0x1ffff9801fffe0001fff9fff9f9f9f9f955555554bebebebe02c0000000000000001f5f55555e1e1e1e1999999980a0bfe00020cc,0x1fff9fff99801980155555555414141400607ffff02bfff9fff9f9f800019801980155555554bebebebf02aac,0x1fffffe01fffe0001fff9fff999999999555555541e1ebebe02dffff5555fffe0001fff9fff9e1e1e1e155555554666667fe020cc,0x1fffffff9ffff5555fffe0001e1e1e1e155555554666667fe02dfffffe01fffe0001f9f9f9f9e1e1414155555554666667fe020cc,0x1fffffff9fffe0001e1e14141999998015555555404bfffffe01fffe0001f9f9f9f999999801555555541e1ebebe020cc,0x607fe000001f9f8725fffffff9fffffe01fffe000199999999555555541e1ebebe02ccc,0x1ffffe1e1ffff5555ff99ff99e1e1e1e155555554666667fe020000000000000000000000000000000000607f9f80601fe00724cc,0x1ffffe1e1ffff5555fe01fe01e9e9f9f88888989802000000001fff9fff9e1e1e1e155555554060667ff020ac,0x1ffffe1e1ffff5555fe01fe01e9e9f9f999999998021ffffffe1ffff5555fe01fe01e1e1e1e08888989802aac,0x1ffffff99ffffe1e1ffff5555e1e1e1e155555554666667fe02c00000001ffff5555fe01fe01e1e1e1e199999998aaaabea0020cc,0x1ffff5555e1e1e1e199999998aaaabe00021fffffe01ffff5555e1e1e1e0888898980288c,0x1fffffe01fffe0001e1e1e1e19999999955555554666667fe1e1ebebe000000000000000000000000001ffff5555e1e1e1e199999998aaabfe00020ec,0x1ffffffe1fffe0001e1e141419999999955555554666667fe02dffffff99fffe0001e1e1e1e1e1e1414155555554666667fe02ccc,0x1ffffffe1fffe00019999999999999801555555541e1ebebe02dffffff99fffe0001e1e1e1e199999801555555541e1ebebe02ccc,0x1fffffe01ffffdddde1e1e1e1555555548889999802bfffffe01ffff5555e1e1e1e1dddddddc8889999802aac,0x1ffffe1e1ffff5555fe01fe01e9e9f9f88889999802bfffffe01ffff9999e9e9f9f9e1e1e1e15555555402aac,0x1fffffe01ffff5555ff55ff55e1e1e1e08889999802bfffffe01ffff5555e9e9f9f9e1e1e1e08889999802aac,0x1ffffffe1ffff5555fe01fe01e1e1e1e08889999802bfffffe01ffff5555ffe1ffe1e1e1e1e08889999802aac,0x1ffff5555fe89fe01e1e1e1e088899998029ffff5555fe01fe01e9e9e1e0888999980288c,0x1ffffff55fffffe01ffff5555e1e1e1e08889999802bffffffe1fffffe01ffff5555e1e1e1e08889999802aac,0x1fffffe01e9e99999e1e1e1e155555554029fffffe01ffffddddffff5555e1e1e1e08889999802aac,0x1ffff5555feabfe01e1e1e1e088899998029fffffe01f5f55555e1e1e1e0888999980288c,0x1fffffe01ffff5555e9e9f9f9e1e1e1e19999999802a00000001ffff5555e1e1e1e0aaabfe0088899998020ac,0x1ffff5555ff99fe01e1e1e1e088899998029fffffe01ffff5555f9f9f9f9e1e1e1e08889999802aac,0x1fffffe01ffff9999e1e1e1e1555555548889dddc02bfffffe01ffff5555e1e1e1e1999999988889dddc02aac,0x1ffff9999e1e1e1e1dddddddd55555554aaabfe00021ffff5555e1e1e1e1dddddddd99999998aaabfe00020ac,0x1ffffdddde1e1e1e19999999955555554aaabfe00021fffffe01e1e1e1e1dddddddd55555554aaab999802aac,0x1fffffe01ffff5555e1e1e1e189899998029fffffe01e1e1e1e19999999955555554aaabdddc02aac,0x1fffffe01ffff5555e1e1e1e199999998a8a9f9f802a00000001ffff5555ebebfe01e1e1e1e199999998020ac,0x1ffff5555f9f9f9f9e1e1e1e199999998aaabfe00021fffffe01ffff9999e1e1e1e155555554a8a9f9f802aac,0x1fffffe01f9f9f9f9e1e1e1e155555554aaab999802bffff9999f9f9f9f9e1e1e1e155555554aaabfe00020ac,0x1ffff5555ffe1ffe1e1e1e1e199999998aaabfe00021ffff5555ff55ff55e1e1e1e199999998aaabfe00020ac,0x1ffff5555ebebffe1e1e1e1e199999998aaabfe00021ffff5555fe01fe01e1e1e1e199999998aaabffe0020ac,0x1ffffddddffff5555e1e1e1e199999998aaabfe00021ffffff55ffff5555e1e1e1e199999998aaabfe0002aac,0x1ffffffe1ffff5555e1e1e1e199999998aaabfe0002bfffffe01ffff5555ebebffe1e1e1e1e199999998020ac,0x1fffffe01ffff5555e1e1e1e199999998aaabff54021fffffe01ffff5555e1e1e1e199999998aaabffe0020ac,0x1fffffe01ffff5555e1e1e1e199999998aaabdddc02bffff5555fe01fe01ebebffe1e1e1e1e199999998020ac,0x1f5f55555e1e1e1e199999998aaabfe00021ffff5555e1e1e1e199999998aa89fe000288c,0x1f9f99999e1e1e1e155555554aaabfe00021fffffe01e1e1e1e155555554a8a999980288c,0x1ffff5555e1e1e1e199999998ee89fe00029ffff5555e1e1e1e1dddd9998aaabfe000208c]
def g10u2p7 := TailArchive.packed 5 8 #[0x1ffffff99fffe0001f5f5f5f5e1e14140666667fe02bfffffe01fffe0001f5f5f5f599999998666667fe1e1ebebe000cc,0x1fffffe01fffe0001f9f9f9f955555554666667fe1e1ebebe00000000001ffffff99fffe0001f5f5f5f5999998001e1ebebe02acc,0x1fffffff9fffe000199999801555555541e1ebebe02bfffffff9fffe0001e1e1414155555554666667fe02aac,0x1ffffffe1fffe00019999999955555554666667fe1e1ebebe00dffffff99fffe0001e1e1e1e155555554666667fe1e1ebebe00ccc]
def g10u2p8 := TailArchive.packed 4 2 #[0x1fffffff9fffe000155555554666667fe1e1ebebe00bffffff99fffe0001f5f5f5f4666667fe1e1ebebe00aac]
def g10u2h : Array Nat := #[0x8f,0x1f6cb06,0x4f,0x9b,0x504022,0x97,0x1f6ca0a,0xd3,0x174d20a,0xa7,0x1241412,0xb0c512,0x174d242,0x11b,0xab,0x2f,0x5b,0xb04012,0xcb,0xa08006,0x50400a,0x1f,0x1a3,0x1f6ca22,0x57,0xb24512,0x12b,0xb04512,0x133,0x193,0x174ca22,0x70d20a,0x6b,0x504042,0x174cb06,0x37,0x1f6da22,0x1f6cb0e,0xb4d242,0x117,0x67,0xc7,0xd30a0a,0x10f,0x1f6cb26,0x3b,0xb04042,0x174ca0a,0xb0c506,0x14b,0x1d6ca0a,0xe3,0x1f6da62,0x1208022,0x74d242,0xf6cb06,0xb0c70a,0x1f4cb06,0xe10506,0x127,0x1a61412,0xb0d242,0xb3,0x719412,0x1d64b06,0x1e6cb06,0x153,0xd24a0a,0x1d6cb06,0xb0d20a,0x154d242,0x70d242,0x1a6cb06,0x708a22,0x164d20a,0x1e6ca0a,0x176cb06,0x89,0xe18506,0x1d6da22,0x73,0x174cb26,0x74d20a,0x49,0x1c3,0x1d64a0a,0x718a22,0xe30506,0xf6ca0a,0x74ca22,0x85,0x141000a,0x176ca22,0x1545242,0x174d206,0x4d,0xd20a0a,0xf4cb06,0xf4d242,0xf6ca22,0x91,0x45,0x18b,0x1410006,0x709242,0x1d65a22,0x105,0x70ca0a,0x124cb06,0x51,0x147,0x719242,0x1f6ca06,0x154ca22,0x1d6ca22,0x154520a,0xa04012,0x164d242,0xb0ca0a,0x1a60a0a,0x70ca22,0x1208006,0x1240512,0x154d20a,0x70d206,0x1208012,0xf4ca22,0x70c506,0xa1,0xb0c71a,0xb0c50a,0x1f64b06,0x1544506,0x718506,0x1c60a0a,0x164ca22,0x1e6ca22,0x176ca0a,0x109,0x154ca0a,0xb6da22,0xaf,0xd30e1a,0xb24a0a,0x1a6cb0e,0x176cb26,0xe19242,0x74d206,0x1a6ca0a,0x1241432,0x1a61c22,0x1d4cb06,0x164ca0a,0xb4d20a,0x174ca12,0xd31422,0xbb,0x9f,0x187,0x8d,0x1544512,0x1744512,0x1a60e12,0x1618506,0xe1850e,0x154d206,0x1c30a0a,0x71920a,0x3f,0x156ca22,0x54d242,0x1f6ca12,0x1f6ce12,0xa08012,0x1d6cb0e,0x174da62,0x174d262,0x124cb26,0x1a6cb26,0x6d,0x1c61a22,0x719612,0xb6ca0a,0x5f,0x174cb0e,0x1e4cb06,0x154cb26,0x1545206,0xd31446,0xd31412,0x54ca22,0x1430a0a,0xb45242,0x166cb06,0xf4ca0a,0x79,0x59,0xd31546,0x154cb06]
namespace g10u2m8
abbrev K := chunk g10u2h g10u2p8 (fun _ => none) 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p8 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 2 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p8 i = some t → ¬Fits t := TailArchive.after (S a0)
end g10u2m8
abbrev g10u2l8 := g10u2m8.A
namespace g10u2m7
abbrev K := chunk g10u2h g10u2p7 g10u2p8 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p7 i n := chunkSafe g10u2l8 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 8 0xa01d00c0000280600000403 = true := by decide +kernel
theorem A : ∀ i t, g10u2p7 i = some t → ¬Fits t := TailArchive.after (S a0)
end g10u2m7
abbrev g10u2l7 := g10u2m7.A
namespace g10u2m6
abbrev K := chunk g10u2h g10u2p6 g10u2p7 3 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p6 i n := chunkSafe g10u2l7 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x518109040b000a08164de0613780d0000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1fc0bab40a0031681467c0b19f01a0040099f02c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x93781819f0340000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x800000015016a01a202c4037729bda107c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x20000000000000000000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 10 0x801 = true := by decide +kernel
theorem A : ∀ i t, g10u2p6 i = some t → ¬Fits t := TailArchive.after (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84))))
end g10u2m6
abbrev g10u2l6 := g10u2m6.A
namespace g10u2m5
abbrev K := chunk g10u2h g10u2p5 g10u2p6 7 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p5 i n := chunkSafe g10u2l6 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x800004003002002000000020080a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0xe700e0000280c0020050300080060040000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x10536d81516f117a98b6db06a004000000000039c01417002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x1001014090020000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10000000000000004008b60280000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x10010010000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x24090481200000000000000000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x13794f05c0a80c26f0d706f4699f6c22238010001a04834090000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x28013c702d8380c108a409983808819a30204a2306f3621a30c87e1d06401701101a003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xc4090006204800003df01800000000002d02400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x40087be038008e4090007204800000d409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x40000200000000000000000200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x4116f060b78161e9ff0540060000000001000a00001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x100000400800800004000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x40000200400801000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x21981267c9b82c00400800811403800600400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0xfe061748c1b87f2c9466c411545100602480c00245e53c161340591780b8370feb6494ce2500100200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18000030fe058b7818612c8130b782481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x8000000000001000006003348126502400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x198107111381719f01ed7ce2b74de6c4606d01a000b780d19f0305bc6d124221488bc1ba0fa35336a0f11c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x102048fa051e47504c00000b780c16f02481a0000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x2ebd7050baa30494aa119f164210950f855028550293a4c99f0a2190254404882412468124480b05bcda0628c0842833e01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x48812004000000080000000004c20498402c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x2b95a824588140040030015a0495205001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x19204800000000058ac1048000025e81400400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x6e812000011aa05800d902400315aa099aa68828c50140033409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x38409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xe9024007481200394097281200000000240900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x7a812000000040078812004000fa053b4fa09000c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x80080000200001000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x21b0580837110150d0261202a0a04c0409001800c003f40a3e40a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x10012102a3a04c64098c81200000000000045409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x910252204800002532504c00cb4054a40992812002001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1390149a80b9c81335024008004003310153102400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0xaa814ae80ba2812002824d6b20f55409a8812a0a9aa483ce902545505254f42800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x16db28256d026d204d9409002c2048000050d94c141c262030a080c869015041e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x20000100000ac80a5440a5540a001490293d02800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x1000000000080000000090240000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x100000801001710240000000002e204dc409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x2000000040000000000005d40900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4080078003000000ea050008d01400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 8 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p5 i = some t → ¬Fits t := TailArchive.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (joinSafe (S a36) (S a48)))) (joinSafe (joinSafe (S a60) (joinSafe (S a72) (S a84))) (joinSafe (S a96) (joinSafe (S a108) (S a120))))) (joinSafe (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (joinSafe (S a168) (S a180)))) (joinSafe (joinSafe (S a192) (joinSafe (S a204) (S a216))) (joinSafe (S a228) (joinSafe (S a240) (S a252)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a264) (S a276)) (joinSafe (S a288) (joinSafe (S a300) (S a312)))) (joinSafe (joinSafe (S a324) (joinSafe (S a336) (S a348))) (joinSafe (S a360) (joinSafe (S a372) (S a384))))) (joinSafe (joinSafe (joinSafe (S a396) (S a408)) (joinSafe (S a420) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (S a456) (joinSafe (S a468) (S a480))) (joinSafe (S a492) (joinSafe (S a504) (S a516)))))))
end g10u2m5
abbrev g10u2l5 := g10u2m5.A
namespace g10u2m4
abbrev K := chunk g10u2h g10u2p4 g10u2p5 10 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p4 i n := chunkSafe g10u2l5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xe03c00d0100090028004260000080000098100000026040005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x4004001403a0680100000000a00640f002a0098008804c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x840c000006000981006380f00204c0a002002001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x6f01c000989820000000040080700d0020de03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x200302900e00100000104c08025317003a0040000384c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x6a01cb604298100000006218e00e000c5ae0681681802d00f01680e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x3d00780000200100100000800800607206001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x700200400809a0680100009206001004502208200f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x100080000200050000000200000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x1f3d82a0040040082605000260400002881c003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x6001400001000180080002981c0030001640c05508e01c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x183281800426260801840d0000060ba060010020018005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x5300b0001a54c0a80002981c002000c00001800001400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x7503c03880583600000c00cb000e0b601b9606d00640da01000100040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xc00001c07810a04083801f40f20e0000000000401c038038068005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0xe000c00000c008000e704a800e112102082005304414c2540c8010004880b811a02241d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x400002002000120040000004c81c0020039c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x98100002c0913020294c5c1800028401e13a0604e81813a00f014c0e014c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18a60ad0175b0076d80b898db0b102c0a618e0638270b600e05680e00180a6070a60db01900e05800802c2a417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x16c0505c816a01d0980a2981202981c29814004008010a605001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x1000600060818260405e818260400000200102380e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0xc903018a068000040000080030004c0800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x42547380362604022473800f020435406c4c0800ef6260dbd898201a200443340c00000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x181f1304c1c20680103740110d900e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x1001001000000010010021d20340087280705f80d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x5001ec080f577e0b878866ccf08c4c080edc30cd0804c0800000130204c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0xd5c075d4c658568b66d805402c007b2c3f516002ea616cdb00a016c01c0170044002800000a605098090003e411c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x21207841440419001000800500100060009810016a60638c700c4029b2cdb0460007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xa001b600b844000019602596016004004006003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3fc0f00200100018006003021a078000040040010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xb601806d08e08e1200000008c82000022a0700008881c19a07c1700000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x49424f2fe129181046041181046041181024200802ee07000d6c23a0aa2c0508e805c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x968011230208c08002ac4c10004e93c1a230204a60c142302005816460ddafadcd79b0e48c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x20001380c130200028748e7dd5391f1391108c0811f48f37d53a3f1351108c0800f15f9659c4c4bb8820ef03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1451391356185a00141381649e06000341811062820a418110604218100044f40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x165831610804c60c05815d159069e6048aa86f0190022a204c4c1f14d0078a4803c009ff003c8c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0xc881831a06098c482806143020e0be8bc8302ea2e3f616d0b45a40cab13042ac087b130408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x418d082800400418a0828b9dec4c1b23020004830206744c141990304c65414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0xf1c0c034a6301f4605f6c6d46b8aa10f03410f27e57cab9471b140e28835a55e03caf9579b1a940e2d0af8181a529e0c03bc0d831610500d70380d703800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0xc006011d183702fb63b235c4b2306f37174615843c0d0ea80362042c1cd1c170de8e8b3f230b039a3926186a70c0398708e2c821e0718381a506b8372ae51f6e8c714651c10de8118d706e99f6e8c6e462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x219215211130b08340c0027790482e2640a0a1008183fa3f20644c6241403ea1810707c47b4181e91e5fb0f085b39c77417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0xfb11480c3ec4520b118104640317473616118104604118104604112818403060a1108b083043a01c84423 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4d560880000148f401e0011c80700e281b5008d460488d407646e400bc8c0800208c48b41a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0x826041248195626046ac3782648a61c1724100e0000084c26088005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25d00e0000025901a4aa0612884c1501313050009268260b00000209d584c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x14081a4fa06000804f208000304ea0098380049c49b41809a4265004210e4c20c063818021c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x200329d29914a94884383e002002001851a070010c302eaca1414289030a140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x82a90012289030a940c0000040022a100eab7b04000ab7bab060004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0x4004ab18e02c51206050a071588ab41900000ab7bab06000ab7bab13082ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x2c52c115e84c2e2b9013062af0c4c182b527100d8015581013680f28902e27d12a862ab1468034003ab10e260d801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5ca034b8408e0c8012dd030b6411c1800202d50245a20083d8101ec0b341b0b24041ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x156f6081828ba433c2530177e0bd58115683c137b2fd1748425f2060ab020f2e9029285030b94bd4182e517881a2ed17481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x41810118153dc0b51e0591811060418485ea0b75ec31ab13040309038c240cab022ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x8c080cc0a0c5431130d002e230208c0839e05f981073c0b0abc0e016e1dc1a230208c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x63a33058c60480080b772e71ccba9a079b1248c1bc5d1cd85646041cf02c23028e781603181c02dc3b8342306e1fcc666c9c43f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x11810831a10548c0839e05832e071cf02c65cc941805b81a16e06118100c845bcc34272de4dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x1060400186260800183020008cd40c1989968ca4267b021ec0883023cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x867a30a0ca6c0900bc0e831410500138bf836a3024ce4319007a8c08285ab7b07041816003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0xb024058161a098c0787f5b35102f362a058100b27e668669a81ca388c3493180f334334540f362803302c68229e0c83bc0d4d81201781c02c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x11837a38b9b0ac8c0802c0a1b880d340c70b075eec1436d1acf991852369365068a0986409381c1d70d042c1ba199ad9b094717407f0386ba35908c0b8370feb66aa99c6402c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x1000870206004e07098106fa060010001c138160de43750748c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x1c89c689b848467031747361611810460421810703060a1c480705d0c08001e79c282e0045fc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x9c060ec5b38300045fceb4180020018752318301d29d09ce830d00e4e6403804e069ca86303004e5fc17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x58120ae0601397f05c8c082302019816860402702c0043b90bf83286040ed40d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0xe001e0803c0000189898200d846a201004c0180fe061de81aa86320ac460ddafadcff9b0e88c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x100000000005589820005560400031e28011001801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x1ec087b02000c18d0829062c20a5589820000001300b5580589802c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0xbf0344c088314105000ab020f240c830208c080070304c0883022adec10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0xde3e11e89a8c1c19870da8b244e000541e698d0bd1a99f08179b14a2c0801ee8d3406c40c03ae53c1822f8b0503d93d5034503520e875c79a3411a502e0de8c2b62cf45338f60e381c3cd29e0c071c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x10020058c08318120d703541c0c3de059ef02cf78160060c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0x18c090160598c090160580f02c058160cc0b1f680b060f941f48367ca4dc171d70582a4dc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0xcc0901e05a8c094011fe8070009fc8fc40d0fc40d3f51f88320001b8180ef0340dc0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x8340d0502028d442620a800601a6802c75cdb82c409068aab04c0b381c3ae0d04b383715f974680b43c63001806703c0781603c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x11814460404e4431042d0ac1d71e680dc5fa1a9d1a148bf18909422f0460dd07a9d1a10a0f18828b81e0050f81683a20c905427002834110520c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1ab803d165115154451066293d1f065ec4c107d8120bf034d5c10a44053d13611c50288d77cc151aed182a89a44945e1ac86f408c1bc5a22d1a1ccd90c44143d4390421219aa8dc81648e6e2e8d0d42c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x11c51b41b4690311945c7ec8c21685f81849c0b00111740c0001200024db5eb82e6da07f0648c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x25692a5295287ed27493292a4851ad73bd82692248d489090a902200010604000fbfb0451f40c13435050004790311d40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x14244c142629234a0aa03f61d93f49f29ea9e29da9d225272a70a6ea6c8604a9246a6a84c0013453353244990cc98a98297afb0b84b925aa5884e12640f7d921416002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0x254d031527ec5d55142c54153d060a725290694d54c54b42452901aa4a06134498a0d1484a3a0d28ca8aa88a868604d125481b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c281e0c481c002c692a5627ec585242890fb24280c06140d58115f52755e7ec5755710c481915b40c5695650615855455745c430001565557ed5442c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0xb7ab720da9480d5b52d88cf42619e80e5ad5a95a509000254807ad0acea6c8985848d1667ec2327c9655644260b0a02297212c44c23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0xc1218106d815807ecae216afe8183020357e40c5f55f1060bdabd20c8bca0717840d17740e5d95d55d10b9a2e48a089a5c55c101b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x18c58b40cb14b12b10fd800c0aee94a45040d067a03400830205040c0018740c0030d8641461503184583418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x18b406b28b26830000a081800098c4828c920632281864163d064c72068c6a03c6140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x19d40e0024199c45042366d030cd2068cca0700141a1a828cbacaa0c000661fb65d6590b59550d45d424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x6a9352b50b4eb4c87ccfa0359640c695655061965a5418631031a45a34180004da2414685030d020699f59e419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0xc3021b55f6c826d15ed1410486cd0320c08141030d92068d52d8a6c109daf40c6b96b506297816d620619f5ab5aa425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0x6c96ad34099a60c4ce120a6e0a063808186fd3788d8ad426f904369d031bb5b35ac5b05a65965ecc926f52fc9bc4846ed0320c086e96e5061b840c001b75b6418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x26040010002eae5bf610394b9283038c81ce4271971d09438c9c541c001c440c70d14106000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0xe9a0609b92828e92e6a0c0013a29c641938c807ba0873d06dce4504187350314260c14001cc40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x75d74d01a830205040c13021d644c14130220c0833d030e9a03a0c087550304dd4414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x46040008ed2eaaf6103b4818eca063a48182820609a1a828eca063b0c1828e6a06001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0xeeaee20c8008004b676d0540c0810230208c0823020002c181000160c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x2786262610001201831610808c0843e058bdc8c1500200473d50e0c800c0061de40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x20c08230200b817e60400176041b702d638160048c08230204c4c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0xab0200000037801d9020230204e477d09a828230208c080004c4c109b02000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x1e340c002f120600000000005e140c781031e040c8302000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x20c080010c08791030000000080004e059278180001380d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x43020138162fef320c00063024c602800002002001e540c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x10020020018017a10310c08630200000279d8305000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x7810340043021ea40c000007a50300084c08430208604801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x106043d8818f5a0641810001f6050f3df60b06ce077d810d9c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x10c0800000c181000001130204c0800000830210c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x37c965be28425b7c1054002cd810f6043debdc8302604000f6a0610c0530c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x6381830508c08418d082a0040060030f9a07801000008004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x230208c082302000c30204f0c100021fe06118102756260c09d5820003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x342068c95fb42611000c3f4810002fca0341ba860586129f85f740d3eca1692f3ea887c310c04293e10088a3028fa201084024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x402803c004430201381600113a004192273feffa090ffbd8267f510655f4141fe4fea4157f1068460420c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x20240cab0204c087b021ec080000080013c3130600028005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x120440cab0204c087b02000002000a275608001000b01a00f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x61898201bc0b819032065edec1c00302a0260c06f02eac08000004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0xc10c0e830618980a0005002adec049078008801560404c090020640c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0x41681826044148198604001001ec08825c305000800001ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x1301677a034ef43786f30e16801230208c08230208c08230220b60a5ec20ab13c3062ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 4 0x831304400415d00e15900e = true := by decide +kernel
theorem A : ∀ i t, g10u2p4 i = some t → ¬Fits t := TailArchive.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a336) (joinSafe (S a348) (S a360))) (joinSafe (joinSafe (S a372) (S a384)) (joinSafe (S a396) (S a408)))) (joinSafe (joinSafe (S a420) (joinSafe (S a432) (S a444))) (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))))) (joinSafe (joinSafe (joinSafe (S a504) (joinSafe (S a516) (S a528))) (joinSafe (joinSafe (S a540) (S a552)) (joinSafe (S a564) (S a576)))) (joinSafe (joinSafe (joinSafe (S a588) (S a600)) (joinSafe (S a612) (S a624))) (joinSafe (joinSafe (S a636) (S a648)) (joinSafe (S a660) (S a672))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a684) (joinSafe (S a696) (S a708))) (joinSafe (joinSafe (S a720) (S a732)) (joinSafe (S a744) (S a756)))) (joinSafe (joinSafe (S a768) (joinSafe (S a780) (S a792))) (joinSafe (joinSafe (S a804) (S a816)) (joinSafe (S a828) (S a840))))) (joinSafe (joinSafe (joinSafe (S a852) (joinSafe (S a864) (S a876))) (joinSafe (joinSafe (S a888) (S a900)) (joinSafe (S a912) (S a924)))) (joinSafe (joinSafe (joinSafe (S a936) (S a948)) (joinSafe (S a960) (S a972))) (joinSafe (joinSafe (S a984) (S a996)) (joinSafe (S a1008) (S a1020)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1032) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))) (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188))))) (joinSafe (joinSafe (joinSafe (S a1200) (joinSafe (S a1212) (S a1224))) (joinSafe (joinSafe (S a1236) (S a1248)) (joinSafe (S a1260) (S a1272)))) (joinSafe (joinSafe (joinSafe (S a1284) (S a1296)) (joinSafe (S a1308) (S a1320))) (joinSafe (joinSafe (S a1332) (S a1344)) (joinSafe (S a1356) (S a1368))))))))
end g10u2m4
abbrev g10u2l4 := g10u2m4.A
namespace g10u2m3
abbrev K := chunk g10u2h g10u2p3 g10u2p4 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p3 i n := chunkSafe g10u2l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x9a04506cb0480124088045008201e8580720351d9d858d000c40169d80a4ec04b2676767676163c008400742c6389f0ec032015008858d81887933b7318801a001218e27c3400037d58d96cad4c0014ac4c0a616c00082614c0acad6c0dcc6c3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x2f42cec0b993008a589602e9d8582d42b12f833b0254ec1627623800502b64c0a9052828413a0991604be0cec0953b0c812208dfb1b030448cf02142c1020114b03eb1f26800f204800ea00e40e236061e81b406903292c62e0614b931b4b1ac05d02c81540a200e4ecac5405b2c6cec22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x8684272c10507618e0ec162363406cb610100d85837060d89a985414c1fa16c02703e40f50d81e236362183b40e901ca31dcc1c2760dd17c53003db5b06e81876036400e06a9d89f933b13425e26e636061680ba0d11308c19a0c9062bd85e00c105889827 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0xa480a280b09e7616228050413d0185010ea1cedcc2709c8087070135098825a04a424a20e060649c438ee10e21c24212047402320f04540d0deab1b03535b000a061306d4c22213031b935b5b1ee360606388007601cb5c1f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x6061290dc86d4371cc06c42ce6a1c02296258035a0948e6160b0d4869434231033ae604f41990654410c89070c68312360618519e09e858604022764985f407005e4060d858581750b885b40c2d256e6060696e613cadcc2c8f016539b9958521610ae81958184f2b730b1542b20554151398585342c50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x2987c406b6363981e589603da398341e92982b5b030c481e126e61087944c0c0c3c2060696e6062d01dd0016061301d929832c04feded8374ec59731cf0c1a0ea81d103e138e61cd0e49585801c5006f42c161c110416e606641950b06f52c4c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1008056c00e958988a60b850044ab6088402b0014c12029ad80320874432e608542110835cc10486f43f24009881405c2d88040c8cb00d96c3fa06036b61f9130faa994c2201cc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x32c0d80c4e2b606c462062a8ded89b44c4d2a61d2d8d89944c2a619000a60905312e86f6c4b2061f0530032c1d025501ba0f894424d06c2321909241b627c232190a61228db08c120847a08e423508c41622d1b2b5bdb0bdb734b3b0b2b800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x2a114e82d8a641c029500f20b10b1b0318e7677267676963f32c00d65801a2d7034365b2b1488022361e8dad828d13530bc5b00c0144809c5e58a1428113e81710c04f2088db09d56c025 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x20ced4c00280705daa61341749da982e500e1c85317085ba0e700de0d4c26363636061c82d902d50b441ce0b342502c90b14ec5822bd3b3b13e2d0ae4a6036b6b6e606210ad46d4c13031b03735b3b0a6818d80002b11568d8d840439b982c44d6c690203060aa413b9c98470a9429 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xca40c7413d05c0c9464201bcb0d87f43986f44d6c6f0fc80e02110400c743faa65b2dad863218aad8c454c787373c31868c243200060a0b81ce3010e613005fa36b6e62f90702980ad6c0c2717a842a17d0bc437a1606365606e616e61193b0b2820c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x1a480d172c02a00198a983a34119e86c19c8d8d88506370606623626a6200a60cd43606b6b7b639818a829819885b13e37b606cec53131b0353000a061b8a60cb5b035b03730311e0c6d4c13031b1bcb03035b3b73031c8001b53000a2632d0d000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xe1422d17b6038102c1637d1bca98dd54c8816c2d80b8a61b8836d6c0021b68903690d943611ae85c981c98d95b985321726e6967616560010637060d89a986435929801adadb981884360639c1a88186400070029822298cb5b033b73030f60c0d546a2163634d1b0318e31c0c6dcd2cec2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x1deb2c7725b0ed401020c6d4c076226a61c8014c11298eb47525b4986a531d2b6c69a160e846d4c063639d035b8b3b1b1b1ac732531cab2f6c72222d1382d81ce0361b031ce0d740c331b5b071a26138d8e240b0005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x1074a620c905482220688129620290042d4c118878a96590ff47f23f53b0bc1f8a587da3e90b078a3e51587c23dd1ec8f547a23cd1383c903b0f14148a6006b606e6061b0010636a600144c2f0a601adb98185a001ce0a06c2f9cb13e3606cec45cb0f0416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x120445510346ba56161208fa058d9584e47910346a206180d8e704c8ea010238a991b419ea61ba58160911a44652308fb462a45d22c88aa451089a33c40509e837a1f685858c54e50b94738892088a1d910487a08720b1d0435218842d24c405058898ae1f690a467862a0b0f484a42119e058045cc44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x100113648524d519ec9c9a24cd15eac9920642913132b2628180142c6c2608cf1fab1f0de8588a1f688324bd0583325c92d4678f54962160b10b17010644ad254a99294401284ac49d17ea61b81858215649911541b130d492a491246a5891248506d2c5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x4ed16c053094274810272a982b06a619e370636061e001ed04c00281e1b6b6a624501613846781905b5b5301e14c01adad87e40c3a6189ba07602619e39c6c2c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x1c2b6ca2a2888a61e1060a61e4e587020b18e31c0b03c8e106a600142c6c6c0c639d89c1b9a59d9d90432ca1a37d14240d4659414a0227e8343b07920b81be96c4f90530cc002d84f5530812f0d4c1809e2a6062aeaf0c0d4c28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x1002c4a9a0e8a925b05c5452a0c5a994f4a724bc0c6ca6a8b298adc59d82062cb01b6b652d02216d6ca5204229801adadb98186c1b2d94940860c6d4c13031b03035b3b7303188a4233c10251d63e1eb6c38528c82500d6dcc0c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x530b60a95a45655313e400a160d958870b10e265734b3b0b28c0002865958401709814caba0cb2c02d960165b0ab20c0aaa5515ae1305b003c00c1a984c0c6c6c0c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x5b00c659960986580741a996740b818d8d81890db0cb02c004059901bd18e85c1965951644b6180b1a5898b532c2abf2c080cafa365792ba91631d5b8b3b0c0c599836d6cae204456d19e1810944384385f424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0xb625ad732d4b0c6cae4e4e4c23ad8e632c16d6c0c3fa0de81894565034763618c8aa44f840406c0b13b1980fd58d96d4c05e471ab531e4836065a519e10885a984f21bd4b0589d9540032c02d960165b0b423fc23002003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x365b2bcb00d12b0ea0d4c509002858d8d8f046c6c0c6c6789c18e6960d10b2cb2cbb22995842828175b8b2eaed8a040e881724a0d6c2e8bd84e5b8bcb17340c502e200d86f2e4c1a989fa47102ef61bc27d0e881706281729c000b8a0790a40f8310639c26363636261e17042de836b6e626b62316e42dae18d95b9ad87370c59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x17c413701eb7c4badc379b15cbdae677c20007c2f12eb68fe13882460417a405e507c05dc1002f080b070083e088058185b00b0a6035b73030b053050d0bcb1c48d96c0cbbbb62891cc0c84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x998348f84000581c0c12160c1181029703460551e4610980417f41d132fc9af0801370384cbea49c2000938220049c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x5814631062d30f13e0dd08c89c460418a58c153128cc16310861d131b037361e76363ddccac0cecac8a230208c08018641230a898998442a0581218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x46043d819c1501605898a704c0630380c6a160c806303c0581608f81c00f38244604018c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0x11f65ecbd53a3f2ee21118101904c7a7bc270b021bfa1b7f0b23e5dc3c230200ef0382c08047c0e0c726dc1a00160787bc07a9f8b0b53e5dc49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3d8d91830019f413066058999e4151301ea7e2e8ccdb3621898999d41d0b338a199b52786a66966e3fccca1666119746ccb2860632a8d99441399340ccceccb2302032499158c2435e91d4fc5b379b0f1edce8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x23e05918100b0240d1208812e070ff1fe931a14d0202749e29118114604198100b024bb0288c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x798180c0a63c1b35881f08c1b8a062c0b9ab4bb8ca46041aa40279499a940cd4269d15c266990582c081af030ff8c69fcfba9a3f23e695158d2264932098c079f754e8fc8f9a3474230202c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x6c11313c335e8640bc0b4d8120660601981817703400bc1065e059181047c0b31ce1803d0c51316166b92ee2f81ad411 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x4c5382602c0b230226c08005e078cc097b7b63061ec5b80f079ec6c8c188336681f364898da5a1818d8d95b9959b14ecac9a2ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x6604002c0d230204c3bc142ec0a0db81a9b024b3c0c1bf0308c087b630402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x136042e78343384998d87046041c166c150b0208c087b1b2306066048380820166fd4337c998646f5378fd859bb46cdd286063728d9b84dba6d936a999b44bb4d93f3ef1746e1c3a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x4d8140bc0b230226c0838a9c450ccc6cec3a9b0204ce1a0aae78343384998d81880160405810460403bc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x9b0208c0801ae0781ca42c192302006b81e07250660e4d81026721054f3028e3a0689899c641d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x2c0d035c0e00f2af3796674655c420cc0a1d2453c1a03181a00b03474507411cf4e7273539890f1ae3481bf03c8c08131339683a0bc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x3b8e1c9cd84a3b6803a088793f2ae55ca39da4afd18f43b29d8423811c73d30eabc079572af27372675d2bf46580e8a1d6443c291d54e72d1c261d44e9acfc8c2e08e0ef0607390af83646040581006b81cf62629c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x1f344e8c1d3e48dd183a7c5c31301e55e6cf6317462c1f040cc193de9d9ee50cf6a7b13d695f170f527a53d0c3f3cefd9db98d9e650c0c7951b3c88bca78d3c49e140cccf02567c83be82008e00f439b15499d19de45302ec0e03baf9918420e8a43c1b0021e4fcab95728f1657e8c5a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x46040d702c3f482c180fca07fed0c7e1333ee8fb22be3391811760479918200ee061f566c15058127d123055ec6c8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x85d042c89f42a86c8510830768214268188c849211508283d20e506a1606363656068057310e3616e613d002769670083141681a0a423856068250309e13c2784f410938062681d0340ca05502280d404818195818d8d84f09e3680510f268013843fe8e601dccff27627e4cee4c641ae058986704c03aa8e9206301e8617b7467f51ae389f44c78303f881dd43a8811b183702fb7467ed1ae4001fc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0xabab7b7b03f561bead1daf68e94b2b0de8e54b470a3751b28d54689b2022450c1b4669192118a8c11b931208bd45ca2d4448b98188e22c46c0c1f045682201bc1581b1152268a5c3114289d2b4b2b18044c88950891446911224910a88143e887943a887142c8874368f021a48593b13f11c3b10ca49c9a184ecec3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25b4ad2d213d2ca158184f4b084f09e95d3b4ac9272a41b730488bd4aa898469514a6a52528a9417b124127a0481d9272835930b88bd49a89a4c4301d925a9293b058807110124a0482484ab048ea46407756915ab488d5a39521a909482a3441b034808cf23f46c2c8f941a8582c42cf3ab11ea8f12b4bab03e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x12703933a9d506826744e889cd05e27244d0a5a7143309c100fa68426f40cf4dc84da8163781fab4b4d889ad4d495a581f134b4d28769a117e4f00d818267401d0d2d0c334cc932a4c8931a98911130a084d4beb9866260400ee697d933b4ac84f3628cc979097525c4734ae8595a5652c67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x13c2460a84f0827a44dc2d13ca4570ee13852e0709e144f15e13277412e0d29702d47918261370344d3b20a89702c049c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x27d40b05c46048031820016e1dc1b02bc0e4f88c603d0ccc2bcda134522302018c0c13134f683a66040989704c02c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0xa090b70ee1200cc0d50282bc1a2302011c08e55e128a0108e0b70ee1904fe93f257c292302046048031820016e1dc1b02bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x119c0f0014623184228b405b8770a428a4a2533098045f0480af0397604a88540be646150a1d1432028543128442b8320b02540a50698c24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5b87706802c0c09867053cc080f60a353184a28d416e1dc2783f304063029a781602ce080078af8ba39b71e1d08c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x3181401482c60e029045b87709c1dc0c23781a03181c02dc3b83446043da8f58c1d51ea1701e11a8e5ce8c1d018c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x5f8ef32e65e2ce3d18bf16800c608802dc3b83823024524b182e2924a616309452e8b70ee12a9654aa528949a333311c5de068a491309a9142d0cc0a053c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x9887c1728f4a355ee4617853a998300985389c7094e78161970350f81673ce782c029045bb9732e65d4ce3d1cd8c4003a9b41b14d271c1a00700e1dccbc5d1cda99452 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x1ec6c8c187b73a30620d3a207d38a369686063656e656a8d033b2b54493e28d48c17bb023cfcc1018c0a131354283aa8153e9984400e2626a790a45d8161efcc8c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x262bc1311605899df04c01c131355a8561562aad4309f5549daa9453118120ee06098af04c9b0288b0284c4cef836550aa750ca9913ea955489d9e446b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x2870348c08136058989ab341d002f04002b241403b81a01c1314e102b1451082b042d03f81aa3d55eaae42701dc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x2c0e0ae10cc1a014e0780ae07000b03c6301e8666add0af36228c603d0ccd6e3bcd880460404d8182b640f000bc120ad55688cc26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0x538242570160c0b0d0b0914e153d898a706c330284d60a29e108318184ae58082bf4af90af5578abb42c2c730ae92b940bc2a0016078003d0ccc5f215e6c33898029c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x165ab290af918c07a1a199ac942bcd8f02c8449c1b0af558e97613858cac55e64617057a83306c07781e00ae08000b03c5888cc181181202c0b02c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x9748eb7c4bc5cd878b4104dc07adf12e15d6e6c5759e8dd183a15d7faff12e21e6c3f052e07828f2305c59c937068b0102c18257005e0d801305e0d16020583059a82bf40b27e868666b310ae51c6f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x5c0adf56f2b755b8adb56d2e7065b2836b6143032d746d6b20275aa8199859ea4604007a199ad4463a15e6c490169a09807a199ad8575a4cd88815d0c2bad8579b0e40003d0ccc63215e6d68a289181066040cc095febfccc438579b0f08c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x1e6460801dc0da3020cc0802c0a5cc9182af636460c02ec0d5caae4407adfa35c2c5cd8aa00581c066062e3403ae250d70a5fc45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x2c0b17fa1983208c0b17f2460b80b02c03d0ccd6c2bafd66c445f88bed0ae1385f4805838be55f08bdd4304ebd92fe2a2f54bd12f34bc95e2af04bbd5dc85daaec42eb50c5d48275d2827142a5d097f413ae74bf8cc2d3123022ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0x1e8666b615e6c3388a5cc8c110740fe06b0340b15288446c60dc3fadb0240bcd8f8180a460dc3fad8579b31e2a1181046040cc09330201dc0c30042b83215c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x62cd5b1540918a356c4dab624b1141b036208cf30f46c2cc390de85b0642cc4061a81832186230b41f614830941e18423075832160636067676372676769641998100ae0602c090660582615c15058eac1418c07a199adb0542e6c6a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x5810130bb82c0031e58ea0d31c5ec67816150c6d1305c634bd82e31940f1b03786f44c2a63081a360db064ac27062e8981a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0x1303bc167b03ec60d81f42e03c210df562727361580b02cb60480c6073d85704c8c0803181a4604098989b1f425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0x3d8d8af06c97cb3ab7a32cee3c4003e1bd9221186f7300c6d6b2193d8d91830f727360c41b1e40f8da5a1818d95b995b234ecad91256491181064281c262626c810948c0803e01c8c1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x2c08058e0780ef03ded8c10831932263636369606add3b1b1eee60676564786302c4d92a0a80bc0d02c0a05781a34f034059c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0xcc0c65082625c2223020160480f238ff1747361b029c0d7b1b230612f81756f466fd2f87e2629c1300f59e86a9e8d93a1f80785a1c5d19bf0dd2f85a5f56f466fc3c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0x25f02c8c0800ce0785810460416702c8c080c6058989b2941d330204c8f82602c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x460432b47bb2a46c0c350b021edce8c182306f1747361fc3683230404c338262331e0de2e8e6c37130370506fc0c00670402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x16068cc0900bc0e230209b0284c4d96a0e82f02c00b03833816460432c47b8d9d85019c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1981a6728a78345808582c0ce12bf40e820593f33438b66ea0728e400cd966a815f20e7a3180f33438b668a079b22cb010582e15ea33064ccd14f0682bd4664b3158c34520819820cbd16e3bc46630220d972261bc6c0dcc6cadcc0cecac70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x6604814e071181066040160500f2390f1747361b029c0d7b1b230600f99ca666ac170c7496301ee7463898b736768179b2a8538161981444e29040c69fccd0d4d03cdb3a46b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x6829ef0680b028d0115e0c99fa160b19f2160b19ea0702c0906303046048989b3c41d00581a0cc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x11812c6040b3818131368e83cd191b06c4c4da2a3606f6bbc0c0c67ab9818d9d93c230240630380d7038d110b058686b424661288c0907bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0xd516305c0b02803181e0016081a9ad49198486a2b504661208c091a7ad3969a86969a62bb1151a5a26e0c92b80b05cd296928cc2434842c16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c081181207781c06303576048c605002c0d058120c60661b5658c1d06aa8583218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0x7b019c1900f031b0a6be85784e6bed182cd8135f4661235e46ba86b8858d6d35a5acae6d6101b031442c0813136ae83a05814011b18378ba302f36220980dc15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0x15eabb0646c88db83603bc0f0af5033070630280581601cd8d0b131b731b03731b0353ee6566656460016070019c110d8933061ec8c100cc0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x160484c33828f636460c0364560a31c98c078afcba36d49679b1ec00fbb43cba36d2cd886036e0804c338285808582c1670340afd0164fd77a1b684ce8ca38c66ce857c8c603d77a1b664ce8e6c6b2c0436542c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x4d238262609f82c0c606118102626db1074318162615c130160591810262786dad095861bf0588c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x2ffec97d18bf25e1e065e8bf06c1781600b27e8687174651c434d93f3ef1746e1c3a2302033243bc1c7b1ba30600fc9cd836261336e41f1313136da84a46c685e2e8e6c33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x1bc247360de2e8e4788a05c0b0f60ddd3184a3248dd909b27e7dcfbc599d1b7546f1ba2cc921f0a03735b925ee46188a3505b87709c5ffdfd92fa317e1c8cc121f06c2fccbc5d1b7145f87e330471c1b6e080ef9b73ee7d4ce3d1b6f462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0x1460400bc0d0430300160691810197adf91de143d86704c95c1ba2364599a58e87550583743286c5d1b7d4a394f364fcfbc5d1c970e42c65e60c9be2ded6f48373458a87511181706e5058ba36f2a672ac2c641fc1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0xcc0d38b4012e25c2a38a4c383638943c96d099ba86432cc4ed27109c3a03c96212baec1770c87b6f4b857cc8c4207fe4fc5842f6362bc1b7088d897080e0d704b814ec002a58076cc99a236968606b25933b3ae9d89f7309ee01033b3b2b4282c0805a1c5d1b7f4a387200bc0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x3985cbae5909df63dfed0dcaa18b944ec7bb937edc92722b905c7ae3971a908160402fefec97d19470dc0cc0c23020005e0880b02dc63160a85d81803ce2bc1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0x7dabec5f5a13836fa905df4a7d0be75f33f67ca8f3d7c8be35f1201916fb3cf46c1f0f7031f0a11be05efaf797ba868f710b7b6bda7ec0deca8606f617aebd640deaa66f512b5e9a7a4bd15e823cf5e7279a8be3cc5e5a794bc94790bc745378c9e2af117469e1af09fb3b0b3c15e02efd1b2b3be5deaef13bb436ee97729c25cca369691bb85dbbf6ed976abb45d9aec9762bb05d7aeb93ad4a5758bab5d52ea5750ba75d32e95fb748ba35d12e85654ba05cfae79548b9d5ce2e6d734b99526 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x410607a0d1fc27a499a073035fb11d03140b5d3c0a5d3c09604301d80c8e7015800c045c9a1a4035009802fdc0043d1b7fe82a7fcbfd5fe23e546c0c477f687f48d8185a1f2afe503094fe17eebf65f6361c8fd51b05dfa3f6fcd7e4bf15f827debee46c6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x43961c3f60686ec3661230d536a8d843450cd43250c537cc2452c5b860c2f617303d0d216b0b1fb856c2a614b0a184ec26509520f09120e508f7846a1c22610a67511e10236060e9ff27f0c1f42941e5075838c1b60d221c1960c305d82c8d9e44493fe4fa13b04b055828c134ec0c373e84f49824c11436 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0x1125030541b0290c087e0c487ed0e23a861fc46622b04109e222878c43414c42620a79109c8788d82e168710187e998dc3e44787a8182a21e30ed1b742b874ba741a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x20e0591810f636460c0d781822720841918201ef034041c10035e07c4d40d3389882b12d89499d427 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x13230402e2928636e9d331b1086604809703c228a08831818262714107402c0c03303004c4b82e460444f66c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0x660406605118187cc5f41522f31750345c62da4bcec4d1691b0345962cf23168a6c5862ba031b3b38c8c088ac8582a8aa91f0651512ee0c81605009703c114d0488c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x2627460c24146d0dcc6e34319d0588a8230251992b45151390ac3c176058f32304cfa22627871950c84644cc18463631336118bf02c0cc0c46140e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x1e4717473663c3609c6b41623020cc0846a42b8331a59b0542c080330308c08046058d702c4c8c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x2c70311b137e0c8166fc151313a30604c53826016063785ec8d8e2e8e6df822537866c1502e058c60507f02c005c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x46e638b7611a38a8e0f9918591b90ef0642c080b0204e37a0add81036e0646e636b3611003c0d2cf0302c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x26c088ea899183a2646084d8111d18e6a19d998d9d88446042ec09238be6460f86605058111c90b0548c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x19248f6864119a47438b66f371e91bc8c08087c0e017b9183336047981005c0b230204c8c108f28989d184b1e1c39b0763ba3686e6371d98ce82c4ac5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x5815061f90870be85c4604458111f98fa80144c6c0dcc438d8f7732b033b2b2348c0823021ec630481e60681f003ba88e8c1b95862e3e205e6c7103ec609d1a7f4357e41e6c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x20e3fe55a872a9952a54329d4a6652a3dca4651a0d4a25285940a4fa93c923d04f27504e3b0938a4da48f46e4c3d00f724d293297ea1dc9864bb25909e4aa1725120f24d03924a181c91648209cce4d742508ff247b2390270cc7fa578ff6348d413923114a45b22994f22520e3fd22190ec8652159089161bfa8676104836413205900c7f441 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x4b252853b04b309035285013cc147f866066980cbf52f90d52f54bc47fcb797687f2e920f2e520f2e10f65ba3fc83cb665ab2d11281b96682e964cb1483a58293ca4da95e8d8063812796305c9368d81cae42c256a364ac426 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x8730905668a09c189a0ccf56b21384ce45fa8d850168733504e573310f413ccb58ccf216cca664a76111bfa1983027c6c0c1b4b244306132110e63a8616cc6662b3119868dad6449 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x26d21736543788cd84ec4c2302019816a30250c081981335d33ccd64274ce50c0b818104ce46e6aa12218112a520e3fe6a29a6a1cd250c5b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x2733395034e4671b38973134e15ae33814df66f236033dad462d6b3169b8cdd41380c6ced211ae058160505810460402c090cc0a09b882336044db48c1513230426c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x176058f32304d73226273a90a84e94cc18518122fc0bbb020bb0280cc0c00b03001c4c4e7421489cea18b514cc413841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x13bd0ae0c85810330248c0804605899182027360831246d0c37cee437b3b513eec080bb0300f32305827629d687b00c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x8d8e2e8e54b361ad18101fc0b017033cc0818c0a09e087f070005c1031e05879c0d23020cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0x19816160405810269e282d76040db819460402c09079c0e1314e098058182619c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0xf30208c0813230404c8c109ee89d183b3d99eacd8453d19e6a1b9cee437a073c91648c080ff0308c082ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x3df99183800e2bc177b1b15e0d8038073be115055ccef8405328bfa08a1d0368123628280b40147a5baa4bc2e7fa01d93a373f943032d14ef276791346cfd67e33ed031b1b43ded8c1000dd1672818d0ba1a9d1cfa42e6c6e238b42eebd93cd8729f280373411b1a1753a39f08179b1c401fc10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 12 0x8c0802703285a41db8a16266d28d81969215c6d6b209dbb999d94e4604113aec152273fe33080ffcd82615e0603302c35e77c1850a5425a109d9b7a2fcce908634ad07541911a2ec0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1380 : K 1380 12 0x76060952954a19dcd1e549d0de85818d8d9581d1d46c2c279a84ed2cc5a4cd254ae922f6560748d03031900c4e912074858ecd2068fb47903032b031b1b09e13c6e8eb27471358a36919da2282c42cac0c6c0cee4cee4cecd3a769652d1a68ca574617b2b4ba2e81a581d1640c810313a2a81d14679344da24d1140c0cacac6c0cae88277267743d34033028287208dd8106604286a50c4c3858013841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1392 : K 1392 12 0x53c69db4e90a4a72a0f069dbd3865fd37430a6c80781d80da6ad3269a34a90d299a374c97b0a81cc0c14298a060bd3052e97a274b92b4b11e96a0a5883f4ad76e01e9523de4dcdcc53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1404 : K 1404 12 0x21e05d4f40af839539036a6a06d2e6a62363696861d0e60554b6a52e60750d2b646899525a90b995c995aa24471cc0ea1b51d2b0d2a32c9c0c0c0c0ea2a569613ea229750d24e46d426a0a060606075012b4ba7ed3e52e4c8791853d40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1416 : K 1416 12 0x1181116041dc70dcc8c25aa2c18dd184a17606079918298643c131a381a33f23054aa0aaf0693f87705857c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1428 : K 1428 12 0x46059181116042cf70c6c8c25230202a9ac60c80581829703451e460a954926e0d009382049c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1440 : K 1440 12 0x1702cfa218f06860287f0688c082302002c0c59e9dc48c1bc5d2e68e6c528b02063028d3c0c01670408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1452 : K 1452 12 0x8c08019c0e5cc81fc1a3e8805c1a0de1be0c7bbaf2388178330e35ad5940bd5840b93af663c13606bcc1660681f00f46159732aae83800b81d5590de01eaaa01c039da7c31f137940ba1b0255827ed02f55135680730e1fc0ba0531c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1464 : K 1464 12 0x2c080b020198162fc0b0071313ab685218c0b016058bb02c8c0883830028986f0de369606363ddcc0cecac86156904003a7d3066fa8589b6a46dcd9dae6367606c151fd46cacd72e63dcccece4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1476 : K 1476 2 0x2ec0a0cc0a = true := by decide +kernel
theorem A : ∀ i t, g10u2p3 i = some t → ¬Fits t := TailArchive.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (joinSafe (S a84) (S a96)) (joinSafe (S a108) (S a120))) (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (S a168))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a180) (S a192)) (joinSafe (S a204) (S a216))) (joinSafe (joinSafe (S a228) (S a240)) (joinSafe (S a252) (S a264)))) (joinSafe (joinSafe (joinSafe (S a276) (S a288)) (joinSafe (S a300) (S a312))) (joinSafe (joinSafe (S a324) (S a336)) (joinSafe (S a348) (S a360)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a372) (joinSafe (S a384) (S a396))) (joinSafe (joinSafe (S a408) (S a420)) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))) (joinSafe (joinSafe (S a504) (S a516)) (joinSafe (S a528) (S a540))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a552) (S a564)) (joinSafe (S a576) (S a588))) (joinSafe (joinSafe (S a600) (S a612)) (joinSafe (S a624) (S a636)))) (joinSafe (joinSafe (joinSafe (S a648) (S a660)) (joinSafe (S a672) (S a684))) (joinSafe (joinSafe (S a696) (S a708)) (joinSafe (S a720) (S a732))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a744) (joinSafe (S a756) (S a768))) (joinSafe (joinSafe (S a780) (S a792)) (joinSafe (S a804) (S a816)))) (joinSafe (joinSafe (joinSafe (S a828) (S a840)) (joinSafe (S a852) (S a864))) (joinSafe (joinSafe (S a876) (S a888)) (joinSafe (S a900) (S a912))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a924) (S a936)) (joinSafe (S a948) (S a960))) (joinSafe (joinSafe (S a972) (S a984)) (joinSafe (S a996) (S a1008)))) (joinSafe (joinSafe (joinSafe (S a1020) (S a1032)) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188)))) (joinSafe (joinSafe (joinSafe (S a1200) (S a1212)) (joinSafe (S a1224) (S a1236))) (joinSafe (joinSafe (S a1248) (S a1260)) (joinSafe (S a1272) (S a1284))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1296) (S a1308)) (joinSafe (S a1320) (S a1332))) (joinSafe (joinSafe (S a1344) (S a1356)) (joinSafe (S a1368) (S a1380)))) (joinSafe (joinSafe (joinSafe (S a1392) (S a1404)) (joinSafe (S a1416) (S a1428))) (joinSafe (joinSafe (S a1440) (S a1452)) (joinSafe (S a1464) (S a1476))))))))
end g10u2m3
abbrev g10u2l3 := g10u2m3.A
namespace g10u2m2
abbrev K := chunk g10u2h g10u2p2 g10u2p3 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p2 i n := chunkSafe g10u2l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x219d35334c42a5617f4f4dac1f88f5b5bb307fc7d60fdac2cc3042220d104840a2010fe83f21f505b587c43da0bb30b282e43d21e53700f0d9a99c61ddb30ec9dd98e707578daecc3a245cd38737aecc393c61c5b30e0f5d9d9d985a5606f4372361b506c64dadaf2c35a23ecc2cbd7661a95b2c41a50d0d9a9819d0cc8654eecf2c191e36b22e69d6cd3d9f19a78bebb35bebebebb3b3b300ad9f185a860c6862516185530c085f417905d42e20b0bf96d616d0b485b5c5c585976f6c2c2b6b7b615d0ac85542dac2d5b02a28b0a6a985241450a084f427213504c425a1290495af2c1f845c243c611d07ed716b717b61195b5b08a84441f8434213661056834c2020fd07c83d41e20ed07483941c20dd06c83542c4783444783374c8b83248ba1e98588f06282e443830417a0b90b10e0b505882b415201505285bbe0a16b5304e8d80dadadadac132d617f4f4e2c47adadf5d9b598c0256cd4c0488234ec112085b3cb02040fa45f8dacd3add99a78bb3ebb3db03cf5d981d6cecc0e29c01b40d2065eb03081740b2055028813409204502085f580f407203501880b4052860250bb30108c7b300ef58c7eb0b18f66019b300a80442dc1001b66a60024eceecf2c005d36b22e69d6eccd3c5f5d9ed8005afacda = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x358e546e2fae2f6c6f6c3911c685e4713c63850b3b0b1c08df54c6f2a63753d06e31607e2d4c36d1b48d940f8d862f2c35d06b3c6d63551a8a2c69ab717b634953530d1434104a467a33919a8226cd781988cb46523251908b554c63a31918a8c4461a3091828c045fa2f917a8bc50c5da162e919e2e51708b745b22d50b531688b345920d9162858b0408a2bd0b7c1ac6c6dae2c5723766762b5536b530e636d6a6d62b101b5b5bef0beb7d7a62ade3eb0bed61656358d8d8e70aa40f4c3e22a56b6be3431ec543a6a629d698a6452a5617f4f4f2d1b8a4451a0fc47adade985f8b6bd3144ed850a0ff8faf4f8d0c1fb585abe28113e84f213a89c54c26d0585f6b8b5b0f8ad89a6cc16dd313289842dac2f2cff12ef1a99c62591b07fc6d6addac1fadedf18df8b6be3cb718955ac2f8f8d0f4f4c2d0e1288d8da9893449216d6d716d6d7b62450b6b5f189042fb585b5b5e59c23df8d4c47a08e446a37c62316b1bf17c645f8dac6fbe76b5b8bdb6be3cb1af8c45a87c62294a444a3636a6036b6b8b6b1108875aecdadadaf2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x9e24ed27489ca4e113749b2064d5058590a4d104b246a59986c266932498a26092f44b925a9592c495a964a92529d89712e6004a124e824c8495248c992352c2c6d1b835324492f036b0be17dae2dadac73e992178c8bb5f1a185f6b0b3706dae2e0c6f2c90227923e8d8df191e44c6c2c941b8b83cb23a91c48db063dc8d30605c7a2329185ac8ba036b6b6b6b22c85f5bebd311e455228f188feb226818d859dad636224911440a4411b16a90f4872435204431216c5a990a55f8ff21285a2c8439641d699065ac82a41120682c812b7a717164052008ff76c7f20b0ccf58fd42520d90b6b0b689ac4f316d716b62055bb30bc8fc47da3e90b1b0b1f28f847baa66687b23d58b530f4479a4bc2e2f2c3c9e36b1e28f042d163bd5bdbe38b8b1dc8ed47623ad06647523a51d08e74161639904481142f4c2dad = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x160401e1819394afa5790b0b13d2cac2966612959304aea965712b69d95a4aca6bc8f8f804995445610aba2ac9554aa254d0b0b1f42a485450326a9504bb128a7a0653929a81a5a58181a595a58dc9b5a191e531c3c329694a40c9aba6162e02929484a3a4995a594642c5928a82888a1a27d2ca122594140ca0203034b27ec99595a592a4ee4dac9f24d13d402c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0xcaa0ca264d19246620c18d99146cc8236063663d1be331c8e831a98c4c5a62918940c0cc427661d3b93eb05e4c01864c2a161318440388f47e171834c1213c8b8587025e19816ec2730097f4bf207cbebe6462797c412c0cacac7b97b44902f497944e517844c12ee8bb22eab1b19025d12e68b925c51704b7a965b9194b6a5b12d696a45a503032d096740cb325952c896352cae2589932c29604ec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x1ad4d626ad1b033549a946a11b34e9a64d2a471a44178300626066294b3469d9a24d0a68105e0bc7f19f4cf26750c923607762792c6711b4b430bc3249982f070636768614033682c198343040cd2366653308d81b9f1a18ae05e0619744c4ccb206069656760606d60bc75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1c640e2a38882c370e1a07091c152648d9333150e0226e63606861a8cfa6fd13bb0ac6f937abdf99186633e86f131498c333769ba4dca6e136aa59b745600e66099b660cec6cdaa766d111c016068d9a3648073629b042e6c5135ec19d9ae42a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x3ca8987913185e3a0c99394f1a7891988c4989c980b0947853c084f3be9de4279dd47713b69da4eca76121e35cb055843050eba06275675903032b2b1b936b431c807551c442c283a889898e9a964d56b0b140074903031c14e8b762283a08e7a1ce47353989263889354705125466664d00e5b26072624a858807293929c84e3a5606765726967727660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x8f908f523c51da8e945c998b48e523851ba8d946aa3440cacac0cc3a4ad3b4b4b11e665a08cd1192768c54609da2f5173267625cef910068b545881a2b51528a545081819595a274ac95b26769625cef99c2264b344ad9a24511a9dd1127766885b3440a1a774322e87debb3b334e1766879b343aa1c5fba1b7aececc03ab221a50ca861eb42ea1650aa851426a12508a84141e9d85f5a0e506a831416a0a504a868214322e176681d40cd9f590f40ad985a046cd01a809402a004ffbd617661a93fcc381fd40c0c4b430c4fe2267ed3a0dd86e7e97b3f29f87cc8c3f0fbb567d9933ea813e13cfa22f9f34f927c53e09ef4f7206067b53d8819e54e4a7ad2b3d49624f4b2677d3d09e74f32890189a59395ec6c2c3d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x26c46c9ad1b1b4c2a189213524d28584c9a11b4ce8da6646d2c6d32bc6863604c8931b7613018989a6240c0cacad30a06065606d77641098125f4ed2f279c5789006269754b8a5b52d206065656965033ce2bc8f12c2257495925549514a68949331b09454a0a4f449ca4d526292d24a524a8fd3333258490923b2691948ac9f5cd8ae244476768fdb30b0f521a1212482a4051fa27c2c58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x2a04ed4fa53ca9d46d4e2a6d1889c51b46ca9a4cc382994ed4c252ea964ed4aa36a295288ea00b0360c6c0c6d49a369636a49e35228ce13020a41318540351ea8e44d2eb26a3528c545a8d95149a2544aa2150ea8653faa15508a7b58d8d07141a0b70ee13a82540aa01934fea7e53ea9f14f68b70ee43027a49e52546ec354f093ba9d92754ac4e8a734ac6d392863f938a9c14dea6e49b525446caccc69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x161a0b090cc28582ac04afd2be55ea578abb4ec4d533332100ae90356ca5ab957622ab8415ba56ad94b0cc4556a8568ab34ac9aaac9562858c22b042af5572ab52ac4155a8e925292b4179142aa4552aa8553a06360726772696767696764a9b305e58153202c19152a0636a91430d09c51b13bb09951aa89542bda6052ebe6462c818c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x15abf5862c2d5d870c29612b08583af32311583260ab044c0d604b014c015feafe45faafc4bed2e557d2be52da5572be15eeaf650c5eaaf4579abc95e2af0577a0606bb95daaec406b912c8aeb4ad6caaa15d4ae95742b9d460660481abf4ec9ca5cc9999890172ab915be96f25c6ae24b852e056fac6c64615ade56eab711987056b6d5b4ad956c2964b95aead64b5512e15c8f16a22d35692b45139568259e8b3912e566ab31596aca564a16166780b2158e89621868b1903c358a8195ac440c0cacac6cadad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x2b646997a16178472b65c95b2d40f958d8dc9b2c74d0c7d031313656818195958d81b5dd8ca056060616120654994a661361b2874c2b85187a6660c327432642c25192ac9164699120606360726767697d61643b2174d902c7d2bd36bd307fa7a7a60fc2c4783f062f1f5d98df32dad8f2c756b638b1b58d2c65630b1758b23616d6d7a7a7c6c55e3436b0bd362892710f67d7c616c3ecd89a45c3caddecd893a616ce8c45620b0f40d872c3510c55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xe6d1d098d210290b475a32d150b0b1dc4c0da220303030303676ab264cacacee4dada1a4e8473425a0ad0167eb3e4acac0d58a572696772623c179602626cf56788181b3b52c0d9d2d679c772b132ec1a672bd9e646138c60501f2b00f95b3359c2211981186560656cdd1b1b9366ce9b35467668b182a062606a356669a35992c8d662e1b3058d8c8b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x6b59e09b605afa16161535e435d4d7106da9a662500b02dada062603036b495b53530b26d619c786b29ac2d5d6acb555aa2065606d4d6a49da588f33291edec0629c246a289b5040da7a06d350369cb414acb12e629c53942062697863616180981b4d5ec4d2c4da62f636b1c656968989834a4c61b81e1b4941484cc35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x6e081ab64acbb0e2ec086c0f99183a0d89b1834dbd6dc8da5b6d43706dab2660fb6c5b5a3636d956d48881b0202c1b836d28d818da58db6878d0c5a6ce8670600db2226d9903134b6acb654d12d916c68670ce4c86c4b6142c25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x726b925c8ae41930303939313e13d2d2fac2c94ab03e71e959c7229c4271a89b8c5c5a06e290371081b894b2256dc97314e29cae0357e9de1b99986a2656e2103f8696e1d03ee653c631c32e152bf41c221c1ae0963631a0af0cac3308803702b0c700b7f5bf21beadf16f6b7a42c2c9013036f2bd8181a595958dc9b5b7847206ee8660d8dd9ab375417860dd16e6b725b8a0636063726967697660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0xde0a26d990374ca59a34f0d784b915e0af016363298efd04700ace55722bbe5deaef10b0b1e9dda774bb9427baf5cfba62bc6077084f2b4bd3a30e023bb75db2ed575ea588f3316823bb45d9aec973e95a588f0b1881d8aec175ebae419886eb57589d5aea909eea54b7508e5d3333205d3a06e990181ba54acc3ae91936b7468fee890e85740b9f4e790e5d2b93058dce7539c5cdae6973295a5b985cbae5911e16460e55728a592c2c35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x6afd030f79330d47babdc4267b684ded27b287b09ebaf597aabd442c2cac08e56f4d7a4959581a5a5958195046d2f4de8a4b83d043306c079e9e7206030303388e3cd4f311b79681b3a46c0d2caced2b94e8a7606369619c33984eed08e11e4c8c33776856e9918c2e7949e4af214b78e9e322b4b78a8d211c330570de2256063727a6862284739558c21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x26565656fd11b4b937e6b5a18c426c60801bf044db3206a357e4e1bf144df82c6c64301e1bef4cc2500c4c3ee42c2a0fb519832fb17d6e1bea5f4afa1032b0330e9d95e99991c3e75f32267ca81818d81c99d95f5858f4f9113ab7c6818181be140c0cacac6dcdac5392496afd7c4898ddd8742606f857b137b7c089bd8d9b71940c4eadefa18c30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x838c1b60d32607015938029eca0607270656feacf427c99dd4ac4f95c184ec27c99df7ae0ba961ee25a281613082ce1882aa0a234882f13c23c134b22fe52b032b8249574ee4c4782f22a08ae052d1608281ec0e42c2c60206a68e899ebb0316fa902d68ec064f77776479b230197b40a604b0214076033e6463b40544cf5d2cb60224036012c63127f53db0054005ffa7fcbfd5fe2fed7f48b71de4d0fe51544ac2fe16fa965a3f74aa21fb2fd5333326dec6c8c187b18c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x23da8f4c7963c24b47763b31d50b1ba3a31cd1b8e485e25a38b1c18de9987411d1b98da9a34aeb1b1032b2b038d6c6a4ed2d2c47999651a58d0c6740e333195464631a6be8c7703138c481c614b1a5758c0818195958195c5f64ced2cd7d19831798bafd85c5c42e2db1698b2c5850e2ba86168acc5562a21714d8a4c51628313d89cc4d6262166712d33556253125890c476233115888c436213105fb88085c3f61f30f5878c3b5b530e9872a1c3850e1ba170d986aa9461a30cd0b864c314da30c185ec2e616b0b185685c2a4ce14b10a14226427484ca18790950381ab4840c0cacac6dcdad0c6f3dc6122e050b0b0e108d00e21129ed7b4a10a840b80568277920fb0793c0c1d4bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x948ca365129428587c363728143094bb02a4fa262727903034b2b6ca81819581b5dd90f275938c9b7cc8c3769e89b6664d32659308181a595c9740fcc8c8e2b0ac6e4b2c650d24aa928c936493245490523d91ca3baab92a851c58d6999997e91ac9a3ba16160dc8c5cc6e45b2290fd225471644214a43b21990aa8d642320d9048181c8152018fec6b5453271f98fac7c4dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x984a60be646164c065fa06972f997a8dc8565e233254a92898c25976cba65ca772e136ac6d65ba31a4a28f4cb64cc314a451e94b565a32cd0b1312c94b165832bd95ccad42e6c604ac52ad0b0b0b00c6e5528612a54b2a194e92411b03bb13e532258ae52a369686228920b724accc2d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0xcc0a132d856db3490c268b341039928181a5add4ad2cad6ca3726d733d27a672660a80715b4aea0bc3199abf74b12fe51b031b934b3b3b4b3b2b8d982f2702c08998e198601fbb0d1e0a07d32d9949e6462293255be96f213214c74e0d5becc6662b311636326e4e61a3727d430c92a54a46ec24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x15d2240fd2169021d051f68f2a3a97d347111d46da34d19546b461a2ed1640745503a28d136892666ae54c3b445935cad10687a828a1ca86a49a852725930b14e862a16a853425a108589741da0cd05682340d10505524c2c2028131b5344d0168020607272613d2d2fac2c8e9fe9071ff3f90b9fa85a7e33ed9f4cf967c2873dd430b4f667ab3d10b9e68279e48279e2cf04cc2d3e9decee676b3b19d6cea674a41c7fcb7674339d9cc85ce5672338d78ace25b6b3859c0a1cdf50e6f216ce19baa9b66e336d0b9b4cd94dbb3619ae8279accd54ce6a21709e189a6a184186073317f08195b4940c0cacac6dcdad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x2a0b50153f42c3553e54f5a1885858720195d3c50c2753b69d34e553854950ad47d0350d6eeec82292a660b95a182051f69bb761253644c4e9aa060696574d103032b6bbb1fe99b4c9a62d3054bdf323149c5226d99a5cd2d6962060696574ad03f323238a1ab4140e952061620d2954a1a4ea932a4aa92348d50a4cccc7d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xab0d57531d808bfb4b130154f8c015a523607559aaa970a7913b3ca9764de297551aa6d526a8a9a0bca0b05ea82262753d7068f77624bf05eea73535a989e646270189f2ba6ca1860a769760c2a5a7991841529a92d4852ea3a57465a8cd4546b53b54a13184aa509511a869986550957f461050c4cccc1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0xb26d9252cad2ec8a3dc6ec828de6c7258f6c73215344c98f02060763593933b2b09fd6165195d8c6c5a7a53c0d8a6c4b6214bb0e958d84f09f263761921f36675856c22d632503e3216b6b6bb06b58df430bed7c617a623ec13605e311fd7601afe83fafc85feb07f5f507ead35d7c6bdad75e9af28bfa8ad7865e35ddaec90e6baad6d7a75d1e3ae6f1a1d7250dac2f4eb8b67d7c6175c1b32f6d6f6b735b5ad8b585d9d6b6b535a5d30b7ceadffab4286148981d50600356060656563606d686395675c2a5d848accab2a61c15910e6b1b3212c8cc95ff27be9581ae3571256b91378a5d626b0a5e9c2a2f2ab0266661d2afaabcd5d4ff14fe9c2215712eeaadaab4d59499 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xcc0a00581a06262769903032b2b1b03036bbb1b6d2b691036b230c80c4db3368db44da140c0cacac6c0cf39190e01958566612018180616115a04167d3309c2b3304acf36754b034bb38897a314acdb465346d9a56db665032b030330e9d95ada74ccca82bb30d97575ab6db2cd9540c0caeca296b6913e0625e8cb6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0xb6ec0b4b13035036988d81c975a6a6168ddb64dfa9619c33982f6f7539b4abf059cb6d5542db446ed9a40047612db25ee0fcc3db6281f08f6c108ea9acca699af05812b0859cb6bd3f297d4deb6b993b5a9da26c25b5881f00e1fc437bb56c0764ead91307550b6a937ada94c798f2504dec2381f7b8302e20976051e6460916a16305ed3b01e2c204fe1dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0xc4563058c450cc1805c56e221613ae1af6b848585868f60b0440d46a27705b80818195b0e6dfa06d629c84a6c9a370edf36f5032b0361c9d95e99990309d02c1793e9a26de36ed0181c981a5959170b1e04c4c0ea82f6f6060606f852b2b1b936bb7491e11d53dc32c8ccc6062f812b4b70e9581a5b8852d862576e53f69814dfb2623edc2840984db3a2619c31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 3 0x2ec0a1b23041ee0eec18 = true := by decide +kernel
theorem A : ∀ i t, g10u2p2 i = some t → ¬Fits t := TailArchive.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84)))) (joinSafe (joinSafe (joinSafe (S a96) (S a108)) (joinSafe (S a120) (S a132))) (joinSafe (joinSafe (S a144) (S a156)) (joinSafe (S a168) (joinSafe (S a180) (S a192)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240))) (joinSafe (joinSafe (S a252) (S a264)) (joinSafe (S a276) (S a288)))) (joinSafe (joinSafe (joinSafe (S a300) (S a312)) (joinSafe (S a324) (S a336))) (joinSafe (joinSafe (S a348) (S a360)) (joinSafe (S a372) (joinSafe (S a384) (S a396)))))))
end g10u2m2
abbrev g10u2l2 := g10u2m2.A
namespace g10u2m1
abbrev K := chunk g10u2h g10u2p1 g10u2p2 9 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p1 i n := chunkSafe g10u2l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x5f79a06f240de2bc177aee41fbb57628e5d6ba90be586eeecc507e96e941fba173ae646fb95722e35c483f07ee146fb816fa37dbcb756e237d4c83f6dada53bb65d31f2d85aea1a1aead65aa95b512b69ad25a2b411becf59ca3966acc41f8a165a66666835b2964ad6c858eb1962ac478d86b0960ad6d7a7a6c057eaf9d35eabc78ceab5aed11fc63e447ae9434353d72ae1035ba06b656aad159a17d6485f2c237d6283f14217d6083f0b0b3981fabd5720fd5aab155a37d54aa5542a741f83f1be37c6fa9907ea5548a8d512a17ad40e98e9eb4fa9e53aaae9c536a694ca9852ea594aa94526a4948a9051ea3946a8c516a2944a884469999a048750ca15eb42283504a05403667f4fc9f53e27b7acf49e53c2774ecd99d53a2734e49c5b33826f7acdc9b5363663a4d69a934a684ce9996e4ca99131a624c2c99812fa5e4ba9712da5a4b29612ba564aaf595129a234a48585a0e514a093deb2724d49892d2524949091d232457ac8890d212414808fd1f23d478d98edb3ebb31d3d6394708dd1b20bc17b0437c6a8d119a324628c117a2e45a8b115a9dc54a7714a37c508df13a2644a89111a224428810b0b4e43e8790ea1c62c36a98690ca1842e8590aa1442c26c5849cb08a1041e83906a860c42c16c58295b04b160876c0e81902a044068580900a0042dc8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 10 0x31ce35c638b714e25c4217c1fe1d0befb42fe1907ee541fe156b61b84706a1a19fe078244de4a5e05c36a3806fe89addbbbb216fcdf5be37b6f4de5f3231482fde1bbb766eadd1b9b7242f85f7da17ee2dc1b7b6e6dadb146e0fd54dadb53696d0b59fd46f676ccd95b2363568b13616c0bc9afb5e6baa59ae35b6b4981acb5858d8caaabb566aad51a9b526a2d41a7b4e69ad31a5b4a5cad25a434768cd15a2343554d09a0b4067ecf923b3d678ced9d2b5ce59c3375a8cd99ab3452cccd9933145ccc197b2e4ccccb596b2c656ca994b2864ec9992b24646c8990b2063ec7961b1d638c6d8d319630c5d8b27f62ac5189b1248ec458830f61cc35862cbc2d8530956ec2183b064c0c158230345cc0980b005febf90b0b32c2f81bf50befc42fbed7d2f95f0bdd0bedbdb78df0bef651b83f53237deab59d546ef450d0d28 = true := by decide +kernel
theorem A : ∀ i t, g10u2p1 i = some t → ¬Fits t := TailArchive.after (joinSafe (S a0) (S a12))
end g10u2m1
abbrev g10u2l1 := g10u2m1.A
namespace g10u2m0
abbrev K := chunk g10u2h g10u2p0 g10u2p1 5 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p0 i n := chunkSafe g10u2l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x55a3364c582f5cb562b54a54274c9522344856301e8686062cce8c2e6ce5 = true := by decide +kernel
theorem A : ∀ i t, g10u2p0 i = some t → ¬Fits t := TailArchive.after (S a0)
end g10u2m0
abbrev g10u2l0 := g10u2m0.A
theorem bound10 : ¬Fits ⟨rootState 10 2,0⟩ := g10u2l0 0 _ (by decide +kernel)
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
theorem firstBit : full.testBit 0=true := by decide
def zeroPhase (w : Nat) := if w.testBit 0 then inverter full w else w &&& full
def gate (a b : Nat) (i : Fin 4) : Nat :=
  if i.val=0 then gateOut full true a b else if i.val=1 then gateOut full true a (inverter full b)
  else if i.val=2 then gateOut full true (inverter full a) b else gateOut full false a b
theorem evalInv (w j : Nat) : (inverter full w).testBit j = (full.testBit j ^^ (full.testBit j && w.testBit j)) := by
  simp only [inverter,Nat.testBit_and,Nat.testBit_xor]
theorem evalGate (op : Bool) (a b j : Nat) : (gateOut full op a b).testBit j =
    ((if op then a.testBit j && b.testBit j else a.testBit j || b.testBit j) && full.testBit j) := by
  cases op <;> simp only [gateOut,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true]
theorem evalPhase (w j : Nat) : (zeroPhase w).testBit j =
    (if w.testBit 0 then full.testBit j ^^ (full.testBit j && w.testBit j) else w.testBit j && full.testBit j) := by
  unfold zeroPhase
  split
  · exact evalInv w j
  · exact Nat.testBit_and _ _ _
theorem evalFree (a b : Nat) (i : Fin 4) (j : Nat) : (gate a b i).testBit j =
    (if i.val=0 then (a.testBit j && b.testBit j) && full.testBit j
     else if i.val=1 then (a.testBit j && (full.testBit j ^^ (full.testBit j && b.testBit j))) && full.testBit j
     else if i.val=2 then ((full.testBit j ^^ (full.testBit j && a.testBit j)) && b.testBit j) && full.testBit j
     else (a.testBit j || b.testBit j) && full.testBit j) := by
  fin_cases i <;> simp [gate,evalGate,evalInv]
theorem validInv (w : Nat) : Valid full (inverter full w) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,evalInv]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem validGate (op : Bool) (a b : Nat) : Valid full (gateOut full op a b) := by
  cases op <;> simp [Valid,gateOut,Nat.and_assoc]
theorem validPhase (w : Nat) : Valid full (zeroPhase w) := by
  unfold zeroPhase
  split
  · exact validInv w
  · simp [Valid,Nat.and_assoc]
theorem doubleInv (w : Nat) : inverter full (inverter full w)=w &&& full := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalInv,Nat.testBit_and]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseInv (w : Nat) : zeroPhase (inverter full w)=zeroPhase w := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalPhase,evalInv,firstBit]
  cases w.testBit 0 <;> cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseNonzero {w : Nat} (ok : Valid full w) (nc : Nonconstant full w) : zeroPhase w≠0 := by
  unfold zeroPhase
  split
  · intro h
    have ee:=congrArg (inverter full) h
    rw [doubleInv,show w &&& full=w from ok,show inverter full 0=full by decide] at ee
    exact nc.2 ee
  · simpa [show w &&& full=w from ok] using nc.1
theorem phaseGate (a b : Nat) (op : Bool) :
    ∃ i : Fin 4, zeroPhase (gateOut full op a b)=gate (zeroPhase a) (zeroPhase b) i := by
  cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;> cases op
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
theorem diagonal {x : Nat} (v : Valid full x) (i : Fin 4) : gate x x i=x ∨ gate x x i=0 := by
  have xs : x &&& full=x := v
  have mask : gateOut full true x (inverter full x)=0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases a : x.testBit j <;> cases d : full.testBit j <;> simp [gateOut,inverter,Nat.testBit_xor,Nat.testBit_and,a,d]
  fin_cases i <;> simp [gate,gateOut, xs, show x &&& inverter full x &&& full=0 from mask,Nat.and_comm (inverter full x) x]
def binary (a b : Nat) : Finset Nat :=
  ((Finset.univ : Finset (Fin 4)).image (gate a b)).filter (fun z => z≠0)
def noUnary (_ : Nat) : Finset Nat := ∅
theorem optSub {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem buildFrom {b u S} (tr : TwoRun full target b u S) {A : Finset Nat}
    (cover : ∀ w∈S,zeroPhase w∈A) : Por.build binary noUnary (zeroPhase target) b A := by
  induction tr generalizing A with
  | done => exact cover _ (by simp)
  | unary a k na fresh useful child ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with eq|rest
    · subst w
      rw [phaseInv]
      exact cover _ (by simp)
    · apply cover
      cases k <;> simp_all [CircuitNormalization.optional]
  | @binary n nInv tail a b op ka kb ne na nb fresh useful child ih =>
    let z:=gateOut full op a b
    obtain ⟨i,eq⟩ := phaseGate a b op
    have nz : zeroPhase z≠0 := phaseNonzero (validGate op a b) useful
    have hold {A' : Finset Nat} (sub : A⊆A') (added : zeroPhase z∈A') :
        Por.build binary noUnary (zeroPhase target) n A' := by
      apply ih
      intro w hw
      rcases Finset.mem_insert.mp hw with e|rest
      · exact e ▸ added
      · apply sub
        apply cover
        rcases Finset.mem_insert.mp (optSub rest) with eq|inside
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (optSub inside)
    by_cases same : zeroPhase a=zeroPhase b
    · apply Or.inl
      rw [same] at eq
      rcases diagonal (validPhase b) i with self|zero
      · exact hold (Finset.Subset.rfl) (eq.trans self ▸ cover b (by simp))
      · exact (nz (eq.trans zero)).elim
    · apply Or.inr
      apply Or.inl
      refine ⟨zeroPhase a,cover _ (by simp),zeroPhase b,cover _ (by simp),same,zeroPhase z,?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩,nz⟩
      · exact hold (Finset.subset_insert _ _) (by simp)
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def Good (w : Nat) := Valid full w ∧ w.testBit 0=false ∧ w≠0
theorem goodNeFull {w} (g : Good w) : w≠full := by
  intro eq
  have b:=g.2.1
  rw [eq,firstBit] at b
  contradiction
theorem goodGate {a b} (ha : Good a) (hb : Good b) (i : Fin 4) (nz : gate a b i≠0) : Good (gate a b i) := by
  refine ⟨?_,?_,nz⟩
  · unfold gate
    split
    · exact validGate true a b
    · split
      · exact validGate true a _
      · split
        · exact validGate true _ b
        · exact validGate false a b
  · simp only [evalFree,ha.2.1,hb.2.1,firstBit]
    fin_cases i <;> rfl
theorem invBit {a} (h : Good a) : (inverter full a).testBit 0=true := by simp only [evalInv,firstBit,h.2.1];rfl
theorem invDiff {a b} (ha : Good a) (hb : Good b) : inverter full a ≠ b := by
  intro eq
  have h:=invBit ha
  rw [eq,hb.2.1] at h
  contradiction
theorem invNonconstant {a} (h : Good a) : Nonconstant full (inverter full a) := by
  constructor
  · intro eq
    have b := invBit h
    rw [eq] at b
    contradiction
  · intro eq
    have ee := congrArg (inverter full) eq
    rw [doubleInv,show a &&& full=a from h.1,show inverter full full=0 by decide] at ee
    exact h.2.2 ee
inductive Live : Nat → Finset Nat → Prop
  | done : Live 0 {target}
  | step {n tail} (a b : Nat) (i : Fin 4) (ka kb : Bool)
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gate a b i∉insert a (insert b tail)) (nz : gate a b i≠0)
      (child : Live n (insert (gate a b i) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Live (n+1) (insert a (insert b tail))
theorem subTail {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem swapTail (t : Finset Nat) (a b : Nat) (ka kb : Bool) :
    CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a =
    CircuitNormalization.optional (CircuitNormalization.optional t ka a) kb b := by
  cases ka <;> cases kb <;> simp [CircuitNormalization.optional,Finset.insert_comm]
theorem mixRight {n u a b : Nat} {t : Finset Nat} {ka kb : Bool} (ne : a≠b) (na : a∉t) (nb : b∉t)
    (g : ∀ w∈insert a (insert b t), Good w)
    (fresh : gateOut full true a (inverter full b) ∉insert a (insert b t))
    (useful : Nonconstant full (gateOut full true a (inverter full b)))
    (gz : Good (gateOut full true a (inverter full b)))
    (next : TwoRun full target n u (insert (gateOut full true a (inverter full b))
      (CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a))) :
    TwoRun full target (n+1) (u+1) (insert a (insert b t)) := by
  let z := gateOut full true a (inverter full b)
  let bt := CircuitNormalization.optional t kb b
  have ha := g a (by simp)
  have hb := g b (by simp)
  have old {w} (hw : w∈bt) : w∈insert a (insert b t) := Finset.mem_insert_of_mem (subTail hw)
  have tn : a∉bt := fun h => (Finset.mem_insert.mp (subTail h)).elim ne na
  have ni : inverter full b∉bt := fun h => invDiff hb (g _ (old h)) rfl
  have zz : z∉insert a (insert (inverter full b) bt) := by
    intro hz
    rcases Finset.mem_insert.mp hz with eq|ins
    · exact fresh (by simpa [z,eq])
    · rcases Finset.mem_insert.mp ins with eq|tail
      · exact invDiff hb gz eq.symm
      · exact fresh (old tail)
  have binaryRun : TwoRun full target (n+1) u (insert a (insert (inverter full b) bt)) :=
    .binary a (inverter full b) true ka false (Ne.symm (invDiff hb ha)) tn ni zz useful
      (by simpa [bt,CircuitNormalization.optional] using next)
  have repr : insert (inverter full b) (CircuitNormalization.optional (insert a t) kb b) =
      insert a (insert (inverter full b) bt) := by
    cases kb <;> simp [bt,CircuitNormalization.optional,Finset.insert_comm]
  have nf : inverter full b∉insert b (insert a t) := fun h =>
    invDiff hb (g _ (by simpa [Finset.insert_comm b a] using h)) rfl
  have result : TwoRun full target (n+1) (u+1) (insert b (insert a t)) :=
    .unary b kb (by simp [Ne.symm ne,nb]) nf (invNonconstant hb) (repr.symm ▸ binaryRun)
  simpa [Finset.insert_comm b a] using result
theorem actualize {n S} (run : Live n S) (good : ∀ w∈S, Good w) : ∃ u≤n, TwoRun full target n u S := by
  induction run with
  | done => exact ⟨0,by omega,.done⟩
  | step a b i ka kb ne na nb fresh nz child ih =>
    have gz := goodGate (good a (by simp)) (good b (by simp)) i nz
    have nc : Nonconstant full (gate a b i) := ⟨nz,goodNeFull gz⟩
    obtain ⟨u,hu,tail⟩ := ih (fun w h => by
      rcases Finset.mem_insert.mp h with eq|rest
      · exact eq ▸ gz
      · apply good
        rcases Finset.mem_insert.mp (subTail rest) with eq|inside
        · simp [eq]
        · exact Finset.mem_insert_of_mem (subTail inside))
    fin_cases i
    · exact ⟨u,by omega,.binary a b true ka kb ne na nb fresh nc tail⟩
    · exact ⟨u+1,by omega,mixRight ne na nb good fresh nc gz tail⟩
    · change gateOut full true (inverter full a) b ∉ _ at fresh
      change Nonconstant full (gateOut full true (inverter full a) b) at nc
      change Good (gateOut full true (inverter full a) b) at gz
      change TwoRun full target _ u (insert (gateOut full true (inverter full a) b) _) at tail
      have swap : gateOut full true b (inverter full a)=gateOut full true (inverter full a) b := by
        simp [gate,gateOut,Nat.and_comm b (inverter full a)]
      have r := mixRight (a:=b) (b:=a) (ka:=kb) (kb:=ka) ne.symm nb na
        (by simpa only [Finset.insert_comm b a] using good)
        (by simpa only [swap,Finset.insert_comm b a] using fresh)
        (by simpa only [swap] using nc) (by simpa only [swap] using gz)
        (by simpa only [swap,swapTail _ b a kb ka] using tail)
      exact ⟨u+1,by omega,by simpa only [Finset.insert_comm b a] using r⟩
    · exact ⟨u,by omega,.binary a b false ka kb ne na nb fresh nc tail⟩
theorem reify {zs S} (tr : Por.liveTrace binary noUnary target zs S) : Live zs.length S := by
  induction zs generalizing S with
  | nil =>
    change S={target} at tr
    exact tr ▸ Live.done
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,fresh,old,new⟩,tail⟩ := tr
    have path := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,nz⟩ := Finset.mem_filter.mp out
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp written
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      rw [before]
      exact .step a b i ka kb ne (by simp [t]) (by simp [t]) (before ▸ fresh) nz (after ▸ path)
    · simpa [noUnary] using out
theorem root {n u} (r : TwoRun full target n u roots.toFinset) : ∃ k≤n, Live k roots.toFinset := by
  have rootPhases : ∀ w∈roots, zeroPhase w=w := by decide
  have build := buildFrom r (A:=roots.toFinset) (fun w mem => by rwa [rootPhases _ (List.mem_toFinset.mp mem)])
  rw [show zeroPhase target=target by decide] at build
  obtain ⟨zs,le,S,sub,trail⟩ := Por.compress_trace build
  have run := reify trail
  have rawOK : ∀ w∈roots,Good w := by unfold Good Valid; decide
  obtain ⟨u',_,ordinary⟩ := actualize run (fun w mem => rawOK _ (List.mem_toFinset.mp (sub mem)))
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
        ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (Scheduled.plain ordinary) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,quiet⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,quiet⟩)
  exact ⟨zs.length,le,eq ▸ run⟩
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeSearch
open SixInputPrefix SixInputCompact MorningSuffix FreePhase CircuitNormalization
open PEqualNP.Outside.V_meta_127808__k14

def Fits (s : State) := s.inv = s.bin+1 ∧ (∀ w∈s.words.toFinset,Good w) ∧ ∃ n≤s.bin,Live n s.words.toFinset

theorem possible {s : State} (h : Fits s) : Possible full target s := by
  obtain ⟨eq,good,n,le,r⟩ := h
  obtain ⟨u,hu,p⟩ := actualize r good
  exact ⟨n,u,le,by omega,p⟩

def children (s : State) : List State :=
  if s.bin=0 then [] else
    let bin:=s.bin-1
    let inv:=bin+1
    let ds:=Fused.bank (inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then (List.finRange 4).flatMap (fun i =>
        let z:=gate a.1 b.1 i
        if allowed full s.words z then Fused.flags s.words bin inv ds a b z Fused.bothFlags else []) else []

theorem dep (a b : Nat) (i : Fin 4) : Inherit.Dep a b (gate a b i) := by
  intro r q hr hq ha hb
  simp only [evalFree,hr,hq,ha,hb]

def mirror (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 1 else i

theorem gateSwap (a b : Nat) (i : Fin 4) : gate b a (mirror i)=gate a b i := by
  fin_cases i <;> simp [mirror,gate,gateOut,Nat.and_comm,Nat.or_comm]

theorem inLt {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (lt : b<a) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  simp only [children,live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (((s.bin-1)+1)==0) a), Fused.bank_mem _ ha, List.mem_flatMap.mpr
    ⟨(b,Fused.mask (((s.bin-1)+1)==0) b), Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨i,by fin_cases i <;> decide,?_⟩
  simp only [ok,ite_true]
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  exact Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (dep a b i) pos

theorem inBoth {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (ne : a≠b) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have member := inLt (i:=mirror i) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [gateSwap] using ok)
      (by simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using pos)
    simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using member
  · exact inLt live ha hb lt ok pos

theorem step {s : State} {n S} (tr : Live n S) (repr : s.words.toFinset=S)
    (good : ∀w∈s.words.toFinset,Good w) (le : n≤s.bin) :
    doneAt target s=true ∨ ∃ q∈children s, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ s.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈s.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | step a b i ka kb ne na nb fresh nz run =>
    right
    have ha : a∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have gz := goodGate (good _ (List.mem_toFinset.mpr ha)) (good _ (List.mem_toFinset.mpr hb)) i nz
    let q : State := ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩
    have has : Fits q := by
      refine ⟨rfl,?_,_,by change _≤s.bin-1; omega,(Scheduled.binaryWords repr ne na nb).symm ▸ run⟩
      intro w mem
      rcases memChild.mp (List.mem_toFinset.mp mem) with eq|rest
      · exact eq ▸ gz
      · exact good w (List.mem_toFinset.mpr rest.1)
    exact ⟨q,inBoth (by omega) ha hb ne (Scheduled.allowedIf ⟨nz,goodNeFull gz⟩ (repr ▸ fresh)) (possible has),has⟩

theorem complete {s : State} (h : Fits s) : doneAt target s=true ∨ ∃ q∈children s,Fits q := by
  obtain ⟨_,good,n,le,r⟩ := h
  exact step r rfl good le
end FreeSearch
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeReport
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch
def edges (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        decide (next ((data >>> 2) % (2^nw)) = some t) && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨later _ _ (of_decide_eq_true link), ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def forceWords (ws : List Nat) (f : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => Matrix.forceN w (fun v => next (fun rest => k (v :: rest)))) ws) f
theorem forceWords_eq (ws : List Nat) (f : List Nat → Bool) : forceWords ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change Matrix.forceN w (fun v => forceWords ws (fun r => f (v :: r))) = _
    rw [Matrix.forceN_eq, ih]
def rowOK (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) (s : State) (data : Nat) :=
  Matrix.forceN s.bin fun b => Matrix.forceN s.inv fun u => forceWords s.words fun ws =>
    let v : State := ⟨ws,b,u⟩
    !doneAt target v && edges book next nw hw (FreeSearch.children v) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  simp only [rowOK,Matrix.forceN_eq,forceWords_eq] at ok
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases FreeSearch.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total code : Nat) : State :=
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  ⟨ws.foldr insertWord [], total-1, total⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option State) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option State) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : State), (none : Option State)=some t → ¬Fits t := by
  intro i t h
  contradiction
end FreeReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeCatalogue
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch FreeReport
def g9u1x : Array Nat := #[0x88888888,0x44444444,0x22222222,0xeeeeeeee,0xa0a0a0a0,0x50505050,0xa0a0a0a,0xfafafafa,0xc0c0c0c0,0x30303030,0xc0c0c0c,0xfcfcfcfc,0xaa00aa00,0x55005500,0xaa00aa,0xffaaffaa,0xcc00cc00,0x33003300,0xcc00cc,0xffccffcc,0xf000f000,0xf000f00,0xf000f0,0xfff0fff0,0xaaaa0000,0x55550000,0xaaaa,0xffffaaaa,0xcccc0000,0x33330000,0xcccc,0xffffcccc,0xf0f00000,0xf0f0000,0xf0f0,0xfffff0f0,0xff000000,0xff0000,0xff00,0xffffff00,0x88880000,0x77770000,0xffff8888,0xb0b0b0b0,0x4040404,0xf4f4f4f4,0xbbbb0000,0xffff4444,0xdd00dd00,0xff22ff22,0xdddd0000,0xffff2222,0xe0e0e0e,0xfefefefe,0xeeee0000,0x11110000,0xeeee,0xffffeeee,0x4c4c4c4c,0xecececec,0x5f005f00,0xffa0ffa0,0x5f5f0000,0xffffa0a0,0xdcdcdcdc,0xafaf0000,0xffff5050,0xc4c4c4c4,0xa0a0000,0xf5f50000,0xffff0a0a,0xfafa0000,0xfafa,0x3f3f0000,0xffffc0c0,0xcf00cf00,0xff30ff30,0xcfcf0000,0xffff3030,0xaeaeaeae,0xc0c0000,0xf3f30000,0xc0c,0xffff0c0c,0x54545454,0xfc00fc,0xfffcfffc,0xfcfc0000,0xfcfc,0xfffffcfc,0x55ff0000,0xffffaa00,0xaaff0000,0xffff5500,0xcc44cc44,0xcceeccee,0xff550000,0xffff00aa,0xffaa0000,0xffaa,0x22aa22aa,0x33ff0000,0xffffcc00,0xbbaabbaa,0xccff0000,0xffff3300,0xf0fcf0fc,0xff330000,0xffff00cc,0x55445544,0xffcc0000,0xffcc,0xfff0000,0xfffff000,0xa0aaa0aa,0xafaaafaa,0xf0ff0000,0xffff0f00,0xcc0ccc0c,0xccfcccfc,0xff0f0000,0xffff00f0,0xaaa0aaa0,0x55505550,0x4444cccc,0xeeeecccc,0xfafaf0f0,0x5500ff00,0xffaaff00,0x8888cccc,0xddddcccc,0xaa00ff00,0xff55ff00,0x33332222,0x4444,0x5500,0xffffffaa,0x2222aaaa,0xfcfcf0f0,0x3300ff00,0xffccff00,0x8888aaaa,0xbbbbaaaa,0xcc00ff00,0xff33ff00,0xaaaa2222,0xaaaaeeee,0xf0f03030,0xf0f0fcfc,0x55554444,0xf0f0c0c,0xa0aaaaa,0xfafaaaaa,0xc0ccccc,0xfcfccccc,0xf00ff00,0xfff0ff00,0xa0a0aaaa,0xc0c0cccc,0xf000ff00,0xff0fff00,0xccccfcfc,0xaaaaa0a0,0xccccc0c0,0x33333030,0xaaaaaa,0xaaffaaaa,0xaaaa00aa,0xaaaaffaa,0xaaaaaa00,0x55555500,0xfff4fff4,0xf4f4,0xfffff4f4,0xffffdd00,0xffffff22,0xdddddd00,0xfefe,0xf0f0fefe,0xffff5f00,0x5f00,0xffffffa0,0x5f5f5f00,0xdcdc,0x5050dcdc,0xc4c4cccc,0x404cccc,0xffffcf00,0x3030fcfc,0xfbfbaaaa,0x5454,0xffff5454,0xffff00fc,0x55545554,0xfffc,0x5454fcfc,0xa8a8fcfc,0xfcfc5454,0xaaaafefe,0xffff22aa,0xf5f4f5f4,0xf0f0fffc,0xffffa0aa,0xffffafaa,0xccfc,0xf0ccfc,0xffff5550,0xf4f4fcfc,0x5555ff00,0xf0f0f4f4,0xf0f0f5f0,0x3333ff00,0xfff0ff30,0xf0fff00,0x44444c4c,0xaaaaaeae,0x4444cc44]
def g9u1p0 := bank g9u1x 10 1 8 #[0xf9]
def g9u1p1 := bank g9u1x 9 42 14 #[0x43e4ff93be4df933e4bf92be49f923e47f91be45f913e43f90be41f9,0x83e5ff97be5df973e5bf96be59f963e57f95be55f953e53f94be51f9,0xa3e68b99fe67b99be65f993e63f98be61f9]
def g9u1p2 := bank g9u1x 8 333 26 #[0xc00ba4080be9000bbe4b802d9000bb64002df92c00b64002cd928006e40427b91c007c4041bf1000afe4002af9000a7e40002f9,0xcde40032b9000c6e4a002b90209ee49002f92000ba4081fe91c00be47002f10206fc40030f9000bfe46002f90204ba44402e9,0xebe40039f9000e3e40037f920013a4101fe91c013e4101af9000dbe40035f90c013a4100be92800ee40034f9000d1e40033f9,0x604fe40041f928016e41427b900103e4004079000ffe4003f79000fae4003db90c01764003ce9000efa4a004b924013e41022f9,0x804fe4a007b90709ee47007f10706fc40047f90011be40045f90c01f640044f92801ae41827b90607fe40043f90010be45006f9,0x13fe4004ef900136e4004cb900033e4a009b90012fe4004af928022e42027b900127e40048f90807fe47008f10806fc45008f9,0xc067e40057f90015be40055f92802ee4900bf92002fa42c1fe91c02fe40054f90014fe40052f900147e40050f92802ae4281ff9,0x28032e43027b90016be43059f900167e43058f900163e4900cf90c08be4800ce90c07fe4301fe90c077e4700cf90c06fe4301af9,0x1006be43c27b90018be400627900187e400617900183a4005fe92803ae4700ef90017be4005df928036e4005cf90016fe4400db9,0x1b7e4006cf91804ee4006bf91c04be4006af9001a7e40068f90019fe40066f91c047e40065f900193e40063f91009ee47010f9,0x1e3a40077e91c05be40076f9001d7e40074f9001cfe40072f9001c7e40070f9001bfe49014f91c053e4006ef92404fe47013f9,0x1fba4007df9191f7a4007de90006fe4641bf11807fe4601df91c063e4601af9001f3e4007bf91707fe4007af9001e7e40078f9,0x20fe40082f900073e4701af128066e46427b91c067c47019790006be4641a7981066e40081b919202e40080b9001ffe5f819e9,0x2006fe4701b792806ae46827b91a09de468273925069e4901a791a089e4681f791d069e40019f98506ae40085b98406ae40084b9,0x28073e4a01cb91c09fe47027b91c09de47027391c095e4901c791c089e4801cf91c07fe4701f791c075e4a01bf92806ee49c1bb9,0x20075e4001ef91d079e6341db900236e4748cb900232e4008bf90007fe4741fe90022be6241cf91c223e4e81cf91c21fe40086f9,0x1e07de4001df99107ae40091b99007ae40090b900083e4801ee90023fe63c1ef10023fc6381ef10023bc4a01db91d09ee4801de9,0x28082e48027b924083e4a01fb92707ee4901ff92307fe4801f799507fe40095f99407fe40093f90024be4a01eb91e09ee4781fe9,0x282e40024f92408b64009ff90027be4a021b924087640022f900276e4009cb90026fa4009ae900267c40098f10025fe40096f9,0x29be56824f92414fe400a5f900293e400a3f928092e49027b92808ee400a2f92808ae48827b92208f668422b900286e68022b9,0xabf9002abe4a0abb9282aae400a9f9002a3e4a027b92809ce6a427b9a809ee40028b90029fe40027b9]
def g9u1p3 := bank g9u1x 7 205 36 #[0xa02e99000b82799002b82ed9000b8add9000802ec9000b81fc9000702ed9000702ed1000b81bd1002b02ed9000b812c9000b811c91c0042731000a82739000007de9000002ed9,0x703079000a02f39000008ff12803002a90c00827a90000859e91c03002e10c0081be1000c00ce9000a02eb9000b827b9000902ed9000b81fe9000702ef1000b81bf1000602ed9,0xb3f90025404e900000b2f9000d81fe92803004a90001059e90003039e9280100ba900000b1b9000a03439002c0343900000afb90025402e91c00827312407002711c0081f61,0x1c03007d100000b9f90010c14f90010c13f9001b406f9000a041b900000b8f9001041fe900000b7b9000a04039001002739002d8403900100b53900000b4b9280300599000a03ca9,0xbdf9001341fb900000bcb90000059f9000301fe9000a0483900000bbe91c02027311c0201f711c05008f11c02013f1001b408f91c01c273100118273900000bae9280300799,0xc4f9000307de900000c3f90007057f900000c2f90007056f900000c1f9000a055b90015427b9001541fe90007055f1001541bf100000c0f900000bff90000095f900000bef1,0xa05839000905979000885979000309fe9280800ca92003027a9280301fa90c09c1fa91c03027390007059791c0301f6900000c6f90c06827390006859790c0681f6900000c5f9,0xc9f9240701379000706d791c06013b9001b418b9001f013b9000706a790007068f100000c879001882739000705e790016827b9000a059b9000a059390009c59b900000c7f9,0x707de1000707d69000687d69003407de9001f41be10006095d900000cff90025417d900000cef900000cdf9001e01fe9001e0cde900000ccf900000cb7900000caf9240701479,0x3442739002801a39002541a79000688c390007027391c068273100000d1b928070193100068273900070803900068803900000d0f9002047da9002007da9000a07da9001f427a9,0x70a9f12807027391c2a427b100070a8713a07027398907027391c2a427311c2a0273100070a039200702739280701f390007093f1000709579000708c39280801b39003441a39,0xa095b90025427b90009095d90025423d9003541fb9002448fb1002408fb1000a08fb10023c27b1000808fe10023c1fe10023c1f7100000d4b9000748f7100070d3d900070d2d9,0xd9e9002ac2739000a0a9b90036427a900090d8f100000d7e9000a0a2b900000d6b9000a09ba9000a099b12809020392808c1f39002881fe9]
def g9u1p4 := bank g9u1x 6 23 43 #[0xe182f200705509cc400e0aa0fb080000a0b8390050020b252007095009840140042c94f00c00827210038010b2c200702e09cc40120381728801c0b81f6100381704e2202b81c0b94400e05c0fa080ac0b81189,0x1c3658400e1b213908000070d13100500e0fa4200706d060e400003861bc8000070c2f1]
def g9u1h : Array Nat := #[0x9b,0x4f,0x8f,0x5b,0xab,0xd3,0x2f,0x97,0x1f,0xa7,0x57,0xb3,0xcb,0x6b,0x67,0xe3,0x37,0x3b,0x4d,0xc7,0x19,0x85,0x89,0x99,0x49,0x91]
namespace g9u1m4
abbrev K := chunk g9u1h g9u1p4 (fun _ => none) 1 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p4 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 11 0x2000800000004006003001000600400 = true := by decide +kernel
theorem A : ∀ i t, g9u1p4 i = some t → ¬Fits t := afterBank (joinSafe (S a0) (S a12))
end g9u1m4
abbrev g9u1l4 := g9u1m4.A
namespace g9u1m3
abbrev K := chunk g9u1h g9u1p3 g9u1p4 5 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p3 i n := chunkSafe g9u1l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x20280580080d120a0c00100102c008020280000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1000c80e2a041101cc9511058000006002068058901c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x2901c108c8680e8a810004414520840080000250094202129d03909d03800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x2002d010b407000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x218808620380000000800200100100000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x200071560300ab010002000000020030000040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x18000e00000000000040040000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x100114cbb301c598452081e20b0ecc07000f404807a010001b90050d40500e4d4030003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x400800800391082403a06350100040000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x200000800000b5282000400180000200400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x40080060014008004024aac0b809203c4928c14a3518120010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x2680e00000000000030a301a0040080100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xa880f4407a3340e0000000000800004d01c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x400180114810000015101c0080000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x40080100050022c81200400600215409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x20000080100000000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x155009000008008000000000400800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 1 0x59009 = true := by decide +kernel
theorem A : ∀ i t, g9u1p3 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (joinSafe (S a84) (S a96))))) (joinSafe (joinSafe (joinSafe (S a108) (S a120)) (joinSafe (S a132) (S a144))) (joinSafe (joinSafe (S a156) (S a168)) (joinSafe (S a180) (joinSafe (S a192) (S a204))))))
end g9u1m3
abbrev g9u1l3 := g9u1m3.A
namespace g9u1m2
abbrev K := chunk g9u1h g9u1p2 g9u1p3 8 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p2 i n := chunkSafe g9u1l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xf4390d43102d0a4250840e80c8054112000040c00040e331b53730b0b0c0000350c090700340c0b0210c028090b530b0882c6c050680042c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x3e82501100075112428811942482105506108a0740924c0418fa174168f21636028ea170001040b002a0200088160c0e2368691946117401625016050b22ac9dd828809a2488a020806502c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x332749943090cc6c996b0098956b535373530c90e2c2c6c20438b040cc6c102446dcd4c2220c791c42c83d0661002241b42a8390360e8930428a20880b40c08104d05211a0143a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x528bd00d05858ea0d058d8583016040588b90300000b00003016a0b106800082b42a4528585250800f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x660d801b21aa00703446680e6d61621c5858d840870608198d820648d82462802c173046c12331b0b0b0800ad28418000200008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10107e8010880040c0e9007800307083e4038001ea78810058d82001ea00170f1076800223a43941c2118666e9b286628304198493562c06c6c6c6c36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x8e962006d4dcc2424748ca2a020800800232006404548880024101002286a1a1201004341fa01d00b0310c084242d4c2c220b0b0b41422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x198d80030163608198d93901d4d46dcc2c2209884b41a83430420c0290c2d4c1810d290061210010430031290b1b0b4954c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x142003c00080004b40160c80000d002145298583a16a616a0858541616080000519b98209c92d4f41f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0xda81451b10949685b5ad48056003695a119561402c559001304f52d0580a48019d332655715a41551fa328de2a21910610276358930a0c0803205f45e41a2ea0b8816d0522d21650058054584ae8565555454d524000045f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x19a18094599a983086040734e486f5ad6945848098a568e2373a2e28d4b42ceb1a0ae80da2d1313a20b0096820e69c9714dcb6a332c4800a282a46907054908f013125a0db7a1636161100dc811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x12ec8d8d8d8443666ec80e19bb21636110d858d830663608198d820663616361000001d502466036ea8084cc6c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xf283c2078cc0cde5004666360800f0804ccc06c001c33530400000c1dd430b0b0910c1b0482c6c104300a0000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0xcc2c103306e0500f858d820010080170010097102320c07f401e04987e40044001f93ea7c48a803b1b930106fa9ed0888ed09a1636080f887b47a42c0bc93bb0001c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x8850aa1d0118d819828163608086442a0386636844074cc6c2d4c2020d0012338340d804266a60810680112094353530b0b0cd0c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x331b040179128807a35936498b42c30916418f6398b6358c409200516858240114813000600002e21f10158000902250f4802202c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x265984ce4509a5d1b9046c240b9863d0710e598e41c9742d4c1a956350b0706c2e4d068cc6c109546e490b09259954cc6c2400060b1b0141a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x9e50c126153a806271430482c6c2c0508a5d53048cc6d0ccc209742c12331b0410c0800200136801a0b9a412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x289030000160142800649b40c0285009858112e8d82534cca0a2180531a26d9a6819f4359742c120006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x15c8160ae536814aa6103600ae457a0800299134ab92b506f5490c0016ac42fab44d32ed52863b26742428691206d4b509124da06358402fc84282d14e8012005320500a540a44108014cca91d51a2043d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x331b0402c08a2671331b0900000384b4a280682c0810c0a05520783ab62abd08c15681e03ed82a4423530b531d422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x3ac9ba6e5b642c30b86ddb66d5b46c901002d4c75068cc6c10b340a730214c08430202d4c750b0882ec90486c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x14c2c6c05091cee13306add1bb341cb554c12b450c120b1b0414ee90b068cc6c100bb954c1a331b040000bb6412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0xc25429ad015ba2029935202900c2412c154a9a55fa000d06857c80680bd408e0b78b0126202d0b0212d001f7edf24c4bd6f1a367508a6210000b923483bb412d28a118148811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x10c0ac571133c34cc2e430202c2c10331b040cc6c10c45ac12331b0430d6b5333088cc6c10002002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x60ac640318c8988c04230b023150290c080b020cc6c100b020cc6e9d9e42400102c081b128a01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x150bb32e83792864863608000936cba668612016051b900705eb9081900b530500086b0b1b0bc742c0c2407ba200d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 9 0xcb40b0502c08cb403000ca415e94c222b10b1b0bcc42e0ae465201e43cb4cc6c2210c4baad55299483a = true := by decide +kernel
theorem A : ∀ i t, g9u1p2 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324))))))
end g9u1m2
abbrev g9u1l2 := g9u1m2.A
namespace g9u1m1
abbrev K := chunk g9u1h g9u1p1 g9u1p2 9 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p1 i n := chunkSafe g9u1l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x7f47e41f53e27b4467a4f29e11dd0ec9d53a239a724e29c137a6e4da818991a581191918189d0336256464676764746a89507acc9ad2b3520d29a133a0cc995322634ec4cec8c4c0c8cec0c4cb6918910727626624149595a406156c6042fa065e40c4c0cba81898197103233b03137b7b3b132da465606560680169232ca06584ec4c0c0cececec4c4c0c4c8c4d8cac0c0cb915d15902caa9595114d0a4945130303132824f42b2b13a0a4acad8cacad8d8cad02139135009892d25206494908981898191d7b2b2b7b2b632b4b032325656567988a888821a1092b20a064047e826067606c656f6f656f63e40c8c0d8d8ce90f50f10076958e92b1ca963840c4cac6e8181a58d9031aaf6c65656f656f696563440c8e6c66819595a923258c6286085e8b916a2c4568a914a1423b230313234b13a2640c4c4a89123234b002469696469a08d2b112462148c40b587d0313230f20626c61d40c4c0c4c0c8c8d8c8d2c8cac8d050e21b43480ca1842e8590550289184d2b0920228413b233b0307a0e41a83105a0a4ec12821034b23639b2b9b4b4b5c00e81902a044068180900a26060606c6560606964647360066c8c8cd8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x58181898581972970add2d9018181819b923033b13035aab440c0ccccd3a9d898181248d0dad9668b240d6281819d918989818989ac10357a069606ae40cac0cac0ced1b5b56a15881aad03033b233b2b23035b133b13034b034b0355206a940cea0b0354206a744ccccc4cec0cec0c4cec8c0ced8cac0c0cb65353206a554c8d48851a08c8cdc81918981819d81a892b23033b4b2822023c1acad42850213e91a79034ea5646765626465676464f43f49c48c4c0cec4d2c8c8c0d106b5b4da13481a6503033b2b233b23233b13033b032308a76069840cac0cea73234ba06964ed2a83b233b4b132303234b234b131303033b23134b082c69440c0d0a0b49a069242d22a4123d0181898181899d9191a58981898191a5818989a013d06d1ca3503462068b40d1481819dad9d898189818981a581a25034b0344206067682a1d5b43210a81a1103035b2b23133b5b5b035b130303034b032303131339d06ada090340a0626804ed6c0d6c4c0c0c0d2c0c8c0c0cecbc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x18185818189cb59433e4facf532a9e29da1606573a672ce10396b2944e3ac691d0b61522a1403c26a418a0d258e6ead81ccd8b0346525c81898189818981cd9034b032b2b2b2b32a6acd196b3362d0dceb5d13430139933140c4e60cbd033ba25ccb518212c8e5898d2b2b95a48530952072944c0d0e50a18989c9d03033b93226060696772544c8e48819da5b1c8d132b912060695c617baa60646267d40e4289c217f22f48e4095c7d8f31d4461843005feb996fa01d934a2b432a611c636c698ca4618830f5ecb957223594258c2b9566876462606754e88d098114d10d45d8b232b1544c062a430c397b31448e2681b4512622c218830f5fac397ea0270d618819dc2d85206c646760709610c1d8330545a95c1181a069840980b005febd97eafe5fab8d6aab8409bf17da0606fa5f29d9cd0f84c6819dbdd7b2c6f54ac02a70de576bd10b79a060309859581b1bc917af148cf0496cc58ebbd772ed5d8bad7523a5742e75ccb9572238d6f2cc592b215ba56a51aa0536a554824323926742924c45282e8590158e5c4b853811be86f256b6ba59ab791303130338a0a292d1303632b0aa0452c8d2c0da8ae9479bab716dada5b2b616bad65aab312b5b632d458cad908f409b4d6920606d15a0819c10c656060628433d16ace4ad9ab3160996b2964ac8574b1963ac644d8ab11030361ac240cde860a4840c0d2d80afd035f2bd5788055daba540 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 6 0x8606360616060626a646469616074c696d1943a2a361666ef5c4816363616a6d6d6e6163687506a754668ad01331b1b0b836b6b73331ba5349672cdd9ab2a63ec71893025dcb856eacb4fe9ad30a5a4ae93922a3d46488d0e20758fa32874556e0c0ddabad1b682d0c0d6d6c0c8cad6c8d22a395b5b1303130313034b034b03a42074740d469c2b73440e3cc6d88b015d8ba9702dc5b4b29a334268a9f92b5b232b24d4888f1035b035b632b0da0658d6d8d6e88add0d5b6406d6e0d0c4d0c2c6e8489818981a581a581d05032b032b82ccc0d0c0d0dd2b650303a022606062676460676473f40c0cc4 = true := by decide +kernel
theorem A : ∀ i t, g9u1p1 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36)))
end g9u1m1
abbrev g9u1l1 := g9u1m1.A
namespace g9u1m0
abbrev K := chunk g9u1h g9u1p0 g9u1p1 6 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p0 i n := chunkSafe g9u1l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x296867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49484746454443424140550 = true := by decide +kernel
theorem A : ∀ i t, g9u1p0 i = some t → ¬Fits t := afterBank (S a0)
end g9u1m0
abbrev g9u1l0 := g9u1m0.A
theorem bound9 : ¬Fits (rootState 9 10) := g9u1l0 0 _ (by decide +kernel)
end FreeCatalogue
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix MorningSuffix Scheduled CircuitNormalization PEqualNP.MetaComplexity
theorem rootBudget {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 7 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have test : Matrix.binateClique (rootState 6 u).words (SixInputCompact.wordsFor roots 19) (rootState 6 u).bin = true :=
      (by decide +kernel : Matrix.binateClique roots (SixInputCompact.wordsFor roots 19) 6 = true)
    exact Matrix.binateClique_sound test ⟨b,u,by change b ≤ 6; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [11,27,31]) run (by decide)
    have two : successiveDrops target 1 [11,27,31] = 2 := by decide
    rw [two] at bound
    by_contra! low
    have h : u = 0 ∨ u = 1 := by omega
    rcases h with hu | hu <;> simp_all
theorem coreLower (s : Nat) (has : HasCircuitSize 5 (fun x : Fin 5 → Bool => (185275230 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,ev⟩ := has
  have sampleTarget : ∀ r : Fin 32, target.testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 32) : C.eval (sample i) = target.testBit i.val :=
    (ev _).trans (sampleTarget i)
  obtain ⟨b0,u0,total,base⟩ := initial fan rep
  obtain ⟨b,u,tally,run⟩ := schedule base
  obtain ⟨hb,hu⟩ := rootBudget (forget run)
  by_contra! low
  have signed : b=10 := by
    by_contra ne
    have le : b≤9 := by omega
    obtain ⟨k,kl,free⟩ := FreePhase.root (forget run)
    have rawOK : ∀ w∈roots, FreePhase.Good w := by unfold FreePhase.Good Valid; decide
    exact FreeCatalogue.bound9 ⟨rfl,fun w mem => rawOK _ (List.mem_toFinset.mp mem),k,by change k≤9; omega,free⟩
  subst b
  exact bound10 ⟨10,u,by rfl,by change u ≤ 2; omega,run⟩
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Elim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]


def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)




theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg


theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2


def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

abbrev table (n mask : Nat) : (Fin n → Bool) → Bool := fun x => mask.testBit (tableIndex x)

end PEqualNP.Outside.V_meta_127808__k14.Elim

namespace PEqualNP.Outside.V_meta_127808__k14.Relabel
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def idx {n : Nat} (p : Fin n → Fin n) (i : Nat) : Nat :=
  if h : i < n then (p ⟨i,h⟩).val else i

def gate {n} (p : Fin n → Fin n) (g : Gate) : Gate := ⟨g.op, g.inputs.map (idx p)⟩

theorem getD_eq {n} (p : Fin n → Fin n) (x : Fin n → Bool) (w : List Bool) (i : Nat) :
    (List.ofFn (fun j => x (p j)) ++ w).getD i false =
    (List.ofFn x ++ w).getD (idx p i) false := by
  by_cases h : i < n
  · simp only [idx, dite_eq_left h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left (by simp)]
    simp [h]
  · simp only [idx, dite_eq_right h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h),
        List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

theorem simulate {n} (p : Fin n → Fin n) (x : Fin n → Bool) :
    ∀ (gs : List Gate) (w : List Bool), ∃ t : List Bool,
      run gs (List.ofFn (fun j => x (p j)) ++ w) = List.ofFn (fun j => x (p j)) ++ t ∧
      run (gs.map (gate p)) (List.ofFn x ++ w) = List.ofFn x ++ t := by
  intro gs; induction gs with
  | nil => intro w; exact ⟨w,rfl,rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ w).getD (idx p i) false)
    have eqv : g.op.eval (g.inputs.map fun i => (List.ofFn (fun j => x (p j)) ++ w).getD i false) = v := by
      dsimp [v]; congr 1; apply List.map_congr_left; intro i _; exact getD_eq p x w i
    obtain ⟨t,ha,hb⟩ := ih (w ++ [v])
    refine ⟨t, ?_, ?_⟩
    · change run gs ((List.ofFn (fun j => x (p j)) ++ w) ++ [_]) = _
      simpa only [eqv, List.append_assoc] using ha
    · change run (gs.map (gate p)) ((List.ofFn x ++ w) ++ [_]) = _
      simpa [gate, v, List.map_map, Function.comp_def, List.append_assoc] using hb

theorem relabel {n t} (p : Fin n → Fin n) {f : (Fin n → Bool) → Bool} (h : HasCircuitSize n f t) :
    HasCircuitSize n (fun x => f (fun j => x (p j))) t := by
  obtain ⟨C, hf, hs, he⟩ := h
  refine ⟨⟨C.gates.map (gate p), idx p C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    simpa [gate] using hf g0 hg0
  · simpa [Circuit.size] using hs
  · intro x
    obtain ⟨w,ha,hb⟩ := simulate p x C.gates []
    rw [List.append_nil] at ha hb
    change _ = f (fun j => x (p j))
    rw [← he (fun j => x (p j))]
    change (run (C.gates.map (gate p)) (List.ofFn x)).getD (idx p C.output) false =
      (run C.gates (List.ofFn (fun j => x (p j)))).getD C.output false
    rw [ha,hb]; exact (getD_eq p x w C.output).symm
end PEqualNP.Outside.V_meta_127808__k14.Relabel

namespace PEqualNP.Outside.V_meta_127808__k14.Combine
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Outside.V_meta_127808__k14.Elim
def perm : Fin 6 → Fin 6 := ![0,1,5,2,4,3]
theorem project {s : Nat} (hs : HasCircuitSize 6 (table 6 122460525706499566) s) :
    ∃ u, u + 1 ≤ s ∧ HasCircuitSize 5 (table 5 185275230) u := by
  have hre := PEqualNP.Outside.V_meta_127808__k14.Relabel.relabel perm hs
  have ident : (fun x : Fin 6 → Bool => table 6 122460525706499566 (fun j => x (perm j))) = table 6 795751053933810526 := by
    funext x
    exact (by decide +kernel : ∀ x : Fin 6 → Bool, table 6 122460525706499566 (fun j => x (perm j)) = table 6 795751053933810526 x) x
  rw [ident] at hre
  have dep : ∃ x : Fin 6 → Bool, table 6 795751053933810526 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ table 6 795751053933810526 x :=
    ⟨fun i => (16 : Nat).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) ≠ table 6 795751053933810526 (Fin.snoc y' true) :=
    ⟨fun i => (1 : Nat).testBit i.val, fun i => (0 : Nat).testBit i.val, by decide +kernel⟩
  have eq : (fun y : Fin 5 → Bool => table 6 795751053933810526 (Fin.snoc y true)) = table 5 185275230 := by
    funext y
    exact (by decide +kernel : ∀ y : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) = table 5 185275230 y) y
  simpa only [eq] using gate_elim_one 5 (table 6 795751053933810526) true s dep nc hre
end PEqualNP.Outside.V_meta_127808__k14.Combine

namespace PEqualNP.Outside.V_meta_127808__k14.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuit : Circuit := {
  gates := [⟨.and, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 18]⟩]
  output := 19 }
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : Nat).testBit (tableIndex x)) 14 := by
  refine ⟨circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127808__k14.Witness

theorem PEqualNP.Outside.V_meta_127808__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_127808__k14.Witness.upper, ?_⟩
  intro s hs
  obtain ⟨u, hu, core⟩ := PEqualNP.Outside.V_meta_127808__k14.Combine.project hs
  have h := PEqualNP.Outside.V_meta_127808__k14.Front.coreLower u core
  omega
