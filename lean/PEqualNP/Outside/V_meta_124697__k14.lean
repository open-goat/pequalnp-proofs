import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124697__k14_aux

private def appendWord (high low : Nat) : Nat := high * 2^64 + low
private def maskWord0 : Nat := (appendWord 201523392 3462145515300326403)
private def maskWord2 : Nat := (appendWord 806093568 13848582061201305612)
private def maskWord4 : Nat := (appendWord 3224374275 54096023676567600)
private def maskWord6 : Nat := (appendWord 64487485500 1081920473531352000)
private def maskWord7 : Nat := ((appendWord 67043328 1023) * 2^10)
private def maskWord8 : Nat := (appendWord 1343489281 4634226028292624404)
private def maskWord12 : Nat := (appendWord 17868407440 11828997177276115210)
private def maskWord13 : Nat := (appendWord 36542908450 613088268334432800)
private def maskWord43 : Nat := (appendWord (appendWord 2263592 7028474847032811914) 2927487128344856608)
private def maskWord46 : Nat := (appendWord (appendWord 2263592 11711092555229209222) 2927768672041044000)
private def maskWord49 : Nat := (appendWord (appendWord 2263592 11712200592434176650) 2927768672041044000)
private def maskWord52 : Nat := (appendWord (appendWord 2263592 11712218459498128010) 2927768672041044000)
private def maskWord69 : Nat := (appendWord 50356236 108139193397417987)
private def maskWord70 : Nat := (appendWord 469991536 1009299138375901212)
private def maskWord72 : Nat := (appendWord 1611399552 3460454188717375584)
private def maskWord74 : Nat := (appendWord 688201892 1477902309764712489)
private def maskWord75 : Nat := ((appendWord 16785412 36046397799139329) * 2^8)
private def maskWord77 : Nat := (17583596111871 * 2^44)
private def maskWord78 : Nat := (appendWord 8627701769 81104395048063490)
private def maskWord80 : Nat := (appendWord 18531094850 2901735022830715984)
private def maskWord83 : Nat := (appendWord 2215674384 4758124509486391428)
private def maskWord137 : Nat := (appendWord (appendWord 393264 108099586807234584) 54049793403617292)
private def maskWord140 : Nat := (appendWord ((appendWord 49158 13512448350904323) * 2^8) 1729593388915753344)
private def maskWord143 : Nat := (appendWord (appendWord 17303616 4756381819518321696) 2378190909759160848)
private def maskWord146 : Nat := (appendWord (appendWord 5374608 1477361019698872648) 738680509849436324)
private def maskWord149 : Nat := (appendWord (appendWord 67444777 92335063731179540) 9269539568720365578)
private def maskWord151 : Nat := (appendWord (appendWord 144721154 2887159797643223681) 1443579898821611840)
private def maskWord157 : Nat := (appendWord (appendWord 552 11784293924826816906) 1774847167434197024)
private def maskWord162 : Nat := (appendWord (appendWord 3670464 1008929476867522784) 504464738433761392)
private def maskWord173 : Nat := (appendWord (appendWord 552 16325048524068135558) 1775128572617689120)
private def maskWord176 : Nat := (appendWord (appendWord 568 16397088530216034954) 2927768672040781856)
private def maskWord182 : Nat := (appendWord (appendWord 552 11784276332640772490) 1774565692457224224)
private def maskWord185 : Nat := (appendWord (appendWord 552 16395962351068144266) 2909749874411046944)
private def maskWord192 : Nat := (appendWord (appendWord 568 11713362230763872646) 1775128573691430944)
private def maskWord193 : Nat := (appendWord (appendWord 568 16397106122402079370) 2928050147017754656)
private def maskWord194 : Nat := (appendWord (appendWord 98316 27024896701808646) 13512448350904323)
private def maskWord196 : Nat := (appendWord (appendWord 536 11712236326492873094) 621925593034131488)
private def maskWord197 : Nat := (appendWord (appendWord 536 11783167745678926218) 1756828369804462112)
private def maskWord206 : Nat := (appendWord (appendWord 552 16252990930030207622) 1775128572617689120)
private def maskWord211 : Nat := (appendWord (appendWord 552 16325030931882091142) 1774847097640716320)
private def maskWord212 : Nat := (appendWord (appendWord 552 16395979943254188682) 2910031349388019744)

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
def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))
def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n
def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)
def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x
def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x
def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b
def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b
def qUnsignedCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: rest =>
    let c := qUnsignedCovers rest
    (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
  let u := w.s1 ^^^ (w.s1 &&& dup)
  let p := u &&& w.s0
  (p,u ^^^ p)
def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def qForceFold (dup : ℕ) : List W → ℕ × ℕ
  | [] => (0,0)
  | w::ws =>
    let x := qSignedMasks dup w
    let tail := qForceFold dup ws
    if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail
def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws
def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
  w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
  let a := qForceMasks ws
  (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
  (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)
def kwGuard (cell target k : ℕ) (ws : List W) : Bool :=
  let n := (kwPos cell target (List.range 25)).length
  let d := (kwNeg cell target (List.range 25)).length
  let rows := kwRowStarts d n
  if Nat.beq k (lenW ws + 1) then kwForce n d rows ws
  else true
lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuard cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  change !(kwGuard cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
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
theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp
theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp
theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]
theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)
theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh
theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r
theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm
theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩
theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
  word : ℕ
  color : ℕ → Option Bool
  mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
  covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
    ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
  ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j
theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
  refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
  · intro i j hh; simp [QDir] at hh
  · intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
  obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
    QDir d a i j ∨ QDir d b i j := by
  cases d
  · exact bopM_anti M i j a b z hz h
  · exact bopM_mon M i j a b z hz h
theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
    (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
    Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let color := fun w => if w = a ∨ w = b then old.color z else old.color w
  have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
      (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases qDir_bop hz hd with ha | hb
      · exact ⟨a,by simp,by simp [color,hc],ha⟩
      · exact ⟨b,by simp,by simp [color,hc],hb⟩
    · have hna : w ≠ a := fun e => na (e ▸ hw)
      have hnb : w ≠ b := fun e => nb (e ▸ hw)
      exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
  refine ⟨⟨old.word,color,?_,?_⟩⟩
  · intro i j hq
    obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
    exact move hw hc hd
  · intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
    · exact Or.inl hq
    · obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩
theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
    (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
    Nonempty (Q2Fact ps (insert a r)) := by
  let c := fun v => if v = a then none else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
  · by_cases eq : v = a
    · exact Or.inl (eq ▸ qDir_ne hd)
    · exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
    (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases qDir_bop hz hd with ha | hb'
    · exact Or.inl (qDir_ne ha)
    · exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
  · by_cases ea : v = a
    · exact Or.inl (ea ▸ qDir_ne hd)
    · refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
      by_cases eb : v = b
      · subst v; simp [c,Ne.symm hab,hb hv]
      · simp [c,ea,eb]
theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
    QUnate ps s (fun _ => true) := by
  intro i j him
  exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc
theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
  have card := liveTrace_card h
  by_cases eq : s.card = zs.length+1
  · exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
  · obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
    refine ⟨fun w => decide (w ∈ R),?_⟩
    intro i j hm
    obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
    rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
    · exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
    · have nr := Finset.disjoint_right.mp hd hw
      exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩
theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
    Nonempty (Q2Fact ps s) := by
  induction zs generalizing s with
  | nil =>
    obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
  | cons z zs ih =>
    by_cases small : (z::zs).length ≤ s.card
    · obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
    have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
    rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
    have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
    have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
      rw [hset] at exactCard ⊢
      by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
      · have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
        exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        exact q2_shared hab hz (fun h => (hb h).elim) hsg
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
        rw [Finset.insert_comm a b]
        exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
      · have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨ft⟩ := ih ht (by omega)
        exact q2_pure ha hb hz ft
    · have hset : s = insert a r := by rw [hs]; ext; simp
      rw [hset] at exactCard ⊢
      have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
      obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
      exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg
def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
  ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
    (diff : q.word.testBit i ≠ q.word.testBit j) :
    q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
  cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
    have eq := hu v hv (by simp [v0,v1])
    subst w; exact ⟨vc,v0.symm,v1.symm⟩
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
    have eq := hu v hv (by simp [v1,v0])
    subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
    (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
    (∃ d, q.color w = some d ∧ QDir d w i j) := by
  rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
  · exact Or.inl (qUniqueQDir q hu hd)
  · have eq := hu v hv (qDir_ne vd)
    subst w; exact Or.inr ⟨d,vc,vd⟩
theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
    (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
    q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
  rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
  · exact hh.2
  · rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
    · simp [hd] at hh
    · have he : d = d' := Option.some.inj (hd.symm.trans hd')
      exact (opp (hi.trans (he.trans hi'.symm))).elim
theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
    (qUnsignedCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hm
  | cons a t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | ht
    · subst w; exact Or.inl hw
    · exact Or.inr (ih ht)
theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
    (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at ha
  | cons w t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
    · exact False.elim (hne (e1.trans e2.symm))
    · subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
    · subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
    · exact Or.inr (ih t1 t2)
theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
    w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
  cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
    simp_all [qSide,qSignedMasks,Nat.testBit_xor]
theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
    qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl
theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
    (qSide d (qForceFold dup ws)).testBit r = true →
    ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
  induction ws with
  | nil => cases d <;> simp [qForceFold,qSide]
  | cons w t ih =>
    intro h
    simp only [qForceFold] at h
    split at h
    · obtain ⟨u,ht,hb,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
    · rename_i hn
      rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with hw | ht
      · refine ⟨w,List.mem_cons_self,hw,?_⟩
        cases d <;> simp_all [qSide,Bool.or_eq_true]
      · obtain ⟨u,hu,hb,hm⟩ := ih ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
    (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
  obtain ⟨hw,hd,h0⟩ := qSigned_true h
  refine ⟨hm,hw,h0,?_⟩
  intro u hu hb
  by_contra hn
  have hh := qCover_double hu hm hn hb hw
  simp_all
theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
    (h : (qSide d (qForceMasks ws)).testBit r = true) :
    ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
  obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
  exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩
theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
    (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
    (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
    kwForce n d (kwRowStarts d n) ws = true := by
  simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
  constructor
  · by_contra h
    obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
    have := (hp i hi j hj h1).1
    have := (hn i hi j' hj' h2).1
    simp_all
  · by_contra h
    obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
    have := (hp i hi j hj h1).2
    have := (hn i' hi' j hj h2).2
    simp_all
theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
    (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
    ∃ hr : r < ps.length,
      QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
  obtain ⟨hm,h1,h0,hu⟩ := hp
  rw [WWF_testBit_s1 (hf w hm)] at h1
  by_cases hr : r < ps.length
  · rw [dite_eq_left hr] at h1
    rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
    refine ⟨hr,?_,?_⟩
    · intro v hv hne
      obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hot : u.s1.testBit r = true := by
        rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
        simpa using hne
      exact congrArg W.tt (hu u hmu hot)
    · unfold QDir
      cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
  · simp [hr] at h1
theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
    q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
  obtain ⟨v,pv,r,pr⟩ := qForce_private h
  obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
  obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
  rw [kwPairs_get hi hj] at u1 d1
  have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
  have hm' := List.getElem_mem hr
  have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
    rw [d1.1, d2.1]; cases d <;> decide
  obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
  exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩
theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  let ps := kwPos M t cells; let ns := kwNeg M t cells
  let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
  let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
  apply kwForce_sound rows cols
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 25))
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
        change (kwGuard M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          unfold kwGuard
          dsimp only
          split_ifs with hq
          · rw [lenW_eq, Nat.beq_eq] at hq
            obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
            exact qForce_mkPairs (hpLayout ▸ q) (hpLayout ▸ hwf)
          · rfl
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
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
def TARGET_FULL : ℕ := 2536115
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
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (2536115 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
theorem srfMono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem srfMono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  srfMono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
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
  srfMono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem subFromRoot {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rsplit (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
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
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subFromRoot (prove_rootFree (req := []) hchk hL ?_)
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
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots
theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootOfSub {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)
def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeS h.1 hL h.2
theorem shrink {M K : ℕ} {A A' : List ℕ} (h : avMA M A ⊆ avMA M A')
    (p : SubRefuteFrom M A' K) : SubRefuteFrom M A K := fun q => p (build_subset q h)
end CircP
def gridAxis (code : Nat) (rows : Bool) : List (Nat × Nat) := (List.range 5).flatMap fun i =>
  let j := code / (8 ^ i) % 8
  if i == j then [] else (List.range 5).map fun h =>
    if rows then (5*i+h,5*j+h) else (5*h+i,5*h+j)
def gridSwap (x y : Nat) (tr : Bool) : List (Nat × Nat) :=
  let s := if tr then (List.range 5).flatMap (fun i => (List.range i).map (fun j => (5*i+j,5*j+i))) else []
  (s ++ gridAxis x true ++ gridAxis y false).reverse
theorem transportFullMask (xs : List (ℕ × ℕ)) {M M' k : ℕ}
    (hm : permGateWord xs M = M')
    (ht : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (ha : (avMA M INP_ALL).image (permGateWord xs) = avMA M' INP_ALL)
    (h : SubRefute M' k) : SubRefute M k :=
  subRefute_of_all (transportA xs hm ht ha (subRefuteFrom_all h))
theorem moveMask (r c : Nat) (t : Bool) {M M' k : Nat} (h : SubRefute M' k)
    (ok : permGateWord (gridSwap r c t) M = M' ∧ permGateWord (gridSwap r c t) (TARGET_FULL &&& M) = TARGET_FULL &&& M' ∧
      (avMA M INP_ALL).image (permGateWord (gridSwap r c t)) = avMA M' INP_ALL) : SubRefute M k :=
  transportFullMask _ ok.1 ok.2.1 ok.2.2 h
def passMask (m k t mask g b : Nat) (ls : List (Nat × Nat)) : Bool :=
  checkNodeS m t (m ^^^ t) mask g b k ls &&
    (((mkInpwA m t ls INP_ALL).sublists.filter (okRoot mask g b k)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun s => !noptF m t (m ^^^ t) mask g k s.ls s.pz s.ws)
theorem proveMask {m k : Nat} (t mask g b : Nat) (ls : List (Nat × Nat))
    (hs : ∀ p ∈ ls, SubRefute p.1 (p.2 - 1)) (h : passMask m k t mask g b ls = true) : SubRefute m k :=
  by
    simp only [passMask, Bool.and_eq_true] at h
    exact prove_submatS h.1 hs h.2
abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem uu {m a k ls} (h : SubRefute m k) (t : D a ls) : D a ((m,k+1)::ls) := cc (subRefuteFrom_of_full a h) t
theorem ss {m a a' k ls} (h : X m a' k) (hx : avMA m (inpA a) ⊆ avMA m (inpA a')) (t : D a ls) :
    D a ((m,k+1)::ls) := cc (shrink hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCase m k ls (inpA a) [] = true) : X m a k :=
  subFromRoot (solveCase h v)
theorem zz {m a k q ls} (h : D a ls) (v : evalCase m k ls (inpA a) q = true) : E m a k q := solveCase h v
theorem moveCond {m m' a a' k k' : ℕ} (r c : ℕ) (tr : Bool) (h : X m' a' k')
    (ok : let xs := gridSwap r c tr
      permGateWord xs m = m' ∧ permGateWord xs (TARGET_FULL &&& m) = TARGET_FULL &&& m' ∧
      (avMA m (inpA a)).image (permGateWord xs) ⊆ avMA m' (inpA a') ∧ k ≤ k') : X m a k := by
  obtain ⟨hm, ht, ha, hk⟩ := ok
  intro hb
  have t := permGateWord_build (gridSwap r c tr) m (TARGET_FULL &&& m) k (avMA m (inpA a)) hb
  rw [hm, ht] at t
  exact h (build_mono (build_subset t ha) hk)
abbrev packW (t lo hi a b : Nat) : W := ⟨t,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩
def rootsFor (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : List St :=
  let target := TARGET_FULL &&& M
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  (inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
    (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))
theorem shTransfer {α : Type} {p : α → Prop} {a b : α} (e : a = b) (h : p b) : p a := e.symm ▸ h
def fm (m : ℕ) := 2 ^ (mkPairs m (TARGET_FULL &&& m) (List.range NM)).length - 1
def ft (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (s : St) :=
  !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k s.ls s.pz s.ws
abbrev fl (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.all (ft m ln k) = true
def fk (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.flatMap (kidsL m (fm m) (packedGuard ln.length) k)
theorem fstep {m ln k L} (ng : L.all (fun s => !isGoalW (TARGET_FULL &&& m) s.ws) = true)
    (h : fl m ln (k+2) (fk m ln (k+2) L)) : fl m ln (k+3) L :=
  expand_refute m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k L ng h
theorem fdone {m k a : ℕ} {qs : List ℕ} {ln : List (ℕ × ℕ)}
    (c : checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) (packedBInit k ln) k ln = true)
    (h : fl m ln k (rootsFor m k ln (inpA a) qs)) : evalCase m k ln (inpA a) qs = true :=
  by unfold evalCase; simp only [Bool.and_eq_true]; exact ⟨c,h⟩
theorem flink {m ln k} (L : List St) (s n : ℕ)
    (hi : fl m ln k ((L.drop s).take n)) (ht : fl m ln k (L.drop (s+n))) : fl m ln k (L.drop s) :=
  all_next L (ft m ln k) s n hi ht
abbrev qz142 : List (ℕ × ℕ) := [(1016831,9),(16220655,9),(24871671,9),(29197152,8),(29197179,9),(492015,7),(754423,7),(885627,7),(951229,7),(984030,8),(7340263,6),(7569415,6),(7569639,7),(11894795,6),(11895136,6)]
abbrev vz142 := fl 33522687 qz142
abbrev uz142 := fk 33522687 qz142
abbrev sw0 := packW 31 1073741823 maskWord0 ((appendWord 4 1) * 2^18) 0
abbrev sw1 := packW 992 1152921503533105152 maskWord2 0x40040000000000000000 0
abbrev sw2 := packW 1015808 (1073741823 * 2^60) maskWord4 1152921504606846976 0
abbrev sw3 := packW 32505856 (1023 * 2^90) maskWord6 18300341325922305 0
abbrev sw4 := packW 2162754 maskWord7 maskWord8 281474976710656 0
abbrev sw5 := packW 4325508 0xffc00003ff0000000000 (appendWord 8665505864 1298304568237622401) ((appendWord 4 1152921504623624257) * 2^18) 0
abbrev sw6 := packW 8651016 (1023 * 2^80) maskWord12 0x1041000001000001000 0
abbrev sw7 := packW 17302032 1151795605772697600 maskWord13 (appendWord 1065220 1152921505680588864) 0
abbrev sx0 : St := ⟨0,(appendWord 35152262 1756832768907675680),[sw0,sw1,sw2,sw3,sw4,sw5,sw6,sw7]⟩
abbrev ez142 : List St := [sx0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz142 : rootsFor 33522687 10 qz142 (inpA 991) [32505856,1015808,992,31] = ez142 := by decide +kernel
abbrev fb0 := ez142
abbrev svfb0 : List St := [sx0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb0 : fb0 = svfb0 := by decide +kernel
abbrev fc0 := uz142 9 svfb0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa2 : vz142 9 ((fc0.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa3 : vz142 9 (fc0.drop 15) := by decide +kernel
lemma fa4 : vz142 9 fc0 := (flink fc0 0 15 fa2 fa3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa1 : vz142 10 fb0 := shTransfer (p := vz142 10) shfb0 (@fstep 33522687 qz142 7 svfb0 (by decide +kernel) fa4)
abbrev qz147 : List (ℕ × ℕ) := [(984030,8),(1016831,9),(16220655,9),(23790294,8),(24871671,9),(32441310,9),(459214,6),(492015,7),(721622,6),(754423,7),(852826,6),(885627,7),(918428,6),(951229,7),(7340263,6),(7569415,6),(7569639,7),(11894795,6),(11895136,6),(11895147,7),(15139264,6),(15139278,7),(15729135,7),(20546144,6),(20546163,7)]
abbrev vz147 := fl 33522687 qz147
abbrev uz147 := fk 33522687 qz147
abbrev sw8 := packW 31 1073741823 maskWord0 (1073745921 * 2^108) 0
abbrev sw9 := packW 992 1152921503533105152 maskWord2 (4097 * 2^90) 0
abbrev sw10 := packW 1015808 (1073741823 * 2^60) maskWord4 (281474976710657 * 2^84) 0
abbrev sw11 := packW 32505856 (1023 * 2^90) maskWord6 0x41041041041000000041 0
abbrev sw12 := packW 1081377 0x3ff00000ffc00003ff (appendWord 4299165700 72128031568756800) (appendWord 4683743612465316096 1153203049377038337) 0
abbrev sw13 := packW 2162754 maskWord7 maskWord8 0x41000000000000000000 0
abbrev sw14 := packW 4325508 0xffc00003ff0000000000 (appendWord 8665505864 1298304568237622401) ((appendWord 1064960 18300271532703809) * 2^60) 0
abbrev sw15 := packW 8651016 (1023 * 2^80) maskWord12 ((appendWord 4683743612465332484 69793218625) * 2^18) 0
abbrev sw16 := packW 17302032 1151795605772697600 maskWord13 ((appendWord 73201365371863296 1090519041) * 2^12) 0
abbrev sx1 : St := ⟨0,(appendWord (appendWord 2197016 7027331075698876806) 1756832767833933856),[sw8,sw9,sw10,sw11,sw12,sw13,sw14,sw15,sw16]⟩
abbrev ez147 : List St := [sx1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz147 : rootsFor 33522687 10 qz147 (inpA 1023) [17318416,8659208,4329604,2164802,1082401,32505856,1015808,992,31] = ez147 := by decide +kernel
abbrev fb1 := ez147
abbrev svfb1 : List St := [sx1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb1 : fb1 = svfb1 := by decide +kernel
abbrev fc1 := uz147 9 svfb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa6 : vz147 9 ((fc1.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa7 : vz147 9 ((fc1.drop 12).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa8 : vz147 9 ((fc1.drop 23).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa9 : vz147 9 ((fc1.drop 35).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa10 : vz147 9 ((fc1.drop 38).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa11 : vz147 9 (fc1.drop 50) := by decide +kernel
lemma fa12 : vz147 9 fc1 := (flink fc1 0 12 fa6 (flink fc1 12 11 fa7 (flink fc1 23 12 fa8 (flink fc1 35 3 fa9 (flink fc1 38 12 fa10 fa11)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa5 : vz147 10 fb1 := shTransfer (p := vz147 10) shfb1 (@fstep 33522687 qz147 7 svfb1 (by decide +kernel) fa12)
abbrev qz229 : List (ℕ × ℕ) := [(22729749,8),(980925,9),(13645229,7),(14071213,8),(22730421,8),(29389724,7),(30278556,7),(30307228,8),(30439357,8),(31359933,8),(31388701,8),(31389600,8),(709653,7),(710325,8),(13741,6)]
abbrev vz229 := fl 31389629 qz229
abbrev uz229 := fk 31389629 qz229
abbrev sw17 := packW 29 1048575 maskWord0 73786976294838206464 0
abbrev sw18 := packW 928 1125899905794048 (appendWord 268697856 4616194020400435204) 0x1001000000000000001 0
abbrev sw19 := packW 29696 0x3ffffc000000000000 (appendWord 1612187137 9250420048693059608) 18014467228958720 0
abbrev sw20 := packW 950272 (1073741823 * 2^70) (appendWord 2149582850 36064015784378400) ((appendWord 256 68719738881) * 2^12) 0
abbrev sw21 := packW 1082401 0xffc0000000003ff003ff (appendWord 4836561412 9304516072369627208) 4467839729664 0
abbrev sw22 := packW 8659208 (1098437886975 * 2^60) (appendWord 17599709584 7212803156875680006) 0x41000000000001000001 0
abbrev sw23 := packW 17318416 1124800396262400 (appendWord 37617699875 631120276226622000) ((appendWord 256 65) * 2^12) 0
abbrev sx2 : St := ⟨0,(appendWord 36200838 1756832768924719200),[sw17,sw18,sw19,sw20,sw21,sw22,sw23]⟩
abbrev ez229 : List St := [sx2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz229 : rootsFor 31389629 10 qz229 (inpA 879) [1015808,31744,992,31] = ez229 := by decide +kernel
abbrev fb2 := ez229
abbrev svfb2 : List St := [sx2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb2 : fb2 = svfb2 := by decide +kernel
abbrev fc2 := uz229 9 svfb2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa14 : vz229 9 ((fc2.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa15 : vz229 9 ((fc2.drop 11).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa16 : vz229 9 (fc2.drop 25) := by decide +kernel
lemma fa17 : vz229 9 fc2 := (flink fc2 0 11 fa14 (flink fc2 11 14 fa15 fa16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa13 : vz229 10 fb2 := shTransfer (p := vz229 10) shfb2 (@fstep 31389629 qz229 7 svfb2 (by decide +kernel) fa17)
abbrev qz230 : List (ℕ × ℕ) := [(980925,9),(709653,7),(710325,8),(13741,6),(29596,6),(30653,7),(439725,7),(918428,6)]
abbrev vz230 := fl 31389629 qz230
abbrev uz230 := fk 31389629 qz230
abbrev sw24 := packW 29 1048575 maskWord0 0 0
abbrev sw25 := packW 928 1125899905794048 (appendWord 268697856 4616194020400435204) 64 0
abbrev sw26 := packW 29696 0x3ffffc000000000000 (appendWord 1612187137 9250420048693059608) 4398046511104 0
abbrev sw27 := packW 950272 (1073741823 * 2^70) (appendWord 2149582850 36064015784378400) 1090781184 0
abbrev sw28 := packW 30408704 0 maskWord6 4467856773185 0
abbrev sw29 := packW 1082401 0xffc0000000003ff003ff (appendWord 4836561412 9304516072369627208) 4398063288320 0
abbrev sw30 := packW 8659208 (1098437886975 * 2^60) (appendWord 17599709584 7212803156875680006) 4160 0
abbrev sw31 := packW 17318416 1124800396262400 (appendWord 37617699875 631120276226622000) 68719738880 0
abbrev sx3 : St := ⟨0,147439273510944,[sw24,sw25,sw26,sw27,sw28,sw29,sw30,sw31]⟩
abbrev ez230 : List St := [sx3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz230 : rootsFor 31389629 10 qz230 (inpA 895) [32505856,1015808,31744,992,31] = ez230 := by decide +kernel
abbrev fb3 := ez230
abbrev svfb3 : List St := [sx3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb3 : fb3 = svfb3 := by decide +kernel
abbrev fc3 := uz230 9 svfb3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa19 : vz230 9 ((fc3.drop 0).take 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa20 : vz230 9 ((fc3.drop 20).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa21 : vz230 9 (fc3.drop 38) := by decide +kernel
lemma fa22 : vz230 9 fc3 := (flink fc3 0 20 fa19 (flink fc3 20 18 fa20 fa21))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa18 : vz230 10 fb3 := shTransfer (p := vz230 10) shfb3 (@fstep 31389629 qz230 7 svfb3 (by decide +kernel) fa22)
abbrev qz236 : List (ℕ × ℕ) := [(24871671,10),(32441280,9),(32441310,10),(16220655,9),(23790294,8),(15139264,7),(23789590,7),(23790272,7),(24870935,8),(984030,8),(1016831,9),(7340263,6),(7569415,6),(7569639,7),(15139278,7),(15729135,7),(23069398,6),(30278556,7),(31359933,8),(31458270,7),(32440350,7),(33521695,8),(33522656,8),(721622,7),(754423,8)]
abbrev vz236 := fl 33522687 qz236
abbrev uz236 := fk 33522687 qz236
abbrev sw32 := packW 1023 1152921504606846975 (appendWord 1007616960 17310727576501632015) 0 0
abbrev sw33 := packW 992 1152921503533105152 maskWord2 ((appendWord 68157440 68719480833) * 2^36) 0
abbrev sw34 := packW 1015808 (1073741823 * 2^60) maskWord4 (281476067229697 * 2^66) 0
abbrev sw35 := packW 1081377 0x3ff00000ffc00003ff (appendWord 4299165700 72128031568756800) (appendWord (18014468302966785 * 2^20) 18018866365993024) 0
abbrev sw36 := packW 2162754 maskWord7 maskWord8 (65 * 2^102) 0
abbrev sw37 := packW 8651016 (1023 * 2^80) maskWord12 (appendWord (appendWord 66560 4294983940) 285941759475713) 0
abbrev sw38 := packW 17302032 1151795605772697600 maskWord13 ((appendWord 260 1171217378093043713) * 2^18) 0
abbrev sx4 : St := ⟨1023,maskWord43,[sw32,sw33,sw34,sw35,sw36,sw37,sw38]⟩
abbrev sw39 := packW 1015839 (appendWord 67108863 17293822570176446463) (appendWord 3425897667 3516241538976894003) 0 0
abbrev sx5 : St := ⟨1015839,maskWord46,[sw39,sw34,sw33,sw35,sw36,sw37,sw38]⟩
abbrev sw40 := packW 2162783 (appendWord 68652367872 1073741823) (appendWord 1545012673 8096371543592950807) 0 0
abbrev sx6 : St := ⟨2162783,maskWord49,[sw40,sw36,sw33,sw34,sw35,sw37,sw38]⟩
abbrev sw41 := packW 8651039 (appendWord 67043328 1073741823) (appendWord 17935581904 12983045682376224011) 4398046511104 0
abbrev sx7 : St := ⟨8651039,maskWord52,[sw41,sw33,sw34,sw35,sw36,sw38]⟩
abbrev sw42 := packW 1016800 (1152921504606846975 * 2^30) (appendWord 4030467843 13902678084877873212) 0 0
abbrev sw43 := packW 31 1073741823 maskWord0 (appendWord (2^68) 4399120252992) 0
abbrev sx8 : St := ⟨1016800,maskWord43,[sw42,sw33,sw43,sw35,sw36,sw37,sw38]⟩
abbrev sx9 : St := ⟨1016800,maskWord46,[sw42,sw34,sw43,sw35,sw36,sw37,sw38]⟩
abbrev sx10 : St := ⟨1016800,(appendWord (appendWord 2263592 7027348942763893126) 2927487128344856608),[sw42,sw33,sw34,sw43,sw35,sw36,sw37,sw38]⟩
abbrev sw44 := packW 1082337 0x3fffffffffc00003ff (appendWord 5105259268 13920710092770062412) ((appendWord 1048576 1) * 2^36) 0
abbrev sx11 : St := ⟨1082337,maskWord43,[sw44,sw33,sw43,sw34,sw36,sw37,sw38]⟩
abbrev sw45 := packW 2064417 (appendWord 67108863 17293823667540591615) (appendWord 7523539975 126224055245324400) (262145 * 2^96) 0
abbrev sx12 : St := ⟨2064417,maskWord46,[sw45,sw34,sw43,sw33,sw36,sw37,sw38]⟩
abbrev sw46 := packW 3244131 (appendWord 68652367935 17293823667541639167) (appendWord 5642654981 4706354059861381204) (2^102) 0
abbrev sx13 : St := ⟨3244131,maskWord49,[sw46,sw36,sw43,sw33,sw34,sw37,sw38]⟩
abbrev sx14 : St := ⟨0,maskWord52,[sw43,sw33,sw34,sw35,sw36,sw37,sw38]⟩
abbrev ez236 : List St := [sx14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz236 : rootsFor 33522687 11 qz236 (inpA 879) [] = ez236 := by decide +kernel
abbrev fb4 := ez236
abbrev svfb4 : List St := [sx14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb4 : fb4 = svfb4 := by decide +kernel
abbrev fc4 := uz236 10 svfb4
abbrev fb5 := ((fc4.drop 0).take 1)
abbrev svfb5 : List St := [sx4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb5 : fb5 = svfb5 := by decide +kernel
abbrev fc5 := uz236 9 svfb5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa25 : vz236 9 ((fc5.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa26 : vz236 9 (fc5.drop 12) := by decide +kernel
lemma fa27 : vz236 9 fc5 := (flink fc5 0 12 fa25 fa26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa24 : vz236 10 fb5 := shTransfer (p := vz236 10) shfb5 (@fstep 33522687 qz236 7 svfb5 (by decide +kernel) fa27)
abbrev fb6 := ((fc4.drop 1).take 1)
abbrev svfb6 : List St := [sx5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb6 : fb6 = svfb6 := by decide +kernel
abbrev fc6 := uz236 9 svfb6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa29 : vz236 9 ((fc6.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa30 : vz236 9 ((fc6.drop 12).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa31 : vz236 9 (fc6.drop 22) := by decide +kernel
lemma fa32 : vz236 9 fc6 := (flink fc6 0 12 fa29 (flink fc6 12 10 fa30 fa31))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa28 : vz236 10 fb6 := shTransfer (p := vz236 10) shfb6 (@fstep 33522687 qz236 7 svfb6 (by decide +kernel) fa32)
abbrev fb7 := ((fc4.drop 2).take 1)
abbrev svfb7 : List St := [sx6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb7 : fb7 = svfb7 := by decide +kernel
abbrev fc7 := uz236 9 svfb7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa34 : vz236 9 ((fc7.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa35 : vz236 9 ((fc7.drop 12).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa36 : vz236 9 (fc7.drop 21) := by decide +kernel
lemma fa37 : vz236 9 fc7 := (flink fc7 0 12 fa34 (flink fc7 12 9 fa35 fa36))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa33 : vz236 10 fb7 := shTransfer (p := vz236 10) shfb7 (@fstep 33522687 qz236 7 svfb7 (by decide +kernel) fa37)
abbrev fb8 := ((fc4.drop 3).take 1)
abbrev svfb8 : List St := [sx7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb8 : fb8 = svfb8 := by decide +kernel
abbrev fc8 := uz236 9 svfb8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa39 : vz236 9 ((fc8.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa40 : vz236 9 (fc8.drop 9) := by decide +kernel
lemma fa41 : vz236 9 fc8 := (flink fc8 0 9 fa39 fa40)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa38 : vz236 10 fb8 := shTransfer (p := vz236 10) shfb8 (@fstep 33522687 qz236 7 svfb8 (by decide +kernel) fa41)
abbrev fb9 := ((fc4.drop 4).take 1)
abbrev svfb9 : List St := [sx8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb9 : fb9 = svfb9 := by decide +kernel
abbrev fc9 := uz236 9 svfb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa43 : vz236 9 ((fc9.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa44 : vz236 9 (fc9.drop 10) := by decide +kernel
lemma fa45 : vz236 9 fc9 := (flink fc9 0 10 fa43 fa44)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa42 : vz236 10 fb9 := shTransfer (p := vz236 10) shfb9 (@fstep 33522687 qz236 7 svfb9 (by decide +kernel) fa45)
abbrev fb10 := ((fc4.drop 5).take 1)
abbrev svfb10 : List St := [sx9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb10 : fb10 = svfb10 := by decide +kernel
abbrev fc10 := uz236 9 svfb10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa47 : vz236 9 ((fc10.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa48 : vz236 9 (fc10.drop 11) := by decide +kernel
lemma fa49 : vz236 9 fc10 := (flink fc10 0 11 fa47 fa48)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa46 : vz236 10 fb10 := shTransfer (p := vz236 10) shfb10 (@fstep 33522687 qz236 7 svfb10 (by decide +kernel) fa49)
abbrev fb11 := ((fc4.drop 6).take 1)
abbrev svfb11 : List St := [sx10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb11 : fb11 = svfb11 := by decide +kernel
abbrev fc11 := uz236 9 svfb11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa51 : vz236 9 ((fc11.drop 0).take 25) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa52 : vz236 9 (fc11.drop 25) := by decide +kernel
lemma fa53 : vz236 9 fc11 := (flink fc11 0 25 fa51 fa52)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa50 : vz236 10 fb11 := shTransfer (p := vz236 10) shfb11 (@fstep 33522687 qz236 7 svfb11 (by decide +kernel) fa53)
abbrev fb12 := ((fc4.drop 7).take 1)
abbrev svfb12 : List St := [sx11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb12 : fb12 = svfb12 := by decide +kernel
abbrev fc12 := uz236 9 svfb12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa55 : vz236 9 ((fc12.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa56 : vz236 9 (fc12.drop 7) := by decide +kernel
lemma fa57 : vz236 9 fc12 := (flink fc12 0 7 fa55 fa56)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa54 : vz236 10 fb12 := shTransfer (p := vz236 10) shfb12 (@fstep 33522687 qz236 7 svfb12 (by decide +kernel) fa57)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa58 : vz236 10 ((fc4.drop 8).take 3) := by decide +kernel
abbrev fb13 := ((fc4.drop 11).take 1)
abbrev svfb13 : List St := [sx12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb13 : fb13 = svfb13 := by decide +kernel
abbrev fc13 := uz236 9 svfb13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa60 : vz236 9 ((fc13.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa61 : vz236 9 ((fc13.drop 12).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa62 : vz236 9 (fc13.drop 17) := by decide +kernel
lemma fa63 : vz236 9 fc13 := (flink fc13 0 12 fa60 (flink fc13 12 5 fa61 fa62))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa59 : vz236 10 fb13 := shTransfer (p := vz236 10) shfb13 (@fstep 33522687 qz236 7 svfb13 (by decide +kernel) fa63)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa64 : vz236 10 ((fc4.drop 12).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa65 : vz236 10 ((fc4.drop 14).take 3) := by decide +kernel
abbrev fb14 := ((fc4.drop 17).take 1)
abbrev svfb14 : List St := [sx13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb14 : fb14 = svfb14 := by decide +kernel
abbrev fc14 := uz236 9 svfb14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa67 : vz236 9 ((fc14.drop 0).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa68 : vz236 9 (fc14.drop 14) := by decide +kernel
lemma fa69 : vz236 9 fc14 := (flink fc14 0 14 fa67 fa68)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa66 : vz236 10 fb14 := shTransfer (p := vz236 10) shfb14 (@fstep 33522687 qz236 7 svfb14 (by decide +kernel) fa69)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa70 : vz236 10 ((fc4.drop 18).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa71 : vz236 10 (fc4.drop 22) := by decide +kernel
lemma fa72 : vz236 10 fc4 := (flink fc4 0 1 fa24 (flink fc4 1 1 fa28 (flink fc4 2 1 fa33 (flink fc4 3 1 fa38 (flink fc4 4 1 fa42 (flink fc4 5 1 fa46 (flink fc4 6 1 fa50 (flink fc4 7 1 fa54 (flink fc4 8 3 fa58 (flink fc4 11 1 fa59 (flink fc4 12 2 fa64 (flink fc4 14 3 fa65 (flink fc4 17 1 fa66 (flink fc4 18 4 fa70 fa71))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa23 : vz236 11 fb4 := shTransfer (p := vz236 11) shfb4 (@fstep 33522687 qz236 8 svfb4 (by decide +kernel) fa72)
abbrev qz237 : List (ℕ × ℕ) := [(23091926,9),(27290432,8),(27290458,9),(31488960,9),(23091904,7),(29389724,8),(31710,8),(23069398,6),(23091222,6),(27289626,6),(31458270,7),(31488030,7),(29596,7),(14694848,7),(18874962,5)]
abbrev vz237 := fl 31488990 qz237
abbrev uz237 := fk 31488990 qz237
abbrev sw47 := packW 30 262143 54148955206583811 0x40000000000001040040 0
abbrev sw48 := packW 960 68719214592 216595820826335244 73805272168324399104 0
abbrev sw49 := packW 30720 18014329790005248 866383283305340976 (4398046773249 * 2^42) 0
abbrev sw50 := packW 2099266 9205357638345294335 360993034710558740 0x1000000000040000000 0
abbrev sw51 := packW 4198532 35115786567680 1173227362809315905 (appendWord 1048576 18014398509486144) 0
abbrev sw52 := packW 8397064 17979214137393152 2490851939502855306 (appendWord 1048576 285873039998977) 0
abbrev sx15 : St := ⟨0,(appendWord 36217482 2928054613783480352),[sw47,sw48,sw49,sw50,sw51,sw52]⟩
abbrev ez237 : List St := [sx15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz237 : rootsFor 31488990 10 qz237 (inpA 495) [] = ez237 := by decide +kernel
abbrev fb15 := ez237
abbrev svfb15 : List St := [sx15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb15 : fb15 = svfb15 := by decide +kernel
abbrev fc15 := uz237 9 svfb15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa74 : vz237 9 ((fc15.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa75 : vz237 9 ((fc15.drop 3).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa76 : vz237 9 (fc15.drop 9) := by decide +kernel
lemma fa77 : vz237 9 fc15 := (flink fc15 0 3 fa74 (flink fc15 3 6 fa75 fa76))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa73 : vz237 10 fb15 := shTransfer (p := vz237 10) shfb15 (@fstep 31488990 qz237 7 svfb15 (by decide +kernel) fa77)
abbrev qz238 : List (ℕ × ℕ) := [(11545952,8),(11906400,9),(15744480,9),(16236000,10),(24895200,10),(29197152,9),(29224800,10),(7347424,7),(7576576,7),(7576800,8),(11895136,7),(11906048,7),(16235520,8),(20546144,7),(20565600,8)]
abbrev vz238 := fl 33554400 qz238
abbrev uz238 := fk 33554400 qz238
abbrev sw53 := packW 992 8589934591 maskWord69 0x1040001000000000000 0
abbrev sw54 := packW 31744 36028788429029376 maskWord70 0x40001000000040000000 0
abbrev sw55 := packW 1015808 (8589934591 * 2^55) maskWord72 4398046515201 0
abbrev sw56 := packW 2164800 (2047 * 2^88) maskWord74 0 0
abbrev sw57 := packW 4329600 0x1ffc00000ffe003ff800 maskWord75 (appendWord 1064964 1152921574400065601) 0
abbrev sw58 := packW 8659200 maskWord77 maskWord78 (1170935904207110145 * 2^24) 0
abbrev sw59 := packW 17318400 8585740288 maskWord80 0x1041041040000041041 0
abbrev sx16 : St := ⟨0,(appendWord 35152262 1756832699114457120),[sw53,sw54,sw55,sw56,sw57,sw58,sw59]⟩
abbrev ez238 : List St := [sx16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz238 : rootsFor 33554400 11 qz238 (inpA 975) [] = ez238 := by decide +kernel
abbrev fb16 := ez238
abbrev svfb16 : List St := [sx16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb16 : fb16 = svfb16 := by decide +kernel
abbrev fc16 := uz238 10 svfb16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa79 : vz238 10 ((fc16.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa80 : vz238 10 ((fc16.drop 1).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa81 : vz238 10 ((fc16.drop 3).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa82 : vz238 10 (fc16.drop 7) := by decide +kernel
lemma fa83 : vz238 10 fc16 := (flink fc16 0 1 fa79 (flink fc16 1 2 fa80 (flink fc16 3 4 fa81 fa82)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa78 : vz238 11 fb16 := shTransfer (p := vz238 11) shfb16 (@fstep 33554400 qz238 8 svfb16 (by decide +kernel) fa83)
abbrev qz240 : List (ℕ × ℕ) := [(15744480,9),(16236000,10),(24895200,10),(31488960,9),(32441280,9),(32472000,10),(32538592,10),(7347424,7),(7576576,7),(7576800,8),(11906400,9),(14694848,7),(15139264,7),(15153600,8),(23091904,7)]
abbrev vz240 := fl 33554400 qz240
abbrev uz240 := fk 33554400 qz240
abbrev sw60 := packW 992 8589934591 maskWord69 281474976710656 0
abbrev sw61 := packW 31744 36028788429029376 maskWord70 0x1000000000001000000 0
abbrev sw62 := packW 1015808 (8589934591 * 2^55) maskWord72 (appendWord 1048580 4466766249985) 0
abbrev sw63 := packW 1082400 73750947497819244543 maskWord83 ((appendWord 4 1171217378093043777) * 2^18) 0
abbrev sw64 := packW 8659200 maskWord77 maskWord78 ((appendWord 256 4467839729665) * 2^12) 0
abbrev sw65 := packW 17318400 8585740288 maskWord80 0x41041041040000000041 0
abbrev sx17 : St := ⟨0,(appendWord 35152262 1756832699114457120),[sw60,sw61,sw62,sw63,sw56,sw64,sw65]⟩
abbrev ez240 : List St := [sx17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz240 : rootsFor 33554400 11 qz240 (inpA 879) [2164802,1082401] = ez240 := by decide +kernel
abbrev fb17 := ez240
abbrev svfb17 : List St := [sx17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb17 : fb17 = svfb17 := by decide +kernel
abbrev fc17 := uz240 10 svfb17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa85 : vz240 10 ((fc17.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa86 : vz240 10 (fc17.drop 5) := by decide +kernel
lemma fa87 : vz240 10 fc17 := (flink fc17 0 5 fa85 fa86)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa84 : vz240 11 fb17 := shTransfer (p := vz240 11) shfb17 (@fstep 33554400 qz240 8 svfb17 (by decide +kernel) fa87)
abbrev qz242 : List (ℕ × ℕ) := [(24895200,10),(27290432,8),(28115776,8),(31488960,9),(32441280,9),(29224800,9),(11906400,9),(16236000,10),(20546144,7),(20565600,8),(23091904,7),(23790272,7),(23812800,8),(27060000,7),(29197152,7),(31389600,8),(33522656,8),(7347424,7),(7576576,7),(7576800,8),(11895136,7),(11906048,7),(14694848,7),(15139264,7),(15153600,8)]
abbrev vz242 := fl 33554400 qz242
abbrev uz242 := fk 33554400 qz242
abbrev sw66 := packW 992 8589934591 maskWord69 (262145 * 2^108) 0
abbrev sw67 := packW 31744 36028788429029376 maskWord70 ((appendWord 4611703610614481152 18014467228962817) * 2^12) 0
abbrev sw68 := packW 1015808 (8589934591 * 2^55) maskWord72 (appendWord (1073741825 * 2^38) 1152921504607109184) 0
abbrev sw69 := packW 1082400 73750947497819244543 maskWord83 (appendWord (appendWord 66576 260) 1152921504623890496) 0
abbrev sw70 := packW 2164800 (2047 * 2^88) maskWord74 (4097 * 2^78) 0
abbrev sw71 := packW 4329600 0x1ffc00000ffe003ff800 maskWord75 (appendWord 4683743612466380800 18295943279415360) 0
abbrev sw72 := packW 8659200 maskWord77 maskWord78 (appendWord 1143766970794244 1171217378093039617) 0
abbrev sx18 : St := ⟨0,(appendWord (appendWord 2263592 11712218459498127750) 1756832768907675680),[sw66,sw67,sw68,sw69,sw70,sw71,sw72]⟩
abbrev ez242 : List St := [sx18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz242 : rootsFor 33554400 11 qz242 (inpA 495) [8659208,4329604,2164802,1082401] = ez242 := by decide +kernel
abbrev fb18 := ez242
abbrev svfb18 : List St := [sx18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb18 : fb18 = svfb18 := by decide +kernel
abbrev fc18 := uz242 10 svfb18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa89 : vz242 10 ((fc18.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa90 : vz242 10 ((fc18.drop 1).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa91 : vz242 10 ((fc18.drop 2).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa92 : vz242 10 (fc18.drop 6) := by decide +kernel
lemma fa93 : vz242 10 fc18 := (flink fc18 0 1 fa89 (flink fc18 1 1 fa90 (flink fc18 2 4 fa91 fa92)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa88 : vz242 11 fb18 := shTransfer (p := vz242 11) shfb18 (@fstep 33554400 qz242 8 svfb18 (by decide +kernel) fa93)
abbrev qz243 : List (ℕ × ℕ) := [(11906400,9),(15744480,9),(16236000,10),(24895200,10),(29197152,9),(29224800,10),(31488960,9),(32441280,9),(32472000,10),(7347424,7),(7576576,7),(7576800,8),(11895136,7),(11906048,7),(14694848,7)]
abbrev vz243 := fl 33554400 qz243
abbrev uz243 := fk 33554400 qz243
abbrev sw73 := packW 992 8589934591 maskWord69 0x40001000000000000000 0
abbrev sw74 := packW 31744 36028788429029376 maskWord70 0x1000000040001000000 0
abbrev sw75 := packW 1015808 (8589934591 * 2^55) maskWord72 (appendWord 1048576 18014467228958784) 0
abbrev sw76 := packW 1082400 73750947497819244543 maskWord83 (281474976714817 * 2^36) 0
abbrev sw77 := packW 4329600 0x1ffc00000ffe003ff800 maskWord75 0x41000000000041000001 0
abbrev sw78 := packW 8659200 maskWord77 maskWord78 74957912197954797568 0
abbrev sw79 := packW 17318400 8585740288 maskWord80 (appendWord 1065220 1170935903116333121) 0
abbrev sx19 : St := ⟨0,(appendWord 35152262 1756546826091235360),[sw73,sw74,sw75,sw76,sw56,sw77,sw78,sw79]⟩
abbrev ez243 : List St := [sx19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz243 : rootsFor 33554400 11 qz243 (inpA 1007) [17318416,8659208,4329604,2164802,1082401] = ez243 := by decide +kernel
abbrev fb19 := ez243
abbrev svfb19 : List St := [sx19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb19 : fb19 = svfb19 := by decide +kernel
abbrev fc19 := uz243 10 svfb19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa95 : vz243 10 ((fc19.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa96 : vz243 10 (fc19.drop 9) := by decide +kernel
lemma fa97 : vz243 10 fc19 := (flink fc19 0 9 fa95 fa96)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa94 : vz243 11 fb19 := shTransfer (p := vz243 11) shfb19 (@fstep 33554400 qz243 8 svfb19 (by decide +kernel) fa97)
abbrev qz249 : List (ℕ × ℕ) := [(777975,10),(23789590,8),(23790294,9),(24870935,9),(24871671,10),(24894487,10),(7576583,8),(236551,7),(709653,7),(710325,8),(721622,7),(754423,8),(777239,8),(7569415,7),(22729749,8),(22730421,9),(23812118,8),(23812822,9),(7347431,8),(7569639,7),(7576807,8),(23091926,8),(23790272,6),(24895200,8),(7399,7)]
abbrev vz249 := fl 24895223 qz249
abbrev uz249 := fk 24895223 qz249
abbrev sw80 := packW 759 1152921504606846975 maskWord0 0 0
abbrev sw81 := packW 23 1073741823 (appendWord 67174464 1154048505100108801) (65 * 2^132) 0
abbrev sw82 := packW 23552 0x3ff000000000000000 (appendWord 1880884993 13866614069093494812) (appendWord (appendWord 16 1125899906859012) 1152921504623890496) 0
abbrev sw83 := packW 24117248 (1023 * 2^90) (appendWord 60188319800 1009792441962595200) (appendWord (appendWord 65536 260) 1171221776139550721) 0
abbrev sw84 := packW 1082401 0xffc0000000ffc00003ff (appendWord 8867029256 4760450083537948804) (appendWord (69793218625 * 2^32) 1152921504606851136) 0
abbrev sw85 := packW 2164802 maskWord7 (appendWord 2821327490 11576549066785466410) (4466765987905 * 2^48) 0
abbrev sw86 := packW 17318416 1151795605772697600 (appendWord 39767282725 667184292011000400) ((appendWord 17592187109632 4398046511169) * 2^36) 0
abbrev sx20 : St := ⟨759,(appendWord (appendWord 2262552 11712218180257079686) 1756832767833933856),[sw80,sw81,sw82,sw83,sw84,sw85,sw86]⟩
abbrev sw87 := packW 736 1152921503533105152 (appendWord 134348928 2308097010200217602) (appendWord 4296032512 285942816702528) 0
abbrev sx21 : St := ⟨0,(appendWord (appendWord 2263592 11712218180257079686) 1756832767833933856),[sw81,sw87,sw82,sw83,sw84,sw85,sw86]⟩
abbrev ez249 : List St := [sx21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz249 : rootsFor 24895223 11 qz249 (inpA 887) [] = ez249 := by decide +kernel
abbrev fb20 := ez249
abbrev svfb20 : List St := [sx21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb20 : fb20 = svfb20 := by decide +kernel
abbrev fc20 := uz249 10 svfb20
abbrev fb21 := ((fc20.drop 0).take 1)
abbrev svfb21 : List St := [sx20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb21 : fb21 = svfb21 := by decide +kernel
abbrev fc21 := uz249 9 svfb21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa100 : vz249 9 ((fc21.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa101 : vz249 9 (fc21.drop 16) := by decide +kernel
lemma fa102 : vz249 9 fc21 := (flink fc21 0 16 fa100 fa101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa99 : vz249 10 fb21 := shTransfer (p := vz249 10) shfb21 (@fstep 24895223 qz249 7 svfb21 (by decide +kernel) fa102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa103 : vz249 10 ((fc20.drop 1).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa104 : vz249 10 ((fc20.drop 2).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa105 : vz249 10 ((fc20.drop 5).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa106 : vz249 10 ((fc20.drop 6).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa107 : vz249 10 ((fc20.drop 7).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa108 : vz249 10 ((fc20.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa109 : vz249 10 (fc20.drop 11) := by decide +kernel
lemma fa110 : vz249 10 fc20 := (flink fc20 0 1 fa99 (flink fc20 1 1 fa103 (flink fc20 2 3 fa104 (flink fc20 5 1 fa105 (flink fc20 6 1 fa106 (flink fc20 7 1 fa107 (flink fc20 8 3 fa108 fa109)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa98 : vz249 11 fb20 := shTransfer (p := vz249 11) shfb20 (@fstep 24895223 qz249 8 svfb20 (by decide +kernel) fa110)
abbrev qy251 : List (ℕ × ℕ) := [(16236000,10),(24895200,10),(29224800,10),(32472000,10),(32538592,10),(11906400,9),(15744480,9),(29197152,9),(31488960,9),(32441280,9),(1048544,8),(31389600,8),(33522656,8),(7576800,8),(15153600,8),(20565600,8),(23812800,8),(24894464,8),(913248,7),(980896,7),(27060000,7),(33553408,7),(7347424,7),(7576576,7),(11895136,7)]
abbrev vy251 := fl 33554400 qy251
abbrev uy251 := fk 33554400 qy251
abbrev sw88 := packW 992 8589934591 maskWord69 (68736253953 * 2^102) 0
abbrev sw89 := packW 31744 36028788429029376 maskWord70 ((appendWord 274877906944 1073745921) * 2^42) 0
abbrev sw90 := packW 1015808 (8589934591 * 2^55) maskWord72 ((appendWord 17592186044416 16781313) * 2^24) 0
abbrev sw91 := packW 1082400 73750947497819244543 maskWord83 ((appendWord 16388 69793218561) * 2^18) 0
abbrev sw92 := packW 2164800 (2047 * 2^88) maskWord74 (18295873486192641 * 2^66) 0
abbrev sw93 := packW 8659200 maskWord77 maskWord78 (appendWord (1170935903133372417 * 2^14) 64) 0
abbrev sw94 := packW 17318400 8585740288 maskWord80 (appendWord ((appendWord 4 1170935903116329025) * 2^14) 69793218561) 0
abbrev sx22 : St := ⟨0,(appendWord (appendWord 2262552 16397122877068436106) 4044379835915704352),[sw88,sw89,sw90,sw91,sw92,sw93,sw94]⟩
abbrev ey251 : List St := [sx22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy251 : rootsFor 33554400 11 qy251 (inpA 879) [] = ey251 := by decide +kernel
abbrev fb22 := ey251
abbrev svfb22 : List St := [sx22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb22 : fb22 = svfb22 := by decide +kernel
abbrev fc22 := uy251 10 svfb22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa112 : vy251 10 ((fc22.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa113 : vy251 10 (fc22.drop 5) := by decide +kernel
lemma fa114 : vy251 10 fc22 := (flink fc22 0 5 fa112 fa113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa111 : vy251 11 fb22 := shTransfer (p := vy251 11) shfb22 (@fstep 33554400 qy251 8 svfb22 (by decide +kernel) fa114)
abbrev qy252 : List (ℕ × ℕ) := [(777975,10),(24871671,10),(24894487,10),(24895200,10),(7347431,8),(7576583,8),(7576807,8),(22730421,8),(23091926,8),(23790294,8),(23812822,8),(24141559,8),(24311,8),(710325,8),(754423,8),(777239,8),(7576800,8),(20565600,8),(22729749,8),(23812118,8),(23812800,8),(24140823,8),(24870935,8),(24894464,8),(7569639,7),(20546163,7),(20565619,7),(7399,7),(23254,7),(236551,7),(236775,7),(709653,7),(721622,7),(744150,7),(7347207,7),(7347424,7),(7576576,7),(20546144,7),(23091904,7),(23789590,7)]
abbrev vy252 := fl 24895223 qy252
abbrev uy252 := fk 24895223 qy252
abbrev sw95 := packW 23 1073741823 (appendWord 67174464 1154048505100108801) ((appendWord ((appendWord (266305 * 2^50) 4398063288385) * 2^14) 1) * 2^18) 0
abbrev sw96 := packW 736 1152921503533105152 (appendWord 134348928 2308097010200217602) ((appendWord ((appendWord (1152925903727104001 * 2^20) 285941759737857) * 2^14) 262145) * 2^12) 0
abbrev sw97 := packW 23552 0x3ff000000000000000 (appendWord 1880884993 13866614069093494812) (appendWord ((appendWord (appendWord 4195328 17592186044420) 1153202979583557633) * 2^20) 18014398509482048) 0
abbrev sw98 := packW 753664 (1048575 * 2^70) (appendWord 6448748550 108192047353135200) ((appendWord ((appendWord 274878971904 4466765987841) * 2^38) 285873039998977) * 2^24) 0
abbrev sw99 := packW 1082401 0xffc0000000ffc00003ff (appendWord 8867029256 4760450083537948804) ((appendWord (appendWord 292733975783342080 72057594037928196) 4161) * 2^48) 0
abbrev sw100 := packW 2164802 maskWord7 (appendWord 2821327490 11576549066785466410) ((appendWord (appendWord 65536 4) 68719476737) * 2^42) 0
abbrev sw101 := packW 17318416 1151795605772697600 (appendWord 39767282725 667184292011000400) ((appendWord ((appendWord 73201086131879940 281474976710657) * 2^8) 4161) * 2^24) 0
abbrev sx23 : St := ⟨0,(appendWord (appendWord (appendWord 147440347257058 9959889290741843480) 7027331350644957834) 2909758740297287713),[sw95,sw96,sw97,sw98,sw99,sw100,sw101]⟩
abbrev ey252 : List St := [sx23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy252 : rootsFor 24895223 11 qy252 (inpA 879) [] = ey252 := by decide +kernel
abbrev fb23 := ey252
abbrev svfb23 : List St := [sx23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb23 : fb23 = svfb23 := by decide +kernel
abbrev fc23 := uy252 10 svfb23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa116 : vy252 10 ((fc23.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa117 : vy252 10 (fc23.drop 5) := by decide +kernel
lemma fa118 : vy252 10 fc23 := (flink fc23 0 5 fa116 fa117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa115 : vy252 11 fb23 := shTransfer (p := vy252 11) shfb23 (@fstep 24895223 qy252 8 svfb23 (by decide +kernel) fa118)
abbrev qz250 : List (ℕ × ℕ) := [(24895223,12),(33522687,12),(33554400,12),(31389629,11),(24895200,10),(31488990,10),(15744480,9),(32441280,9),(22729749,8),(23812800,8),(7347207,7),(7347424,7),(7576576,7),(15139264,7),(23091222,7),(23789590,7),(6150,4),(10823680,5),(31389600,8),(23789568,5),(7340263,6),(7569415,6),(23091200,5)]
abbrev vz250 := fl 33554431 qz250
abbrev uz250 := fk 33554431 qz250
abbrev sw102 := packW 32767 (2^104 - 1) (appendWord (appendWord 4162044 1144053960376566014) 572026980188283007) (2^114) 0
abbrev sw103 := packW 1023 0x3fffffffffffffffffff (appendWord (appendWord 491580 135124483509043230) 67562241754521615) (1152925903727099905 * 2^72) 0
abbrev sw104 := packW 992 0x3fffffffff8000000000 maskWord137 ((appendWord 1064964 18300340268961793) * 2^48) 0
abbrev sw105 := packW 1015808 (549755813887 * 2^104) maskWord140 ((appendWord 274945015812 18014468302700609) * 2^30) 0
abbrev sw106 := packW 1082401 (appendWord 9006099743113216 4503049871564799) maskWord143 ((appendWord 274878955780 1171217378109820929) * 2^30) 0
abbrev sw107 := packW 2164802 ((appendWord (8191 * 2^66) 8191) * 2^13) maskWord146 ((appendWord 67108864 1073741825) * 2^18) 0
abbrev sw108 := packW 8659208 (4503049871564799 * 2^91) maskWord149 (appendWord (appendWord 16 4684869516735283460) 1171217378109816833) 0
abbrev sw109 := packW 17318416 0x3ffe0000007ffc000000 maskWord151 ((appendWord 68157444 1152925972463353857) * 2^36) 0
abbrev sx24 : St := ⟨32767,(appendWord (appendWord 536 11783167750042067082) 1774847167434197024),[sw102,sw103,sw104,sw105,sw106,sw107,sw108,sw109]⟩
abbrev sw110 := packW 32736 ((2^65 - 1) * 2^39) (appendWord (appendWord 4063728 1117029063674757368) 558514531837378684) (68736253953 * 2^90) 0
abbrev sx25 : St := ⟨32736,maskWord157,[sw110,sw103,sw105,sw106,sw107,sw108,sw109]⟩
abbrev sw111 := packW 1016800 ((appendWord 1099511627774 549755813887) * 2^39) (appendWord (appendWord 12977712 3567286364638741272) 1783643182319370636) ((appendWord 256 68736253953) * 2^60) 0
abbrev sw112 := packW 31744 (67108863 * 2^78) maskWord162 (appendWord 4684869512439283712 4398046511168) 0
abbrev sx26 : St := ⟨1016800,maskWord157,[sw111,sw103,sw112,sw106,sw107,sw108,sw109]⟩
abbrev sw113 := packW 1083361 (appendWord 9006099743129599 18446743523953745919) (appendWord (appendWord 17696880 4864481406325556280) 2432240703162778140) (281476050718785 * 2^84) 0
abbrev sx27 : St := ⟨1083361,maskWord157,[sw113,sw103,sw112,sw105,sw107,sw108,sw109]⟩
abbrev sx28 : St := ⟨1023,maskWord157,[sw103,sw104,sw112,sw105,sw106,sw107,sw108,sw109]⟩
abbrev sw114 := packW 1047552 ((2^65 - 1) * 2^78) (appendWord (appendWord 16254912 4468116254699029472) 2234058127349514736) (2^120) 0
abbrev sw115 := packW 1015839 (appendWord (549755813887 * 2^40) 549755813887) (appendWord (appendWord 12682764 3486211674533315334) 1743105837266657667) ((appendWord 4294967296 1073741825) * 2^36) 0
abbrev sx29 : St := ⟨1047552,maskWord173,[sw114,sw115,sw104,sw106,sw107,sw108,sw109]⟩
abbrev sx30 : St := ⟨1015839,maskWord173,[sw115,sw105,sw104,sw112,sw106,sw107,sw108,sw109]⟩
abbrev sw116 := packW 10824031 (appendWord ((appendWord 1 18446743523953745919) * 2^27) 549755813887) (appendWord (appendWord 72852157 1578704382330655070) 10012724228020103343) 0 0
abbrev sx31 : St := ⟨10824031,maskWord176,[sw116,sw107,sw104,sw112,sw105,sw106,sw109]⟩
abbrev sw117 := packW 2165730 ((appendWord (appendWord 32764 1) 18446744073642450943) * 2^13) (appendWord (appendWord 5636784 1549427410903695704) 774713705451847852) 281474976710656 0
abbrev sw118 := packW 2164831 (appendWord (8191 * 2^79) 549755813887) (appendWord (appendWord 5472924 1504385916400681294) 752192958200340647) (2^108) 0
abbrev sx32 : St := ⟨2165730,maskWord182,[sw117,sw104,sw118,sw112,sw105,sw106,sw108,sw109]⟩
abbrev sw119 := packW 3247203 (appendWord (4503049871564799 * 2^40) 4503049938665471) (appendWord (appendWord 22678224 6233742839217194344) 3116871419608597172) 0 0
abbrev sx33 : St := ⟨3247203,maskWord176,[sw119,sw118,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sx34 : St := ⟨3247203,maskWord185,[sw119,sw106,sw118,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sx35 : St := ⟨2164831,maskWord176,[sw118,sw107,sw104,sw112,sw105,sw106,sw108,sw109]⟩
abbrev sw120 := packW 17333776 ((appendWord 16383 18446743523953745919) * 2^26) (appendWord (appendWord 146294210 3319558144872162017) 1659779072436081008) (285873023221761 * 2^78) 0
abbrev sw121 := packW 8659231 (appendWord (4503049871564799 * 2^27) 549755813887) (appendWord (appendWord 67477549 101343362631782422) 9274043718170667019) ((appendWord 17592253153280 285874096963585) * 2^24) 0
abbrev sx36 : St := ⟨17333776,maskWord192,[sw120,sw109,sw121,sw104,sw105,sw106,sw107]⟩
abbrev sx37 : St := ⟨8659231,maskWord193,[sw121,sw104,sw112,sw105,sw106,sw107,sw109]⟩
abbrev sw122 := packW 31 549755813887 maskWord194 ((appendWord 72057873277911044 1170940302253363201) * 2^12) 0
abbrev sx38 : St := ⟨1016800,maskWord157,[sw111,sw110,sw122,sw106,sw107,sw108,sw109]⟩
abbrev sx39 : St := ⟨1016800,maskWord196,[sw111,sw105,sw110,sw122,sw106,sw107,sw108,sw109]⟩
abbrev sx40 : St := ⟨2164831,maskWord182,[sw118,sw107,sw110,sw104,sw105,sw106,sw108,sw109]⟩
abbrev sx41 : St := ⟨32736,maskWord157,[sw110,sw104,sw122,sw105,sw106,sw107,sw108,sw109]⟩
abbrev sx42 : St := ⟨1083361,maskWord157,[sw113,sw111,sw122,sw112,sw107,sw108,sw109]⟩
abbrev sx43 : St := ⟨1083361,maskWord197,[sw113,sw106,sw111,sw122,sw112,sw107,sw108,sw109]⟩
abbrev sx44 : St := ⟨2165730,maskWord182,[sw117,sw107,sw111,sw122,sw112,sw106,sw108,sw109]⟩
abbrev sx45 : St := ⟨2164831,maskWord182,[sw118,sw107,sw111,sw104,sw112,sw106,sw108,sw109]⟩
abbrev sw123 := packW 1113121 (appendWord 9007199254724608 4503049871564799) (appendWord (appendWord 20449728 5621178513976198368) 2810589256988099184) ((appendWord 256 281543696187393) * 2^42) 0
abbrev sx46 : St := ⟨1113121,maskWord197,[sw123,sw106,sw111,sw104,sw122,sw107,sw108,sw109]⟩
abbrev sx47 : St := ⟨1016800,maskWord157,[sw111,sw104,sw122,sw112,sw106,sw107,sw108,sw109]⟩
abbrev sx48 : St := ⟨1047552,maskWord173,[sw114,sw111,sw122,sw106,sw107,sw108,sw109]⟩
abbrev sx49 : St := ⟨1016800,maskWord173,[sw111,sw105,sw122,sw112,sw106,sw107,sw108,sw109]⟩
abbrev sw124 := packW 2066401 (appendWord (appendWord 32767 18446742974197940223) 18446743523953745919) (appendWord (appendWord 30281328 8323668184157062968) 4161834092078531484) (281474976714753 * 2^84) 0
abbrev sx50 : St := ⟨2066401,maskWord196,[sw124,sw104,sw105,sw122,sw112,sw107,sw108,sw109]⟩
abbrev sx51 : St := ⟨1047552,maskWord196,[sw114,sw111,sw104,sw122,sw106,sw107,sw108,sw109]⟩
abbrev sx52 : St := ⟨1016800,maskWord196,[sw111,sw104,sw105,sw122,sw112,sw106,sw107,sw108,sw109]⟩
abbrev sx53 : St := ⟨2066401,maskWord196,[sw124,sw105,sw104,sw122,sw112,sw107,sw108,sw109]⟩
abbrev sx54 : St := ⟨2164831,maskWord182,[sw118,sw107,sw113,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sx55 : St := ⟨8659231,maskWord157,[sw121,sw113,sw104,sw112,sw105,sw107,sw109]⟩
abbrev sx56 : St := ⟨1083361,maskWord157,[sw113,sw104,sw122,sw112,sw105,sw107,sw108,sw109]⟩
abbrev sx57 : St := ⟨1083361,maskWord197,[sw113,sw104,sw106,sw122,sw112,sw105,sw107,sw108,sw109]⟩
abbrev sx58 : St := ⟨2165730,maskWord182,[sw117,sw104,sw107,sw122,sw112,sw105,sw106,sw108,sw109]⟩
abbrev sw125 := packW 1047583 (appendWord ((2^65 - 1) * 2^14) 549755813887) (appendWord (appendWord 16353228 4495141151400838118) 2247570575700419059) 0 0
abbrev sx59 : St := ⟨1047583,maskWord206,[sw125,sw114,sw105,sw104,sw106,sw107,sw108,sw109]⟩
abbrev sw126 := packW 1048544 ((2^104 - 1) * 2^39) (appendWord (appendWord 16648176 4576215841506264056) 2288107920753132028) 0 0
abbrev sx60 : St := ⟨1048544,maskWord206,[sw126,sw114,sw105,sw122,sw106,sw107,sw108,sw109]⟩
abbrev sw127 := packW 3115074 ((appendWord (4503599627370495 * 2^27) 8191) * 2^13) (appendWord (appendWord 13764240 3783485538253210440) 1891742769126605220) 0 0
abbrev sx61 : St := ⟨3115074,maskWord211,[sw127,sw107,sw114,sw122,sw104,sw106,sw108,sw109]⟩
abbrev sx62 : St := ⟨2164831,maskWord211,[sw118,sw107,sw114,sw105,sw104,sw106,sw108,sw109]⟩
abbrev sx63 : St := ⟨8659231,maskWord173,[sw121,sw114,sw105,sw104,sw106,sw107,sw109]⟩
abbrev sx64 : St := ⟨1083361,maskWord196,[sw113,sw104,sw114,sw105,sw122,sw107,sw108,sw109]⟩
abbrev sx65 : St := ⟨3247203,maskWord211,[sw119,sw107,sw114,sw105,sw122,sw104,sw108,sw109]⟩
abbrev sx66 : St := ⟨1047552,maskWord173,[sw114,sw105,sw122,sw104,sw106,sw107,sw108,sw109]⟩
abbrev sx67 : St := ⟨8659231,maskWord212,[sw121,sw123,sw106,sw104,sw105,sw107,sw109]⟩
abbrev sx68 : St := ⟨1113121,maskWord212,[sw123,sw106,sw122,sw104,sw105,sw107,sw108,sw109]⟩
abbrev sx69 : St := ⟨17333776,maskWord192,[sw120,sw109,sw122,sw104,sw105,sw106,sw107,sw108]⟩
abbrev sw128 := packW 2065441 (appendWord (549755813887 * 2^40) 4503049871564799) (appendWord (appendWord 29888064 8215568597349828384) 4107784298674914192) ((appendWord 274877906948 18014398509481985) * 2^30) 0
abbrev sx70 : St := ⟨2065441,maskWord173,[sw128,sw105,sw122,sw104,sw112,sw107,sw108,sw109]⟩
abbrev sx71 : St := ⟨3115074,maskWord211,[sw127,sw105,sw107,sw122,sw104,sw112,sw106,sw108,sw109]⟩
abbrev sx72 : St := ⟨8659231,maskWord212,[sw121,sw119,sw106,sw104,sw112,sw105,sw109]⟩
abbrev sx73 : St := ⟨3247203,maskWord212,[sw119,sw106,sw122,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sw129 := packW 10824010 ((appendWord ((appendWord 1 18446743523953745919) * 2^14) 8191) * 2^13) (appendWord (appendWord 72819385 1569696083430052188) 10008220078569801902) 281474976710656 0
abbrev sx74 : St := ⟨10824010,maskWord176,[sw129,sw119,sw122,sw104,sw112,sw105,sw109]⟩
abbrev sx75 : St := ⟨8659231,maskWord176,[sw121,sw119,sw107,sw104,sw112,sw105,sw109]⟩
abbrev sx76 : St := ⟨3247203,maskWord176,[sw119,sw107,sw122,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sx77 : St := ⟨8659231,maskWord185,[sw121,sw119,sw106,sw107,sw104,sw112,sw105,sw109]⟩
abbrev sx78 : St := ⟨3247203,maskWord185,[sw119,sw106,sw107,sw122,sw104,sw112,sw105,sw108,sw109]⟩
abbrev sw130 := packW 9741609 (appendWord (4503049938665471 * 2^27) 4503049871564799) (appendWord (appendWord 84748393 4848716883249501236) 11647730478479526426) ((appendWord 16384 1152925972446576641) * 2^54) 0
abbrev sx79 : St := ⟨9741609,maskWord212,[sw130,sw106,sw122,sw104,sw112,sw105,sw107,sw109]⟩
abbrev sw131 := packW 18400817 (appendWord 9006099743129598 4503599560269823) (appendWord (appendWord 162024770 7643541617161545377) 3821770808580772688) (17039361 * 2^78) 0
abbrev sx80 : St := ⟨18400817,maskWord192,[sw131,sw109,sw122,sw104,sw112,sw105,sw107,sw108]⟩
abbrev sx81 : St := ⟨10824010,maskWord176,[sw129,sw107,sw122,sw104,sw112,sw105,sw106,sw109]⟩
abbrev sx82 : St := ⟨0,maskWord193,[sw122,sw104,sw112,sw105,sw106,sw107,sw108,sw109]⟩
abbrev ez250 : List St := [sx82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz250 : rootsFor 33554431 13 qz250 (inpA 879) [] = ez250 := by decide +kernel
abbrev fb24 := ez250
abbrev svfb24 : List St := [sx82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb24 : fb24 = svfb24 := by decide +kernel
abbrev fc24 := uz250 12 svfb24
abbrev fb25 := ((fc24.drop 0).take 1)
abbrev svfb25 : List St := [sx28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb25 : fb25 = svfb25 := by decide +kernel
abbrev fc25 := uz250 11 svfb25
abbrev fb26 := ((fc25.drop 0).take 1)
abbrev svfb26 : List St := [sx24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb26 : fb26 = svfb26 := by decide +kernel
abbrev fc26 := uz250 10 svfb26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa122 : vz250 10 ((fc26.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa123 : vz250 10 (fc26.drop 10) := by decide +kernel
lemma fa124 : vz250 10 fc26 := (flink fc26 0 10 fa122 fa123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa121 : vz250 11 fb26 := shTransfer (p := vz250 11) shfb26 (@fstep 33554431 qz250 8 svfb26 (by decide +kernel) fa124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa125 : vz250 11 ((fc25.drop 1).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa126 : vz250 11 ((fc25.drop 3).take 4) := by decide +kernel
abbrev fb27 := ((fc25.drop 7).take 1)
abbrev svfb27 : List St := [sx25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb27 : fb27 = svfb27 := by decide +kernel
abbrev fc27 := uz250 10 svfb27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa128 : vz250 10 ((fc27.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa129 : vz250 10 ((fc27.drop 8).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa130 : vz250 10 ((fc27.drop 18).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa131 : vz250 10 (fc27.drop 24) := by decide +kernel
lemma fa132 : vz250 10 fc27 := (flink fc27 0 8 fa128 (flink fc27 8 10 fa129 (flink fc27 18 6 fa130 fa131)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa127 : vz250 11 fb27 := shTransfer (p := vz250 11) shfb27 (@fstep 33554431 qz250 8 svfb27 (by decide +kernel) fa132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa133 : vz250 11 ((fc25.drop 8).take 1) := by decide +kernel
abbrev fb28 := ((fc25.drop 9).take 1)
abbrev svfb28 : List St := [sx26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb28 : fb28 = svfb28 := by decide +kernel
abbrev fc28 := uz250 10 svfb28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa135 : vz250 10 ((fc28.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa136 : vz250 10 ((fc28.drop 10).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa137 : vz250 10 (fc28.drop 17) := by decide +kernel
lemma fa138 : vz250 10 fc28 := (flink fc28 0 10 fa135 (flink fc28 10 7 fa136 fa137))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa134 : vz250 11 fb28 := shTransfer (p := vz250 11) shfb28 (@fstep 33554431 qz250 8 svfb28 (by decide +kernel) fa138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa139 : vz250 11 ((fc25.drop 10).take 2) := by decide +kernel
abbrev fb29 := ((fc25.drop 12).take 1)
abbrev svfb29 : List St := [sx27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb29 : fb29 = svfb29 := by decide +kernel
abbrev fc29 := uz250 10 svfb29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa141 : vz250 10 ((fc29.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa142 : vz250 10 (fc29.drop 13) := by decide +kernel
lemma fa143 : vz250 10 fc29 := (flink fc29 0 13 fa141 fa142)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa140 : vz250 11 fb29 := shTransfer (p := vz250 11) shfb29 (@fstep 33554431 qz250 8 svfb29 (by decide +kernel) fa143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa144 : vz250 11 ((fc25.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa145 : vz250 11 ((fc25.drop 15).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa146 : vz250 11 ((fc25.drop 18).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa147 : vz250 11 ((fc25.drop 19).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa148 : vz250 11 ((fc25.drop 20).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa149 : vz250 11 ((fc25.drop 24).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa150 : vz250 11 ((fc25.drop 26).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa151 : vz250 11 ((fc25.drop 28).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa152 : vz250 11 (fc25.drop 32) := by decide +kernel
lemma fa153 : vz250 11 fc25 := (flink fc25 0 1 fa121 (flink fc25 1 2 fa125 (flink fc25 3 4 fa126 (flink fc25 7 1 fa127 (flink fc25 8 1 fa133 (flink fc25 9 1 fa134 (flink fc25 10 2 fa139 (flink fc25 12 1 fa140 (flink fc25 13 2 fa144 (flink fc25 15 3 fa145 (flink fc25 18 1 fa146 (flink fc25 19 1 fa147 (flink fc25 20 4 fa148 (flink fc25 24 2 fa149 (flink fc25 26 2 fa150 (flink fc25 28 4 fa151 fa152))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa120 : vz250 12 fb25 := shTransfer (p := vz250 12) shfb25 (@fstep 33554431 qz250 9 svfb25 (by decide +kernel) fa153)
abbrev fb30 := ((fc24.drop 1).take 1)
abbrev svfb30 : List St := [sx30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb30 : fb30 = svfb30 := by decide +kernel
abbrev fc30 := uz250 11 svfb30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa155 : vz250 11 ((fc30.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa156 : vz250 11 ((fc30.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa157 : vz250 11 ((fc30.drop 4).take 1) := by decide +kernel
abbrev fb31 := ((fc30.drop 5).take 1)
abbrev svfb31 : List St := [sx29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb31 : fb31 = svfb31 := by decide +kernel
abbrev fc31 := uz250 10 svfb31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa159 : vz250 10 ((fc31.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa160 : vz250 10 ((fc31.drop 5).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa161 : vz250 10 (fc31.drop 8) := by decide +kernel
lemma fa162 : vz250 10 fc31 := (flink fc31 0 5 fa159 (flink fc31 5 3 fa160 fa161))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa158 : vz250 11 fb31 := shTransfer (p := vz250 11) shfb31 (@fstep 33554431 qz250 8 svfb31 (by decide +kernel) fa162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa163 : vz250 11 ((fc30.drop 6).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa164 : vz250 11 (fc30.drop 7) := by decide +kernel
lemma fa165 : vz250 11 fc30 := (flink fc30 0 3 fa155 (flink fc30 3 1 fa156 (flink fc30 4 1 fa157 (flink fc30 5 1 fa158 (flink fc30 6 1 fa163 fa164)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa154 : vz250 12 fb30 := shTransfer (p := vz250 12) shfb30 (@fstep 33554431 qz250 9 svfb30 (by decide +kernel) fa165)
abbrev fb32 := ((fc24.drop 2).take 1)
abbrev svfb32 : List St := [sx35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb32 : fb32 = svfb32 := by decide +kernel
abbrev fc32 := uz250 11 svfb32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa167 : vz250 11 ((fc32.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa168 : vz250 11 ((fc32.drop 3).take 2) := by decide +kernel
abbrev fb33 := ((fc32.drop 5).take 1)
abbrev svfb33 : List St := [sx31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb33 : fb33 = svfb33 := by decide +kernel
abbrev fc33 := uz250 10 svfb33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa170 : vz250 10 ((fc33.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa171 : vz250 10 (fc33.drop 8) := by decide +kernel
lemma fa172 : vz250 10 fc33 := (flink fc33 0 8 fa170 fa171)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa169 : vz250 11 fb33 := shTransfer (p := vz250 11) shfb33 (@fstep 33554431 qz250 8 svfb33 (by decide +kernel) fa172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa173 : vz250 11 ((fc32.drop 6).take 2) := by decide +kernel
abbrev fb34 := ((fc32.drop 8).take 1)
abbrev svfb34 : List St := [sx32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb34 : fb34 = svfb34 := by decide +kernel
abbrev fc34 := uz250 10 svfb34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa175 : vz250 10 ((fc34.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa176 : vz250 10 (fc34.drop 10) := by decide +kernel
lemma fa177 : vz250 10 fc34 := (flink fc34 0 10 fa175 fa176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa174 : vz250 11 fb34 := shTransfer (p := vz250 11) shfb34 (@fstep 33554431 qz250 8 svfb34 (by decide +kernel) fa177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa178 : vz250 11 ((fc32.drop 9).take 1) := by decide +kernel
abbrev fb35 := ((fc32.drop 10).take 1)
abbrev svfb35 : List St := [sx33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb35 : fb35 = svfb35 := by decide +kernel
abbrev fc35 := uz250 10 svfb35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa180 : vz250 10 ((fc35.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa181 : vz250 10 ((fc35.drop 6).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa182 : vz250 10 ((fc35.drop 10).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa183 : vz250 10 (fc35.drop 13) := by decide +kernel
lemma fa184 : vz250 10 fc35 := (flink fc35 0 6 fa180 (flink fc35 6 4 fa181 (flink fc35 10 3 fa182 fa183)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa179 : vz250 11 fb35 := shTransfer (p := vz250 11) shfb35 (@fstep 33554431 qz250 8 svfb35 (by decide +kernel) fa184)
abbrev fb36 := ((fc32.drop 11).take 1)
abbrev svfb36 : List St := [sx34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb36 : fb36 = svfb36 := by decide +kernel
abbrev fc36 := uz250 10 svfb36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa186 : vz250 10 ((fc36.drop 0).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa187 : vz250 10 (fc36.drop 14) := by decide +kernel
lemma fa188 : vz250 10 fc36 := (flink fc36 0 14 fa186 fa187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa185 : vz250 11 fb36 := shTransfer (p := vz250 11) shfb36 (@fstep 33554431 qz250 8 svfb36 (by decide +kernel) fa188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa189 : vz250 11 ((fc32.drop 12).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa190 : vz250 11 ((fc32.drop 13).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa191 : vz250 11 ((fc32.drop 16).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa192 : vz250 11 ((fc32.drop 19).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa193 : vz250 11 (fc32.drop 21) := by decide +kernel
lemma fa194 : vz250 11 fc32 := (flink fc32 0 3 fa167 (flink fc32 3 2 fa168 (flink fc32 5 1 fa169 (flink fc32 6 2 fa173 (flink fc32 8 1 fa174 (flink fc32 9 1 fa178 (flink fc32 10 1 fa179 (flink fc32 11 1 fa185 (flink fc32 12 1 fa189 (flink fc32 13 3 fa190 (flink fc32 16 3 fa191 (flink fc32 19 2 fa192 fa193))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa166 : vz250 12 fb32 := shTransfer (p := vz250 12) shfb32 (@fstep 33554431 qz250 9 svfb32 (by decide +kernel) fa194)
abbrev fb37 := ((fc24.drop 3).take 1)
abbrev svfb37 : List St := [sx37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb37 : fb37 = svfb37 := by decide +kernel
abbrev fc37 := uz250 11 svfb37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa196 : vz250 11 ((fc37.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa197 : vz250 11 ((fc37.drop 2).take 3) := by decide +kernel
abbrev fb38 := ((fc37.drop 5).take 1)
abbrev svfb38 : List St := [sx31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb38 : fb38 = svfb38 := by decide +kernel
abbrev fc38 := uz250 10 svfb38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa199 : vz250 10 ((fc38.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa200 : vz250 10 (fc38.drop 8) := by decide +kernel
lemma fa201 : vz250 10 fc38 := (flink fc38 0 8 fa199 fa200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa198 : vz250 11 fb38 := shTransfer (p := vz250 11) shfb38 (@fstep 33554431 qz250 8 svfb38 (by decide +kernel) fa201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa202 : vz250 11 ((fc37.drop 6).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa203 : vz250 11 ((fc37.drop 9).take 1) := by decide +kernel
abbrev fb39 := ((fc37.drop 10).take 1)
abbrev svfb39 : List St := [sx36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb39 : fb39 = svfb39 := by decide +kernel
abbrev fc39 := uz250 10 svfb39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa205 : vz250 10 ((fc39.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa206 : vz250 10 (fc39.drop 11) := by decide +kernel
lemma fa207 : vz250 10 fc39 := (flink fc39 0 11 fa205 fa206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa204 : vz250 11 fb39 := shTransfer (p := vz250 11) shfb39 (@fstep 33554431 qz250 8 svfb39 (by decide +kernel) fa207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa208 : vz250 11 ((fc37.drop 11).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa209 : vz250 11 ((fc37.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa210 : vz250 11 (fc37.drop 15) := by decide +kernel
lemma fa211 : vz250 11 fc37 := (flink fc37 0 2 fa196 (flink fc37 2 3 fa197 (flink fc37 5 1 fa198 (flink fc37 6 3 fa202 (flink fc37 9 1 fa203 (flink fc37 10 1 fa204 (flink fc37 11 2 fa208 (flink fc37 13 2 fa209 fa210))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa195 : vz250 12 fb37 := shTransfer (p := vz250 12) shfb37 (@fstep 33554431 qz250 9 svfb37 (by decide +kernel) fa211)
abbrev fb40 := ((fc24.drop 4).take 1)
abbrev svfb40 : List St := [sx41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb40 : fb40 = svfb40 := by decide +kernel
abbrev fc40 := uz250 11 svfb40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa213 : vz250 11 ((fc40.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa214 : vz250 11 ((fc40.drop 1).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa215 : vz250 11 ((fc40.drop 2).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa216 : vz250 11 ((fc40.drop 4).take 4) := by decide +kernel
abbrev fb41 := ((fc40.drop 8).take 1)
abbrev svfb41 : List St := [sx38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb41 : fb41 = svfb41 := by decide +kernel
abbrev fc41 := uz250 10 svfb41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa218 : vz250 10 ((fc41.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa219 : vz250 10 ((fc41.drop 7).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa220 : vz250 10 ((fc41.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa221 : vz250 10 (fc41.drop 11) := by decide +kernel
lemma fa222 : vz250 10 fc41 := (flink fc41 0 7 fa218 (flink fc41 7 1 fa219 (flink fc41 8 3 fa220 fa221)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa217 : vz250 11 fb41 := shTransfer (p := vz250 11) shfb41 (@fstep 33554431 qz250 8 svfb41 (by decide +kernel) fa222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa223 : vz250 11 ((fc40.drop 9).take 1) := by decide +kernel
abbrev fb42 := ((fc40.drop 10).take 1)
abbrev svfb42 : List St := [sx39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb42 : fb42 = svfb42 := by decide +kernel
abbrev fc42 := uz250 10 svfb42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa225 : vz250 10 ((fc42.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa226 : vz250 10 (fc42.drop 13) := by decide +kernel
lemma fa227 : vz250 10 fc42 := (flink fc42 0 13 fa225 fa226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa224 : vz250 11 fb42 := shTransfer (p := vz250 11) shfb42 (@fstep 33554431 qz250 8 svfb42 (by decide +kernel) fa227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa228 : vz250 11 ((fc40.drop 11).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa229 : vz250 11 ((fc40.drop 14).take 1) := by decide +kernel
abbrev fb43 := ((fc40.drop 15).take 1)
abbrev svfb43 : List St := [sx40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb43 : fb43 = svfb43 := by decide +kernel
abbrev fc43 := uz250 10 svfb43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa231 : vz250 10 ((fc43.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa232 : vz250 10 (fc43.drop 13) := by decide +kernel
lemma fa233 : vz250 10 fc43 := (flink fc43 0 13 fa231 fa232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa230 : vz250 11 fb43 := shTransfer (p := vz250 11) shfb43 (@fstep 33554431 qz250 8 svfb43 (by decide +kernel) fa233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa234 : vz250 11 ((fc40.drop 16).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa235 : vz250 11 ((fc40.drop 17).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa236 : vz250 11 ((fc40.drop 20).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa237 : vz250 11 ((fc40.drop 23).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa238 : vz250 11 (fc40.drop 30) := by decide +kernel
lemma fa239 : vz250 11 fc40 := (flink fc40 0 1 fa213 (flink fc40 1 1 fa214 (flink fc40 2 2 fa215 (flink fc40 4 4 fa216 (flink fc40 8 1 fa217 (flink fc40 9 1 fa223 (flink fc40 10 1 fa224 (flink fc40 11 3 fa228 (flink fc40 14 1 fa229 (flink fc40 15 1 fa230 (flink fc40 16 1 fa234 (flink fc40 17 3 fa235 (flink fc40 20 3 fa236 (flink fc40 23 7 fa237 fa238))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa212 : vz250 12 fb40 := shTransfer (p := vz250 12) shfb40 (@fstep 33554431 qz250 9 svfb40 (by decide +kernel) fa239)
abbrev fb44 := ((fc24.drop 5).take 1)
abbrev svfb44 : List St := [sx47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb44 : fb44 = svfb44 := by decide +kernel
abbrev fc44 := uz250 11 svfb44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa241 : vz250 11 ((fc44.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa242 : vz250 11 ((fc44.drop 2).take 3) := by decide +kernel
abbrev fb45 := ((fc44.drop 5).take 1)
abbrev svfb45 : List St := [sx42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb45 : fb45 = svfb45 := by decide +kernel
abbrev fc45 := uz250 10 svfb45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa244 : vz250 10 ((fc45.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa245 : vz250 10 ((fc45.drop 7).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa246 : vz250 10 (fc45.drop 9) := by decide +kernel
lemma fa247 : vz250 10 fc45 := (flink fc45 0 7 fa244 (flink fc45 7 2 fa245 fa246))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa243 : vz250 11 fb45 := shTransfer (p := vz250 11) shfb45 (@fstep 33554431 qz250 8 svfb45 (by decide +kernel) fa247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa248 : vz250 11 ((fc44.drop 6).take 1) := by decide +kernel
abbrev fb46 := ((fc44.drop 7).take 1)
abbrev svfb46 : List St := [sx43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb46 : fb46 = svfb46 := by decide +kernel
abbrev fc46 := uz250 10 svfb46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa250 : vz250 10 ((fc46.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa251 : vz250 10 (fc46.drop 8) := by decide +kernel
lemma fa252 : vz250 10 fc46 := (flink fc46 0 8 fa250 fa251)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa249 : vz250 11 fb46 := shTransfer (p := vz250 11) shfb46 (@fstep 33554431 qz250 8 svfb46 (by decide +kernel) fa252)
abbrev fb47 := ((fc44.drop 8).take 1)
abbrev svfb47 : List St := [sx44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb47 : fb47 = svfb47 := by decide +kernel
abbrev fc47 := uz250 10 svfb47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa254 : vz250 10 ((fc47.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa255 : vz250 10 (fc47.drop 8) := by decide +kernel
lemma fa256 : vz250 10 fc47 := (flink fc47 0 8 fa254 fa255)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa253 : vz250 11 fb47 := shTransfer (p := vz250 11) shfb47 (@fstep 33554431 qz250 8 svfb47 (by decide +kernel) fa256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa257 : vz250 11 ((fc44.drop 9).take 1) := by decide +kernel
abbrev fb48 := ((fc44.drop 10).take 1)
abbrev svfb48 : List St := [sx45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb48 : fb48 = svfb48 := by decide +kernel
abbrev fc48 := uz250 10 svfb48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa259 : vz250 10 ((fc48.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa260 : vz250 10 (fc48.drop 10) := by decide +kernel
lemma fa261 : vz250 10 fc48 := (flink fc48 0 10 fa259 fa260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa258 : vz250 11 fb48 := shTransfer (p := vz250 11) shfb48 (@fstep 33554431 qz250 8 svfb48 (by decide +kernel) fa261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa262 : vz250 11 ((fc44.drop 11).take 1) := by decide +kernel
abbrev fb49 := ((fc44.drop 12).take 1)
abbrev svfb49 : List St := [sx46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb49 : fb49 = svfb49 := by decide +kernel
abbrev fc49 := uz250 10 svfb49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa264 : vz250 10 ((fc49.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa265 : vz250 10 (fc49.drop 10) := by decide +kernel
lemma fa266 : vz250 10 fc49 := (flink fc49 0 10 fa264 fa265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa263 : vz250 11 fb49 := shTransfer (p := vz250 11) shfb49 (@fstep 33554431 qz250 8 svfb49 (by decide +kernel) fa266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa267 : vz250 11 ((fc44.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa268 : vz250 11 ((fc44.drop 15).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa269 : vz250 11 ((fc44.drop 16).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa270 : vz250 11 (fc44.drop 23) := by decide +kernel
lemma fa271 : vz250 11 fc44 := (flink fc44 0 2 fa241 (flink fc44 2 3 fa242 (flink fc44 5 1 fa243 (flink fc44 6 1 fa248 (flink fc44 7 1 fa249 (flink fc44 8 1 fa253 (flink fc44 9 1 fa257 (flink fc44 10 1 fa258 (flink fc44 11 1 fa262 (flink fc44 12 1 fa263 (flink fc44 13 2 fa267 (flink fc44 15 1 fa268 (flink fc44 16 7 fa269 fa270)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa240 : vz250 12 fb44 := shTransfer (p := vz250 12) shfb44 (@fstep 33554431 qz250 9 svfb44 (by decide +kernel) fa271)
abbrev fb50 := ((fc24.drop 6).take 1)
abbrev svfb50 : List St := [sx49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb50 : fb50 = svfb50 := by decide +kernel
abbrev fc50 := uz250 11 svfb50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa273 : vz250 11 ((fc50.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa274 : vz250 11 ((fc50.drop 1).take 3) := by decide +kernel
abbrev fb51 := ((fc50.drop 4).take 1)
abbrev svfb51 : List St := [sx48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb51 : fb51 = svfb51 := by decide +kernel
abbrev fc51 := uz250 10 svfb51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa276 : vz250 10 ((fc51.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa277 : vz250 10 ((fc51.drop 6).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa278 : vz250 10 (fc51.drop 8) := by decide +kernel
lemma fa279 : vz250 10 fc51 := (flink fc51 0 6 fa276 (flink fc51 6 2 fa277 fa278))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa275 : vz250 11 fb51 := shTransfer (p := vz250 11) shfb51 (@fstep 33554431 qz250 8 svfb51 (by decide +kernel) fa279)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa280 : vz250 11 ((fc50.drop 5).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa281 : vz250 11 ((fc50.drop 6).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa282 : vz250 11 ((fc50.drop 7).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa283 : vz250 11 (fc50.drop 9) := by decide +kernel
lemma fa284 : vz250 11 fc50 := (flink fc50 0 1 fa273 (flink fc50 1 3 fa274 (flink fc50 4 1 fa275 (flink fc50 5 1 fa280 (flink fc50 6 1 fa281 (flink fc50 7 2 fa282 fa283))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa272 : vz250 12 fb50 := shTransfer (p := vz250 12) shfb50 (@fstep 33554431 qz250 9 svfb50 (by decide +kernel) fa284)
abbrev fb52 := ((fc24.drop 7).take 1)
abbrev svfb52 : List St := [sx52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb52 : fb52 = svfb52 := by decide +kernel
abbrev fc52 := uz250 11 svfb52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa286 : vz250 11 ((fc52.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa287 : vz250 11 ((fc52.drop 1).take 1) := by decide +kernel
abbrev fb53 := ((fc52.drop 2).take 1)
abbrev svfb53 : List St := [sx50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb53 : fb53 = svfb53 := by decide +kernel
abbrev fc53 := uz250 10 svfb53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa289 : vz250 10 fc53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa288 : vz250 11 fb53 := shTransfer (p := vz250 11) shfb53 (@fstep 33554431 qz250 8 svfb53 (by decide +kernel) fa289)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa290 : vz250 11 ((fc52.drop 3).take 4) := by decide +kernel
abbrev fb54 := ((fc52.drop 7).take 1)
abbrev svfb54 : List St := [sx51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb54 : fb54 = svfb54 := by decide +kernel
abbrev fc54 := uz250 10 svfb54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa292 : vz250 10 ((fc54.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa293 : vz250 10 (fc54.drop 9) := by decide +kernel
lemma fa294 : vz250 10 fc54 := (flink fc54 0 9 fa292 fa293)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa291 : vz250 11 fb54 := shTransfer (p := vz250 11) shfb54 (@fstep 33554431 qz250 8 svfb54 (by decide +kernel) fa294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa295 : vz250 11 ((fc52.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa296 : vz250 11 ((fc52.drop 11).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa297 : vz250 11 (fc52.drop 14) := by decide +kernel
lemma fa298 : vz250 11 fc52 := (flink fc52 0 1 fa286 (flink fc52 1 1 fa287 (flink fc52 2 1 fa288 (flink fc52 3 4 fa290 (flink fc52 7 1 fa291 (flink fc52 8 3 fa295 (flink fc52 11 3 fa296 fa297)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa285 : vz250 12 fb52 := shTransfer (p := vz250 12) shfb52 (@fstep 33554431 qz250 9 svfb52 (by decide +kernel) fa298)
abbrev fb55 := ((fc24.drop 8).take 1)
abbrev svfb55 : List St := [sx56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb55 : fb55 = svfb55 := by decide +kernel
abbrev fc55 := uz250 11 svfb55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa300 : vz250 11 ((fc55.drop 0).take 1) := by decide +kernel
abbrev fb56 := ((fc55.drop 1).take 1)
abbrev svfb56 : List St := [sx53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb56 : fb56 = svfb56 := by decide +kernel
abbrev fc56 := uz250 10 svfb56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa302 : vz250 10 fc56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa301 : vz250 11 fb56 := shTransfer (p := vz250 11) shfb56 (@fstep 33554431 qz250 8 svfb56 (by decide +kernel) fa302)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa303 : vz250 11 ((fc55.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa304 : vz250 11 ((fc55.drop 3).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa305 : vz250 11 ((fc55.drop 7).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa306 : vz250 11 ((fc55.drop 8).take 3) := by decide +kernel
abbrev fb57 := ((fc55.drop 11).take 1)
abbrev svfb57 : List St := [sx54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb57 : fb57 = svfb57 := by decide +kernel
abbrev fc57 := uz250 10 svfb57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa308 : vz250 10 ((fc57.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa309 : vz250 10 ((fc57.drop 8).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa310 : vz250 10 (fc57.drop 13) := by decide +kernel
lemma fa311 : vz250 10 fc57 := (flink fc57 0 8 fa308 (flink fc57 8 5 fa309 fa310))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa307 : vz250 11 fb57 := shTransfer (p := vz250 11) shfb57 (@fstep 33554431 qz250 8 svfb57 (by decide +kernel) fa311)
abbrev fb58 := ((fc55.drop 12).take 1)
abbrev svfb58 : List St := [sx55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb58 : fb58 = svfb58 := by decide +kernel
abbrev fc58 := uz250 10 svfb58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa313 : vz250 10 ((fc58.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa314 : vz250 10 (fc58.drop 11) := by decide +kernel
lemma fa315 : vz250 10 fc58 := (flink fc58 0 11 fa313 fa314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa312 : vz250 11 fb58 := shTransfer (p := vz250 11) shfb58 (@fstep 33554431 qz250 8 svfb58 (by decide +kernel) fa315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa316 : vz250 11 ((fc55.drop 13).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa317 : vz250 11 (fc55.drop 17) := by decide +kernel
lemma fa318 : vz250 11 fc55 := (flink fc55 0 1 fa300 (flink fc55 1 1 fa301 (flink fc55 2 1 fa303 (flink fc55 3 4 fa304 (flink fc55 7 1 fa305 (flink fc55 8 3 fa306 (flink fc55 11 1 fa307 (flink fc55 12 1 fa312 (flink fc55 13 4 fa316 fa317)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa299 : vz250 12 fb55 := shTransfer (p := vz250 12) shfb55 (@fstep 33554431 qz250 9 svfb55 (by decide +kernel) fa318)
abbrev fb59 := ((fc24.drop 9).take 1)
abbrev svfb59 : List St := [sx57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb59 : fb59 = svfb59 := by decide +kernel
abbrev fc59 := uz250 11 svfb59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa320 : vz250 11 ((fc59.drop 0).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa321 : vz250 11 ((fc59.drop 4).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa322 : vz250 11 ((fc59.drop 7).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa323 : vz250 11 ((fc59.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa324 : vz250 11 ((fc59.drop 11).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa325 : vz250 11 (fc59.drop 12) := by decide +kernel
lemma fa326 : vz250 11 fc59 := (flink fc59 0 4 fa320 (flink fc59 4 3 fa321 (flink fc59 7 1 fa322 (flink fc59 8 3 fa323 (flink fc59 11 1 fa324 fa325)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa319 : vz250 12 fb59 := shTransfer (p := vz250 12) shfb59 (@fstep 33554431 qz250 9 svfb59 (by decide +kernel) fa326)
abbrev fb60 := ((fc24.drop 10).take 1)
abbrev svfb60 : List St := [sx58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb60 : fb60 = svfb60 := by decide +kernel
abbrev fc60 := uz250 11 svfb60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa328 : vz250 11 ((fc60.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa329 : vz250 11 ((fc60.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa330 : vz250 11 ((fc60.drop 3).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa331 : vz250 11 ((fc60.drop 10).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa332 : vz250 11 ((fc60.drop 12).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa333 : vz250 11 (fc60.drop 13) := by decide +kernel
lemma fa334 : vz250 11 fc60 := (flink fc60 0 2 fa328 (flink fc60 2 1 fa329 (flink fc60 3 7 fa330 (flink fc60 10 2 fa331 (flink fc60 12 1 fa332 fa333)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa327 : vz250 12 fb60 := shTransfer (p := vz250 12) shfb60 (@fstep 33554431 qz250 9 svfb60 (by decide +kernel) fa334)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa335 : vz250 12 ((fc24.drop 11).take 2) := by decide +kernel
abbrev fb61 := ((fc24.drop 13).take 1)
abbrev svfb61 : List St := [sx66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb61 : fb61 = svfb61 := by decide +kernel
abbrev fc61 := uz250 11 svfb61
abbrev fb62 := ((fc61.drop 0).take 1)
abbrev svfb62 : List St := [sx59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb62 : fb62 = svfb62 := by decide +kernel
abbrev fc62 := uz250 10 svfb62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa338 : vz250 10 ((fc62.drop 0).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa339 : vz250 10 (fc62.drop 14) := by decide +kernel
lemma fa340 : vz250 10 fc62 := (flink fc62 0 14 fa338 fa339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa337 : vz250 11 fb62 := shTransfer (p := vz250 11) shfb62 (@fstep 33554431 qz250 8 svfb62 (by decide +kernel) fa340)
abbrev fb63 := ((fc61.drop 1).take 1)
abbrev svfb63 : List St := [sx60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb63 : fb63 = svfb63 := by decide +kernel
abbrev fc63 := uz250 10 svfb63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa342 : vz250 10 ((fc63.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa343 : vz250 10 (fc63.drop 8) := by decide +kernel
lemma fa344 : vz250 10 fc63 := (flink fc63 0 8 fa342 fa343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa341 : vz250 11 fb63 := shTransfer (p := vz250 11) shfb63 (@fstep 33554431 qz250 8 svfb63 (by decide +kernel) fa344)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa345 : vz250 11 ((fc61.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa346 : vz250 11 ((fc61.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa347 : vz250 11 ((fc61.drop 4).take 2) := by decide +kernel
abbrev fb64 := ((fc61.drop 6).take 1)
abbrev svfb64 : List St := [sx61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb64 : fb64 = svfb64 := by decide +kernel
abbrev fc64 := uz250 10 svfb64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa349 : vz250 10 ((fc64.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa350 : vz250 10 (fc64.drop 10) := by decide +kernel
lemma fa351 : vz250 10 fc64 := (flink fc64 0 10 fa349 fa350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa348 : vz250 11 fb64 := shTransfer (p := vz250 11) shfb64 (@fstep 33554431 qz250 8 svfb64 (by decide +kernel) fa351)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa352 : vz250 11 ((fc61.drop 7).take 1) := by decide +kernel
abbrev fb65 := ((fc61.drop 8).take 1)
abbrev svfb65 : List St := [sx62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb65 : fb65 = svfb65 := by decide +kernel
abbrev fc65 := uz250 10 svfb65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa354 : vz250 10 ((fc65.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa355 : vz250 10 ((fc65.drop 10).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa356 : vz250 10 (fc65.drop 15) := by decide +kernel
lemma fa357 : vz250 10 fc65 := (flink fc65 0 10 fa354 (flink fc65 10 5 fa355 fa356))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa353 : vz250 11 fb65 := shTransfer (p := vz250 11) shfb65 (@fstep 33554431 qz250 8 svfb65 (by decide +kernel) fa357)
abbrev fb66 := ((fc61.drop 9).take 1)
abbrev svfb66 : List St := [sx63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb66 : fb66 = svfb66 := by decide +kernel
abbrev fc66 := uz250 10 svfb66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa359 : vz250 10 ((fc66.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa360 : vz250 10 (fc66.drop 7) := by decide +kernel
lemma fa361 : vz250 10 fc66 := (flink fc66 0 7 fa359 fa360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa358 : vz250 11 fb66 := shTransfer (p := vz250 11) shfb66 (@fstep 33554431 qz250 8 svfb66 (by decide +kernel) fa361)
abbrev fb67 := ((fc61.drop 10).take 1)
abbrev svfb67 : List St := [sx64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb67 : fb67 = svfb67 := by decide +kernel
abbrev fc67 := uz250 10 svfb67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa363 : vz250 10 ((fc67.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa364 : vz250 10 (fc67.drop 7) := by decide +kernel
lemma fa365 : vz250 10 fc67 := (flink fc67 0 7 fa363 fa364)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa362 : vz250 11 fb67 := shTransfer (p := vz250 11) shfb67 (@fstep 33554431 qz250 8 svfb67 (by decide +kernel) fa365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa366 : vz250 11 ((fc61.drop 11).take 2) := by decide +kernel
abbrev fb68 := ((fc61.drop 13).take 1)
abbrev svfb68 : List St := [sx65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb68 : fb68 = svfb68 := by decide +kernel
abbrev fc68 := uz250 10 svfb68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa368 : vz250 10 ((fc68.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa369 : vz250 10 (fc68.drop 10) := by decide +kernel
lemma fa370 : vz250 10 fc68 := (flink fc68 0 10 fa368 fa369)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa367 : vz250 11 fb68 := shTransfer (p := vz250 11) shfb68 (@fstep 33554431 qz250 8 svfb68 (by decide +kernel) fa370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa371 : vz250 11 (fc61.drop 14) := by decide +kernel
lemma fa372 : vz250 11 fc61 := (flink fc61 0 1 fa337 (flink fc61 1 1 fa341 (flink fc61 2 1 fa345 (flink fc61 3 1 fa346 (flink fc61 4 2 fa347 (flink fc61 6 1 fa348 (flink fc61 7 1 fa352 (flink fc61 8 1 fa353 (flink fc61 9 1 fa358 (flink fc61 10 1 fa362 (flink fc61 11 2 fa366 (flink fc61 13 1 fa367 fa371))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa336 : vz250 12 fb61 := shTransfer (p := vz250 12) shfb61 (@fstep 33554431 qz250 9 svfb61 (by decide +kernel) fa372)
abbrev fb69 := ((fc24.drop 14).take 1)
abbrev svfb69 : List St := [sx68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb69 : fb69 = svfb69 := by decide +kernel
abbrev fc69 := uz250 11 svfb69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa374 : vz250 11 ((fc69.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa375 : vz250 11 ((fc69.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa376 : vz250 11 ((fc69.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa377 : vz250 11 ((fc69.drop 4).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa378 : vz250 11 ((fc69.drop 6).take 1) := by decide +kernel
abbrev fb70 := ((fc69.drop 7).take 1)
abbrev svfb70 : List St := [sx67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb70 : fb70 = svfb70 := by decide +kernel
abbrev fc70 := uz250 10 svfb70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa380 : vz250 10 ((fc70.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa381 : vz250 10 (fc70.drop 9) := by decide +kernel
lemma fa382 : vz250 10 fc70 := (flink fc70 0 9 fa380 fa381)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa379 : vz250 11 fb70 := shTransfer (p := vz250 11) shfb70 (@fstep 33554431 qz250 8 svfb70 (by decide +kernel) fa382)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa383 : vz250 11 ((fc69.drop 8).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa384 : vz250 11 (fc69.drop 12) := by decide +kernel
lemma fa385 : vz250 11 fc69 := (flink fc69 0 2 fa374 (flink fc69 2 1 fa375 (flink fc69 3 1 fa376 (flink fc69 4 2 fa377 (flink fc69 6 1 fa378 (flink fc69 7 1 fa379 (flink fc69 8 4 fa383 fa384)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa373 : vz250 12 fb69 := shTransfer (p := vz250 12) shfb69 (@fstep 33554431 qz250 9 svfb69 (by decide +kernel) fa385)
abbrev fb71 := ((fc24.drop 15).take 1)
abbrev svfb71 : List St := [sx69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb71 : fb71 = svfb71 := by decide +kernel
abbrev fc71 := uz250 11 svfb71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa387 : vz250 11 ((fc71.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa388 : vz250 11 ((fc71.drop 7).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa389 : vz250 11 (fc71.drop 11) := by decide +kernel
lemma fa390 : vz250 11 fc71 := (flink fc71 0 7 fa387 (flink fc71 7 4 fa388 fa389))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa386 : vz250 12 fb71 := shTransfer (p := vz250 12) shfb71 (@fstep 33554431 qz250 9 svfb71 (by decide +kernel) fa390)
abbrev fb72 := ((fc24.drop 16).take 1)
abbrev svfb72 : List St := [sx70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb72 : fb72 = svfb72 := by decide +kernel
abbrev fc72 := uz250 11 svfb72
abbrev fb73 := ((fc72.drop 0).take 1)
abbrev svfb73 : List St := [sx50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb73 : fb73 = svfb73 := by decide +kernel
abbrev fc73 := uz250 10 svfb73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa393 : vz250 10 fc73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa392 : vz250 11 fb73 := shTransfer (p := vz250 11) shfb73 (@fstep 33554431 qz250 8 svfb73 (by decide +kernel) fa393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa394 : vz250 11 ((fc72.drop 1).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa395 : vz250 11 ((fc72.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa396 : vz250 11 ((fc72.drop 4).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa397 : vz250 11 ((fc72.drop 5).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa398 : vz250 11 (fc72.drop 8) := by decide +kernel
lemma fa399 : vz250 11 fc72 := (flink fc72 0 1 fa392 (flink fc72 1 2 fa394 (flink fc72 3 1 fa395 (flink fc72 4 1 fa396 (flink fc72 5 3 fa397 fa398)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa391 : vz250 12 fb72 := shTransfer (p := vz250 12) shfb72 (@fstep 33554431 qz250 9 svfb72 (by decide +kernel) fa399)
abbrev fb74 := ((fc24.drop 17).take 1)
abbrev svfb74 : List St := [sx71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb74 : fb74 = svfb74 := by decide +kernel
abbrev fc74 := uz250 11 svfb74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa401 : vz250 11 ((fc74.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa402 : vz250 11 (fc74.drop 7) := by decide +kernel
lemma fa403 : vz250 11 fc74 := (flink fc74 0 7 fa401 fa402)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa400 : vz250 12 fb74 := shTransfer (p := vz250 12) shfb74 (@fstep 33554431 qz250 9 svfb74 (by decide +kernel) fa403)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa404 : vz250 12 ((fc24.drop 18).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa405 : vz250 12 ((fc24.drop 19).take 1) := by decide +kernel
abbrev fb75 := ((fc24.drop 20).take 1)
abbrev svfb75 : List St := [sx73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb75 : fb75 = svfb75 := by decide +kernel
abbrev fc75 := uz250 11 svfb75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa407 : vz250 11 ((fc75.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa408 : vz250 11 ((fc75.drop 5).take 3) := by decide +kernel
abbrev fb76 := ((fc75.drop 8).take 1)
abbrev svfb76 : List St := [sx72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb76 : fb76 = svfb76 := by decide +kernel
abbrev fc76 := uz250 10 svfb76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa410 : vz250 10 ((fc76.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa411 : vz250 10 (fc76.drop 16) := by decide +kernel
lemma fa412 : vz250 10 fc76 := (flink fc76 0 16 fa410 fa411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa409 : vz250 11 fb76 := shTransfer (p := vz250 11) shfb76 (@fstep 33554431 qz250 8 svfb76 (by decide +kernel) fa412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa413 : vz250 11 (fc75.drop 9) := by decide +kernel
lemma fa414 : vz250 11 fc75 := (flink fc75 0 5 fa407 (flink fc75 5 3 fa408 (flink fc75 8 1 fa409 fa413)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa406 : vz250 12 fb75 := shTransfer (p := vz250 12) shfb75 (@fstep 33554431 qz250 9 svfb75 (by decide +kernel) fa414)
abbrev fb77 := ((fc24.drop 21).take 1)
abbrev svfb77 : List St := [sx76]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb77 : fb77 = svfb77 := by decide +kernel
abbrev fc77 := uz250 11 svfb77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa416 : vz250 11 ((fc77.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa417 : vz250 11 ((fc77.drop 1).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa418 : vz250 11 ((fc77.drop 4).take 4) := by decide +kernel
abbrev fb78 := ((fc77.drop 8).take 1)
abbrev svfb78 : List St := [sx74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb78 : fb78 = svfb78 := by decide +kernel
abbrev fc78 := uz250 10 svfb78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa420 : vz250 10 ((fc78.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa421 : vz250 10 (fc78.drop 7) := by decide +kernel
lemma fa422 : vz250 10 fc78 := (flink fc78 0 7 fa420 fa421)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa419 : vz250 11 fb78 := shTransfer (p := vz250 11) shfb78 (@fstep 33554431 qz250 8 svfb78 (by decide +kernel) fa422)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa423 : vz250 11 ((fc77.drop 9).take 2) := by decide +kernel
abbrev fb79 := ((fc77.drop 11).take 1)
abbrev svfb79 : List St := [sx75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb79 : fb79 = svfb79 := by decide +kernel
abbrev fc79 := uz250 10 svfb79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa425 : vz250 10 ((fc79.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa426 : vz250 10 ((fc79.drop 3).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa427 : vz250 10 (fc79.drop 15) := by decide +kernel
lemma fa428 : vz250 10 fc79 := (flink fc79 0 3 fa425 (flink fc79 3 12 fa426 fa427))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa424 : vz250 11 fb79 := shTransfer (p := vz250 11) shfb79 (@fstep 33554431 qz250 8 svfb79 (by decide +kernel) fa428)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa429 : vz250 11 ((fc77.drop 12).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa430 : vz250 11 (fc77.drop 18) := by decide +kernel
lemma fa431 : vz250 11 fc77 := (flink fc77 0 1 fa416 (flink fc77 1 3 fa417 (flink fc77 4 4 fa418 (flink fc77 8 1 fa419 (flink fc77 9 2 fa423 (flink fc77 11 1 fa424 (flink fc77 12 6 fa429 fa430)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa415 : vz250 12 fb77 := shTransfer (p := vz250 12) shfb77 (@fstep 33554431 qz250 9 svfb77 (by decide +kernel) fa431)
abbrev fb80 := ((fc24.drop 22).take 1)
abbrev svfb80 : List St := [sx78]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb80 : fb80 = svfb80 := by decide +kernel
abbrev fc80 := uz250 11 svfb80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa433 : vz250 11 ((fc80.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa434 : vz250 11 ((fc80.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa435 : vz250 11 ((fc80.drop 11).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa436 : vz250 11 ((fc80.drop 13).take 1) := by decide +kernel
abbrev fb81 := ((fc80.drop 14).take 1)
abbrev svfb81 : List St := [sx77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb81 : fb81 = svfb81 := by decide +kernel
abbrev fc81 := uz250 10 svfb81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa438 : vz250 10 ((fc81.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa439 : vz250 10 (fc81.drop 15) := by decide +kernel
lemma fa440 : vz250 10 fc81 := (flink fc81 0 15 fa438 fa439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa437 : vz250 11 fb81 := shTransfer (p := vz250 11) shfb81 (@fstep 33554431 qz250 8 svfb81 (by decide +kernel) fa440)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa441 : vz250 11 (fc80.drop 15) := by decide +kernel
lemma fa442 : vz250 11 fc80 := (flink fc80 0 8 fa433 (flink fc80 8 3 fa434 (flink fc80 11 2 fa435 (flink fc80 13 1 fa436 (flink fc80 14 1 fa437 fa441)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa432 : vz250 12 fb80 := shTransfer (p := vz250 12) shfb80 (@fstep 33554431 qz250 9 svfb80 (by decide +kernel) fa442)
abbrev fb82 := ((fc24.drop 23).take 1)
abbrev svfb82 : List St := [sx79]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb82 : fb82 = svfb82 := by decide +kernel
abbrev fc82 := uz250 11 svfb82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa444 : vz250 11 ((fc82.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa445 : vz250 11 (fc82.drop 12) := by decide +kernel
lemma fa446 : vz250 11 fc82 := (flink fc82 0 12 fa444 fa445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa443 : vz250 12 fb82 := shTransfer (p := vz250 12) shfb82 (@fstep 33554431 qz250 9 svfb82 (by decide +kernel) fa446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa447 : vz250 12 ((fc24.drop 24).take 1) := by decide +kernel
abbrev fb83 := ((fc24.drop 25).take 1)
abbrev svfb83 : List St := [sx80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb83 : fb83 = svfb83 := by decide +kernel
abbrev fc83 := uz250 11 svfb83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa449 : vz250 11 ((fc83.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa450 : vz250 11 (fc83.drop 10) := by decide +kernel
lemma fa451 : vz250 11 fc83 := (flink fc83 0 10 fa449 fa450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa448 : vz250 12 fb83 := shTransfer (p := vz250 12) shfb83 (@fstep 33554431 qz250 9 svfb83 (by decide +kernel) fa451)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa452 : vz250 12 ((fc24.drop 26).take 1) := by decide +kernel
abbrev fb84 := ((fc24.drop 27).take 1)
abbrev svfb84 : List St := [sx81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb84 : fb84 = svfb84 := by decide +kernel
abbrev fc84 := uz250 11 svfb84
abbrev fb85 := ((fc84.drop 0).take 1)
abbrev svfb85 : List St := [sx31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb85 : fb85 = svfb85 := by decide +kernel
abbrev fc85 := uz250 10 svfb85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa455 : vz250 10 ((fc85.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa456 : vz250 10 (fc85.drop 8) := by decide +kernel
lemma fa457 : vz250 10 fc85 := (flink fc85 0 8 fa455 fa456)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa454 : vz250 11 fb85 := shTransfer (p := vz250 11) shfb85 (@fstep 33554431 qz250 8 svfb85 (by decide +kernel) fa457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa458 : vz250 11 ((fc84.drop 1).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa459 : vz250 11 ((fc84.drop 7).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa460 : vz250 11 (fc84.drop 15) := by decide +kernel
lemma fa461 : vz250 11 fc84 := (flink fc84 0 1 fa454 (flink fc84 1 6 fa458 (flink fc84 7 8 fa459 fa460)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa453 : vz250 12 fb84 := shTransfer (p := vz250 12) shfb84 (@fstep 33554431 qz250 9 svfb84 (by decide +kernel) fa461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa462 : vz250 12 ((fc24.drop 28).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa463 : vz250 12 ((fc24.drop 29).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa464 : vz250 12 (fc24.drop 30) := by decide +kernel
lemma fa465 : vz250 12 fc24 := (flink fc24 0 1 fa120 (flink fc24 1 1 fa154 (flink fc24 2 1 fa166 (flink fc24 3 1 fa195 (flink fc24 4 1 fa212 (flink fc24 5 1 fa240 (flink fc24 6 1 fa272 (flink fc24 7 1 fa285 (flink fc24 8 1 fa299 (flink fc24 9 1 fa319 (flink fc24 10 1 fa327 (flink fc24 11 2 fa335 (flink fc24 13 1 fa336 (flink fc24 14 1 fa373 (flink fc24 15 1 fa386 (flink fc24 16 1 fa391 (flink fc24 17 1 fa400 (flink fc24 18 1 fa404 (flink fc24 19 1 fa405 (flink fc24 20 1 fa406 (flink fc24 21 1 fa415 (flink fc24 22 1 fa432 (flink fc24 23 1 fa443 (flink fc24 24 1 fa447 (flink fc24 25 1 fa448 (flink fc24 26 1 fa452 (flink fc24 27 1 fa453 (flink fc24 28 1 fa462 (flink fc24 29 1 fa463 fa464)))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa119 : vz250 13 fb24 := shTransfer (p := vz250 13) shfb24 (@fstep 33554431 qz250 10 svfb24 (by decide +kernel) fa465)
abbrev qy339 : List (ℕ × ℕ) := [(15855,8),(7347431,8),(15744480,8),(11545963,7),(13645229,7),(14694862,7),(15729135,7),(15744015,7),(7399,7),(7347207,7),(11627,6),(13741,6),(14798,6),(7340263,6),(7347424,6),(11545611,6),(14694848,6),(495,6),(15375,5),(6297798,5),(11534699,5),(11545952,5),(13645216,5),(231,5),(462,5)]
abbrev vy339 := fl 15744495 qy339
abbrev uy339 := fk 15744495 qy339
abbrev sw132 := packW 15 262143 54148955206583811 ((appendWord 73183493945819392 1) * 2^12) 0
abbrev sw133 := packW 480 68719214592 216595820826335244 ((appendWord 4 281474976714753) * 2^42) 0
abbrev sw134 := packW 15360 18014329790005248 866383283305340976 ((appendWord 17867064999940 4398046511105) * 2^36) 0
abbrev sw135 := packW 1049633 133956095 1443972138842234960 ((appendWord 1125899907891204 4398046511105) * 2^30) 0
abbrev sw136 := packW 2099266 9205357638345555456 649787462479005732 ((appendWord 17592186044416 4398046511105) * 2^24) 0
abbrev sw137 := packW 8397064 17979214137393152 4801207361650431242 (appendWord (1152921573326323777 * 2^14) 18295873486192704) 0
abbrev sx83 : St := ⟨0,(appendWord (appendWord 2263592 16395979659853456010) 4044661379629189153),[sw132,sw133,sw134,sw135,sw136,sw137]⟩
abbrev sw138 := packW 15728640 9205357638345293824 8086243977516515776 (appendWord (appendWord 66560 17867063951620) 1153202979583557633) 0
abbrev sx84 : St := ⟨0,(appendWord (appendWord 2263592 16468019661705355654) 2891458468765108256),[sw132,sw133,sw138,sw135,sw136,sw137]⟩
abbrev sx85 : St := ⟨0,(appendWord (appendWord 2197032 16395979385042657670) 2909477196601624608),[sw132,sw134,sw138,sw135,sw136,sw137]⟩
abbrev sx86 : St := ⟨0,(appendWord (appendWord 2197049 2560903741803356550) 2891458400045635616),[sw133,sw134,sw138,sw135,sw136,sw137]⟩
abbrev sx87 : St := ⟨0,(appendWord (appendWord 2197032 16395961792789504390) 2891458400045631520),[sw132,sw133,sw134,sw138,sw135,sw136,sw137]⟩
abbrev ey339 : List St := [sx83,sx84,sx85,sx86,sx87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy339 : rootsFor 15744495 9 qy339 (inpA 895) [] = ey339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa466 : vy339 9 ((ey339.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa467 : vy339 9 (ey339.drop 3) := by decide +kernel
lemma fa468 : vy339 9 ey339 := (flink ey339 0 3 fa466 fa467)
abbrev qz267 : List (ℕ × ℕ) := [(33522687,11),(777975,10),(980925,10),(1048575,11),(15744495,10),(24894487,10),(24895223,11),(31389629,11),(32538623,11),(507375,9),(1016831,9),(16220655,9),(16236015,10),(24871671,9),(31488990,9),(32441310,9),(32472030,10),(33553439,10),(33554400,10),(32767,9),(22730421,9),(23812822,9),(24140823,8),(24141559,9),(24870935,8),(31488960,8),(32441280,8),(32538592,9),(913275,9),(1014750,8),(1048544,8),(7576807,8),(14071213,8),(16235535,8),(16236000,8),(24895200,8),(29223963,9),(29224800,9),(29224827,10),(30307228,8)]
abbrev vz267 := fl 33554431 qz267
abbrev uz267 := fk 33554431 qz267
abbrev sw139 := packW 31 549755813887 maskWord194 ((appendWord 1126179079717120 18300271532703745) * 2^108) 0
abbrev sw140 := packW 992 0x3fffffffff8000000000 maskWord137 ((appendWord ((appendWord 1125904201809920 4399120252929) * 2^8) 1) * 2^30) 0
abbrev sw141 := packW 31744 (67108863 * 2^78) maskWord162 (appendWord (appendWord 268500992 67125252) 1152921504606846977) 0
abbrev sw142 := packW 1015808 (549755813887 * 2^104) maskWord140 ((appendWord (281543713226753 * 2^26) 1152921504623624193) * 2^24) 0
abbrev sw143 := packW 32505856 (8191 * 2^143) ((appendWord (appendWord 491580 135124483509043230) 67562241754521615) * 2^9) (appendWord ((appendWord 4 1170935903116328961) * 2^50) 1170935903116595264) 0
abbrev sw144 := packW 1082401 (appendWord 9006099743113216 4503049871564799) maskWord143 ((appendWord (appendWord 4194304 67109124) 4398046515265) * 2^84) 0
abbrev sw145 := packW 2164802 ((appendWord (8191 * 2^66) 8191) * 2^13) maskWord146 ((appendWord ((appendWord 1125899906842880 1) * 2^44) 1073741825) * 2^12) 0
abbrev sw146 := packW 8659208 (4503049871564799 * 2^91) maskWord149 (appendWord ((appendWord (appendWord 16 17592186044420) 1171221776139550721) * 2^14) 69793218624) 0
abbrev sw147 := packW 17318416 0x3ffe0000007ffc000000 maskWord151 ((appendWord (266305 * 2^98) 285874096963585) * 2^24) 0
abbrev sx88 : St := ⟨0,(appendWord (appendWord (appendWord 151907130288290 9955385673120843288) 7027331075698876806) 1756546826091235360),[sw139,sw140,sw141,sw142,sw143,sw144,sw145,sw146,sw147]⟩
abbrev ez267 : List St := [sx88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz267 : rootsFor 33554431 12 qz267 (inpA 895) [32505856,1015808,31744,992,31] = ez267 := by decide +kernel
abbrev fb86 := ez267
abbrev svfb86 : List St := [sx88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb86 : fb86 = svfb86 := by decide +kernel
abbrev fc86 := uz267 11 svfb86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa470 : vz267 11 ((fc86.drop 0).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa471 : vz267 11 ((fc86.drop 4).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa472 : vz267 11 ((fc86.drop 7).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa473 : vz267 11 ((fc86.drop 10).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa474 : vz267 11 ((fc86.drop 12).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa475 : vz267 11 ((fc86.drop 15).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa476 : vz267 11 (fc86.drop 20) := by decide +kernel
lemma fa477 : vz267 11 fc86 := (flink fc86 0 4 fa470 (flink fc86 4 3 fa471 (flink fc86 7 3 fa472 (flink fc86 10 2 fa473 (flink fc86 12 3 fa474 (flink fc86 15 5 fa475 fa476))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa469 : vz267 12 fb86 := shTransfer (p := vz267 12) shfb86 (@fstep 33554431 qz267 9 svfb86 (by decide +kernel) fa477)
abbrev qo32538623k9 : List (ℕ × ℕ) := [(32538592,7),(32537631,7),(32506879,7),(32767,8),(31488990,9),(30439357,8),(28340091,7),(24141559,8)]
abbrev vo32538623k9 := fl 32538623 qo32538623k9
abbrev uo32538623k9 := fk 32538623 qo32538623k9
abbrev sw148 := packW 31 8589934591 maskWord69 1 0
abbrev sw149 := packW 992 73786976286248271872 (appendWord 201424944 432556773589671948) 64 0
abbrev sw150 := packW 31744 (4194303 * 2^66) (appendWord 1879966144 4037196553503604848) 4096 0
abbrev sw151 := packW 2099266 ((appendWord 16769024 2047) * 2^11) (appendWord 604274832 1297670320769015844) 1073741824 0
abbrev sw152 := packW 4198532 0x1ffc007ff00000000000 (appendWord 4313850884 9263924234378807553) 68719476736 0
abbrev sw153 := packW 8397064 (2047 * 2^77) (appendWord 8761985065 369475577441178122) 4398046511104 0
abbrev sx89 : St := ⟨0,143040136484961,[sw148,sw149,sw150,sw151,sw152,sw153]⟩
abbrev sw154 := packW 32505856 (2047 * 2^88) (appendWord 32227991043 13868851553218856832) 262144 0
abbrev sx90 : St := ⟨0,143040136226913,[sw148,sw149,sw154,sw151,sw152,sw153]⟩
abbrev sx91 : St := ⟨0,143040136222881,[sw148,sw150,sw154,sw151,sw152,sw153]⟩
abbrev sx92 : St := ⟨0,143040136222818,[sw149,sw150,sw154,sw151,sw152,sw153]⟩
abbrev sx93 : St := ⟨0,143040136222817,[sw148,sw149,sw150,sw154,sw151,sw152,sw153]⟩
abbrev sw155 := packW 16794128 73750947506404982784 (appendWord 18262528258 2324992658044486720) 0 0
abbrev sx94 : St := ⟨0,143040136484961,[sw148,sw149,sw150,sw151,sw152,sw153,sw155]⟩
abbrev sx95 : St := ⟨0,143040136226913,[sw148,sw149,sw154,sw151,sw152,sw153,sw155]⟩
abbrev sx96 : St := ⟨0,143040136222881,[sw148,sw150,sw154,sw151,sw152,sw153,sw155]⟩
abbrev sx97 : St := ⟨0,143040136222818,[sw149,sw150,sw154,sw151,sw152,sw153,sw155]⟩
abbrev sx98 : St := ⟨0,143040136222817,[sw148,sw149,sw150,sw154,sw151,sw152,sw153,sw155]⟩
abbrev eo32538623k9 : List St := [sx89,sx90,sx91,sx92,sx93,sx94,sx95,sx96,sx97,sx98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma sho32538623k9 : rootsFor 32538623 9 qo32538623k9 (inpA 1023) [] = eo32538623k9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa478 : vo32538623k9 9 ((eo32538623k9.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa479 : vo32538623k9 9 ((eo32538623k9.drop 2).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa480 : vo32538623k9 9 (eo32538623k9.drop 4) := by decide +kernel
lemma fa481 : vo32538623k9 9 eo32538623k9 := (flink eo32538623k9 0 2 fa478 (flink eo32538623k9 2 2 fa479 fa480))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11627_5 : SubRefute 11627 5 :=
  proveMask 8227 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_7347424_5 : SubRefute 7347424 5 :=
  moveMask 18705 18130 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7399_5 : SubRefute 7399 5 :=
  proveMask 4259 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_7340263_5 : SubRefute 7340263 5 :=
  moveMask 18697 18064 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7347431_7 : SubRefute 7347431 7 :=
  proveMask 2101411 68719476735 133152 137313 [(7347424,6),(7340263,6),(7399,6)] (bc ub_7347424_5 (bc ub_7340263_5 (bc ub_7399_5 ball_nil))) (by decide +kernel)
lemma ub_23790294_7 : SubRefute 23790294 7 :=
  moveMask 18120 18572 false ub_7347431_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y132 : X 236551 895 6 := xx ee (by decide +kernel)
lemma y134 : X 709653 895 6 := moveCond 18056 18592 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y146 : X 22197 895 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y147 : X 710325 895 7 := xx (cc y134 (cc y146 ee)) (by decide +kernel)
lemma y37 : X 754423 990 7 := moveCond 18578 18577 true y147 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y29 : X 7569415 990 6 := xx ee (by decide +kernel)
lemma y30 : X 7340263 990 6 := moveCond 18128 18056 false y29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y36 : X 7569639 990 7 := xx (cc y30 ee) (by decide +kernel)
lemma ub_20546144_5 : SubRefute 20546144 5 :=
  moveMask 18201 18592 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y34 : X 3244131 990 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y33 : X 20545555 991 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_229607_4 : SubRefute 229607 4 :=
  proveMask 164003 262143 0 0 [] ball_nil (by decide +kernel)
lemma ub_19923571_4 : SubRefute 19923571 4 :=
  moveMask 18569 18720 true ub_229607_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y35 : X 20546163 990 7 := xx (uu ub_20546144_5 (cc y34 (ss y33 (by decide) (uu ub_19923571_4 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y32 : X 24870935 990 7 := xx (cc y29 ee) (by decide +kernel)
lemma y31 : X 721622 1022 6 := moveCond 18578 18137 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y38 : X 24871671 990 9 := xx (uu ub_23790294_7 (cc y37 (cc y36 (cc y35 (cc y32 (ss y31 (by decide) (cc y30 (cc y29 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z98 : E 33522687 990 10 [] := zz (cc y38 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22550_3 : SubRefute 22550 3 :=
  proveMask 4114 511 0 0 [] ball_nil (by decide +kernel)
lemma ub_6297792_3 : SubRefute 6297792 3 :=
  moveMask 18066 18184 true ub_22550_3 (by decide +kernel)
lemma ub_23069376_3 : SubRefute 23069376 3 :=
  moveMask 18697 18064 false ub_22550_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y90 : X 18874944 1007 3 := xx ee (by decide +kernel)
lemma y94 : X 6291648 1007 3 := moveCond 18056 18632 false y90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y197 : X 23091904 943 7 := xx (uu ub_6297792_3 (uu ub_23069376_3 (ss y94 (by decide) (ss y90 (by decide) ee)))) (by decide +kernel)
lemma y39 : X 459214 958 7 := moveCond 18640 18642 true y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z99 : E 33522687 958 10 [1082401] := zz (cc y39 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y265 : X 5285 895 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y266 : X 7399 894 7 := xx (ss y265 (by decide) ee) (by decide +kernel)
lemma y40 : X 721622 894 7 := moveCond 18120 18572 false y266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z100 : E 33522687 894 10 [2164802,1082401] := zz (cc y40 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y167 : X 23091904 1007 6 := xx (uu ub_6297792_3 (uu ub_23069376_3 (cc y94 (cc y90 ee)))) (by decide +kernel)
lemma y178 : X 7347424 1007 6 := moveCond 18056 18571 false y167 (by decide +kernel)
lemma y164 : X 14694848 1007 6 := moveCond 18064 18568 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y80 : X 28115776 1015 5 := xx ee (by decide +kernel)
lemma y184 : X 11545952 1007 5 := moveCond 18640 18706 false y80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11534699_4 : SubRefute 11534699 4 :=
  proveMask 2097187 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_13645216_4 : SubRefute 13645216 4 :=
  moveMask 18578 18577 true ub_11534699_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y23 : X 10813760 1007 4 := xx ee (by decide +kernel)
lemma y183 : X 3148896 1007 4 := moveCond 18128 18122 false y23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y77 : X 10813450 1015 4 := xx ee (by decide +kernel)
lemma y171 : X 6297792 1007 4 := moveCond 18633 18128 false y77 (by decide +kernel)
lemma y170 : X 10496320 1007 4 := moveCond 18120 18056 false y23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y95 : X 32440320 1007 4 := xx ee (by decide +kernel)
lemma y210 : X 15729120 1007 4 := moveCond 18128 18700 false y95 (by decide +kernel)
lemma y209 : X 15744000 1007 4 := moveCond 18120 18060 false y95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_13728_3 : SubRefute 13728 3 :=
  proveMask 12448 255 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_15840_3 : SubRefute 15840 3 :=
  proveMask 12448 65535 0 0 [] ball_nil (by decide +kernel)
lemma ub_7340256_3 : SubRefute 7340256 3 :=
  moveMask 18697 18651 false ub_22550_3 (by decide +kernel)
lemma ub_14694400_3 : SubRefute 14694400 3 :=
  moveMask 18706 18576 false ub_22550_3 (by decide +kernel)
lemma y208 : X 3145824 1007 3 := moveCond 18056 18634 false y90 (by decide +kernel)
lemma y169 : X 6297600 1007 3 := moveCond 18064 18632 false y90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y87 : X 28114944 1007 3 := xx ee (by decide +kernel)
lemma y207 : X 7347200 1007 3 := moveCond 18120 18699 false y87 (by decide +kernel)
lemma y168 : X 10496000 1007 3 := moveCond 18064 18568 false y90 (by decide +kernel)
lemma y206 : X 11534688 1007 3 := moveCond 18128 18698 false y87 (by decide +kernel)
lemma y205 : X 11545600 1007 3 := moveCond 18120 18186 false y87 (by decide +kernel)
lemma y91 : X 14680512 1007 3 := moveCond 18128 18696 false y87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_9504_2 : SubRefute 9504 2 :=
  proveMask 8224 15 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11616_2 : SubRefute 11616 2 :=
  proveMask 8224 255 0 0 [] ball_nil (by decide +kernel)
lemma ub_9446688_2 : SubRefute 9446688 2 :=
  moveMask 18121 18721 true ub_11616_2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7392_1 : SubRefute 7392 1 :=
  proveMask 4256 511 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y211 : X 15744480 1007 8 := xx (cc y178 (cc y164 (cc y184 (uu ub_13645216_4 (cc y183 (cc y171 (cc y170 (cc y210 (cc y209 (uu ub_13728_3 (uu ub_15840_3 (uu ub_7340256_3 (uu ub_14694400_3 (cc y208 (cc y94 (cc y169 (cc y207 (cc y168 (cc y206 (cc y205 (cc y91 (uu ub_9504_2 (uu ub_11616_2 (uu ub_9446688_2 (uu ub_7392_1 ee))))))))))))))))))))))))) (by decide +kernel)
lemma y43 : X 28115802 766 8 := moveCond 18720 18649 true y211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z101 : E 33522687 766 10 [4329604,2164802,1082401] := zz (cc y43 ee) (by decide +kernel)
lemma y55 : X 721622 893 6 := moveCond 18128 18572 false y132 (by decide +kernel)
lemma y54 : X 918428 893 6 := moveCond 18193 18146 false y29 (by decide +kernel)
lemma ub_459214_5 : SubRefute 459214 5 :=
  moveMask 18123 18074 false ub_11627_5 (by decide +kernel)
lemma ub_852826_5 : SubRefute 852826 5 :=
  moveMask 18120 18188 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y338 : X 495 895 5 := xx ee (by decide +kernel)
lemma y53 : X 990 893 5 := moveCond 18056 18060 false y338 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y52 : X 984000 893 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_15375_4 : SubRefute 15375 4 :=
  proveMask 12291 65535 0 0 [] ball_nil (by decide +kernel)
lemma ub_983070_4 : SubRefute 983070 4 :=
  moveMask 18120 18081 false ub_15375_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y51 : X 462 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y56 : X 984030 893 8 := xx (cc y55 (cc y54 (uu ub_459214_5 (uu ub_852826_5 (cc y53 (cc y52 (uu ub_983070_4 (cc y51 ee)))))))) (by decide +kernel)
lemma y45 : X 23790294 510 8 := moveCond 18594 18586 true y56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z102 : E 33522687 510 10 [8659208,4329604,2164802,1082401] := zz (cc y45 ee) (by decide +kernel)
lemma ub_984030_7 : SubRefute 984030 7 :=
  moveMask 18644 18121 true ub_7347431_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_439725_6 : SubRefute 439725 6 :=
  proveMask 438433 4294967295 0 0 [] ball_nil (by decide +kernel)
lemma ub_951229_6 : SubRefute 951229 6 :=
  moveMask 18195 18067 true ub_439725_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_492015_6 : SubRefute 492015 6 :=
  proveMask 426147 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_885627_6 : SubRefute 885627 6 :=
  moveMask 18059 18200 false ub_492015_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1016831_8 : SubRefute 1016831 8 :=
  proveMask 426675 18014398509481983 8521760 8788064 [(984030,8),(951229,7),(885627,7),(492015,7)] (bc ub_984030_7 (bc ub_951229_6 (bc ub_885627_6 (bc ub_492015_6 ball_nil)))) (by decide +kernel)
lemma y0 : X 844825 990 6 := moveCond 18187 18131 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : E 913275 990 8 [] := zz (cc y0 ee) (by decide +kernel)
lemma y1 : X 371723 958 6 := moveCond 18067 18131 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1 : E 913275 958 8 [1082401] := zz (cc y1 ee) (by decide +kernel)
lemma y2 : X 11627 766 6 := moveCond 18578 18643 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2 : E 913275 766 8 [2164802,1082401] := zz (cc y2 ee) (by decide +kernel)
lemma y3 : X 844825 510 6 := moveCond 18187 18131 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3 : E 913275 510 8 [8659208,2164802,1082401] := zz (cc y3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : E 913275 1022 8 [17318416,8659208,2164802,1082401] := zz ee (by decide +kernel)
lemma z5 : E 913275 1022 8 [8659208,2164802,1082401] := rsplit 17318416 (by decide) z3 z4
lemma z6 : E 913275 1022 8 [2164802,1082401] := rsplit 8659208 (by decide) z2 z5
lemma z7 : E 913275 1022 8 [1082401] := rsplit 2164802 (by decide) z1 z6
lemma z8 : E 913275 1022 8 [] := rsplit 1082401 (by decide) z0 z7
lemma y4 : X 845600 989 6 := moveCond 18187 18067 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9 : E 913275 989 8 [31] := zz (cc y4 ee) (by decide +kernel)
lemma ub_27482_5 : SubRefute 27482 5 :=
  moveMask 18056 18188 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_372075_6 : SubRefute 372075 6 :=
  proveMask 303139 68719476735 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : E 913275 957 8 [1082401,31] := zz (uu ub_11627_5 (uu ub_27482_5 (uu ub_372075_6 (uu ub_852826_5 ee)))) (by decide +kernel)
lemma y5 : X 11627 765 6 := moveCond 18578 18643 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11 : E 913275 765 8 [2164802,1082401,31] := zz (cc y5 ee) (by decide +kernel)
lemma y6 : X 845600 509 6 := moveCond 18187 18067 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12 : E 913275 509 8 [8659208,2164802,1082401,31] := zz (cc y6 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13 : E 913275 1021 8 [17318416,8659208,2164802,1082401,31] := zz ee (by decide +kernel)
lemma z14 : E 913275 1021 8 [8659208,2164802,1082401,31] := rsplit 17318416 (by decide) z12 z13
lemma z15 : E 913275 1021 8 [2164802,1082401,31] := rsplit 8659208 (by decide) z11 z14
lemma z16 : E 913275 1021 8 [1082401,31] := rsplit 2164802 (by decide) z10 z15
lemma z17 : E 913275 1021 8 [31] := rsplit 1082401 (by decide) z9 z16
lemma y7 : X 11627 987 6 := moveCond 18651 18586 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z18 : E 913275 987 8 [992,31] := zz (cc y7 ee) (by decide +kernel)
lemma y8 : X 27482 955 6 := moveCond 18651 18712 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19 : E 913275 955 8 [1082401,992,31] := zz (cc y8 ee) (by decide +kernel)
lemma y9 : X 371723 763 6 := moveCond 18056 18120 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : E 913275 763 8 [2164802,1082401,992,31] := zz (cc y9 ee) (by decide +kernel)
lemma y10 : X 27482 507 6 := moveCond 18651 18712 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z21 : E 913275 507 8 [8659208,2164802,1082401,992,31] := zz (cc y10 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : E 913275 1019 8 [17318416,8659208,2164802,1082401,992,31] := zz ee (by decide +kernel)
lemma z23 : E 913275 1019 8 [8659208,2164802,1082401,992,31] := rsplit 17318416 (by decide) z21 z22
lemma z24 : E 913275 1019 8 [2164802,1082401,992,31] := rsplit 8659208 (by decide) z20 z23
lemma z25 : E 913275 1019 8 [1082401,992,31] := rsplit 2164802 (by decide) z19 z24
lemma z26 : E 913275 1019 8 [992,31] := rsplit 1082401 (by decide) z18 z25
lemma y11 : X 371723 983 6 := moveCond 18192 18075 true y29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z27 : E 913275 983 8 [31744,992,31] := zz (cc y11 ee) (by decide +kernel)
lemma y12 : X 852826 951 6 := moveCond 18578 18712 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28 : E 913275 951 8 [1082401,31744,992,31] := zz (cc y12 ee) (by decide +kernel)
lemma y13 : X 371723 759 6 := moveCond 18056 18120 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : E 913275 759 8 [2164802,1082401,31744,992,31] := zz (cc y13 ee) (by decide +kernel)
lemma y14 : X 852826 503 6 := moveCond 18578 18712 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30 : E 913275 503 8 [8659208,2164802,1082401,31744,992,31] := zz (cc y14 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z31 : E 913275 1015 8 [17318416,8659208,2164802,1082401,31744,992,31] := zz ee (by decide +kernel)
lemma z32 : E 913275 1015 8 [8659208,2164802,1082401,31744,992,31] := rsplit 17318416 (by decide) z30 z31
lemma z33 : E 913275 1015 8 [2164802,1082401,31744,992,31] := rsplit 8659208 (by decide) z29 z32
lemma z34 : E 913275 1015 8 [1082401,31744,992,31] := rsplit 2164802 (by decide) z28 z33
lemma z35 : E 913275 1015 8 [31744,992,31] := rsplit 1082401 (by decide) z27 z34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36 : E 913275 991 8 [1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z37 : E 913275 959 8 [1082401,1015808,31744,992,31] := zz (uu ub_11627_5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38 : E 913275 767 8 [2164802,1082401,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z39 : E 913275 511 8 [8659208,2164802,1082401,1015808,31744,992,31] := zz ee (by decide +kernel)
lemma ub_371723_5 : SubRefute 371723 5 :=
  moveMask 18072 18120 false ub_7399_5 (by decide +kernel)
lemma ub_844825_5 : SubRefute 844825 5 :=
  moveMask 18072 18656 false ub_7399_5 (by decide +kernel)
lemma ub_845600_5 : SubRefute 845600 5 :=
  moveMask 18073 18656 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_30653_6 : SubRefute 30653 6 :=
  proveMask 12977 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_845625_6 : SubRefute 845625 6 :=
  moveMask 18660 18144 true ub_30653_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40 : E 913275 1023 8 [17318416,8659208,2164802,1082401,1015808,31744,992,31] := zz (uu ub_11627_5 (uu ub_27482_5 (uu ub_371723_5 (uu ub_372075_6 (uu ub_844825_5 (uu ub_845600_5 (uu ub_845625_6 (uu ub_852826_5 ee)))))))) (by decide +kernel)
lemma z41 : E 913275 1023 8 [8659208,2164802,1082401,1015808,31744,992,31] := rsplit 17318416 (by decide) z39 z40
lemma z42 : E 913275 1023 8 [2164802,1082401,1015808,31744,992,31] := rsplit 8659208 (by decide) z38 z41
lemma z43 : E 913275 1023 8 [1082401,1015808,31744,992,31] := rsplit 2164802 (by decide) z37 z42
lemma z44 : E 913275 1023 8 [1015808,31744,992,31] := rsplit 1082401 (by decide) z36 z43
lemma z45 : E 913275 1023 8 [31744,992,31] := rsplit 1015808 (by decide) z35 z44
lemma z46 : E 913275 1023 8 [992,31] := rsplit 31744 (by decide) z26 z45
lemma z47 : E 913275 1023 8 [31] := rsplit 992 (by decide) z17 z46
lemma z48 : E 913275 1023 8 [] := rsplit 31 (by decide) z8 z47
lemma ub_913275_8 : SubRefute 913275 8 := subRefute_of_all (subFromRoot z48)
lemma ub_16220655_8 : SubRefute 16220655 8 :=
  moveMask 18187 18200 false ub_913275_8 (by decide +kernel)
lemma ub_506895_6 : SubRefute 506895 6 :=
  moveMask 18074 18594 false ub_30653_6 (by decide +kernel)
lemma ub_15855_7 : SubRefute 15855 7 :=
  moveMask 18640 18057 true ub_7347431_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_507375_8 : SubRefute 507375 8 :=
  proveMask 438435 9223372036854775807 8521760 8783969 [(506895,7),(492015,7),(15855,8),(439725,7)] (bc ub_506895_6 (bc ub_492015_6 (bc ub_15855_7 (bc ub_439725_6 ball_nil)))) (by decide +kernel)
lemma ub_24871671_8 : SubRefute 24871671 8 :=
  moveMask 18593 18208 true ub_507375_8 (by decide +kernel)
lemma ub_31710_7 : SubRefute 31710 7 :=
  moveMask 18644 18057 true ub_7347431_7 (by decide +kernel)
lemma ub_23091926_7 : SubRefute 23091926 7 :=
  moveMask 18056 18572 false ub_7347431_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_31488990_8 : SubRefute 31488990 8 :=
  proveMask 2110098 9223372036854775807 2080 2080 [(31710,8),(23091926,8)] (bc ub_31710_7 (bc ub_23091926_7 ball_nil)) (by decide +kernel)
lemma ub_32441310_8 : SubRefute 32441310 8 :=
  moveMask 18120 18056 false ub_31488990_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z103 : E 33522687 1022 10 [17318416,8659208,4329604,2164802,1082401] := zz (uu ub_984030_7 (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_32441310_8 (cc y31 (uu ub_459214_5 ee)))))))) (by decide +kernel)
lemma z104 : E 33522687 1022 10 [8659208,4329604,2164802,1082401] := rsplit 17318416 (by decide) z102 z103
lemma z105 : E 33522687 1022 10 [4329604,2164802,1082401] := rsplit 8659208 (by decide) z101 z104
lemma z106 : E 33522687 1022 10 [2164802,1082401] := rsplit 4329604 (by decide) z100 z105
lemma z107 : E 33522687 1022 10 [1082401] := rsplit 2164802 (by decide) z99 z106
lemma z108 : E 33522687 1022 10 [] := rsplit 1082401 (by decide) z98 z107
lemma y48 : X 7340263 989 6 := moveCond 18073 18720 true y132 (by decide +kernel)
lemma y123 : X 918428 511 6 := moveCond 18131 18714 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y124 : X 30278556 511 7 := xx (cc y123 ee) (by decide +kernel)
lemma y49 : X 15729135 989 7 := moveCond 18706 18586 true y124 (by decide +kernel)
lemma ub_11895136_5 : SubRefute 11895136 5 :=
  moveMask 18187 18072 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y104 : X 29197152 991 7 := xx (uu ub_11895136_5 (uu ub_20546144_5 ee)) (by decide +kernel)
lemma y46 : X 29197152 989 7 := moveCond 18056 18056 false y104 (by decide +kernel)
lemma ub_11895147_6 : SubRefute 11895147 6 :=
  moveMask 18187 18072 false ub_372075_6 (by decide +kernel)
lemma ub_20546163_6 : SubRefute 20546163 6 :=
  moveMask 18593 18208 true ub_492015_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y105 : X 29197179 991 8 := xx (cc y104 (uu ub_885627_6 (uu ub_11895147_6 (uu ub_20546163_6 ee)))) (by decide +kernel)
lemma y47 : X 29197179 989 8 := moveCond 18056 18056 false y105 (by decide +kernel)
lemma ub_754423_6 : SubRefute 754423 6 :=
  moveMask 18593 18064 true ub_439725_6 (by decide +kernel)
lemma ub_7569639_6 : SubRefute 7569639 6 :=
  moveMask 18066 18577 true ub_30653_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z109 : E 33522687 989 10 [31] := zz (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_24871671_8 (cc y48 (cc y49 (cc y46 (cc y47 (uu ub_492015_6 (uu ub_754423_6 (uu ub_885627_6 (uu ub_951229_6 (uu ub_984030_7 (uu ub_7569639_6 (uu ub_11895136_5 (uu ub_11895147_6 ee))))))))))))))) (by decide +kernel)
lemma y50 : X 7340263 957 7 := moveCond 18697 18064 false y266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z110 : E 33522687 957 10 [1082401,31] := zz (cc y50 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z111 : E 33522687 893 10 [2164802,1082401,31] := zz (cc y56 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y173 : X 27290432 495 7 := xx (ss y90 (by decide) ee) (by decide +kernel)
lemma y57 : X 28115776 765 7 := moveCond 18720 18584 true y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z112 : E 33522687 765 10 [4329604,2164802,1082401,31] := zz (cc y57 ee) (by decide +kernel)
lemma y60 : X 23790294 509 8 := moveCond 18721 18210 true y56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z113 : E 33522687 509 10 [8659208,4329604,2164802,1082401,31] := zz (cc y60 ee) (by decide +kernel)
lemma y61 : X 7340263 1021 6 := moveCond 18073 18720 true y132 (by decide +kernel)
lemma y62 : X 15729135 1021 7 := moveCond 18706 18586 true y124 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z114 : E 33522687 1021 10 [17318416,8659208,4329604,2164802,1082401,31] := zz (uu ub_984030_7 (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_32441310_8 (cc y61 (cc y62 ee)))))))) (by decide +kernel)
lemma z115 : E 33522687 1021 10 [8659208,4329604,2164802,1082401,31] := rsplit 17318416 (by decide) z113 z114
lemma z116 : E 33522687 1021 10 [4329604,2164802,1082401,31] := rsplit 8659208 (by decide) z112 z115
lemma z117 : E 33522687 1021 10 [2164802,1082401,31] := rsplit 4329604 (by decide) z111 z116
lemma z118 : E 33522687 1021 10 [1082401,31] := rsplit 2164802 (by decide) z110 z117
lemma z119 : E 33522687 1021 10 [31] := rsplit 1082401 (by decide) z109 z118
lemma y69 : X 492015 983 7 := moveCond 18192 18587 true y35 (by decide +kernel)
lemma y106 : X 7569415 959 6 := moveCond 18187 18064 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y112 : X 24870935 959 7 := xx (cc y106 ee) (by decide +kernel)
lemma y66 : X 11895147 983 7 := moveCond 18704 18712 true y112 (by decide +kernel)
lemma y63 : X 11894795 983 6 := moveCond 18129 18656 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y65 : X 16220175 983 7 := xx (cc y63 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_879450_6 : SubRefute 879450 6 :=
  proveMask 270866 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_15139278_6 : SubRefute 15139278 6 :=
  moveMask 18635 18200 false ub_879450_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_13645229_6 : SubRefute 13645229 6 :=
  proveMask 12449 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_15729135_6 : SubRefute 15729135 6 :=
  moveMask 18578 18577 true ub_13645229_6 (by decide +kernel)
lemma y64 : X 7569415 983 6 := moveCond 18073 18656 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y70 : X 16220655 983 9 := xx (cc y69 (cc y66 (cc y65 (uu ub_7569639_6 (uu ub_15139278_6 (uu ub_15729135_6 (cc y64 (cc y63 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z120 : E 33522687 983 10 [992,31] := zz (cc y70 ee) (by decide +kernel)
lemma y71 : X 11894795 951 7 := moveCond 18203 18136 false y266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z121 : E 33522687 951 10 [1082401,992,31] := zz (cc y71 ee) (by decide +kernel)
lemma y72 : X 23789590 887 7 := moveCond 18184 18137 true y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z122 : E 33522687 887 10 [2164802,1082401,992,31] := zz (cc y72 ee) (by decide +kernel)
lemma y73 : X 852826 759 7 := moveCond 18578 18712 false y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z123 : E 33522687 759 10 [4329604,2164802,1082401,992,31] := zz (cc y73 ee) (by decide +kernel)
lemma y22 : X 28115776 503 7 := moveCond 18696 18072 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z124 : E 33522687 503 10 [8659208,4329604,2164802,1082401,992,31] := zz (cc y22 ee) (by decide +kernel)
lemma y84 : X 852826 1015 6 := moveCond 18578 18712 false y167 (by decide +kernel)
lemma y83 : X 28114970 1015 6 := moveCond 18697 18136 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y81 : X 25953048 1015 5 := xx ee (by decide +kernel)
lemma y82 : X 10813770 1015 5 := moveCond 18080 18192 false y81 (by decide +kernel)
lemma ub_27263834_4 : SubRefute 27263834 4 :=
  moveMask 18056 18188 false ub_11534699_4 (by decide +kernel)
lemma y79 : X 328010 1015 4 := moveCond 18698 18072 false y23 (by decide +kernel)
lemma y78 : X 787224 1015 4 := moveCond 18192 18208 false y77 (by decide +kernel)
lemma y76 : X 10813760 1015 4 := moveCond 18568 18072 false y23 (by decide +kernel)
lemma y75 : X 25952280 1015 4 := moveCond 18593 18648 false y23 (by decide +kernel)
lemma y74 : X 25953024 1015 4 := moveCond 18592 18648 false y23 (by decide +kernel)
lemma ub_851994_3 : SubRefute 851994 3 :=
  moveMask 18120 18120 false ub_22550_3 (by decide +kernel)
lemma ub_18874962_3 : SubRefute 18874962 3 :=
  moveMask 18696 18708 true ub_13728_3 (by decide +kernel)
lemma ub_19464786_3 : SubRefute 19464786 3 :=
  moveMask 18696 18204 true ub_15840_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y85 : X 28115802 1015 8 := xx (cc y84 (cc y83 (cc y82 (cc y81 (cc y80 (uu ub_27263834_4 (cc y79 (cc y78 (cc y77 (cc y76 (cc y75 (cc y74 (uu ub_851994_3 (uu ub_18874962_3 (uu ub_19464786_3 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z125 : E 33522687 1015 10 [17318416,8659208,4329604,2164802,1082401,992,31] := zz (cc y85 ee) (by decide +kernel)
lemma z126 : E 33522687 1015 10 [8659208,4329604,2164802,1082401,992,31] := rsplit 17318416 (by decide) z124 z125
lemma z127 : E 33522687 1015 10 [4329604,2164802,1082401,992,31] := rsplit 8659208 (by decide) z123 z126
lemma z128 : E 33522687 1015 10 [2164802,1082401,992,31] := rsplit 4329604 (by decide) z122 z127
lemma z129 : E 33522687 1015 10 [1082401,992,31] := rsplit 2164802 (by decide) z121 z128
lemma z130 : E 33522687 1015 10 [992,31] := rsplit 1082401 (by decide) z120 z129
lemma y86 : X 29197152 975 8 := moveCond 18136 18635 false y211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z131 : E 33522687 975 10 [1015808,992,31] := zz (cc y86 ee) (by decide +kernel)
lemma y25 : X 20546144 943 7 := moveCond 18120 18058 false y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z132 : E 33522687 943 10 [1082401,1015808,992,31] := zz (cc y25 ee) (by decide +kernel)
lemma y101 : X 32441280 1007 8 := moveCond 18136 18571 false y211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z133 : E 33522687 879 10 [2164802,1082401,1015808,992,31] := zz (ss y101 (by decide) ee) (by decide +kernel)
lemma y102 : X 28115776 751 7 := moveCond 18136 18568 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z134 : E 33522687 751 10 [4329604,2164802,1082401,1015808,992,31] := zz (cc y102 ee) (by decide +kernel)
lemma y103 : X 28115776 495 7 := moveCond 18120 18056 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z135 : E 33522687 495 10 [8659208,4329604,2164802,1082401,1015808,992,31] := zz (cc y103 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z136 : E 33522687 1007 10 [17318416,8659208,4329604,2164802,1082401,1015808,992,31] := zz (cc y101 ee) (by decide +kernel)
lemma z137 : E 33522687 1007 10 [8659208,4329604,2164802,1082401,1015808,992,31] := rsplit 17318416 (by decide) z135 z136
lemma z138 : E 33522687 1007 10 [4329604,2164802,1082401,1015808,992,31] := rsplit 8659208 (by decide) z134 z137
lemma z139 : E 33522687 1007 10 [2164802,1082401,1015808,992,31] := rsplit 4329604 (by decide) z133 z138
lemma z140 : E 33522687 1007 10 [1082401,1015808,992,31] := rsplit 2164802 (by decide) z132 z139
lemma z141 : E 33522687 1007 10 [1015808,992,31] := rsplit 1082401 (by decide) z131 z140
lemma ub_7569415_5 : SubRefute 7569415 5 :=
  moveMask 18203 18064 false ub_7399_5 (by decide +kernel)
lemma ub_11894795_5 : SubRefute 11894795 5 :=
  moveMask 18203 18136 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z142 : E 33522687 991 10 [32505856,1015808,992,31] := zz (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_24871671_8 (cc y104 (cc y105 (uu ub_492015_6 (uu ub_754423_6 (uu ub_885627_6 (uu ub_951229_6 (uu ub_984030_7 (uu ub_7340263_5 (uu ub_7569415_5 (uu ub_7569639_6 (uu ub_11894795_5 (uu ub_11895136_5 ee))))))))))))))) (@fdone 33522687 10 991 [32505856,1015808,992,31] qz142 (by decide +kernel) (shTransfer (p := vz142 10) shz142 fa1))
lemma y109 : X 20546144 959 6 := moveCond 18194 18720 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y113 : X 24871648 959 7 := xx (cc y109 ee) (by decide +kernel)
lemma y107 : X 7340263 959 6 := moveCond 18705 18064 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y111 : X 24118007 959 7 := xx (cc y107 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y110 : X 20546163 959 7 := xx (cc y109 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_3244131_4 : SubRefute 3244131 4 :=
  proveMask 2129955 32767 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y108 : X 7569639 959 7 := xx (cc y107 (cc y106 (uu ub_229607_4 (uu ub_3244131_4 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22708917_4 : SubRefute 22708917 4 :=
  proveMask 164529 34359738367 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y114 : X 24871671 959 9 := xx (cc y113 (cc y112 (cc y111 (uu ub_23790294_7 (cc y110 (cc y108 (uu ub_754423_6 (uu ub_22708917_4 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z143 : E 33522687 959 10 [1082401,32505856,1015808,992,31] := zz (cc y114 ee) (by decide +kernel)
lemma y118 : X 721622 895 6 := moveCond 18128 18572 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y119 : X 754423 895 7 := xx (cc y118 ee) (by decide +kernel)
lemma y116 : X 23789590 895 6 := moveCond 18184 18137 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y117 : X 24870935 895 7 := xx (cc y116 ee) (by decide +kernel)
lemma y115 : X 32441280 895 7 := moveCond 18056 18058 false y104 (by decide +kernel)
lemma ub_918428_5 : SubRefute 918428 5 :=
  moveMask 18123 18714 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z144 : E 33522687 895 10 [2164802,1082401,32505856,1015808,992,31] := zz (uu ub_984030_7 (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_32441310_8 (cc y118 (cc y119 (cc y116 (cc y117 (cc y115 (uu ub_459214_5 (uu ub_492015_6 (uu ub_918428_5 (uu ub_951229_6 ee))))))))))))))) (by decide +kernel)
lemma y122 : X 28115802 767 8 := moveCond 18720 18649 true y211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z145 : E 33522687 767 10 [4329604,2164802,1082401,32505856,1015808,992,31] := zz (cc y122 ee) (by decide +kernel)
lemma y125 : X 951229 511 7 := moveCond 18059 18200 false y119 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z146 : E 33522687 511 10 [8659208,4329604,2164802,1082401,32505856,1015808,992,31] := zz (uu ub_984030_7 (uu ub_1016831_8 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_32441310_8 (cc y123 (cc y125 (cc y124 ee)))))))) (by decide +kernel)
lemma ub_721622_5 : SubRefute 721622 5 :=
  moveMask 18120 18572 false ub_7399_5 (by decide +kernel)
lemma ub_15139264_5 : SubRefute 15139264 5 :=
  moveMask 18187 18074 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z147 : E 33522687 1023 10 [17318416,8659208,4329604,2164802,1082401,32505856,1015808,992,31] := zz (uu ub_984030_7 (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_32441310_8 (uu ub_459214_5 (uu ub_492015_6 (uu ub_721622_5 (uu ub_754423_6 (uu ub_852826_5 (uu ub_885627_6 (uu ub_918428_5 (uu ub_951229_6 (uu ub_7340263_5 (uu ub_7569415_5 (uu ub_7569639_6 (uu ub_11894795_5 (uu ub_11895136_5 (uu ub_11895147_6 (uu ub_15139264_5 (uu ub_15139278_6 (uu ub_15729135_6 (uu ub_20546144_5 (uu ub_20546163_6 ee))))))))))))))))))))))))) (@fdone 33522687 10 1023 [17318416,8659208,4329604,2164802,1082401,32505856,1015808,992,31] qz147 (by decide +kernel) (shTransfer (p := vz147 10) shz147 fa5))
lemma z148 : E 33522687 1023 10 [8659208,4329604,2164802,1082401,32505856,1015808,992,31] := rsplit 17318416 (by decide) z146 z147
lemma z149 : E 33522687 1023 10 [4329604,2164802,1082401,32505856,1015808,992,31] := rsplit 8659208 (by decide) z145 z148
lemma z150 : E 33522687 1023 10 [2164802,1082401,32505856,1015808,992,31] := rsplit 4329604 (by decide) z144 z149
lemma z151 : E 33522687 1023 10 [1082401,32505856,1015808,992,31] := rsplit 2164802 (by decide) z143 z150
lemma z152 : E 33522687 1023 10 [32505856,1015808,992,31] := rsplit 1082401 (by decide) z142 z151
lemma z153 : E 33522687 1023 10 [1015808,992,31] := rsplit 32505856 (by decide) z141 z152
lemma z154 : E 33522687 1023 10 [992,31] := rsplit 1015808 (by decide) z130 z153
lemma z155 : E 33522687 1023 10 [31] := rsplit 992 (by decide) z119 z154
lemma z156 : E 33522687 1023 10 [] := rsplit 31 (by decide) z108 z155
lemma ub_33522687_10 : SubRefute 33522687 10 := subRefute_of_all (subFromRoot z156)
lemma ub_980896_6 : SubRefute 980896 6 :=
  moveMask 18148 18121 true ub_439725_6 (by decide +kernel)
lemma ub_979997_6 : SubRefute 979997 6 :=
  moveMask 18074 18570 false ub_30653_6 (by decide +kernel)
lemma ub_947100_6 : SubRefute 947100 6 :=
  moveMask 18195 18722 true ub_30653_6 (by decide +kernel)
lemma ub_710325_6 : SubRefute 710325 6 :=
  moveMask 18074 18570 false ub_439725_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_980925_8 : SubRefute 980925 8 :=
  proveMask 438961 1152921504606846975 142971416741920 147439273515105 [(980896,7),(979997,7),(951229,7),(30653,7),(947100,7),(845625,7),(710325,7),(439725,7)] (bc ub_980896_6 (bc ub_979997_6 (bc ub_951229_6 (bc ub_30653_6 (bc ub_947100_6 (bc ub_845625_6 (bc ub_710325_6 (bc ub_439725_6 ball_nil)))))))) (by decide +kernel)
lemma ub_913248_6 : SubRefute 913248 6 :=
  moveMask 18148 18121 true ub_13645229_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1048544_7 : SubRefute 1048544 7 :=
  proveMask 438944 72057594037927935 32 32 [(913248,7)] (bc ub_913248_6 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1047583_6 : SubRefute 1047583 6 :=
  proveMask 438291 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32767_7 : SubRefute 32767 7 :=
  proveMask 12979 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16235535_7 : SubRefute 16235535 7 :=
  proveMask 2535427 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)
lemma ub_1014750_7 : SubRefute 1014750 7 :=
  moveMask 18148 18057 true ub_16235535_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1048575_9 : SubRefute 1048575 9 :=
  proveMask 438963 (2^99 - 1) 34905131040 34922170529 [(1048544,8),(1047583,7),(1016831,9),(32767,8),(1014750,8),(913275,9)] (bc ub_1048544_7 (bc ub_1047583_6 (bc ub_1016831_8 (bc ub_32767_7 (bc ub_1014750_7 (bc ub_913275_8 ball_nil)))))) (by decide +kernel)
lemma ub_7576583_7 : SubRefute 7576583 7 :=
  moveMask 18072 18056 false ub_7347431_7 (by decide +kernel)
lemma ub_11906059_7 : SubRefute 11906059 7 :=
  moveMask 18072 18120 false ub_7347431_7 (by decide +kernel)
lemma ub_15744495_8 : SubRefute 15744495 8 :=
  moveMask 18056 18060 false ub_31488990_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16236015_9 : SubRefute 16236015 9 :=
  proveMask 2535587 (2^100 - 1) 2080 2080 [(16220655,9),(15744495,9)] (bc ub_16220655_8 (bc ub_15744495_8 ball_nil)) (by decide +kernel)
lemma ub_23812118_6 : SubRefute 23812118 6 :=
  moveMask 18080 18144 false ub_879450_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24894487_8 : SubRefute 24894487 8 :=
  proveMask 2265107 9223372036854775807 2080 2081 [(23812118,7),(7576583,8)] (bc ub_23812118_6 (bc ub_7576583_7 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24895223_9 : SubRefute 24895223 9 :=
  proveMask 2265779 (2^100 - 1) 2080 2080 [(24894487,9),(24871671,9)] (bc ub_24894487_8 (bc ub_24871671_8 ball_nil)) (by decide +kernel)
lemma ub_29223963_8 : SubRefute 29223963 8 :=
  moveMask 18056 18120 false ub_24894487_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z49 : E 29224800 989 8 [] := zz (cc y4 ee) (by decide +kernel)
lemma y15 : X 11895136 957 6 := moveCond 18642 18144 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50 : E 29224800 957 8 [1082401] := zz (cc y15 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z51 : E 29224800 765 8 [2164802,1082401] := zz (uu ub_845600_5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52 : E 29224800 509 8 [8659208,2164802,1082401] := zz (cc y6 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z53 : E 29224800 1021 8 [17318416,8659208,2164802,1082401] := zz ee (by decide +kernel)
lemma z54 : E 29224800 1021 8 [8659208,2164802,1082401] := rsplit 17318416 (by decide) z52 z53
lemma z55 : E 29224800 1021 8 [2164802,1082401] := rsplit 8659208 (by decide) z51 z54
lemma z56 : E 29224800 1021 8 [1082401] := rsplit 2164802 (by decide) z50 z55
lemma z57 : E 29224800 1021 8 [] := rsplit 1082401 (by decide) z49 z56
lemma ub_11906048_5 : SubRefute 11906048 5 :=
  moveMask 18195 18075 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11545963_6 : SubRefute 11545963 6 :=
  proveMask 2105379 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_11906400_6 : SubRefute 11906400 6 :=
  moveMask 18187 18072 false ub_11545963_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z58 : E 29224800 987 8 [992] := zz (uu ub_845600_5 (uu ub_913248_6 (uu ub_11906048_5 (uu ub_11906400_6 ee)))) (by decide +kernel)
lemma y16 : X 11906048 955 6 := moveCond 18586 18656 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z59 : E 29224800 955 8 [1082401,992] := zz (cc y16 ee) (by decide +kernel)
lemma y17 : X 845600 763 6 := moveCond 18057 18656 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z60 : E 29224800 763 8 [2164802,1082401,992] := zz (cc y17 ee) (by decide +kernel)
lemma y18 : X 27290432 507 7 := moveCond 18184 18072 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : E 29224800 507 8 [8659208,2164802,1082401,992] := zz (cc y18 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z62 : E 29224800 1019 8 [17318416,8659208,2164802,1082401,992] := zz ee (by decide +kernel)
lemma z63 : E 29224800 1019 8 [8659208,2164802,1082401,992] := rsplit 17318416 (by decide) z61 z62
lemma z64 : E 29224800 1019 8 [2164802,1082401,992] := rsplit 8659208 (by decide) z60 z63
lemma z65 : E 29224800 1019 8 [1082401,992] := rsplit 2164802 (by decide) z59 z64
lemma z66 : E 29224800 1019 8 [992] := rsplit 1082401 (by decide) z58 z65
lemma y19 : X 11906400 983 7 := moveCond 18194 18147 true y104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z67 : E 29224800 983 8 [31744,992] := zz (cc y19 ee) (by decide +kernel)
lemma y20 : X 11895136 951 6 := moveCond 18642 18144 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z68 : E 29224800 951 8 [1082401,31744,992] := zz (cc y20 ee) (by decide +kernel)
lemma y21 : X 845600 759 6 := moveCond 18057 18656 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z69 : E 29224800 759 8 [2164802,1082401,31744,992] := zz (cc y21 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : E 29224800 503 8 [8659208,2164802,1082401,31744,992] := zz (cc y22 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z71 : E 29224800 1015 8 [17318416,8659208,2164802,1082401,31744,992] := zz ee (by decide +kernel)
lemma z72 : E 29224800 1015 8 [8659208,2164802,1082401,31744,992] := rsplit 17318416 (by decide) z70 z71
lemma z73 : E 29224800 1015 8 [2164802,1082401,31744,992] := rsplit 8659208 (by decide) z69 z72
lemma z74 : E 29224800 1015 8 [1082401,31744,992] := rsplit 2164802 (by decide) z68 z73
lemma z75 : E 29224800 1015 8 [31744,992] := rsplit 1082401 (by decide) z67 z74
lemma y24 : X 11895136 1007 6 := moveCond 18136 18570 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z76 : E 29224800 975 8 [1015808,31744,992] := zz (ss y24 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z77 : E 29224800 943 8 [1082401,1015808,31744,992] := zz (cc y25 ee) (by decide +kernel)
lemma y26 : X 11906048 1007 6 := moveCond 18072 18634 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z78 : E 29224800 751 8 [2164802,1082401,1015808,31744,992] := zz (ss y26 (by decide) ee) (by decide +kernel)
lemma y28 : X 20546144 1007 6 := moveCond 18120 18058 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z79 : E 29224800 495 8 [8659208,2164802,1082401,1015808,31744,992] := zz (ss y28 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z80 : E 29224800 1007 8 [17318416,8659208,2164802,1082401,1015808,31744,992] := zz ee (by decide +kernel)
lemma z81 : E 29224800 1007 8 [8659208,2164802,1082401,1015808,31744,992] := rsplit 17318416 (by decide) z79 z80
lemma z82 : E 29224800 1007 8 [2164802,1082401,1015808,31744,992] := rsplit 8659208 (by decide) z78 z81
lemma z83 : E 29224800 1007 8 [1082401,1015808,31744,992] := rsplit 2164802 (by decide) z77 z82
lemma z84 : E 29224800 1007 8 [1015808,31744,992] := rsplit 1082401 (by decide) z76 z83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z85 : E 29224800 991 8 [32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z86 : E 29224800 959 8 [1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87 : E 29224800 767 8 [2164802,1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z88 : E 29224800 511 8 [8659208,2164802,1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
lemma ub_27060000_6 : SubRefute 27060000 6 :=
  moveMask 18138 18635 false ub_13645229_6 (by decide +kernel)
lemma ub_29197152_6 : SubRefute 29197152 6 :=
  moveMask 18720 18649 true ub_11545963_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z89 : E 29224800 1023 8 [17318416,8659208,2164802,1082401,32505856,1015808,31744,992] := zz (uu ub_845600_5 (uu ub_913248_6 (uu ub_11895136_5 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_20546144_5 (uu ub_27060000_6 (uu ub_29197152_6 ee)))))))) (by decide +kernel)
lemma z90 : E 29224800 1023 8 [8659208,2164802,1082401,32505856,1015808,31744,992] := rsplit 17318416 (by decide) z88 z89
lemma z91 : E 29224800 1023 8 [2164802,1082401,32505856,1015808,31744,992] := rsplit 8659208 (by decide) z87 z90
lemma z92 : E 29224800 1023 8 [1082401,32505856,1015808,31744,992] := rsplit 2164802 (by decide) z86 z91
lemma z93 : E 29224800 1023 8 [32505856,1015808,31744,992] := rsplit 1082401 (by decide) z85 z92
lemma z94 : E 29224800 1023 8 [1015808,31744,992] := rsplit 32505856 (by decide) z84 z93
lemma z95 : E 29224800 1023 8 [31744,992] := rsplit 1015808 (by decide) z75 z94
lemma z96 : E 29224800 1023 8 [992] := rsplit 31744 (by decide) z66 z95
lemma z97 : E 29224800 1023 8 [] := rsplit 992 (by decide) z57 z96
lemma ub_29224800_8 : SubRefute 29224800 8 := subRefute_of_all (subFromRoot z97)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_29224827_9 : SubRefute 29224827 9 :=
  proveMask 2400819 (2^99 - 1) 2080 2080 [(29224800,9),(29223963,9)] (bc ub_29224800_8 (bc ub_29223963_8 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_31359933_7 : SubRefute 31359933 7 :=
  proveMask 426673 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)
lemma ub_31389600_7 : SubRefute 31389600 7 :=
  moveMask 18074 18570 false ub_31359933_7 (by decide +kernel)
lemma ub_29389724_6 : SubRefute 29389724 6 :=
  moveMask 18056 18084 false ub_13645229_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_30439357_7 : SubRefute 30439357 7 :=
  proveMask 12977 9223372036854775807 2080 2080 [(30653,7),(29389724,7)] (bc ub_30653_6 (bc ub_29389724_6 ball_nil)) (by decide +kernel)
lemma ub_31388701_7 : SubRefute 31388701 7 :=
  moveMask 18074 18570 false ub_30439357_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_27060025_7 : SubRefute 27060025 7 :=
  proveMask 303665 72057594037927935 2080 2080 [(27060000,7),(845625,7)] (bc ub_27060000_6 (bc ub_845625_6 ball_nil)) (by decide +kernel)
lemma ub_30307228_7 : SubRefute 30307228 7 :=
  moveMask 18074 18578 false ub_27060025_7 (by decide +kernel)
lemma ub_22730421_7 : SubRefute 22730421 7 :=
  moveMask 18705 18211 true ub_1048544_7 (by decide +kernel)
lemma ub_14071213_7 : SubRefute 14071213 7 :=
  moveMask 18121 18145 true ub_1048544_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_31389629_9 : SubRefute 31389629 9 :=
  proveMask 438961 (2^100 - 1) 9150170671482912 9436113488189537 [(31389600,8),(31388701,8),(31359933,8),(30439357,8),(980925,9),(30307228,8),(27060025,8),(22730421,8),(14071213,8)] (bc ub_31389600_7 (bc ub_31388701_7 (bc ub_31359933_7 (bc ub_30439357_7 (bc ub_980925_8 (bc ub_30307228_7 (bc ub_27060025_7 (bc ub_22730421_7 (bc ub_14071213_7 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_28340091_6 : SubRefute 28340091 6 :=
  proveMask 2105907 9223372036854775807 0 0 [] ball_nil (by decide +kernel)
lemma ub_32472000_6 : SubRefute 32472000 6 :=
  moveMask 18138 18570 true ub_28340091_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32471040_4 : SubRefute 32471040 4 :=
  proveMask 2502656 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_32440350_6 : SubRefute 32440350 6 :=
  moveMask 18081 18081 true ub_879450_6 (by decide +kernel)
lemma ub_31488030_6 : SubRefute 31488030 6 :=
  moveMask 18081 18145 true ub_879450_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1013790_4 : SubRefute 1013790 4 :=
  proveMask 405522 68719476735 0 0 [] ball_nil (by decide +kernel)
lemma ub_28141594_6 : SubRefute 28141594 6 :=
  moveMask 18080 18080 false ub_879450_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32471070_7 : SubRefute 32471070 7 :=
  proveMask 2502674 9223372036854775807 545392672 545916962 [(32471040,5),(32440350,7),(31488030,7),(1013790,5),(28141594,7)] (bc ub_32471040_4 (bc ub_32440350_6 (bc ub_31488030_6 (bc ub_1013790_4 (bc ub_28141594_6 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_28142426_7 : SubRefute 28142426 7 :=
  proveMask 2368018 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_23812822_7 : SubRefute 23812822 7 :=
  proveMask 2232978 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o32472030k9 : X 32472030 1023 9 := xx (uu ub_32472000_6 (uu ub_32471070_7 (uu ub_32441310_8 (uu ub_31488990_8 (uu ub_1014750_7 (uu ub_30307228_7 (uu ub_28142426_7 (uu ub_23812822_7 ee)))))))) (by decide +kernel)
lemma ub_32472030_9 : SubRefute 32472030 9 := subRefute_of_all o32472030k9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32538592_6 : SubRefute 32538592 6 :=
  proveMask 2110112 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32537631_6 : SubRefute 32537631 6 :=
  proveMask 2109459 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32506879_6 : SubRefute 32506879 6 :=
  proveMask 2097843 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24141559_7 : SubRefute 24141559 7 :=
  proveMask 2101939 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o32538623k9 : X 32538623 1023 9 := xx (uu ub_32538592_6 (uu ub_32537631_6 (uu ub_32506879_6 (uu ub_32767_7 (uu ub_31488990_8 (uu ub_30439357_7 (uu ub_28340091_6 (uu ub_24141559_7 ee)))))))) (@fdone 32538623 9 1023 [] qo32538623k9 (by decide +kernel) (shTransfer (p := vo32538623k9 9) sho32538623k9 fa481))
lemma ub_32538623_9 : SubRefute 32538623 9 := subRefute_of_all o32538623k9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z157 : E 33553439 990 9 [] := zz (cc y0 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z158 : E 33553439 958 9 [1082401] := zz (cc y1 ee) (by decide +kernel)
lemma y126 : X 236551 894 7 := moveCond 18072 18056 false y266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z159 : E 33553439 894 9 [2164802,1082401] := zz (cc y126 ee) (by decide +kernel)
lemma y41 : X 28114970 767 6 := moveCond 18696 18137 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z160 : E 33553439 766 9 [4329604,2164802,1082401] := zz (ss y41 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z161 : E 33553439 510 9 [8659208,4329604,2164802,1082401] := zz (cc y3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z162 : E 33553439 1022 9 [17318416,8659208,4329604,2164802,1082401] := zz ee (by decide +kernel)
lemma z163 : E 33553439 1022 9 [8659208,4329604,2164802,1082401] := rsplit 17318416 (by decide) z161 z162
lemma z164 : E 33553439 1022 9 [4329604,2164802,1082401] := rsplit 8659208 (by decide) z160 z163
lemma z165 : E 33553439 1022 9 [2164802,1082401] := rsplit 4329604 (by decide) z159 z164
lemma z166 : E 33553439 1022 9 [1082401] := rsplit 2164802 (by decide) z158 z165
lemma z167 : E 33553439 1022 9 [] := rsplit 1082401 (by decide) z157 z166
lemma y127 : X 7347207 987 6 := moveCond 18185 18579 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z168 : E 33553439 987 9 [31] := zz (cc y127 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z169 : E 33553439 955 9 [1082401,31] := zz (cc y16 ee) (by decide +kernel)
lemma y128 : X 23091222 891 7 := moveCond 18184 18065 true y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z170 : E 33553439 891 9 [2164802,1082401,31] := zz (cc y128 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z171 : E 33553439 763 9 [4329604,2164802,1082401,31] := zz (cc y9 ee) (by decide +kernel)
lemma y129 : X 23091222 507 6 := moveCond 18185 18064 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z172 : E 33553439 507 9 [8659208,4329604,2164802,1082401,31] := zz (cc y129 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z173 : E 33553439 1019 9 [17318416,8659208,4329604,2164802,1082401,31] := zz (uu ub_7576583_7 ee) (by decide +kernel)
lemma z174 : E 33553439 1019 9 [8659208,4329604,2164802,1082401,31] := rsplit 17318416 (by decide) z172 z173
lemma z175 : E 33553439 1019 9 [4329604,2164802,1082401,31] := rsplit 8659208 (by decide) z171 z174
lemma z176 : E 33553439 1019 9 [2164802,1082401,31] := rsplit 4329604 (by decide) z170 z175
lemma z177 : E 33553439 1019 9 [1082401,31] := rsplit 2164802 (by decide) z169 z176
lemma z178 : E 33553439 1019 9 [31] := rsplit 1082401 (by decide) z168 z177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z179 : E 33553439 983 9 [31744,31] := zz (cc y11 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z180 : E 33553439 951 9 [1082401,31744,31] := zz (cc y71 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z181 : E 33553439 887 9 [2164802,1082401,31744,31] := zz (cc y72 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z182 : E 33553439 759 9 [4329604,2164802,1082401,31744,31] := zz (cc y13 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z183 : E 33553439 503 9 [8659208,4329604,2164802,1082401,31744,31] := zz (ss y83 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z184 : E 33553439 1015 9 [17318416,8659208,4329604,2164802,1082401,31744,31] := zz (cc y83 ee) (by decide +kernel)
lemma z185 : E 33553439 1015 9 [8659208,4329604,2164802,1082401,31744,31] := rsplit 17318416 (by decide) z183 z184
lemma z186 : E 33553439 1015 9 [4329604,2164802,1082401,31744,31] := rsplit 8659208 (by decide) z182 z185
lemma z187 : E 33553439 1015 9 [2164802,1082401,31744,31] := rsplit 4329604 (by decide) z181 z186
lemma z188 : E 33553439 1015 9 [1082401,31744,31] := rsplit 2164802 (by decide) z180 z187
lemma z189 : E 33553439 1015 9 [31744,31] := rsplit 1082401 (by decide) z179 z188
lemma y130 : X 7576576 1007 6 := moveCond 18072 18571 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z190 : E 33553439 975 9 [1015808,31744,31] := zz (ss y130 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z191 : E 33553439 943 9 [1082401,1015808,31744,31] := zz (ss y106 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y133 : X 777239 895 7 := xx (cc y132 ee) (by decide +kernel)
lemma y135 : X 22729749 895 7 := moveCond 18138 18649 false y124 (by decide +kernel)
lemma y332 : X 7347207 895 6 := moveCond 18635 18065 true y167 (by decide +kernel)
lemma ub_7576576_5 : SubRefute 7576576 5 :=
  moveMask 18195 18130 false ub_11627_5 (by decide +kernel)
lemma ub_23091222_5 : SubRefute 23091222 5 :=
  moveMask 18592 18721 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24140823_5 : SubRefute 24140823 5 :=
  proveMask 2101267 34359738367 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24894464_5 : SubRefute 24894464 5 :=
  proveMask 2265088 4294967295 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y214 : X 6494400 1007 5 := xx ee (by decide +kernel)
lemma y239 : X 23575 895 5 := moveCond 18651 18065 true y214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y341 : X 24894487 895 9 := xx (uu ub_7576583_7 (cc y133 (cc y135 (cc y117 (uu ub_23812118_6 (cc y132 (cc y134 (cc y332 (cc y116 (uu ub_7569415_5 (uu ub_7576576_5 (uu ub_23091222_5 (uu ub_24140823_5 (uu ub_24894464_5 (cc y239 ee))))))))))))))) (by decide +kernel)
lemma y140 : X 24894487 879 9 := moveCond 18056 18056 false y341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z192 : E 33553439 879 9 [2164802,1082401,1015808,31744,31] := zz (cc y140 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z193 : E 33553439 751 9 [4329604,2164802,1082401,1015808,31744,31] := zz (ss y26 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194 : E 33553439 495 9 [8659208,4329604,2164802,1082401,1015808,31744,31] := zz (uu ub_24894487_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z195 : E 33553439 1007 9 [17318416,8659208,4329604,2164802,1082401,1015808,31744,31] := zz (uu ub_7576583_7 ee) (by decide +kernel)
lemma z196 : E 33553439 1007 9 [8659208,4329604,2164802,1082401,1015808,31744,31] := rsplit 17318416 (by decide) z194 z195
lemma z197 : E 33553439 1007 9 [4329604,2164802,1082401,1015808,31744,31] := rsplit 8659208 (by decide) z193 z196
lemma z198 : E 33553439 1007 9 [2164802,1082401,1015808,31744,31] := rsplit 4329604 (by decide) z192 z197
lemma z199 : E 33553439 1007 9 [1082401,1015808,31744,31] := rsplit 2164802 (by decide) z191 z198
lemma z200 : E 33553439 1007 9 [1015808,31744,31] := rsplit 1082401 (by decide) z190 z199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y141 : X 16235535 991 8 := xx (uu ub_7576583_7 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z201 : E 33553439 991 9 [32505856,1015808,31744,31] := zz (cc y141 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z202 : E 33553439 959 9 [1082401,32505856,1015808,31744,31] := zz (cc y106 ee) (by decide +kernel)
lemma ub_709653_5 : SubRefute 709653 5 :=
  moveMask 18072 18592 false ub_7399_5 (by decide +kernel)
lemma ub_7347207_5 : SubRefute 7347207 5 :=
  moveMask 18592 18121 false ub_11627_5 (by decide +kernel)
lemma ub_15744015_6 : SubRefute 15744015 6 :=
  moveMask 18057 18145 true ub_879450_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z203 : E 33553439 895 9 [2164802,1082401,32505856,1015808,31744,31] := zz (uu ub_7576583_7 (uu ub_24894487_8 (cc y132 (cc y133 (cc y116 (cc y117 (uu ub_506895_6 (uu ub_709653_5 (uu ub_979997_6 (uu ub_7347207_5 (uu ub_7569415_5 (uu ub_7576576_5 (uu ub_11906059_7 (uu ub_15744015_6 (uu ub_16235535_7 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z204 : E 33553439 767 9 [4329604,2164802,1082401,32505856,1015808,31744,31] := zz (cc y41 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z205 : E 33553439 511 9 [8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := zz (uu ub_24894487_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z206 : E 33553439 1023 9 [17318416,8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := zz (uu ub_7576583_7 ee) (by decide +kernel)
lemma z207 : E 33553439 1023 9 [8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := rsplit 17318416 (by decide) z205 z206
lemma z208 : E 33553439 1023 9 [4329604,2164802,1082401,32505856,1015808,31744,31] := rsplit 8659208 (by decide) z204 z207
lemma z209 : E 33553439 1023 9 [2164802,1082401,32505856,1015808,31744,31] := rsplit 4329604 (by decide) z203 z208
lemma z210 : E 33553439 1023 9 [1082401,32505856,1015808,31744,31] := rsplit 2164802 (by decide) z202 z209
lemma z211 : E 33553439 1023 9 [32505856,1015808,31744,31] := rsplit 1082401 (by decide) z201 z210
lemma z212 : E 33553439 1023 9 [1015808,31744,31] := rsplit 32505856 (by decide) z200 z211
lemma z213 : E 33553439 1023 9 [31744,31] := rsplit 1015808 (by decide) z189 z212
lemma z214 : E 33553439 1023 9 [31] := rsplit 31744 (by decide) z178 z213
lemma z215 : E 33553439 1023 9 [] := rsplit 31 (by decide) z167 z214
lemma ub_33553439_9 : SubRefute 33553439 9 := subRefute_of_all (subFromRoot z215)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33522656_7 : SubRefute 33522656 7 :=
  proveMask 2523808 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24895200_7 : SubRefute 24895200 7 :=
  proveMask 2265760 9223372036854775807 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33554400_9 : SubRefute 33554400 9 :=
  proveMask 2536096 (2^99 - 1) 34905131040 35979143265 [(33522656,8),(1048544,8),(32472000,7),(31389600,8),(29224800,9),(24895200,8)] (bc ub_33522656_7 (bc ub_1048544_7 (bc ub_32472000_6 (bc ub_31389600_7 (bc ub_29224800_8 (bc ub_24895200_7 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_777975_7 : SubRefute 777975 7 :=
  proveMask 168627 9223372036854775807 0 0 [] ball_nil (by decide +kernel)
lemma ub_7576807_7 : SubRefute 7576807 7 :=
  moveMask 18066 18577 true ub_32767_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11906411_7 : SubRefute 11906411 7 :=
  proveMask 2400291 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16236000_7 : SubRefute 16236000 7 :=
  proveMask 2535584 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z273 : E 33554431 1023 11 [] := zz (uu ub_33522687_10 (uu ub_15855_7 (uu ub_31710_7 (uu ub_507375_8 (uu ub_913275_8 (uu ub_980925_8 (uu ub_984030_7 (uu ub_1016831_8 (uu ub_1048575_9 (uu ub_7347431_7 (uu ub_7576583_7 (uu ub_11906059_7 (uu ub_15744495_8 (uu ub_16220655_8 (uu ub_16236015_9 (uu ub_23091926_7 (uu ub_23790294_7 (uu ub_24871671_8 (uu ub_24894487_8 (uu ub_24895223_9 (uu ub_29223963_8 (uu ub_29224800_8 (uu ub_29224827_9 (uu ub_31389629_9 (uu ub_31488990_8 (uu ub_32441310_8 (uu ub_32472030_9 (uu ub_32538623_9 (uu ub_33553439_9 (uu ub_33554400_9 (uu ub_32767_7 (uu ub_777975_7 (uu ub_1014750_7 (uu ub_1048544_7 (uu ub_7576807_7 (uu ub_11906411_7 (uu ub_14071213_7 (uu ub_16235535_7 (uu ub_16236000_7 (uu ub_22730421_7 ee)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma coreX1023 : X 33554431 1023 11 := subFromRoot z273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y174 : X 27290458 495 8 := xx (cc y173 ee) (by decide +kernel)
lemma y261 : X 11545963 975 8 := moveCond 18056 18186 false y174 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y259 : X 3244131 975 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y258 : X 11534699 975 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y257 : X 360811 991 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y163 : X 18874962 1007 4 := xx ee (by decide +kernel)
lemma y256 : X 3145827 1007 4 := moveCond 18056 18634 false y163 (by decide +kernel)
lemma y254 : X 3244035 1007 4 := moveCond 18136 18634 false y163 (by decide +kernel)
lemma y182 : X 3244128 1007 4 := moveCond 18569 18130 false y77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y260 : X 11895147 975 8 := xx (ss y24 (by decide) (uu ub_11894795_5 (cc y259 (cc y258 (ss y257 (by decide) (ss y256 (by decide) (ss y254 (by decide) (ss y182 (by decide) ee)))))))) (by decide +kernel)
lemma ub_11545611_5 : SubRefute 11545611 5 :=
  moveMask 18592 18057 false ub_11627_5 (by decide +kernel)
lemma ub_10823690_4 : SubRefute 10823690 4 :=
  moveMask 18121 18080 true ub_15375_4 (by decide +kernel)
lemma y181 : X 3247104 1007 4 := moveCond 18064 18122 false y23 (by decide +kernel)
lemma y180 : X 10823680 1007 4 := moveCond 18578 18072 false y77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y255 : X 11906059 975 8 := xx (ss y26 (by decide) (uu ub_371723_5 (uu ub_11545611_5 (uu ub_11894795_5 (uu ub_10823690_4 (ss y254 (by decide) (ss y181 (by decide) (ss y180 (by decide) ee)))))))) (by decide +kernel)
lemma y187 : X 11906400 1007 8 := moveCond 18635 18202 false y85 (by decide +kernel)
lemma y192 : X 11545952 975 7 := moveCond 18056 18186 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y253 : X 3247203 975 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y262 : X 11906411 975 10 := xx (cc y261 (cc y260 (cc y255 (ss y187 (by decide) (cc y192 (uu ub_372075_6 (cc y253 (ss y24 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z251 : E 33554431 975 12 [] := zz (cc y262 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y196 : X 20565600 943 8 := xx (cc y25 ee) (by decide +kernel)
lemma y202 : X 24894464 943 8 := moveCond 18195 18659 true y196 (by decide +kernel)
lemma y194 : X 7347424 943 7 := moveCond 18056 18571 false y197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y195 : X 7576800 943 8 := xx (cc y194 ee) (by decide +kernel)
lemma y200 : X 24871648 943 8 := moveCond 18715 18211 true y195 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y198 : X 23812800 943 8 := xx (cc y197 ee) (by decide +kernel)
lemma y199 : X 24141536 943 8 := moveCond 18643 18208 true y198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_777952_4 : SubRefute 777952 4 :=
  proveMask 168608 68719476735 0 0 [] ball_nil (by decide +kernel)
lemma ub_22730400_4 : SubRefute 22730400 4 :=
  moveMask 18705 18211 true ub_777952_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y203 : X 24895200 943 10 := xx (cc y202 (cc y200 (cc y199 (cc y198 (cc y196 (cc y195 (uu ub_22730400_4 (uu ub_777952_4 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z252 : E 33554431 943 12 [1082401] := zz (cc y203 ee) (by decide +kernel)
lemma y244 : X 24311 895 7 := moveCond 18633 18064 false y111 (by decide +kernel)
lemma y229 : X 7399 895 6 := moveCond 18072 18056 false y132 (by decide +kernel)
lemma y241 : X 23254 895 6 := moveCond 18072 18572 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y243 : X 236775 895 6 := xx (cc y229 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y242 : X 744150 895 6 := xx (cc y241 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y240 : X 759 895 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y151 : X 439712 1019 5 := xx ee (by decide +kernel)
lemma y238 : X 688821 895 5 := moveCond 18593 18064 true y151 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y245 : X 777975 895 9 := xx (cc y244 (cc y147 (cc y119 (cc y133 (cc y229 (cc y241 (cc y132 (cc y243 (cc y134 (cc y118 (cc y242 (cc y240 (cc y146 (cc y239 (cc y238 ee))))))))))))))) (by decide +kernel)
lemma y99 : X 23790272 1007 6 := moveCond 18120 18056 false y167 (by decide +kernel)
lemma ub_23069398_5 : SubRefute 23069398 5 :=
  moveMask 18697 18580 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24118007_5 : SubRefute 24118007 5 :=
  proveMask 2097843 34359738367 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24871648_5 : SubRefute 24871648 5 :=
  proveMask 2261664 68719476735 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y162 : X 24871671 879 9 := xx (uu ub_23790294_7 (ss y119 (by decide) (ss y117 (by decide) (uu ub_7569639_6 (uu ub_20546163_6 (ss y118 (by decide) (ss y116 (by decide) (ss y99 (by decide) (uu ub_7340263_5 (uu ub_7569415_5 (uu ub_20546144_5 (uu ub_23069398_5 (uu ub_24118007_5 (uu ub_24871648_5 (uu ub_229607_4 ee))))))))))))))) (by decide +kernel)
lemma y179 : X 7576800 1007 7 := moveCond 18195 18657 true y113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y176 : X 20565600 1007 7 := xx (cc y28 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y189 : X 23812800 1007 7 := xx (cc y99 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y190 : X 24895200 1007 9 := xx (cc y179 (cc y176 (cc y189 (cc y178 (cc y130 (cc y28 (cc y167 (cc y99 ee)))))))) (by decide +kernel)
lemma ub_6494214_4 : SubRefute 6494214 4 :=
  moveMask 18057 18080 true ub_15375_4 (by decide +kernel)
lemma ub_202758_3 : SubRefute 202758 3 :=
  moveMask 18066 18577 true ub_22550_3 (by decide +kernel)
lemma ub_675860_3 : SubRefute 675860 3 :=
  moveMask 18706 18577 true ub_22550_3 (by decide +kernel)
lemma ub_720918_3 : SubRefute 720918 3 :=
  moveMask 18120 18056 false ub_22550_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_743446_3 : SubRefute 743446 3 :=
  proveMask 135186 1048575 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y334 : X 23812118 895 7 := xx (cc y116 (uu ub_23091222_5 (uu ub_6494214_4 (uu ub_22550_3 (uu ub_202758_3 (uu ub_675860_3 (uu ub_720918_3 (uu ub_743446_3 ee)))))))) (by decide +kernel)
lemma y136 : X 23812118 879 7 := moveCond 18056 18056 false y334 (by decide +kernel)
lemma y138 : X 24140823 879 7 := moveCond 18635 18065 true y189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y139 : X 24894464 879 7 := xx (ss y130 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_20565619_6 : SubRefute 20565619 6 :=
  proveMask 2130483 72057594037927935 0 0 [] ball_nil (by decide +kernel)
lemma y137 : X 7347207 879 6 := moveCond 18635 18065 true y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y252 : X 24895223 879 11 := xx (ss y245 (by decide) (cc y162 (cc y140 (ss y190 (by decide) (uu ub_7347431_7 (uu ub_7576583_7 (uu ub_7576807_7 (uu ub_22730421_7 (uu ub_23091926_7 (uu ub_23790294_7 (uu ub_23812822_7 (uu ub_24141559_7 (ss y244 (by decide) (ss y147 (by decide) (ss y119 (by decide) (ss y133 (by decide) (ss y179 (by decide) (ss y176 (by decide) (ss y135 (by decide) (cc y136 (ss y189 (by decide) (cc y138 (ss y117 (by decide) (cc y139 (uu ub_7569639_6 (uu ub_20546163_6 (uu ub_20565619_6 (ss y229 (by decide) (ss y241 (by decide) (ss y132 (by decide) (ss y243 (by decide) (ss y134 (by decide) (ss y118 (by decide) (ss y242 (by decide) (cc y137 (ss y178 (by decide) (ss y130 (by decide) (ss y28 (by decide) (ss y167 (by decide) (ss y116 (by decide) ee)))))))))))))))))))))))))))))))))))))))) (@fdone 24895223 11 879 [] qy252 (by decide +kernel) (shTransfer (p := vy252 11) shy252 fa115))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z253 : E 33554431 879 12 [2164802,1082401] := zz (cc y252 ee) (by decide +kernel)
lemma y225 : X 29197152 751 8 := moveCond 18136 18635 false y211 (by decide +kernel)
lemma y223 : X 11545952 751 7 := moveCond 18064 18698 false y173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y224 : X 28340064 751 8 := xx (cc y223 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y222 : X 28142400 751 8 := xx (cc y102 ee) (by decide +kernel)
lemma y221 : X 29223936 751 7 := moveCond 18056 18120 false y139 (by decide +kernel)
lemma y220 : X 27060000 751 7 := moveCond 18074 18577 false y124 (by decide +kernel)
lemma y218 : X 845600 767 6 := moveCond 18057 18656 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y219 : X 913248 767 7 := xx (cc y218 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y226 : X 29224800 751 10 := xx (cc y225 (cc y224 (cc y222 (ss y187 (by decide) (cc y221 (cc y220 (ss y176 (by decide) (ss y219 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z254 : E 33554431 751 12 [4329604,2164802,1082401] := zz (cc y226 ee) (by decide +kernel)
lemma y175 : X 23091926 495 8 := moveCond 18072 18700 false y255 (by decide +kernel)
lemma y172 : X 31488960 1007 8 := moveCond 18064 18571 false y211 (by decide +kernel)
lemma y166 : X 29389724 495 7 := moveCond 18120 18056 false y124 (by decide +kernel)
lemma ub_27289626_5 : SubRefute 27289626 5 :=
  moveMask 18592 18209 false ub_11627_5 (by decide +kernel)
lemma ub_31458270_6 : SubRefute 31458270 6 :=
  moveMask 18722 18577 true ub_13645229_6 (by decide +kernel)
lemma y165 : X 29596 511 6 := moveCond 18074 18714 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z237 : E 31488990 495 10 [] := zz (cc y175 (cc y173 (cc y174 (ss y172 (by decide) (ss y167 (by decide) (cc y166 (uu ub_31710_7 (uu ub_23069398_5 (uu ub_23091222_5 (uu ub_27289626_5 (uu ub_31458270_6 (uu ub_31488030_6 (ss y165 (by decide) (ss y164 (by decide) (ss y163 (by decide) ee))))))))))))))) (@fdone 31488990 10 495 [] qz237 (by decide +kernel) (shTransfer (p := vz237 10) shz237 fa73))
lemma y7003 : X 31488990 495 10 := subFromRoot z237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255 : E 33554431 495 12 [8659208,4329604,2164802,1082401] := zz (cc y7003 ee) (by decide +kernel)
lemma y193 : X 15744480 975 8 := moveCond 18056 18056 false y211 (by decide +kernel)
lemma y204 : X 15153600 1007 7 := moveCond 18192 18146 true y113 (by decide +kernel)
lemma ub_15744480_6 : SubRefute 15744480 6 :=
  moveMask 18578 18577 true ub_11545963_6 (by decide +kernel)
lemma y100 : X 15139264 1007 6 := moveCond 18136 18568 false y167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y215 : X 16235520 1007 6 := xx (cc y130 ee) (by decide +kernel)
lemma y216 : X 16220640 1007 6 := moveCond 18064 18123 false y215 (by decide +kernel)
lemma y186 : X 3247200 1007 5 := moveCond 18649 18202 false y81 (by decide +kernel)
lemma y185 : X 10824000 1007 5 := moveCond 18586 18704 false y81 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y217 : X 16236000 1007 9 := xx (cc y179 (cc y204 (uu ub_11906400_6 (uu ub_15744480_6 (cc y178 (cc y130 (cc y24 (cc y26 (cc y164 (cc y100 (cc y216 (cc y215 (cc y186 (cc y214 (cc y185 ee))))))))))))))) (by decide +kernel)
lemma y191 : X 16236000 975 9 := moveCond 18056 18056 false y217 (by decide +kernel)
lemma y227 : X 29197152 1007 8 := moveCond 18136 18635 false y211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y228 : X 29224800 1007 9 := xx (cc y187 (cc y227 ee)) (by decide +kernel)
lemma y188 : X 29224800 975 9 := moveCond 18056 18056 false y228 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y177 : X 16235520 975 7 := xx (ss y130 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z238 : E 33554400 975 11 [] := zz (cc y192 (ss y187 (by decide) (cc y193 (cc y191 (ss y190 (by decide) (cc y86 (cc y188 (ss y178 (by decide) (ss y130 (by decide) (ss y179 (by decide) (ss y24 (by decide) (ss y26 (by decide) (cc y177 (ss y28 (by decide) (ss y176 (by decide) ee))))))))))))))) (@fdone 33554400 11 975 [] qz238 (by decide +kernel) (shTransfer (p := vz238 11) shz238 fa78))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z239 : E 33554400 943 11 [1082401] := zz (cc y203 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y213 : X 32472000 1007 9 := xx (cc y172 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y212 : X 32538592 879 9 := xx (ss y211 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z240 : E 33554400 879 11 [2164802,1082401] := zz (ss y211 (by decide) (ss y217 (by decide) (ss y190 (by decide) (ss y172 (by decide) (ss y101 (by decide) (ss y213 (by decide) (cc y212 (ss y178 (by decide) (ss y130 (by decide) (ss y179 (by decide) (ss y187 (by decide) (ss y164 (by decide) (ss y100 (by decide) (ss y204 (by decide) (ss y167 (by decide) ee))))))))))))))) (@fdone 33554400 11 879 [2164802,1082401] qz240 (by decide +kernel) (shTransfer (p := vz240 11) shz240 fa84))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z241 : E 33554400 751 11 [4329604,2164802,1082401] := zz (cc y226 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z242 : E 33554400 495 11 [8659208,4329604,2164802,1082401] := zz (ss y190 (by decide) (cc y173 (cc y103 (ss y172 (by decide) (ss y101 (by decide) (uu ub_29224800_8 (ss y187 (by decide) (ss y217 (by decide) (ss y28 (by decide) (ss y176 (by decide) (ss y167 (by decide) (ss y99 (by decide) (ss y189 (by decide) (uu ub_27060000_6 (uu ub_29197152_6 (uu ub_31389600_7 (uu ub_33522656_7 (ss y178 (by decide) (ss y130 (by decide) (ss y179 (by decide) (ss y24 (by decide) (ss y26 (by decide) (ss y164 (by decide) (ss y100 (by decide) (ss y204 (by decide) ee))))))))))))))))))))))))) (@fdone 33554400 11 495 [8659208,4329604,2164802,1082401] qz242 (by decide +kernel) (shTransfer (p := vz242 11) shz242 fa88))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z243 : E 33554400 1007 11 [17318416,8659208,4329604,2164802,1082401] := zz (cc y187 (cc y211 (cc y217 (cc y190 (cc y227 (cc y228 (cc y172 (cc y101 (cc y213 (cc y178 (cc y130 (cc y179 (cc y24 (cc y26 (cc y164 ee))))))))))))))) (@fdone 33554400 11 1007 [17318416,8659208,4329604,2164802,1082401] qz243 (by decide +kernel) (shTransfer (p := vz243 11) shz243 fa94))
lemma z244 : E 33554400 1007 11 [8659208,4329604,2164802,1082401] := rsplit 17318416 (by decide) z242 z243
lemma z245 : E 33554400 1007 11 [4329604,2164802,1082401] := rsplit 8659208 (by decide) z241 z244
lemma z246 : E 33554400 1007 11 [2164802,1082401] := rsplit 4329604 (by decide) z240 z245
lemma z247 : E 33554400 1007 11 [1082401] := rsplit 2164802 (by decide) z239 z246
lemma z248 : E 33554400 1007 11 [] := rsplit 1082401 (by decide) z238 z247
lemma y7004 : X 33554400 1007 11 := subFromRoot z248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z256 : E 33554431 1007 12 [17318416,8659208,4329604,2164802,1082401] := zz (cc y7004 ee) (by decide +kernel)
lemma z257 : E 33554431 1007 12 [8659208,4329604,2164802,1082401] := rsplit 17318416 (by decide) z255 z256
lemma z258 : E 33554431 1007 12 [4329604,2164802,1082401] := rsplit 8659208 (by decide) z254 z257
lemma z259 : E 33554431 1007 12 [2164802,1082401] := rsplit 4329604 (by decide) z253 z258
lemma z260 : E 33554431 1007 12 [1082401] := rsplit 2164802 (by decide) z252 z259
lemma z261 : E 33554431 1007 12 [] := rsplit 1082401 (by decide) z251 z260
lemma coreX1007 : X 33554431 1007 12 := subFromRoot z261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y270 : X 744150 894 8 := xx (cc y40 ee) (by decide +kernel)
lemma y272 : X 777239 894 8 := moveCond 18578 18577 true y270 (by decide +kernel)
lemma y142 : X 709653 894 7 := moveCond 18072 18592 false y266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y269 : X 710325 894 8 := xx (cc y142 ee) (by decide +kernel)
lemma y271 : X 754423 894 8 := moveCond 18578 18577 true y269 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y267 : X 24311 894 8 := xx (cc y266 ee) (by decide +kernel)
lemma y268 : X 236775 894 8 := moveCond 18066 18577 true y267 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y263 : X 642675 1022 5 := xx ee (by decide +kernel)
lemma y264 : X 777952 895 5 := moveCond 18578 18577 true y263 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y273 : X 777975 894 10 := xx (cc y272 (cc y271 (cc y270 (cc y269 (cc y268 (cc y267 (ss y264 (by decide) (ss y263 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z262 : E 33554431 894 12 [] := zz (cc y273 ee) (by decide +kernel)
lemma y286 : X 15855 893 8 := moveCond 18120 18060 false y56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y290 : X 32767 893 9 := xx (cc y286 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y289 : X 507375 893 9 := xx (cc y286 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y288 : X 1014750 893 9 := xx (cc y56 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y287 : X 1016831 893 9 := xx (cc y56 ee) (by decide +kernel)
lemma y285 : X 31710 893 8 := moveCond 18120 18056 false y56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y233 : X 22730421 895 8 := xx (cc y147 (cc y135 ee)) (by decide +kernel)
lemma y283 : X 1048544 893 8 := moveCond 18195 18651 true y233 (by decide +kernel)
lemma y150 : X 30653 893 7 := moveCond 18578 18065 true y36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y143 : X 951229 893 7 := xx (cc y54 ee) (by decide +kernel)
lemma y149 : X 439725 893 7 := moveCond 18067 18211 true y143 (by decide +kernel)
lemma y282 : X 744150 893 7 := moveCond 18148 18057 true y65 (by decide +kernel)
lemma y281 : X 913248 1021 7 := moveCond 18084 18144 true y124 (by decide +kernel)
lemma y145 : X 947100 893 7 := moveCond 18193 18146 false y36 (by decide +kernel)
lemma y280 : X 980896 1021 7 := moveCond 18195 18651 true y147 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y278 : X 1047583 895 7 := xx (cc y133 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y277 : X 1023 893 6 := xx ee (by decide +kernel)
lemma y148 : X 13741 893 6 := moveCond 18713 18130 false y29 (by decide +kernel)
lemma y144 : X 29596 893 6 := moveCond 18713 18146 false y29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y276 : X 32736 893 6 := xx ee (by decide +kernel)
lemma ub_14798_5 : SubRefute 14798 5 :=
  moveMask 18058 18074 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y275 : X 473550 1021 6 := xx (uu ub_14798_5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y274 : X 507360 893 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y291 : X 1048575 893 11 := xx (cc y290 (cc y289 (ss y245 (by decide) (cc y288 (cc y287 (uu ub_913275_8 (uu ub_980925_8 (cc y286 (cc y285 (cc y56 (cc y283 (ss y244 (by decide) (cc y150 (cc y149 (ss y147 (by decide) (cc y282 (ss y119 (by decide) (ss y133 (by decide) (ss y281 (by decide) (cc y145 (cc y143 (ss y280 (by decide) (ss y278 (by decide) (uu ub_372075_6 (uu ub_492015_6 (uu ub_506895_6 (uu ub_845625_6 (uu ub_879450_6 (uu ub_885627_6 (uu ub_979997_6 (cc y277 (ss y229 (by decide) (cc y148 (ss y241 (by decide) (cc y144 (cc y276 (ss y132 (by decide) (ss y243 (by decide) (ss y275 (by decide) (cc y274 ee)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z263 : E 33554431 893 12 [31] := zz (cc y291 ee) (by decide +kernel)
lemma y155 : X 439725 891 7 := moveCond 18064 18587 true y119 (by decide +kernel)
lemma y154 : X 13741 891 6 := moveCond 18120 18057 true y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y326 : X 507375 891 9 := xx (uu ub_15855_7 (cc y155 (uu ub_372075_6 (uu ub_492015_6 (uu ub_506895_6 (ss y229 (by decide) (cc y154 (ss y132 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z216 : E 980925 894 9 [] := zz (cc y142 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217 : E 980925 893 9 [31] := zz (cc y148 (cc y144 (cc y150 (cc y149 (ss y147 (by decide) (cc y54 (cc y145 (cc y143 ee)))))))) (by decide +kernel)
lemma y157 : X 29596 891 6 := moveCond 18148 18057 true y132 (by decide +kernel)
lemma y156 : X 30653 891 7 := moveCond 18578 18065 true y108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y152 : X 30624 891 5 := xx ee (by decide +kernel)
lemma ub_947072_4 : SubRefute 947072 4 :=
  moveMask 18065 18146 false ub_229607_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y153 : X 980896 891 7 := xx (uu ub_845600_5 (cc y152 (ss y151 (by decide) (uu ub_947072_4 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z218 : E 980925 891 9 [992,31] := zz (cc y154 (cc y157 (cc y156 (cc y155 (ss y134 (by decide) (ss y147 (by decide) (cc y153 (uu ub_947100_6 ee)))))))) (by decide +kernel)
lemma y158 : X 918428 887 6 := moveCond 18148 18121 true y132 (by decide +kernel)
lemma y159 : X 951229 887 7 := moveCond 18148 18641 true y147 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z219 : E 980925 887 9 [31744,992,31] := zz (ss y134 (by decide) (ss y147 (by decide) (cc y158 (cc y159 (uu ub_439725_6 (uu ub_947100_6 (uu ub_979997_6 (uu ub_980896_6 ee)))))))) (by decide +kernel)
lemma ub_13741_5 : SubRefute 13741 5 :=
  moveMask 18058 18074 false ub_7399_5 (by decide +kernel)
lemma ub_29596_5 : SubRefute 29596 5 :=
  moveMask 18058 18714 false ub_7399_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z220 : E 980925 895 9 [1015808,31744,992,31] := zz (cc y134 (cc y147 (uu ub_13741_5 (uu ub_29596_5 (uu ub_30653_6 (uu ub_439725_6 (uu ub_918428_5 (uu ub_947100_6 ee)))))))) (by decide +kernel)
lemma z221 : E 980925 895 9 [31744,992,31] := rsplit 1015808 (by decide) z219 z220
lemma z222 : E 980925 895 9 [992,31] := rsplit 31744 (by decide) z218 z221
lemma z223 : E 980925 895 9 [31] := rsplit 992 (by decide) z217 z222
lemma z224 : E 980925 895 9 [] := rsplit 31 (by decide) z216 z223
lemma y7000 : X 980925 895 9 := subFromRoot z224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y343 : X 1048575 895 10 := xx (cc y245 ee) (by decide +kernel)
lemma y327 : X 1048575 891 10 := moveCond 18056 18056 false y343 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y230 : X 23790294 887 8 := xx (cc y72 ee) (by decide +kernel)
lemma y316 : X 7347431 891 8 := moveCond 18120 18571 false y230 (by decide +kernel)
lemma y321 : X 7576583 891 8 := moveCond 18136 18571 false y230 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y325 : X 7576807 891 9 := xx (cc y316 ee) (by decide +kernel)
lemma y328 : X 15744480 895 7 := moveCond 18128 18698 false y104 (by decide +kernel)
lemma ub_14694862_6 : SubRefute 14694862 6 :=
  moveMask 18570 18200 false ub_879450_6 (by decide +kernel)
lemma ub_14694848_5 : SubRefute 14694848 5 :=
  moveMask 18698 18074 false ub_11627_5 (by decide +kernel)
lemma ub_6297798_4 : SubRefute 6297798 4 :=
  moveMask 18057 18720 true ub_15375_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11545952_4 : SubRefute 11545952 4 :=
  proveMask 2105376 262143 0 0 [] ball_nil (by decide +kernel)
lemma y337 : X 231 895 4 := moveCond 18632 18634 true y163 (by decide +kernel)
lemma y336 : X 462 895 4 := moveCond 18200 18122 true y23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y339 : X 15744495 895 9 := xx (uu ub_15855_7 (uu ub_7347431_7 (cc y328 (uu ub_11545963_6 (uu ub_13645229_6 (uu ub_14694862_6 (uu ub_15729135_6 (uu ub_15744015_6 (cc y229 (cc y332 (uu ub_11627_5 (uu ub_13741_5 (uu ub_14798_5 (uu ub_7340263_5 (uu ub_7347424_5 (uu ub_11545611_5 (uu ub_14694848_5 (cc y338 (uu ub_15375_4 (uu ub_6297798_4 (uu ub_11534699_4 (uu ub_11545952_4 (uu ub_13645216_4 (cc y337 (cc y336 ee))))))))))))))))))))))))) (@fdone 15744495 9 895 [] qy339 (by decide +kernel) (shTransfer (p := vy339 9) shy339 fa468))
lemma y317 : X 15744495 891 9 := moveCond 18056 18056 false y339 (by decide +kernel)
lemma y319 : X 23091926 891 8 := moveCond 18120 18056 false y230 (by decide +kernel)
lemma y324 : X 24140823 891 8 := moveCond 18635 18065 true y198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y323 : X 24141559 891 9 := xx (cc y316 ee) (by decide +kernel)
lemma y322 : X 24894487 891 9 := moveCond 18056 18056 false y341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z225 : E 31389629 894 10 [] := zz (cc y142 ee) (by decide +kernel)
lemma ub_30278556_6 : SubRefute 30278556 6 :=
  moveMask 18120 18084 false ub_13645229_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z226 : E 31389629 893 10 [31] := zz (uu ub_980925_8 (cc y148 (cc y144 (cc y150 (cc y149 (ss y147 (by decide) (cc y54 (cc y145 (cc y143 (uu ub_980896_6 (uu ub_13645229_6 (uu ub_14071213_7 (uu ub_22730421_7 (uu ub_29389724_6 (uu ub_30278556_6 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z227 : E 31389629 891 10 [992,31] := zz (uu ub_980925_8 (cc y154 (cc y157 (cc y156 (cc y155 (ss y134 (by decide) (ss y147 (by decide) (cc y153 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y160 : X 980925 887 9 := xx (ss y147 (by decide) (cc y159 (uu ub_30653_6 (uu ub_439725_6 (uu ub_845625_6 (uu ub_947100_6 (uu ub_979997_6 (uu ub_980896_6 (ss y134 (by decide) (cc y158 (uu ub_13741_5 (uu ub_29596_5 (uu ub_844825_5 (uu ub_845600_5 (ss y146 (by decide) ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z228 : E 31389629 887 10 [31744,992,31] := zz (cc y160 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z229 : E 31389629 879 10 [1015808,31744,992,31] := zz (ss y135 (by decide) (uu ub_980925_8 (uu ub_13645229_6 (uu ub_14071213_7 (uu ub_22730421_7 (uu ub_29389724_6 (uu ub_30278556_6 (uu ub_30307228_7 (uu ub_30439357_7 (uu ub_31359933_7 (uu ub_31388701_7 (uu ub_31389600_7 (ss y134 (by decide) (ss y147 (by decide) (uu ub_13741_5 ee))))))))))))))) (@fdone 31389629 10 879 [1015808,31744,992,31] qz229 (by decide +kernel) (shTransfer (p := vz229 10) shz229 fa13))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z230 : E 31389629 895 10 [32505856,1015808,31744,992,31] := zz (uu ub_980925_8 (cc y134 (cc y147 (uu ub_13741_5 (uu ub_29596_5 (uu ub_30653_6 (uu ub_439725_6 (uu ub_918428_5 ee)))))))) (@fdone 31389629 10 895 [32505856,1015808,31744,992,31] qz230 (by decide +kernel) (shTransfer (p := vz230 10) shz230 fa18))
lemma z231 : E 31389629 895 10 [1015808,31744,992,31] := rsplit 32505856 (by decide) z229 z230
lemma z232 : E 31389629 895 10 [31744,992,31] := rsplit 1015808 (by decide) z228 z231
lemma z233 : E 31389629 895 10 [992,31] := rsplit 31744 (by decide) z227 z232
lemma z234 : E 31389629 895 10 [31] := rsplit 992 (by decide) z226 z233
lemma z235 : E 31389629 895 10 [] := rsplit 31 (by decide) z225 z234
lemma y7001 : X 31389629 895 10 := subFromRoot z235
lemma y320 : X 31488990 891 9 := moveCond 18056 18060 false y339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y340 : X 32538623 895 10 := xx (cc y339 ee) (by decide +kernel)
lemma y318 : X 32538623 891 10 := moveCond 18056 18056 false y340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y305 : X 1048544 891 8 := xx (cc y153 ee) (by decide +kernel)
lemma y309 : X 15744480 891 7 := moveCond 18128 18698 false y104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y313 : X 16236000 891 8 := xx (cc y309 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y312 : X 24895200 891 8 := xx (uu ub_7347424_5 (uu ub_7576576_5 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y311 : X 31389600 891 8 := xx (cc y153 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y329 : X 32538592 895 8 := xx (cc y328 ee) (by decide +kernel)
lemma y310 : X 32538592 891 8 := moveCond 18056 18056 false y329 (by decide +kernel)
lemma y307 : X 31488960 891 7 := moveCond 18128 18570 false y104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y308 : X 32472000 891 7 := xx (cc y307 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y314 : X 33554400 891 10 := xx (uu ub_29224800_8 (cc y305 (cc y313 (cc y312 (cc y311 (cc y310 (uu ub_33522656_7 (cc y153 (cc y309 (cc y307 (ss y115 (by decide) (cc y308 (uu ub_913248_6 (uu ub_11906400_6 (uu ub_27060000_6 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y306 : X 32767 895 8 := xx (uu ub_15855_7 ee) (by decide +kernel)
lemma y303 : X 11545963 1019 8 := moveCond 18120 18186 false y85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y304 : X 11906411 1019 9 := xx (cc y303 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z264 : E 33554431 891 12 [992,31] := zz (cc y326 (ss y245 (by decide) (ss y7000 (by decide) (cc y327 (cc y316 (cc y321 (cc y325 (cc y317 (cc y319 (cc y324 (cc y323 (cc y322 (ss y7001 (by decide) (cc y320 (cc y318 (cc y314 (uu ub_16236015_9 (uu ub_24895223_9 (uu ub_32472030_9 (uu ub_33522687_10 (uu ub_33553439_9 (ss y306 (by decide) (cc y305 (ss y303 (by decide) (ss y304 (by decide) ee))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y235 : X 24870935 887 8 := xx (cc y72 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y237 : X 24871671 887 9 := xx (cc y230 ee) (by decide +kernel)
lemma y236 : X 24894487 887 9 := moveCond 18056 18056 false y341 (by decide +kernel)
lemma y234 : X 7569415 887 6 := moveCond 18073 18656 true y132 (by decide +kernel)
lemma y232 : X 23812118 887 7 := moveCond 18120 18056 false y334 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y335 : X 23812822 895 8 := xx (uu ub_23091926_7 (uu ub_23790294_7 (cc y334 (cc y241 ee)))) (by decide +kernel)
lemma y231 : X 23812822 887 8 := moveCond 18120 18056 false y335 (by decide +kernel)
lemma ub_23790272_5 : SubRefute 23790272 5 :=
  moveMask 18201 18594 false ub_11627_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z249 : E 24895223 887 11 [] := zz (ss y245 (by decide) (cc y72 (cc y230 (cc y235 (cc y237 (cc y236 (uu ub_7576583_7 (ss y132 (by decide) (ss y134 (by decide) (ss y147 (by decide) (ss y118 (by decide) (ss y119 (by decide) (ss y133 (by decide) (cc y234 (ss y135 (by decide) (ss y233 (by decide) (cc y232 (cc y231 (uu ub_7347431_7 (uu ub_7569639_6 (uu ub_7576807_7 (uu ub_23091926_7 (uu ub_23790272_5 (uu ub_24895200_7 (ss y229 (by decide) ee))))))))))))))))))))))))) (@fdone 24895223 11 887 [] qz249 (by decide +kernel) (shTransfer (p := vz249 11) shz249 fa98))
lemma y7005 : X 24895223 887 11 := subFromRoot z249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z265 : E 33554431 887 12 [31744,992,31] := zz (cc y7005 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z266 : E 33554431 879 12 [1015808,31744,992,31] := zz (cc y252 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y342 : X 24895223 895 10 := xx (cc y245 (cc y341 ee)) (by decide +kernel)
lemma y333 : X 24140823 895 7 := moveCond 18635 18065 true y189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y331 : X 24141559 895 8 := xx (uu ub_7347431_7 ee) (by decide +kernel)
lemma y330 : X 31488960 895 7 := moveCond 18120 18058 false y104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z267 : E 33554431 895 12 [32505856,1015808,31744,992,31] := zz (uu ub_33522687_10 (cc y245 (cc y7000 (cc y343 (cc y339 (cc y341 (cc y342 (cc y7001 (cc y340 (uu ub_507375_8 (uu ub_1016831_8 (uu ub_16220655_8 (uu ub_16236015_9 (uu ub_24871671_8 (uu ub_31488990_8 (uu ub_32441310_8 (uu ub_32472030_9 (uu ub_33553439_9 (uu ub_33554400_9 (cc y306 (cc y233 (cc y335 (cc y333 (cc y331 (cc y117 (cc y330 (cc y115 (cc y329 (uu ub_913275_8 (uu ub_1014750_7 (uu ub_1048544_7 (uu ub_7576807_7 (uu ub_14071213_7 (uu ub_16235535_7 (uu ub_16236000_7 (uu ub_24895200_7 (uu ub_29223963_8 (uu ub_29224800_8 (uu ub_29224827_9 (uu ub_30307228_7 ee)))))))))))))))))))))))))))))))))))))))) (@fdone 33554431 12 895 [32505856,1015808,31744,992,31] qz267 (by decide +kernel) (shTransfer (p := vz267 12) shz267 fa469))
lemma z268 : E 33554431 895 12 [1015808,31744,992,31] := rsplit 32505856 (by decide) z266 z267
lemma z269 : E 33554431 895 12 [31744,992,31] := rsplit 1015808 (by decide) z265 z268
lemma z270 : E 33554431 895 12 [992,31] := rsplit 31744 (by decide) z264 z269
lemma z271 : E 33554431 895 12 [31] := rsplit 992 (by decide) z263 z270
lemma z272 : E 33554431 895 12 [] := rsplit 31 (by decide) z262 z271
lemma coreX895 : X 33554431 895 12 := subFromRoot z272
lemma y161 : X 32441310 879 9 := moveCond 18120 18060 false y339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33521695_7 : SubRefute 33521695 7 :=
  proveMask 2523155 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z236 : E 33522687 879 11 [] := zz (cc y162 (ss y101 (by decide) (cc y161 (uu ub_16220655_8 (uu ub_23790294_7 (ss y100 (by decide) (ss y116 (by decide) (ss y99 (by decide) (ss y117 (by decide) (uu ub_984030_7 (uu ub_1016831_8 (uu ub_7340263_5 (uu ub_7569415_5 (uu ub_7569639_6 (uu ub_15139278_6 (uu ub_15729135_6 (uu ub_23069398_5 (uu ub_30278556_6 (uu ub_31359933_7 (uu ub_31458270_6 (uu ub_32440350_6 (uu ub_33521695_7 (uu ub_33522656_7 (ss y118 (by decide) (ss y119 (by decide) ee))))))))))))))))))))))))) (@fdone 33522687 11 879 [] qz236 (by decide +kernel) (shTransfer (p := vz236 11) shz236 fa23))
lemma y7002 : X 33522687 879 11 := subFromRoot z236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33553408_6 : SubRefute 33553408 6 :=
  proveMask 2535424 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y251 : X 33554400 879 11 := xx (ss y217 (by decide) (ss y190 (by decide) (ss y228 (by decide) (ss y213 (by decide) (cc y212 (ss y187 (by decide) (ss y211 (by decide) (ss y227 (by decide) (ss y172 (by decide) (ss y101 (by decide) (uu ub_1048544_7 (uu ub_31389600_7 (uu ub_33522656_7 (ss y179 (by decide) (ss y204 (by decide) (ss y176 (by decide) (ss y189 (by decide) (cc y139 (uu ub_913248_6 (uu ub_980896_6 (uu ub_27060000_6 (uu ub_33553408_6 (ss y178 (by decide) (ss y130 (by decide) (ss y24 (by decide) ee))))))))))))))))))))))))) (@fdone 33554400 11 879 [] qy251 (by decide +kernel) (shTransfer (p := vy251 11) shy251 fa111))
lemma y250 : X 31488990 879 9 := moveCond 18056 18060 false y339 (by decide +kernel)
lemma y249 : X 23091222 879 6 := moveCond 18184 18065 true y167 (by decide +kernel)
lemma y248 : X 6150 895 3 := moveCond 18632 18641 true y90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y246 : X 23091200 879 4 := xx ee (by decide +kernel)
lemma y247 : X 23789568 879 4 := moveCond 18120 18056 false y246 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z250 : E 33554431 879 13 [] := zz (cc y252 (cc y7002 (cc y251 (ss y7001 (by decide) (ss y190 (by decide) (cc y250 (ss y211 (by decide) (ss y101 (by decide) (ss y135 (by decide) (ss y189 (by decide) (cc y137 (ss y178 (by decide) (ss y130 (by decide) (ss y100 (by decide) (cc y249 (ss y116 (by decide) (ss y248 (by decide) (ss y180 (by decide) (uu ub_31389600_7 (cc y247 (uu ub_7340263_5 (uu ub_7569415_5 (cc y246 ee))))))))))))))))))))))) (@fdone 33554431 13 879 [] qz250 (by decide +kernel) (shTransfer (p := vz250 13) shz250 fa119))
lemma coreX879 : X 33554431 879 13 := subFromRoot z250
open PEqualNP.CircuitLowerBounds
def cellsN6 : ℕ := 36
def full6 : ℕ := 68719476735
def target6 : ℕ := 2188758371
lemma full6_eq : full6 = 2 ^ cellsN6 - 1 := by decide +kernel
lemma full6_testBit (r : ℕ) : full6.testBit r = decide (r < cellsN6) := by
  rw [full6_eq, Nat.testBit_two_pow_sub_one]
def cells6 : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def row6 (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def samples6 : List (List Bool) := cells6.map row6
def input6 : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
theorem beh_lt6 {W : List (List Bool)} (hN : W.length = cellsN6) (i r : ℕ) (hr : cellsN6 ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma and_full6 {x : ℕ} (hx : ∀ r, cellsN6 ≤ r → x.testBit r = false) : x &&& full6 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, full6_testBit]
  by_cases h : r < cellsN6 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma or_full6 {x : ℕ} (hx : ∀ r, cellsN6 ≤ r → x.testBit r = false) : x ||| full6 = full6 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, full6_testBit]
  by_cases h : r < cellsN6 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
theorem beh_new6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = cellsN6) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < cellsN6 → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (cellsN6 ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_step6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = cellsN6) (av : Finset ℕ) (hinv : ∀ i, inAvailM full6 av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM full6 av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM full6 a b) ∨
        (∃ a ∈ av, z ∈ uopM full6 a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_lt6 hN
  have hmk : ∀ r, cellsN6 ≤ r → full6.testBit r = false := fun r hr => by rw [full6_testBit]; simp; omega
  have hmk' : ∀ r, r < cellsN6 → full6.testBit r = true := fun r hr => by rw [full6_testBit]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨full6, Or.inl (Or.inr (Or.inl rfl)), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨full6, Or.inl (Or.inr (Or.inl rfl)), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨full6 ^^^ beh W i, ?_, beh_new6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : full6 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : full6 ^^^ beh W i = full6
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = full6
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, and_full6 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, and_full6 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = full6
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, or_full6 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, or_full6 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨full6 ^^^ beh W i, ?_, beh_new6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : full6 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : full6 ^^^ beh W i = full6
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
theorem to_build6 (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : target6 ≠ 0) (ht1 : target6 ≠ full6) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = cellsN6 →
      (∀ i, inAvailM full6 av (beh W i)) → ∀ o, beh (stepAll gs W) o = target6 →
      build (bopM full6) (uopM full6) target6 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_step6 hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = cellsN6 := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM full6 av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM full6 (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM full6 (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma samples6_len : samples6.length = cellsN6 := by decide +kernel
lemma samples6_width : ∀ w ∈ samples6, w.length = 12 := by decide +kernel
abbrev primary6 : Finset ℕ := input6.toFinset
theorem six_in_initial (i : ℕ) : inAvailM full6 primary6 (beh samples6 i) := by
  by_cases hi : i < 12
  · have allInputs : (List.range 12).all (fun n => input6.contains (beh samples6 n)) = true := by decide +kernel
    exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp allInputs i (List.mem_range.mpr hi)))))
  · exact Or.inl (beh_beyond samples6_width (Nat.le_of_not_lt hi))
theorem six_goal : enc (cells6.map (fun p => (2188758371 : ℕ).testBit (6 * p.1.val + p.2.val))) = target6 := by decide +kernel
theorem six_build_of_rep {C : Circuit} {k : ℕ} (hF : ∀ g ∈ C.gates, okGateN g)
    (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2188758371 : ℕ).testBit (6 * u.val + v.val)) C) :
    build (bopM 68719476735) (uopM 68719476735) 2188758371 k primary6 := by
  have hfin : beh (stepAll C.gates samples6) C.output = target6 := by
    rw [← six_goal, beh, stepAll_eq, List.map_map]
    congr 1; unfold samples6; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  exact build_mono (to_build6 C.gates hF (by decide) (by decide) 12 samples6 primary6
    samples6_width samples6_len six_in_initial C.output hfin) hs
def sixStock (bank : Finset ℕ) (H : ℕ) : Finset ℕ :=
  (bank.image (fun v => v &&& H)).filter (fun v => v ≠ 0 ∧ v ≠ H)
theorem sliceTrace {M6 target6 H M5 target5 K J : ℕ} {S bank stock5 : Finset ℕ}
    (drop need : Finset ℕ) (xs : List (ℕ × ℕ)) {zs : List ℕ}
    (sbank : S ⊆ bank) (nodrop : ∀ w ∈ drop, w ∉ S) (needed : need ⊆ S)
    (cert : H &&& M6 = H ∧ target6 &&& H ≠ 0 ∧ target6 &&& H ≠ H ∧
      permGateWord xs H = M5 ∧ permGateWord xs (target6 &&& H) = target5 ∧
      ((sixStock (bank \ drop) H).image (permGateWord xs)) ⊆ stock5 ∧
      (∀ w ∈ need, isFlatOn H w = true) ∧ K ≤ J + need.card)
    (lower : ¬ build (bopM M5) (uopM M5) target5 J stock5)
    (hl : zs.length ≤ K) (tr : liveTrace (bopM M6) (uopM M6) target6 zs S) : False := by
  obtain ⟨sub,hn0,hn1,mm,tt,inputs,flat,slack⟩ := cert
  have inv : ∀ w ∈ S, inAvailM H (sixStock (bank \ drop) H) (w &&& H) := by
    intro w hw
    by_cases h0 : w &&& H = 0
    · exact Or.inl h0
    by_cases h1 : w &&& H = H
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨?_,h0,h1⟩))
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨sbank hw,fun hh => nodrop w hh hw⟩)
  obtain ⟨u,hu,hbuilt⟩ := liveTrace_proj_submat sub hn0 hn1 zs S _ tr inv
  have included : need ⊆ S.filter (fun w => isFlatOn H w = true) := by
    intro w hw; exact Finset.mem_filter.mpr ⟨needed hw,flat w hw⟩
  have countBound := Finset.card_le_card included
  have hb := permGateWord_build xs H (target6 &&& H) u _ hbuilt
  rw [mm,tt] at hb
  exact lower (build_mono (build_subset hb inputs) (by omega))
abbrev coreRef (a k : ℕ) : Prop := ¬ build (bopM 33554431) (uopM 33554431) 2536115 k (avMA 33554431 (inpA a))
abbrev bits42 : List (ℕ × ℕ) := [(35,24),(33,23),(34,22),(31,21),(30,20),(23,19),(21,18),(22,17),(19,16),(18,15),(17,14),(15,13),(16,12),(13,11),(12,10),(11,9),(9,8),(10,7),(7,6),(6,5),(5,4),(4,2)]
abbrev bits44 : List (ℕ × ℕ) := [(35,24),(33,23),(32,22),(31,21),(30,20),(23,19),(21,18),(20,17),(19,16),(18,15),(17,14),(15,13),(14,12),(13,11),(12,10),(11,9),(9,8),(8,7),(7,6),(6,5),(5,4)]
abbrev bits52 : List (ℕ × ℕ) := [(29,24),(27,23),(28,22),(25,21),(24,20),(23,19),(21,18),(22,17),(19,16),(18,15),(17,14),(15,13),(16,12),(13,11),(12,10),(11,9),(9,8),(10,7),(7,6),(6,5),(5,4),(4,2)]
abbrev bits54 : List (ℕ × ℕ) := [(29,24),(27,23),(26,22),(25,21),(24,20),(23,19),(21,18),(20,17),(19,16),(18,15),(17,14),(15,13),(14,12),(13,11),(12,10),(11,9),(9,8),(8,7),(7,6),(6,5),(5,4)]
theorem six_lower (all11 : coreRef 1023 11) (noRow12 : coreRef 1007 12)
    (noCol12 : coreRef 895 12) (noBoth13 : coreRef 879 13) :
    ¬ build (bopM 68719476735) (uopM 68719476735) 2188758371 13 primary6 := by
  intro hb
  obtain ⟨zs, hlen, S, hS, hpor⟩ := exists_min_por hb
  have tr := livePor_to_trace hpor
  by_cases hr1 : 1056964608 ∈ S
  ·
    by_cases hc1 : 4363141380 ∈ S
    ·
      apply sliceTrace (H := 63366479611) (stock5 := avMA 33554431 (inpA 1023)) (K := 13) (J := 11) ∅ {1056964608,4363141380} bits42 hS _ _ _ all11 hlen tr
      all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
    · by_cases hc2 : 17452565520 ∈ S
      ·
        apply sliceTrace (H := 50478382063) (stock5 := avMA 33554431 (inpA 1023)) (K := 13) (J := 11) ∅ {1056964608,17452565520} bits44 hS _ _ _ all11 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      ·
        apply sliceTrace (H := 50478382063) (stock5 := avMA 33554431 (inpA 895)) (K := 13) (J := 12) {4363141380,17452565520} {1056964608} bits44 hS _ _ _ noCol12 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
  · by_cases hr2 : 67645734912 ∈ S
    ·
      by_cases hc1 : 4363141380 ∈ S
      ·
        apply sliceTrace (H := 1005567739) (stock5 := avMA 33554431 (inpA 1023)) (K := 13) (J := 11) ∅ {67645734912,4363141380} bits52 hS _ _ _ all11 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      · by_cases hc2 : 17452565520 ∈ S
        ·
          apply sliceTrace (H := 801045487) (stock5 := avMA 33554431 (inpA 1023)) (K := 13) (J := 11) ∅ {67645734912,17452565520} bits54 hS _ _ _ all11 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
        ·
          apply sliceTrace (H := 801045487) (stock5 := avMA 33554431 (inpA 895)) (K := 13) (J := 12) {4363141380,17452565520} {67645734912} bits54 hS _ _ _ noCol12 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
    ·
      by_cases hc1 : 4363141380 ∈ S
      ·
        apply sliceTrace (H := 1005567739) (stock5 := avMA 33554431 (inpA 1007)) (K := 13) (J := 12) {1056964608,67645734912} {4363141380} bits52 hS _ _ _ noRow12 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      · by_cases hc2 : 17452565520 ∈ S
        ·
          apply sliceTrace (H := 801045487) (stock5 := avMA 33554431 (inpA 1007)) (K := 13) (J := 12) {1056964608,67645734912} {17452565520} bits54 hS _ _ _ noRow12 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
        ·
          apply sliceTrace (H := 801045487) (stock5 := avMA 33554431 (inpA 879)) (K := 13) (J := 13) {1056964608,67645734912,4363141380,17452565520} ∅ bits54 hS _ _ _ noBoth13 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
theorem unrestrictedLower {C : PEqualNP.CircuitLowerBounds.Circuit}
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C) :
    14 ≤ C.size := by
  by_contra h
  exact six_lower coreX1023 coreX1007 coreX895 coreX879
    (six_build_of_rep (fun g hg => ⟨(hF g hg).1,(hF g hg).2⟩) (by omega) hrep)
open PEqualNP.CircuitLowerBounds
def circuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [12, 3]⟩,
        ⟨GateOp.and, [13, 11]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [19, 1]⟩,
        ⟨GateOp.or, [18, 16]⟩,
        ⟨GateOp.and, [21, 20]⟩,
        ⟨GateOp.not, [22]⟩,
        ⟨GateOp.or, [21, 20]⟩,
        ⟨GateOp.and, [23, 24]⟩ ]
    output := 25 }
theorem upper : ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, by decide, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
end PEqualNP.Outside.V_meta_124697__k14_aux
open PEqualNP.Outside.V_meta_124697__k14_aux in
theorem PEqualNP.Outside.V_meta_124697__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨upper, fun _ hF _ _ hrep => unrestrictedLower hF hrep⟩
