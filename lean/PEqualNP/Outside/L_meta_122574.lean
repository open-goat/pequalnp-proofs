import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122574

open PEqualNP.CircuitLowerBounds

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k k' : ℕ} {A B : Finset α}
    (hk : k ≤ k') (hAB : A ⊆ B) (h : build ops goal k A) : build ops goal k' B := by
  induction hk with
  | refl =>
    induction k generalizing A B with
    | zero => exact hAB h
    | succ k ih =>
      rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
      · exact Or.inl (ih hAB skip)
      · exact Or.inr ⟨a, hAB ha, b, hAB hb, hab, z, hz, ih (Finset.insert_subset_insert z hAB) tail⟩
  | step _ ih => exact Or.inl ih

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

theorem build_expand {ops : α → α → Finset α} {goal : α} {a0 S : Finset α}
    (h1 : ∀ u ∈ S, u ∈ a0 ∨ ∃ a ∈ a0, ∃ b ∈ a0, a ≠ b ∧ u ∈ ops a b)
    {m : ℕ} (hb : build ops goal m S) :
    build ops goal (m + (S \ a0).card) a0 := by
  have aux : ∀ (T A : Finset α),
      (∀ u ∈ T, ∃ a ∈ a0, ∃ b ∈ a0, a ≠ b ∧ u ∈ ops a b) →
      a0 ⊆ A →
      build ops goal m (T ∪ A) →
      build ops goal (m + T.card) A := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro A _ _ h
      simpa using h
    | @insert x T hx ih =>
      intro A hT hsub h
      have hT' : ∀ u ∈ T, ∃ a ∈ a0, ∃ b ∈ a0, a ≠ b ∧ u ∈ ops a b :=
        fun u hu => hT u (Finset.mem_insert_of_mem hu)
      obtain ⟨a, ha, b, hb', hab, hzx⟩ := hT x (Finset.mem_insert_self x T)
      have h1' : build ops goal m (T ∪ insert x A) := by
        convert h using 1
        ext u; simp [or_left_comm]
      have h2' := ih (insert x A) hT' (hsub.trans (Finset.subset_insert x A)) h1'
      rw [Finset.card_insert_of_notMem hx, ← Nat.add_assoc]
      exact Or.inr ⟨a, hsub ha, b, hsub hb', hab, x, hzx, h2'⟩
  have hSsub : S ⊆ (S \ a0) ∪ a0 := by
    intro u hu
    by_cases h0 : u ∈ a0
    · exact Finset.mem_union_right _ h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, h0⟩)
  have hT : ∀ u ∈ S \ a0, ∃ a ∈ a0, ∃ b ∈ a0, a ≠ b ∧ u ∈ ops a b := by
    intro u hu
    have hu' := Finset.mem_sdiff.mp hu
    exact (h1 u hu'.1).resolve_left hu'.2
  exact aux (S \ a0) a0 hT (Finset.Subset.refl _) (build_mono (Nat.le_refl _) hSsub hb)

lemma perm_of_subset_nodup {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h12 : ∀ a ∈ l1, a ∈ l2) (h21 : ∀ a ∈ l2, a ∈ l1) : l1.Perm l2 :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr fun a => ⟨h12 a, h21 a⟩

end Live

def opsList (dm a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b, Nat.land a (Nat.xor b dm), Nat.land (Nat.xor a dm) b]

def bop (dm a b : ℕ) : Finset ℕ :=
  (opsList dm a b).toFinset.erase 0

lemma bop_comm (dm a b : ℕ) : bop dm a b = bop dm b a := by
  ext z
  simp only [bop, opsList, Finset.mem_erase, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [show Nat.land a b = Nat.land b a from Nat.and_comm a b,
      show Nat.lor a b = Nat.lor b a from Nat.or_comm a b,
      show Nat.land a (Nat.xor b dm) = Nat.land (Nat.xor b dm) a from Nat.and_comm ..,
      show Nat.land (Nat.xor a dm) b = Nat.land b (Nat.xor a dm) from Nat.and_comm ..]
  tauto

lemma bit_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma bit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma bit_xor (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

lemma opsList_mask_pres {dm a b z : ℕ} (ha : Nat.land a dm = a) (hb : Nat.land b dm = b)
    (hz : z ∈ opsList dm a b) : Nat.land z dm = z := by
  have hta : ∀ i, dm.testBit i = false → a.testBit i = false := fun i hi => by
    have h := congrArg (fun n => n.testBit i) ha; rw [bit_land, hi, Bool.and_false] at h; exact h.symm
  have htb : ∀ i, dm.testBit i = false → b.testBit i = false := fun i hi => by
    have h := congrArg (fun n => n.testBit i) hb; rw [bit_land, hi, Bool.and_false] at h; exact h.symm
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> (
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_lor, bit_xor]
    cases hd : dm.testBit i
    · simp [hta i hd, htb i hd]
    · simp)

lemma opsList_restrict {dm dom a b z : ℕ} (hdom : Nat.land dom dm = dom)
    (hz : z ∈ opsList dm a b) :
    (Nat.land a dom = 0 → Nat.land z dom = 0 ∨ Nat.land z dom = Nat.land b dom) ∧
    (Nat.land b dom = 0 → Nat.land z dom = 0 ∨ Nat.land z dom = Nat.land a dom) ∧
    (Nat.land z dom ∈ opsList dom (Nat.land a dom) (Nat.land b dom)) := by
  have hbit : ∀ i, dom.testBit i = true → dm.testBit i = true := by
    intro i hi
    have h := congrArg (fun n => n.testBit i) hdom
    rw [bit_land, hi, Bool.true_and] at h
    exact h
  have h3 : Nat.land (Nat.land a (Nat.xor b dm)) dom =
      Nat.land (Nat.land a dom) (Nat.xor (Nat.land b dom) dom) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_xor]
    cases hd : dom.testBit i
    · simp
    · have hdm := hbit i hd
      cases a.testBit i <;> cases b.testBit i <;> simp [hdm]
  have h4 : Nat.land (Nat.land (Nat.xor a dm) b) dom =
      Nat.land (Nat.xor (Nat.land a dom) dom) (Nat.land b dom) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_xor]
    cases hd : dom.testBit i
    · simp
    · have hdm := hbit i hd
      cases a.testBit i <;> cases b.testBit i <;> simp [hdm]
  have h1 : Nat.land (Nat.land a b) dom = Nat.land (Nat.land a dom) (Nat.land b dom) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land]; cases a.testBit i <;> cases b.testBit i <;> cases dom.testBit i <;> rfl
  have h2 : Nat.land (Nat.lor a b) dom = Nat.lor (Nat.land a dom) (Nat.land b dom) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_lor]; cases a.testBit i <;> cases b.testBit i <;> cases dom.testBit i <;> rfl
  have h0_l : ∀ x, Nat.land 0 x = 0 := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp
  have h0_r : ∀ x, Nat.land x 0 = 0 := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp
  have ho_l : ∀ x, Nat.lor 0 x = x := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp
  have ho_r : ∀ x, Nat.lor x 0 = x := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp
  have hxd_l : ∀ x, Nat.land (Nat.xor 0 dom) (Nat.land x dom) = Nat.land x dom := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_xor, Nat.zero_testBit]
    cases x.testBit i <;> cases dom.testBit i <;> rfl
  have hxd_r : ∀ x, Nat.land (Nat.land x dom) (Nat.xor 0 dom) = Nat.land x dom := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_xor, Nat.zero_testBit]
    cases x.testBit i <;> cases dom.testBit i <;> rfl
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨fun ha => Or.inl (by rw [h1, ha, h0_l]),
            fun hb => Or.inl (by rw [h1, hb, h0_r]),
            by rw [h1]; simp [opsList]⟩
  · refine ⟨fun ha => Or.inr (by rw [h2, ha, ho_l]),
            fun hb => Or.inr (by rw [h2, hb, ho_r]),
            by rw [h2]; simp [opsList]⟩
  · refine ⟨fun ha => Or.inl (by rw [h3, ha, h0_l]),
            fun hb => Or.inr (by rw [h3, hb, hxd_r]),
            by rw [h3]; simp [opsList]⟩
  · refine ⟨fun ha => Or.inr (by rw [h4, ha, hxd_l]),
            fun hb => Or.inl (by rw [h4, hb, h0_r]),
            by rw [h4]; simp [opsList]⟩

lemma opsList_self_dom {dom a z : ℕ} (ha : Nat.land a dom = a) (hz : z ∈ opsList dom a a) :
    z = 0 ∨ z = a := by
  have hbit : ∀ i, a.testBit i = true → dom.testBit i = true := by
    intro i hi
    have h := congrArg (fun n => n.testBit i) ha
    rw [bit_land, hi, Bool.true_and] at h
    exact h
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · right; apply Nat.eq_of_testBit_eq; intro i; simp
  · right; apply Nat.eq_of_testBit_eq; intro i; simp
  · left; apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_xor, Nat.zero_testBit]
    cases h : a.testBit i
    · simp
    · simp [hbit i h]
  · left; apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_land, bit_xor, Nat.zero_testBit]
    cases h : a.testBit i
    · simp
    · simp [hbit i h]

set_option maxRecDepth 100000 in
theorem live_restrict {dm dom goal : ℕ} (hdom : Nat.land dom dm = dom)
    (hg : Nat.land goal dom ≠ 0) {k : ℕ} {s : Finset ℕ}
    (h : live (bop dm) goal k s) :
    (s.filter (fun w => Nat.land w dom = 0)).card ≤ k ∧
    build (bop dom) (Nat.land goal dom) (k - (s.filter (fun w => Nat.land w dom = 0)).card)
      ((s.image (fun w => Nat.land w dom)).erase 0) := by
  let r : ℕ → ℕ := fun w => Nat.land w dom
  let C : Finset ℕ → ℕ := fun t => (t.filter (fun w => r w = 0)).card
  let img : Finset ℕ → Finset ℕ := fun t => (t.image r).erase 0
  have hrg : r goal ≠ 0 := hg
  change C s ≤ k ∧ build (bop dom) (r goal) (k - C s) (img s)
  have hC_ins : ∀ (x : ℕ) (t : Finset ℕ), C (insert x t) ≤ C t + (if r x = 0 then 1 else 0) := by
    intro x t
    simp only [C, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le x _
    · omega
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    subst h
    have hc : C {goal} = 0 := by simp [C, hrg]
    rw [hc]
    exact ⟨Nat.le_refl 0, Finset.mem_erase.mpr ⟨hrg, Finset.mem_image_of_mem r (Finset.mem_singleton_self goal)⟩⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hzout, rest, rfl, tail⟩
    · obtain ⟨hC, hB⟩ := ih skip
      exact ⟨Nat.le_succ_of_le hC, build_mono (by omega) (Finset.Subset.refl _) hB⟩
    · obtain ⟨hC', hB'⟩ := ih tail
      have hz_ops : z ∈ opsList dm a b := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
      obtain ⟨hza, hzb, hzop⟩ := opsList_restrict hdom hz_ops
      have hzrest : z ∉ rest := fun hm => hzout (by simp [hm])
      have hC_s' : C (insert z rest) = C rest + if r z = 0 then 1 else 0 := by
        simp only [C, Finset.filter_insert]
        split_ifs with h0
        · rw [Finset.card_insert_of_notMem (by simp [hzrest])]
        · omega
      have hC_s_le : C (insert a (insert b rest)) ≤
          C rest + (if r a = 0 then 1 else 0) + (if r b = 0 then 1 else 0) := by
        have h1 := hC_ins a (insert b rest)
        have h2 := hC_ins b rest
        omega
      have himg_sub : ∀ u, u ∈ img rest → u ∈ img (insert a (insert b rest)) := by
        intro u hu
        have hu' := Finset.mem_erase.mp hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
        exact Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r (by simp [hx])⟩
      by_cases hra : r a = 0
      · have hrz : r z = 0 ∨ r z = r b := hza hra
        have hC_step : C (insert a (insert b rest)) ≤ C (insert z rest) + 1 := by
          by_cases hrb : r b = 0
          · have hrz0 : r z = 0 := by rcases hrz with h | h <;> simp_all
            simp only [hrz0, ite_true] at hC_s'
            simp only [hra, hrb, ite_true] at hC_s_le
            omega
          · simp only [hra, hrb, ite_true, ite_false] at hC_s_le
            omega
        have himg_step : img (insert z rest) ⊆ img (insert a (insert b rest)) := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases hrz with h0 | hrb'
            · exact (hu'.1 h0).elim
            · refine Finset.mem_erase.mpr ⟨hu'.1, ?_⟩
              rw [hrb']
              exact Finset.mem_image_of_mem r (by simp)
          · exact himg_sub _ (Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r hx'⟩)
        exact ⟨by omega, build_mono (by omega) himg_step hB'⟩
      · by_cases hrb : r b = 0
        · have hrz : r z = 0 ∨ r z = r a := hzb hrb
          have hC_step : C (insert a (insert b rest)) ≤ C (insert z rest) + 1 := by
            simp only [hra, hrb, ite_true, ite_false] at hC_s_le
            omega
          have himg_step : img (insert z rest) ⊆ img (insert a (insert b rest)) := by
            intro u hu
            have hu' := Finset.mem_erase.mp hu
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · rcases hrz with h0 | hra'
              · exact (hu'.1 h0).elim
              · refine Finset.mem_erase.mpr ⟨hu'.1, ?_⟩
                rw [hra']
                exact Finset.mem_image_of_mem r (by simp)
            · exact himg_sub _ (Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r hx'⟩)
          exact ⟨by omega, build_mono (by omega) himg_step hB'⟩
        · have hC_eq : C (insert a (insert b rest)) = C rest := by
            simp [C, Finset.filter_insert, hra, hrb]
          have hC_le : C (insert a (insert b rest)) ≤ C (insert z rest) := by omega
          by_cases hrz0 : r z = 0
          · have himg_step : img (insert z rest) ⊆ img (insert a (insert b rest)) := by
              intro u hu
              have hu' := Finset.mem_erase.mp hu
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact (hu'.1 hrz0).elim
              · exact himg_sub _ (Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r hx'⟩)
            exact ⟨by omega, build_mono (by omega) himg_step hB'⟩
          · by_cases hrab : r a = r b
            · have hrad : Nat.land (r a) dom = r a := by
                apply Nat.eq_of_testBit_eq; intro i; simp [r]
              have hzop' : r z ∈ opsList dom (r a) (r a) := by
                change r z ∈ opsList dom (r a) (r b) at hzop
                rwa [← hrab] at hzop
              have hrz_self : r z = 0 ∨ r z = r a := opsList_self_dom hrad hzop'
              have hrza : r z = r a := hrz_self.resolve_left hrz0
              have himg_step : img (insert z rest) ⊆ img (insert a (insert b rest)) := by
                intro u hu
                have hu' := Finset.mem_erase.mp hu
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · refine Finset.mem_erase.mpr ⟨hu'.1, ?_⟩
                  rw [hrza]
                  exact Finset.mem_image_of_mem r (by simp)
                · exact himg_sub _ (Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r hx'⟩)
              exact ⟨by omega, build_mono (by omega) himg_step hB'⟩
            · have hrz_bop : r z ∈ bop dom (r a) (r b) :=
                Finset.mem_erase.mpr ⟨hrz0, List.mem_toFinset.mpr hzop⟩
              have himg_ins : img (insert z rest) ⊆ insert (r z) (img (insert a (insert b rest))) := by
                intro u hu
                have hu' := Finset.mem_erase.mp hu
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'.2
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (himg_sub _ (Finset.mem_erase.mpr ⟨hu'.1, Finset.mem_image_of_mem r hx'⟩))
              have hstep_b : build (bop dom) (r goal) (k - C (insert a (insert b rest)))
                  (insert (r z) (img (insert a (insert b rest)))) :=
                build_mono (by omega) himg_ins hB'
              have hsub_eq : k + 1 - C (insert a (insert b rest)) = (k - C (insert a (insert b rest))) + 1 := by omega
              refine ⟨by omega, ?_⟩
              rw [hsub_eq]
              exact Or.inr ⟨r a, Finset.mem_erase.mpr ⟨hra, Finset.mem_image_of_mem r (by simp)⟩,
                r b, Finset.mem_erase.mpr ⟨hrb, Finset.mem_image_of_mem r (by simp)⟩,
                hrab, r z, hrz_bop, hstep_b⟩

def maskOf : List ℕ → ℕ
  | [] => 0
  | i :: rest => Nat.lor (Nat.shiftLeft 1 i) (maskOf rest)

lemma testBit_maskOf (idxs : List ℕ) (k : ℕ) :
    (maskOf idxs).testBit k = true ↔ k ∈ idxs := by
  induction idxs with
  | nil => simp [maskOf]
  | cons i rest ih =>
    simp only [maskOf, bit_lor, Bool.or_eq_true, List.mem_cons, ih]
    have h1 : (Nat.shiftLeft 1 i).testBit k = true ↔ k = i := by
      rw [show Nat.shiftLeft 1 i = 1 <<< i from rfl, Nat.testBit_shiftLeft]
      by_cases h : i ≤ k
      · simp [h, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
      · simp [h]; omega
    rw [h1]

def gather : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: rest, w => (if w.testBit i then 1 else 0) + 2 * gather rest w

lemma testBit_gather (idxs : List ℕ) (w k : ℕ) :
    (gather idxs w).testBit k = match idxs[k]? with | some i => w.testBit i | none => false := by
  induction idxs generalizing k with
  | nil => simp [gather]
  | cons i rest ih =>
    cases k with
    | zero =>
      simp only [gather, List.getElem?_cons_zero]
      cases h : w.testBit i <;> simp [Nat.testBit_zero]
    | succ k =>
      simp only [gather, List.getElem?_cons_succ]
      have hdiv : ((if w.testBit i then 1 else 0) + 2 * gather rest w) / 2 = gather rest w := by
        cases w.testBit i <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih]

lemma gather_zero (idxs : List ℕ) : gather idxs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_gather]; cases idxs[k]? <;> simp

lemma gather_inj {idxs : List ℕ} {x y : ℕ}
    (hx : Nat.land x (maskOf idxs) = x) (hy : Nat.land y (maskOf idxs) = y)
    (heq : gather idxs x = gather idxs y) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i ∈ idxs
  · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
    have h1 := congrArg (fun n => n.testBit k) heq
    rw [testBit_gather, testBit_gather, List.getElem?_eq_getElem hk, hget] at h1
    exact h1
  · have hm : (maskOf idxs).testBit i = false := by
      cases hm' : (maskOf idxs).testBit i
      · rfl
      · exact False.elim (hi ((testBit_maskOf idxs i).mp hm'))
    have h1 := congrArg (fun n => n.testBit i) hx
    have h2 := congrArg (fun n => n.testBit i) hy
    rw [bit_land, hm, Bool.and_false] at h1 h2
    rw [← h1, ← h2]

lemma gather_land (idxs : List ℕ) (a b : ℕ) :
    gather idxs (Nat.land a b) = Nat.land (gather idxs a) (gather idxs b) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [bit_land, testBit_gather, testBit_gather, testBit_gather]
  cases idxs[k]? with
  | none => simp
  | some i => exact bit_land a b i

lemma gather_lor (idxs : List ℕ) (a b : ℕ) :
    gather idxs (Nat.lor a b) = Nat.lor (gather idxs a) (gather idxs b) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [bit_lor, testBit_gather, testBit_gather, testBit_gather]
  cases idxs[k]? with
  | none => simp
  | some i => exact bit_lor a b i

lemma testBit_allOnes_nat (L k : ℕ) :
    ((1 <<< L) - 1).testBit k = decide (k < L) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma gather_xor_maskOf (idxs : List ℕ) (a : ℕ) :
    gather idxs (Nat.xor a (maskOf idxs)) = Nat.xor (gather idxs a) ((1 <<< idxs.length) - 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [bit_xor, testBit_gather, testBit_gather, testBit_allOnes_nat]
  by_cases hk : k < idxs.length
  · rw [List.getElem?_eq_getElem hk, decide_eq_true hk]
    dsimp only
    rw [bit_xor]
    have hm : (maskOf idxs).testBit idxs[k] = true := (testBit_maskOf idxs _).mpr (List.getElem_mem hk)
    rw [hm]
  · rw [List.getElem?_eq_none (by omega), decide_eq_false hk]; rfl

lemma gather_ops (idxs : List ℕ) (a b z : ℕ) (hz : z ∈ opsList (maskOf idxs) a b) :
    gather idxs z ∈ opsList ((1 <<< idxs.length) - 1) (gather idxs a) (gather idxs b) := by
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · left; exact gather_land idxs a b
  · right; left; exact gather_lor idxs a b
  · right; right; left; rw [gather_land, gather_xor_maskOf]
  · right; right; right; rw [gather_land, gather_xor_maskOf]

theorem build_gather {idxs : List ℕ} {dom dm' goal : ℕ} {k : ℕ} {A : Finset ℕ}
    (hdom : dom = maskOf idxs) (hdm' : dm' = (1 <<< idxs.length) - 1)
    (hA : ∀ x ∈ A, Nat.land x dom = x)
    (h : build (bop dom) goal k A) :
    build (bop dm') (gather idxs goal) k (A.image (gather idxs)) := by
  subst hdom; subst hdm'
  induction k generalizing A with
  | zero => exact Finset.mem_image_of_mem (gather idxs) h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hA skip)
    · have hz_ops : z ∈ opsList (maskOf idxs) a b := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      have hzm : Nat.land z (maskOf idxs) = z := opsList_mask_pres (hA a ha) (hA b hb) hz_ops
      have hA' : ∀ x ∈ insert z A, Nat.land x (maskOf idxs) = x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hzm
        · exact hA x hx'
      have ht := ih hA' tail
      rw [Finset.image_insert] at ht
      have hgz0 : gather idxs z ≠ 0 := by
        intro h0
        have : z = 0 := gather_inj hzm (by simp [Nat.land]) (h0.trans (gather_zero idxs).symm)
        exact hz0 this
      have hgab : gather idxs a ≠ gather idxs b :=
        fun heq => hab (gather_inj (hA a ha) (hA b hb) heq)
      have hz_op' := gather_ops idxs a b z hz_ops
      exact Or.inr ⟨gather idxs a, Finset.mem_image_of_mem (gather idxs) ha,
        gather idxs b, Finset.mem_image_of_mem (gather idxs) hb, hgab,
        gather idxs z, Finset.mem_erase.mpr ⟨hgz0, List.mem_toFinset.mpr hz_op'⟩, ht⟩

theorem live_gather {idxs : List ℕ} {dom dm' goal : ℕ} {k : ℕ} {s : Finset ℕ}
    (hdom : dom = maskOf idxs) (hdm' : dm' = (1 <<< idxs.length) - 1)
    (hs : ∀ x ∈ s, Nat.land x dom = x)
    (h : live (bop dom) goal k s) :
    live (bop dm') (gather idxs goal) k (s.image (gather idxs)) := by
  subst hdom; subst hdm'
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    subst h
    simp [live]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hzout, rest, rfl, tail⟩
    · exact Or.inl (ih hs skip)
    · have hz_ops : z ∈ opsList (maskOf idxs) a b := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      have hzm : Nat.land z (maskOf idxs) = z := opsList_mask_pres (hs a ha) (hs b hb) hz_ops
      have hrestm : ∀ x ∈ insert z rest, Nat.land x (maskOf idxs) = x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hzm
        · exact hs x (by simp [hx'])
      have ht := ih hrestm tail
      rw [Finset.image_insert] at ht
      have hgz0 : gather idxs z ≠ 0 := fun h0 =>
        hz0 (gather_inj hzm (by simp [Nat.land]) (h0.trans (gather_zero idxs).symm))
      have hgab : gather idxs a ≠ gather idxs b :=
        fun heq => hab (gather_inj (hs a ha) (hs b hb) heq)
      have hgzout : gather idxs z ∉ (insert a (insert b rest)).image (gather idxs) := by
        intro hm
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
        have : x = z := gather_inj (hs x hx) hzm hxe
        exact hzout (this ▸ hx)
      refine Or.inr ⟨gather idxs a, Finset.mem_image_of_mem _ ha,
        gather idxs b, Finset.mem_image_of_mem _ hb, hgab,
        gather idxs z, Finset.mem_erase.mpr ⟨hgz0, List.mem_toFinset.mpr (gather_ops idxs a b z hz_ops)⟩,
        hgzout, rest.image (gather idxs), ?_, ht⟩
      simp [Finset.image_insert]

structure P where
  w : ℕ
  s : ℕ
  deriving DecidableEq

inductive BST where
  | empty
  | node (val : ℕ) (l r : BST)

def BST.toList : BST → List ℕ
  | .empty => []
  | .node v l r => v :: (l.toList ++ r.toList)

structure SubSpec where
  dom : ℕ
  bound : ℕ
  a0 : BST
  a1 : BST

def sepFn (sh fullP w : ℕ) : ℕ :=
  Nat.land (Nat.xor (Nat.shiftRight w sh) w) fullP

def cutsP : List P → ℕ
  | [] => 0
  | p :: r => Nat.lor p.s (cutsP r)

noncomputable section core

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)

def bstMem (x : ℕ) (t : BST) : Bool :=
  BST.rec (motive := fun _ => Bool) false
    (fun v _ _ ihl ihr =>
      Bool.rec (motive := fun _ => Bool) ihl
        (Bool.rec (motive := fun _ => Bool) ihr true (Nat.beq x v))
        (Nat.ble v x)) t

def hasW (x : ℕ) (ws : List P) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq p.w x)) ws

def cntZ (dom : ℕ) (ws : List P) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ ih => Bool.rec (motive := fun _ => ℕ) ih (Nat.succ ih) (Nat.beq (Nat.land p.w dom) 0)) ws

def appP (xs ys : List P) : List P :=
  List.rec (motive := fun _ => List P) ys (fun p _ ih => p :: ih) xs

def loopB (f : P → P → List P → Bool) (a : P) (pre : List P) (ys : List P) : Bool :=
  List.rec (motive := fun _ => List P → Bool) (fun _ => false)
    (fun b tail ih acc =>
      Bool.rec (motive := fun _ => Bool) (ih (b :: acc)) true (f a b (appP acc tail)))
    ys pre

def loopPairs (f : P → P → List P → Bool) (ws : List P) : Bool :=
  List.rec (motive := fun _ => List P → Bool) (fun _ => false)
    (fun a tail ih pre =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre)) true (loopB f a pre tail))
    ws []

def isGoal (tgt : ℕ) (ws : List P) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p tail _ => List.rec (motive := fun _ => Bool) (Nat.beq p.w tgt) (fun _ _ _ => false) tail) ws

def subChkGo (dom : ℕ) (a0 a1 : BST) (lim : ℕ) (ws : List P) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih n1 =>
      st (Nat.land p.w dom) fun nw =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            false
            (Bool.rec (motive := fun _ => Bool) false (ih (Nat.succ n1)) (bstMem nw a1))
            (Nat.ble (Nat.add n1 2) lim))
          (ih n1)
          (bstMem nw a0))
        (ih n1)
        (Nat.beq nw 0)) ws

def subC (sp : SubSpec) (k : ℕ) (ws : List P) : Bool :=
  st (cntZ sp.dom ws) fun cc =>
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add sp.bound cc) k) fun lim => subChkGo sp.dom sp.a0 sp.a1 lim ws 0)
    (Nat.ble (Nat.succ k) (Nat.add sp.bound cc))

def pruned (subs : List SubSpec) (k : ℕ) (ws : List P) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun sp _ ih => Bool.rec (motive := fun _ => Bool) ih true (subC sp k ws)) subs

def tryW (dm sh fullP : ℕ) (extra : ℕ) (next : ℕ → List P → Bool)
    (a b : P) (r : List P) (base w : ℕ) : Bool :=
  st w fun w =>
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (st (sepFn sh fullP w) fun sw =>
           st (Nat.lor sw base) fun v =>
           let pw : P := ⟨w, sw⟩
           Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool)
               false
               (Bool.rec (motive := fun _ => Bool)
                 (Bool.rec (motive := fun _ => Bool)
                   (Bool.rec (motive := fun _ => Bool)
                     false
                     (Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 2) (pw :: a :: b :: r))
                       (Nat.beq (Nat.lor (Nat.lor v a.s) b.s) fullP))
                     (Nat.ble 2 extra))
                   true
                   (Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 1) (pw :: b :: r))
                     (Nat.beq (Nat.lor v b.s) fullP)))
                 true
                 (Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 1) (pw :: a :: r))
                   (Nat.beq (Nat.lor v a.s) fullP)))
               (Nat.ble 1 extra))
             true
             (Bool.rec (motive := fun _ => Bool) false (next extra (pw :: r))
               (Nat.beq v fullP)))
          false (hasW w r))
        false (Nat.beq w b.w))
      false (Nat.beq w a.w))
    false (Nat.beq w 0)

def dispatch (dm sh fullP : ℕ) (extra : ℕ) (next : ℕ → List P → Bool)
    (a b : P) (r : List P) : Bool :=
  st (cutsP r) fun base =>
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tryW dm sh fullP extra next a b r base (Nat.land (Nat.xor a.w dm) b.w))
        true
        (tryW dm sh fullP extra next a b r base (Nat.land a.w (Nat.xor b.w dm))))
      true
      (tryW dm sh fullP extra next a b r base (Nat.lor a.w b.w)))
    true
    (tryW dm sh fullP extra next a b r base (Nat.land a.w b.w))

def searchAux (dm tgt sh fullP : ℕ) (subs : List SubSpec) (k : ℕ) : ℕ → List P → Bool :=
  Nat.rec (motive := fun _ => ℕ → List P → Bool)
    (fun _ ws => isGoal tgt ws)
    (fun k ih extra ws =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (loopPairs (fun a b r => dispatch dm sh fullP extra ih a b r) ws)
          false
          (pruned subs (Nat.succ k) ws))
        true
        (isGoal tgt ws))
    k

end core

lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl

lemma nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact (h (Nat.eq_of_beq_eq_true hb)).elim

lemma bstMem_sound {x : ℕ} {t : BST} (h : bstMem x t = true) : x ∈ t.toList := by
  induction t with
  | empty => simp [bstMem] at h
  | node v l r ihl ihr =>
    change Bool.rec (motive := fun _ => Bool) (bstMem x l)
      (Bool.rec (motive := fun _ => Bool) (bstMem x r) true (Nat.beq x v)) (Nat.ble v x) = true at h
    cases hle : Nat.ble v x
    · rw [hle] at h; exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl h))
    · rw [hle] at h
      cases heq : Nat.beq x v
      · rw [heq] at h; exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr h))
      · exact List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true heq))

lemma appP_eq (xs ys : List P) : appP xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

lemma hasW_iff (x : ℕ) (ws : List P) : hasW x ws = true ↔ x ∈ ws.map P.w := by
  induction ws with
  | nil => simp [hasW]
  | cons p r ih =>
    simp only [List.map_cons, List.mem_cons]
    change Bool.rec (motive := fun _ => Bool) (hasW x r) true (Nat.beq p.w x) = true ↔ _
    cases h : Nat.beq p.w x
    · have hne : x ≠ p.w := Ne.symm (Nat.ne_of_beq_eq_false h)
      simp [ih, hne]
    · simp [(Nat.eq_of_beq_eq_true h).symm]

lemma hasW_false_iff (x : ℕ) (ws : List P) : hasW x ws = false ↔ x ∉ ws.map P.w := by
  rw [← Bool.not_eq_true, hasW_iff]

lemma isGoal_iff (tgt : ℕ) (ws : List P) : isGoal tgt ws = true ↔ ws.map P.w = [tgt] := by
  cases ws with
  | nil => simp [isGoal]
  | cons p t =>
    cases t with
    | nil =>
      change Nat.beq p.w tgt = true ↔ [p.w] = [tgt]
      simp
    | cons _ _ => simp [isGoal]

lemma cntZ_eq (dom : ℕ) (ws : List P) (hnd : (ws.map P.w).Nodup) :
    cntZ dom ws = ((ws.map P.w).toFinset.filter (fun w => Nat.land w dom = 0)).card := by
  induction ws with
  | nil => simp [cntZ]
  | cons p r ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hr := ih hnd.2
    change Bool.rec (motive := fun _ => ℕ) (cntZ dom r) (Nat.succ (cntZ dom r)) (Nat.beq (Nat.land p.w dom) 0) = _
    rw [List.map_cons, List.toFinset_cons, Finset.filter_insert]
    cases h : Nat.beq (Nat.land p.w dom) 0
    · have hne : ¬ (Nat.land p.w dom = 0) := Nat.ne_of_beq_eq_false h
      dsimp only
      rw [hr, ite_eq_right_iff.mpr (fun hc => (hne hc).elim)]
    · have heq : Nat.land p.w dom = 0 := Nat.eq_of_beq_eq_true h
      have hnot : p.w ∉ (r.map P.w).toFinset.filter (fun w => Nat.land w dom = 0) := by
        simp [hnd.1]
      dsimp only
      rw [hr, ite_eq_left_iff.mpr (fun hc => (hc heq).elim), Finset.card_insert_of_notMem hnot]

lemma subChkGo_spec (dom : ℕ) (a0 a1 : BST) (lim : ℕ) (ws : List P) (n0 : ℕ)
    (hn0 : n0 < lim) (h : subChkGo dom a0 a1 lim ws n0 = true) :
    (∀ p ∈ ws, let nw := Nat.land p.w dom; nw = 0 ∨ nw ∈ a0.toList ∨ nw ∈ a1.toList) ∧
    n0 + (((ws.map P.w).toFinset.image (fun w => Nat.land w dom)).erase 0 \ a0.toList.toFinset).card < lim := by
  induction ws generalizing n0 with
  | nil =>
    refine ⟨fun _ hp => by simp at hp, by simpa using hn0⟩
  | cons p r ih =>
    change st (Nat.land p.w dom) (fun nw =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            false
            (Bool.rec (motive := fun _ => Bool) false (subChkGo dom a0 a1 lim r (Nat.succ n0)) (bstMem nw a1))
            (Nat.ble (Nat.add n0 2) lim))
          (subChkGo dom a0 a1 lim r n0)
          (bstMem nw a0))
        (subChkGo dom a0 a1 lim r n0)
        (Nat.beq nw 0)) = true at h
    rw [st_eq] at h
    set nw := Nat.land p.w dom
    have hset : (((((p :: r).map P.w).toFinset.image (fun w => Nat.land w dom)).erase 0) \ a0.toList.toFinset) ⊆
        (if nw = 0 ∨ nw ∈ a0.toList then ∅ else {nw}) ∪
        ((((r.map P.w).toFinset.image (fun w => Nat.land w dom)).erase 0) \ a0.toList.toFinset) := by
      intro u hu
      have hu1 := Finset.mem_sdiff.mp hu
      have hu2 := Finset.mem_erase.mp hu1.1
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu2.2
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · apply Finset.mem_union_left
        have hcond : ¬ (nw = 0 ∨ nw ∈ a0.toList) := by
          rintro (h0 | ha0)
          · exact hu2.1 h0
          · exact hu1.2 (List.mem_toFinset.mpr ha0)
        rw [if_neg hcond]
        exact Finset.mem_singleton_self _
      · apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu2.1, Finset.mem_image_of_mem _ hx'⟩, hu1.2⟩
    cases h0 : Nat.beq nw 0
    · rw [h0] at h; dsimp only at h
      cases ha0 : bstMem nw a0
      · rw [ha0] at h; dsimp only at h
        cases hle : Nat.ble (Nat.add n0 2) lim
        · rw [hle] at h; cases h
        · rw [hle] at h; dsimp only at h
          cases ha1 : bstMem nw a1
          · rw [ha1] at h; cases h
          · rw [ha1] at h; dsimp only at h
            have hlt : Nat.succ n0 < lim := by
              have hle' : n0 + 2 ≤ lim := Nat.le_of_ble_eq_true hle
              omega
            obtain ⟨hall, hcard⟩ := ih (Nat.succ n0) hlt h
            refine ⟨fun q hq => ?_, ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq'
              · exact Or.inr (Or.inr (bstMem_sound ha1))
              · exact hall q hq'
            · have hcle := Finset.card_le_card hset
              have hcu := Finset.card_union_le (if nw = 0 ∨ nw ∈ a0.toList then ∅ else {nw})
                ((((r.map P.w).toFinset.image (fun w => Nat.land w dom)).erase 0) \ a0.toList.toFinset)
              have hc1 : (if nw = 0 ∨ nw ∈ a0.toList then (∅ : Finset ℕ) else {nw}).card ≤ 1 := by
                split_ifs <;> simp
              omega
      · rw [ha0] at h; dsimp only at h
        obtain ⟨hall, hcard⟩ := ih n0 hn0 h
        have hma0 : nw ∈ a0.toList := bstMem_sound ha0
        refine ⟨fun q hq => ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inr (Or.inl hma0)
          · exact hall q hq'
        · have hcle := Finset.card_le_card hset
          simp only [hma0, or_true, ite_true, Finset.empty_union] at hcle
          omega
    · rw [h0] at h; dsimp only at h
      obtain ⟨hall, hcard⟩ := ih n0 hn0 h
      have hnw0 : nw = 0 := Nat.eq_of_beq_eq_true h0
      refine ⟨fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl hnw0
        · exact hall q hq'
      · have hcle := Finset.card_le_card hset
        simp only [hnw0, true_or, ite_true, Finset.empty_union] at hcle
        omega

def SubValid (dm tgt : ℕ) (sp : SubSpec) : Prop :=
  Nat.land sp.dom dm = sp.dom ∧
  Nat.land tgt sp.dom ≠ 0 ∧
  sp.bound ≥ 1 ∧
  (∀ u ∈ sp.a1.toList, ∃ a ∈ sp.a0.toList.toFinset, ∃ b ∈ sp.a0.toList.toFinset, a ≠ b ∧ u ∈ bop sp.dom a b) ∧
  ¬ build (bop sp.dom) (Nat.land tgt sp.dom) (sp.bound - 1) sp.a0.toList.toFinset

lemma subC_unsat {dm tgt : ℕ} {sp : SubSpec} (hv : SubValid dm tgt sp)
    {k : ℕ} {ws : List P} (hnd : (ws.map P.w).Nodup)
    (hl : live (bop dm) tgt k (ws.map P.w).toFinset)
    (hc : subC sp k ws = true) : False := by
  obtain ⟨hdom, hgt, hb1, ha1, hlb⟩ := hv
  dsimp only [subC] at hc
  rw [st_eq] at hc
  cases hle : Nat.ble (Nat.succ k) (Nat.add sp.bound (cntZ sp.dom ws))
  · rw [hle] at hc; cases hc
  · rw [hle] at hc; dsimp only at hc
    rw [st_eq] at hc
    have hlt : k + 1 ≤ sp.bound + cntZ sp.dom ws := Nat.le_of_ble_eq_true hle
    have hlim : 0 < sp.bound + cntZ sp.dom ws - k := by omega
    obtain ⟨hall, hcard⟩ := subChkGo_spec sp.dom sp.a0 sp.a1 _ ws 0 hlim hc
    obtain ⟨hCle, hB⟩ := live_restrict hdom hgt hl
    have hcc : cntZ sp.dom ws = ((ws.map P.w).toFinset.filter (fun w => Nat.land w sp.dom = 0)).card :=
      cntZ_eq sp.dom ws hnd
    have h1 : ∀ u ∈ ((ws.map P.w).toFinset.image (fun w => Nat.land w sp.dom)).erase 0,
        u ∈ sp.a0.toList.toFinset ∨ ∃ a ∈ sp.a0.toList.toFinset, ∃ b ∈ sp.a0.toList.toFinset, a ≠ b ∧ u ∈ bop sp.dom a b := by
      intro u hu
      have hu1 := Finset.mem_erase.mp hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu1.2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      rcases hall p hp with h0 | ha0 | ha1m
      · exact (hu1.1 h0).elim
      · exact Or.inl (List.mem_toFinset.mpr ha0)
      · exact Or.inr (ha1 _ ha1m)
    have hBe := build_expand h1 hB
    have hle_b : k - ((ws.map P.w).toFinset.filter (fun w => Nat.land w sp.dom = 0)).card +
        ((((ws.map P.w).toFinset.image (fun w => Nat.land w sp.dom)).erase 0) \ sp.a0.toList.toFinset).card ≤ sp.bound - 1 := by
      omega
    exact hlb (build_mono hle_b (Finset.Subset.refl _) hBe)

lemma pruned_unsat {dm tgt : ℕ} {subs : List SubSpec}
    (hv : ∀ sp ∈ subs, SubValid dm tgt sp)
    {k : ℕ} {ws : List P} (hnd : (ws.map P.w).Nodup)
    (hl : live (bop dm) tgt k (ws.map P.w).toFinset)
    (hp : pruned subs k ws = true) : False := by
  induction subs with
  | nil => simp [pruned] at hp
  | cons sp rest ih =>
    change Bool.rec (motive := fun _ => Bool) (pruned rest k ws) true (subC sp k ws) = true at hp
    cases h : subC sp k ws
    · rw [h] at hp
      exact ih (fun s hs => hv s (List.mem_cons_of_mem _ hs)) hp
    · exact subC_unsat (hv sp (List.mem_cons_self ..)) hnd hl h

def differs (sh : ℕ) (i : ℕ) (w : ℕ) : Prop :=
  w.testBit (sh + i) ≠ w.testBit i

instance (sh i w : ℕ) : Decidable (differs sh i w) := by
  unfold differs; infer_instance

lemma bop_differs (dm sh i a b z : ℕ)
    (hdm : dm.testBit (sh + i) = true ∧ dm.testBit i = true)
    (hz : z ∈ bop dm a b) (hd : differs sh i z) :
    differs sh i a ∨ differs sh i b := by
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  unfold differs at ha hb hd
  push Not at ha hb
  have hz' : z ∈ opsList dm a b := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz'
  apply hd
  rcases hz' with rfl | rfl | rfl | rfl <;>
    simp only [bit_land, bit_lor, bit_xor, hdm.1, hdm.2, ha, hb]

lemma sepFn_testBit (sh i w : ℕ) (hi : i < sh) :
    (sepFn sh ((1 <<< sh) - 1) w).testBit i = true ↔ differs sh i w := by
  unfold sepFn differs
  rw [bit_land, testBit_allOnes_nat, decide_eq_true hi, Bool.and_true, bit_xor,
      show Nat.shiftRight w sh = w >>> sh from rfl, Nat.testBit_shiftRight]
  have h1 : sh + i = i + sh := Nat.add_comm sh i
  rw [h1]
  cases w.testBit (i + sh) <;> cases w.testBit i <;> decide

lemma cutsP_testBit (sh : ℕ) (ws : List P)
    (hws : ∀ p ∈ ws, p.s = sepFn sh ((1 <<< sh) - 1) p.w) (i : ℕ) (hi : i < sh) :
    (cutsP ws).testBit i = true ↔ ∃ p ∈ ws, differs sh i p.w := by
  induction ws with
  | nil => simp [cutsP]
  | cons p r ih =>
    change (Nat.lor p.s (cutsP r)).testBit i = true ↔ _
    rw [bit_lor, Bool.or_eq_true, ih (fun q hq => hws q (List.mem_cons_of_mem _ hq)),
        hws p (List.mem_cons_self ..), sepFn_testBit sh i p.w hi]
    simp

lemma cutsP_lt (sh : ℕ) (ws : List P)
    (hws : ∀ p ∈ ws, p.s = sepFn sh ((1 <<< sh) - 1) p.w) (i : ℕ) (hi : i ≥ sh) :
    (cutsP ws).testBit i = false := by
  induction ws with
  | nil => simp [cutsP]
  | cons p r ih =>
    change (Nat.lor p.s (cutsP r)).testBit i = false
    rw [bit_lor, ih (fun q hq => hws q (List.mem_cons_of_mem _ hq)),
        hws p (List.mem_cons_self ..)]
    unfold sepFn
    rw [bit_land, testBit_allOnes_nat, decide_eq_false (by omega)]; simp

lemma cutsP_full {dm sh tgt : ℕ}
    (hdm : ∀ i < sh, dm.testBit (sh + i) = true ∧ dm.testBit i = true)
    (htgt : ∀ i < sh, differs sh i tgt)
    {k : ℕ} {ws : List P}
    (hws : ∀ p ∈ ws, p.s = sepFn sh ((1 <<< sh) - 1) p.w)
    (hl : live (bop dm) tgt k (ws.map P.w).toFinset) :
    cutsP ws = (1 <<< sh) - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_allOnes_nat]
  by_cases hi : i < sh
  · rw [decide_eq_true hi, cutsP_testBit sh ws hws i hi]
    obtain ⟨w, hw, hd⟩ := live_separates (differs sh i) (htgt i hi)
      (fun a b z hz => bop_differs dm sh i a b z (hdm i hi) hz) hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact ⟨p, hp, hd⟩
  · rw [decide_eq_false hi, cutsP_lt sh ws hws i (by omega)]

lemma loopB_complete (f : P → P → List P → Bool) (a : P) (pre ys : List P)
    (b : P) (hb : b ∈ ys)
    (h : ∀ r : List P, (pre ++ ys).Perm (b :: r) → f a b r = true) :
    loopB f a pre ys = true := by
  induction ys generalizing pre with
  | nil => simp at hb
  | cons y tail ih =>
    change Bool.rec (motive := fun _ => Bool) (loopB f a (y :: pre) tail) true (f a y (appP pre tail)) = true
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hp : (pre ++ b :: tail).Perm (b :: appP pre tail) := by
        rw [appP_eq]
        exact List.perm_middle
      rw [h (appP pre tail) hp]
    · have hrec : loopB f a (y :: pre) tail = true := ih (y :: pre) hb' fun r hr => by
        apply h r
        have h1 : (pre ++ y :: tail).Perm ((y :: pre) ++ tail) := by
          simp [List.cons_append]
        exact h1.trans hr
      cases f a y (appP pre tail) <;> simp [hrec]

lemma loopPairs_complete (f : P → P → List P → Bool) (ws : List P)
    (a b : P) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b)
    (hf : ∀ x y r, (x = a ∧ y = b ∨ x = b ∧ y = a) → ws.Perm (x :: y :: r) → f x y r = true) :
    loopPairs f ws = true := by
  have aux : ∀ pre ys, (a ∈ ys ∧ b ∈ ys) →
      (∀ x y r, (x = a ∧ y = b ∨ x = b ∧ y = a) → (pre ++ ys).Perm (x :: y :: r) → f x y r = true) →
      List.rec (motive := fun _ => List P → Bool) (fun _ => false)
        (fun u tail ih acc =>
          Bool.rec (motive := fun _ => Bool) (ih (u :: acc)) true (loopB f u acc tail))
        ys pre = true := by
    intro pre ys ⟨ha', hb'⟩ hcall
    induction ys generalizing pre with
    | nil => simp at ha'
    | cons u tail ih =>
      dsimp only
      rcases List.mem_cons.mp ha' with rfl | ha''
      · have hbt : b ∈ tail := (List.mem_cons.mp hb').resolve_left (Ne.symm hab)
        have hlb : loopB f a pre tail = true := loopB_complete f a pre tail b hbt fun r hr => by
          apply hcall a b r (Or.inl ⟨rfl, rfl⟩)
          have h1 : (pre ++ a :: tail).Perm (a :: (pre ++ tail)) := List.perm_middle
          exact h1.trans (hr.cons a)
        rw [hlb]
      · rcases List.mem_cons.mp hb' with rfl | hb''
        · have hlb : loopB f b pre tail = true := loopB_complete f b pre tail a ha'' fun r hr => by
            apply hcall b a r (Or.inr ⟨rfl, rfl⟩)
            have h1 : (pre ++ b :: tail).Perm (b :: (pre ++ tail)) := List.perm_middle
            exact h1.trans (hr.cons b)
          rw [hlb]
        · have hrec : List.rec (motive := fun _ => List P → Bool) (fun _ => false)
              (fun u tail ih acc => Bool.rec (motive := fun _ => Bool) (ih (u :: acc)) true (loopB f u acc tail))
              tail (u :: pre) = true := ih (u :: pre) ha'' hb'' fun x y r hxy hr => by
            apply hcall x y r hxy
            have h1 : (pre ++ u :: tail).Perm ((u :: pre) ++ tail) := by
              simp [List.cons_append]
            exact h1.trans hr
          cases loopB f u pre tail <;> simp [hrec]
  exact aux [] ws ⟨ha, hb⟩ (fun x y r hxy hr => hf x y r hxy (by simpa using hr))

def keepChoicesP (a b : P) (r : List P) : List (List P) :=
  [r, a :: r, b :: r, a :: b :: r]

lemma recover_keptP {ws r : List P} {a b : P} {needed : Finset ℕ}
    (hp : ws.Perm (a :: b :: r)) (hn : (ws.map P.w).Nodup)
    (hs : (ws.map P.w).toFinset = insert a.w (insert b.w needed)) :
    ∃ kept ∈ keepChoicesP a b r, (kept.map P.w).Nodup ∧ (kept.map P.w).toFinset = needed ∧
      ∀ p ∈ kept, p ∈ ws := by
  have hpm : (ws.map P.w).Perm (a.w :: b.w :: r.map P.w) := by
    simpa [List.map_cons] using hp.map P.w
  have habr : (a.w :: b.w :: r.map P.w).Nodup := hpm.nodup_iff.mp hn
  have hbase : (ws.map P.w).toFinset = insert a.w (insert b.w (r.map P.w).toFinset) := by
    ext v; simp [hpm.mem_iff]
  have henne : ∀ v, v ∈ r.map P.w ↔ v ∈ needed ∧ v ≠ a.w ∧ v ≠ b.w := by
    intro v
    have he : v ∈ insert a.w (insert b.w (r.map P.w).toFinset) ↔ v ∈ insert a.w (insert b.w needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  have hmem_r : ∀ p ∈ r, p ∈ ws := fun p hpr => hp.mem_iff.mpr (by simp [hpr])
  have hmem_a : a ∈ ws := hp.mem_iff.mpr (by simp)
  have hmem_b : b ∈ ws := hp.mem_iff.mpr (by simp)
  by_cases ha : a.w ∈ needed <;> by_cases hb : b.w ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoicesP], habr, ?_, ?_⟩
    · ext v; simp [henne]; grind
    · intro p hp'; rcases List.mem_cons.mp hp' with rfl | hp''
      · exact hmem_a
      · rcases List.mem_cons.mp hp'' with rfl | hpr
        · exact hmem_b
        · exact hmem_r p hpr
  · refine ⟨a :: r, by simp [keepChoicesP], ?_, ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
    · intro p hp'; rcases List.mem_cons.mp hp' with rfl | hpr
      · exact hmem_a
      · exact hmem_r p hpr
  · refine ⟨b :: r, by simp [keepChoicesP], (List.nodup_cons.mp habr).2, ?_, ?_⟩
    · ext v; simp [henne]; grind
    · intro p hp'; rcases List.mem_cons.mp hp' with rfl | hpr
      · exact hmem_b
      · exact hmem_r p hpr
  · refine ⟨r, by simp [keepChoicesP], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_, hmem_r⟩
    ext v; simp [henne]; grind

lemma tryW_complete {dm sh : ℕ} {extra k : ℕ} {a b : P} {z : ℕ} {r kept : List P}
    (next : ℕ → List P → Bool)
    (hz0 : z ≠ 0) (hza : z ≠ a.w) (hzb : z ≠ b.w) (hzr : z ∉ r.map P.w)
    (hk : kept ∈ keepChoicesP a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cutsP (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: kept) = (1 <<< sh) - 1)
    (ht : next (k - kept.length) (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: kept) = true) :
    tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) z = true := by
  dsimp only [tryW]
  rw [st_eq]
  rw [nat_beq_false hz0, nat_beq_false hza, nat_beq_false hzb, (hasW_false_iff z r).mpr hzr]
  dsimp only
  rw [st_eq, st_eq]
  simp only [keepChoicesP, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with hk_eq | hk_eq | hk_eq | hk_eq
  · rw [hk_eq] at hn hc ht
    change Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r) = (1 <<< sh) - 1 at hc
    have hsub : k - r.length = extra := by omega
    rw [hsub] at ht
    rw [nat_beq_true hc]; dsimp only; rw [ht]
  · rw [hk_eq] at hn hc ht
    change Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor a.s (cutsP r)) = (1 <<< sh) - 1 at hc
    have hc_eq : Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s =
        Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor a.s (cutsP r)) := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [bit_lor]; ac_rfl
    have hc' : Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s = (1 <<< sh) - 1 :=
      hc_eq.trans hc
    have he1 : Nat.ble 1 extra = true := Nat.ble_eq_true_of_le (by simp at hn; omega)
    have hsub : k - (a :: r).length = Nat.sub extra 1 := by simp; omega
    rw [hsub] at ht
    rw [he1, nat_beq_true hc']; dsimp only; rw [ht]
    cases Bool.rec (motive := fun _ => Bool) false (next extra (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: r))
      (Nat.beq (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) ((1 <<< sh) - 1)) <;> rfl
  · rw [hk_eq] at hn hc ht
    change Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor b.s (cutsP r)) = (1 <<< sh) - 1 at hc
    have hc_eq : Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) b.s =
        Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor b.s (cutsP r)) := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [bit_lor]; ac_rfl
    have hc' : Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) b.s = (1 <<< sh) - 1 :=
      hc_eq.trans hc
    have he1 : Nat.ble 1 extra = true := Nat.ble_eq_true_of_le (by simp at hn; omega)
    have hsub : k - (b :: r).length = Nat.sub extra 1 := by simp; omega
    rw [hsub] at ht
    rw [he1, nat_beq_true hc']; dsimp only; rw [ht]
    cases Bool.rec (motive := fun _ => Bool) false (next extra (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: r))
      (Nat.beq (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) ((1 <<< sh) - 1)) <;>
    cases Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 1) (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: a :: r))
      (Nat.beq (Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s) ((1 <<< sh) - 1)) <;> rfl
  · rw [hk_eq] at hn hc ht
    change Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor a.s (Nat.lor b.s (cutsP r))) = (1 <<< sh) - 1 at hc
    have hc_eq : Nat.lor (Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s) b.s =
        Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (Nat.lor a.s (Nat.lor b.s (cutsP r))) := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [bit_lor]; ac_rfl
    have hc' : Nat.lor (Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s) b.s = (1 <<< sh) - 1 :=
      hc_eq.trans hc
    have he1 : Nat.ble 1 extra = true := Nat.ble_eq_true_of_le (by simp at hn; omega)
    have he2 : Nat.ble 2 extra = true := Nat.ble_eq_true_of_le (by simp at hn; omega)
    have hsub : k - (a :: b :: r).length = Nat.sub extra 2 := by simp; omega
    rw [hsub] at ht
    rw [he1, he2, nat_beq_true hc']; dsimp only; rw [ht]
    cases Bool.rec (motive := fun _ => Bool) false (next extra (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: r))
      (Nat.beq (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) ((1 <<< sh) - 1)) <;>
    cases Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 1) (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: a :: r))
      (Nat.beq (Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) a.s) ((1 <<< sh) - 1)) <;>
    cases Bool.rec (motive := fun _ => Bool) false (next (Nat.sub extra 1) (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: b :: r))
      (Nat.beq (Nat.lor (Nat.lor (sepFn sh ((1 <<< sh) - 1) z) (cutsP r)) b.s) ((1 <<< sh) - 1)) <;> rfl

lemma dispatch_complete {dm sh : ℕ} {extra k : ℕ} {a b : P} {z : ℕ} {r kept : List P}
    (next : ℕ → List P → Bool)
    (hz : z ∈ bop dm a.w b.w) (hza : z ≠ a.w) (hzb : z ≠ b.w) (hzr : z ∉ r.map P.w)
    (hk : kept ∈ keepChoicesP a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cutsP (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: kept) = (1 <<< sh) - 1)
    (ht : next (k - kept.length) (⟨z, sepFn sh ((1 <<< sh) - 1) z⟩ :: kept) = true) :
    dispatch dm sh ((1 <<< sh) - 1) extra next a b r = true := by
  dsimp only [dispatch]
  rw [st_eq]
  have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
  have hzo : z ∈ opsList dm a.w b.w := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
  have htw := tryW_complete (dm := dm) (sh := sh) next hz0 hza hzb hzr hk he hn hc ht
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hzo
  rcases hzo with rfl | rfl | rfl | rfl
  · rw [htw]
  · rw [htw]; cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.land a.w b.w) <;> rfl
  · rw [htw]
    cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.land a.w b.w) <;>
    cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.lor a.w b.w) <;> rfl
  · rw [htw]
    cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.land a.w b.w) <;>
    cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.lor a.w b.w) <;>
    cases tryW dm sh ((1 <<< sh) - 1) extra next a b r (cutsP r) (Nat.land a.w (Nat.xor b.w dm)) <;> rfl

lemma singleton_listP {tgt : ℕ} {ws : List P} (hnd : (ws.map P.w).Nodup)
    (hs : (ws.map P.w).toFinset = {tgt}) : ws.map P.w = [tgt] := by
  have hc := List.toFinset_card_of_nodup hnd
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons p t =>
    cases t with
    | nil => simpa using hs
    | cons _ _ => simp at hc

set_option maxRecDepth 100000 in
theorem searchAux_complete {dm tgt sh : ℕ} {subs : List SubSpec}
    (hdm : ∀ i < sh, dm.testBit (sh + i) = true ∧ dm.testBit i = true)
    (htgt : ∀ i < sh, differs sh i tgt)
    (hsubs : ∀ sp ∈ subs, SubValid dm tgt sp) :
    ∀ (k : ℕ) (ws : List P),
      (ws.map P.w).Nodup →
      (∀ p ∈ ws, p.s = sepFn sh ((1 <<< sh) - 1) p.w) →
      live (bop dm) tgt k (ws.map P.w).toFinset →
      searchAux dm tgt sh ((1 <<< sh) - 1) subs k (k + 1 - ws.length) ws = true := by
  intro k
  induction k with
  | zero =>
    intro ws hnd _ hl
    change (ws.map P.w).toFinset = {tgt} at hl
    exact (isGoal_iff tgt ws).mpr (singleton_listP hnd hl)
  | succ k ih =>
    intro ws hnd hws hl
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (loopPairs (fun a b r => dispatch dm sh ((1 <<< sh) - 1) (k + 1 + 1 - ws.length)
        (searchAux dm tgt sh ((1 <<< sh) - 1) subs k) a b r) ws)
        false (pruned subs (k + 1) ws))
      true (isGoal tgt ws) = true
    rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hzout, needed, hset, htail⟩
    · rw [(isGoal_iff tgt ws).mpr (singleton_listP hnd done)]
    · cases hpr : pruned subs (k + 1) ws
      · cases hg : isGoal tgt ws
        · dsimp only
          obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
          obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
          have hpab : pa ≠ pb := fun he => hab (congrArg P.w he)
          apply loopPairs_complete _ ws pa pb hpa hpb hpab
          intro x y r hxy hperm
          have hxy_step : (ws.map P.w).toFinset = insert x.w (insert y.w needed) ∧ z ∈ bop dm x.w y.w := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hset, hz⟩
            · exact ⟨by rw [hset]; ext u; simp [or_left_comm], bop_comm dm x.w y.w ▸ hz⟩
          obtain ⟨kept, hk, hnd_k, hset_k, hmem_k⟩ := recover_keptP hperm hnd hxy_step.1
          have hz_not_k : z ∉ kept.map P.w := by
            intro hm
            obtain ⟨q, hqk, rfl⟩ := List.mem_map.mp hm
            exact hzout (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hmem_k q hqk, rfl⟩))
          let pz : P := ⟨z, sepFn sh ((1 <<< sh) - 1) z⟩
          have hnd_zk : ((pz :: kept).map P.w).Nodup := List.nodup_cons.mpr ⟨hz_not_k, hnd_k⟩
          have hset_zk : ((pz :: kept).map P.w).toFinset = insert z needed := by
            simp [pz, hset_k]
          have hws_zk : ∀ p ∈ pz :: kept, p.s = sepFn sh ((1 <<< sh) - 1) p.w := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hpk
            · rfl
            · exact hws p (hmem_k p hpk)
          have hcard_ws : ws.length ≤ k + 2 := by
            have := live_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_map] at this; exact this
          have hcard_zk : kept.length ≤ k := by
            have := live_card (hset_zk ▸ htail)
            rw [List.toFinset_card_of_nodup hnd_zk, List.length_map, List.length_cons] at this; omega
          have hlen_perm : ws.length = r.length + 2 := by
            have := hperm.length_eq; simp at this; omega
          have hex : (k + 1 + 1 - ws.length) + r.length = k := by omega
          have hcut : cutsP (pz :: kept) = (1 <<< sh) - 1 :=
            cutsP_full hdm htgt hws_zk (hset_zk ▸ htail)
          have hrec := ih (pz :: kept) hnd_zk hws_zk (hset_zk ▸ htail)
          have hsub_len : k + 1 - (pz :: kept).length = k - kept.length := by simp
          rw [hsub_len] at hrec
          have hzx : z ≠ x.w := fun he => hzout (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hperm.mem_iff.mpr (by simp), he.symm⟩))
          have hzy : z ≠ y.w := fun he => hzout (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hperm.mem_iff.mpr (by simp), he.symm⟩))
          have hzr : z ∉ r.map P.w := fun hm => by
            obtain ⟨q, hqr, rfl⟩ := List.mem_map.mp hm
            exact hzout (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hperm.mem_iff.mpr (by simp [hqr]), rfl⟩))
          exact dispatch_complete (dm := dm) (sh := sh) _ hxy_step.2 hzx hzy hzr hk hex hcard_zk hcut hrec
        · rfl
      · exact (pruned_unsat hsubs hnd hl hpr).elim

def DM3 : ℕ := 0xfff
def TGT3 : ℕ := 0xfc0
def vars3 : List ℕ := [0x5c3, 0xb4c, 0xeb0]
def vars3P : List P := [⟨0x5c3, 0x14⟩, ⟨0xb4c, 0x21⟩, ⟨0xeb0, 0xa⟩]

def DM4 : ℕ := 0xffffff
def TGT4 : ℕ := 0xfff000
def vars4 : List ℕ := [0x24f007, 0x4b9038, 0x9d21c0, 0xf24e00]
def vars4P : List P := [⟨0x24f007, 0x248⟩, ⟨0x4b9038, 0x481⟩, ⟨0x9d21c0, 0x812⟩, ⟨0xf24e00, 0x124⟩]

def DM5 : ℕ := 0x1ffffffffff
def TGT5 : ℕ := 0xfffff00000
def vars5 : List ℕ := [0x1111f0000f, 0x222f1000f0, 0x44f2200f00, 0x8f4440f000, 0xf8888f0000]
def vars5P : List P := [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]

def idxs43_0 : List ℕ := [0, 1, 3, 4, 6, 7, 12, 13, 15, 16, 18, 19]
def idxs43_1 : List ℕ := [0, 2, 3, 5, 9, 10, 12, 14, 15, 17, 21, 22]
def idxs43_2 : List ℕ := [1, 2, 6, 8, 9, 11, 13, 14, 18, 20, 21, 23]
def idxs43_3 : List ℕ := [4, 5, 7, 8, 10, 11, 16, 17, 19, 20, 22, 23]
def idxs54_0 : List ℕ := [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34]
def idxs54_1 : List ℕ := [0, 1, 3, 4, 5, 7, 8, 9, 11, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 31, 36, 37, 38]
def idxs54_2 : List ℕ := [0, 2, 3, 4, 6, 7, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 32, 33, 35, 36, 37, 39]
def idxs54_3 : List ℕ := [1, 2, 3, 8, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 28, 30, 31, 32, 34, 35, 36, 38, 39]
def idxs54_4 : List ℕ := [5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39]
def idxs53_0 : List ℕ := [0, 1, 4, 5, 8, 9, 20, 21, 24, 25, 28, 29]
def idxs53_1 : List ℕ := [0, 2, 4, 6, 12, 13, 20, 22, 24, 26, 32, 33]
def idxs53_2 : List ℕ := [0, 3, 4, 7, 16, 17, 20, 23, 24, 27, 36, 37]
def idxs53_3 : List ℕ := [1, 2, 8, 10, 12, 14, 21, 22, 28, 30, 32, 34]
def idxs53_4 : List ℕ := [1, 3, 8, 11, 16, 18, 21, 23, 28, 31, 36, 38]
def idxs53_5 : List ℕ := [2, 3, 12, 15, 16, 19, 22, 23, 32, 35, 36, 39]
def idxs53_6 : List ℕ := [5, 6, 9, 10, 13, 14, 25, 26, 29, 30, 33, 34]
def idxs53_7 : List ℕ := [5, 7, 9, 11, 17, 18, 25, 27, 29, 31, 37, 38]
def idxs53_8 : List ℕ := [6, 7, 13, 15, 17, 19, 26, 27, 33, 35, 37, 39]
def idxs53_9 : List ℕ := [10, 11, 14, 15, 18, 19, 30, 31, 34, 35, 38, 39]

def subs4 : List SubSpec := [
  ⟨0xdb0db, 4, (BST.node 0x99018 (BST.node 0x4b003 BST.empty BST.empty) (BST.node 0xd20c0 BST.empty BST.empty)), (BST.node 0x90000 (BST.node 0x42000 (BST.node 0x9003 (BST.node 0x9000 BST.empty BST.empty) (BST.node 0x9018 BST.empty BST.empty)) (BST.node 0x420c0 (BST.node 0x42003 BST.empty BST.empty) BST.empty)) (BST.node 0xdb01b (BST.node 0x900c0 (BST.node 0x90018 BST.empty BST.empty) BST.empty) (BST.node 0xdb0d8 (BST.node 0xdb0c3 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x62d62d, 4, (BST.node 0x429028 (BST.node 0x20d005 BST.empty BST.empty) (BST.node 0x624600 BST.empty BST.empty)), (BST.node 0x420000 (BST.node 0x204000 (BST.node 0x9005 (BST.node 0x9000 BST.empty BST.empty) (BST.node 0x9028 BST.empty BST.empty)) (BST.node 0x204600 (BST.node 0x204005 BST.empty BST.empty) BST.empty)) (BST.node 0x62d02d (BST.node 0x420600 (BST.node 0x420028 BST.empty BST.empty) BST.empty) (BST.node 0x62d628 (BST.node 0x62d605 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0xb46b46, 4, (BST.node 0x942140 (BST.node 0x246006 BST.empty BST.empty) (BST.node 0xb04a00 BST.empty BST.empty)), (BST.node 0x900000 (BST.node 0x204000 (BST.node 0x42006 (BST.node 0x42000 BST.empty BST.empty) (BST.node 0x42140 BST.empty BST.empty)) (BST.node 0x204a00 (BST.node 0x204006 BST.empty BST.empty) BST.empty)) (BST.node 0xb46146 (BST.node 0x900a00 (BST.node 0x900140 BST.empty BST.empty) BST.empty) (BST.node 0xb46b40 (BST.node 0xb46a06 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0xdb0db0, 4, (BST.node 0x990180 (BST.node 0x4b0030 BST.empty BST.empty) (BST.node 0xd20c00 BST.empty BST.empty)), (BST.node 0x900000 (BST.node 0x420000 (BST.node 0x90030 (BST.node 0x90000 BST.empty BST.empty) (BST.node 0x90180 BST.empty BST.empty)) (BST.node 0x420c00 (BST.node 0x420030 BST.empty BST.empty) BST.empty)) (BST.node 0xdb01b0 (BST.node 0x900c00 (BST.node 0x900180 BST.empty BST.empty) BST.empty) (BST.node 0xdb0d80 (BST.node 0xdb0c30 BST.empty BST.empty) BST.empty)))⟩
]
def subs5 : List SubSpec := [
  ⟨0x777707777, 7, (BST.node 0x472200700 (BST.node 0x227100070 (BST.node 0x111700007 BST.empty BST.empty) BST.empty) (BST.node 0x744407000 BST.empty BST.empty)), (BST.node 0x304407000 (BST.node 0x100400000 (BST.node 0x22000000 (BST.node 0x10200000 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x11300007 BST.empty BST.empty)) (BST.node 0x32200700 (BST.node 0x23100070 BST.empty BST.empty) BST.empty)) (BST.node 0x204000000 (BST.node 0x110600007 (BST.node 0x101500007 BST.empty BST.empty) BST.empty) (BST.node 0x226000070 (BST.node 0x205100070 BST.empty BST.empty) BST.empty))) (BST.node 0x573700707 (BST.node 0x450200700 (BST.node 0x440000000 (BST.node 0x337700077 BST.empty BST.empty) BST.empty) (BST.node 0x540407000 (BST.node 0x462000700 BST.empty BST.empty) BST.empty)) (BST.node 0x755707007 (BST.node 0x677300770 (BST.node 0x644007000 BST.empty BST.empty) BST.empty) (BST.node 0x776607700 (BST.node 0x767507070 BST.empty BST.empty) BST.empty))))⟩,
  ⟨0x70bbb70bbb, 7, (BST.node 0x40b2200b00 (BST.node 0x202b1000b0 (BST.node 0x1011b0000b BST.empty BST.empty) BST.empty) (BST.node 0x7088870000 BST.empty BST.empty)), (BST.node 0x3008870000 (BST.node 0x1000800000 (BST.node 0x22000000 (BST.node 0x10200000 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x1130000b BST.empty BST.empty)) (BST.node 0x32200b00 (BST.node 0x231000b0 BST.empty BST.empty) BST.empty)) (BST.node 0x2008000000 (BST.node 0x1010a0000b (BST.node 0x100190000b BST.empty BST.empty) BST.empty) (BST.node 0x202a0000b0 (BST.node 0x20091000b0 BST.empty BST.empty) BST.empty))) (BST.node 0x50b3b00b0b (BST.node 0x4090200b00 (BST.node 0x4080000000 (BST.node 0x303bb000bb BST.empty BST.empty) BST.empty) (BST.node 0x5080870000 (BST.node 0x40a2000b00 BST.empty BST.empty) BST.empty)) (BST.node 0x7099b7000b (BST.node 0x60bb300bb0 (BST.node 0x6088070000 BST.empty BST.empty) BST.empty) (BST.node 0x70baa70b00 (BST.node 0x70ab9700b0 BST.empty BST.empty) BST.empty))))⟩,
  ⟨0xbb0ddbb0dd, 7, (BST.node 0x8b0440b000 (BST.node 0x220d1000d0 (BST.node 0x1101d0000d BST.empty BST.empty) BST.empty) (BST.node 0xb8088b0000 BST.empty BST.empty)), (BST.node 0x30088b0000 (BST.node 0x1000800000 (BST.node 0x204000000 (BST.node 0x100400000 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x10150000d BST.empty BST.empty)) (BST.node 0x30440b000 (BST.node 0x2051000d0 BST.empty BST.empty) BST.empty)) (BST.node 0x2008000000 (BST.node 0x1100c0000d (BST.node 0x100190000d BST.empty BST.empty) BST.empty) (BST.node 0x220c0000d0 (BST.node 0x20091000d0 BST.empty BST.empty) BST.empty))) (BST.node 0x9b05d0b00d (BST.node 0x890040b000 (BST.node 0x8800000000 (BST.node 0x330dd000dd BST.empty BST.empty) BST.empty) (BST.node 0x98008b0000 (BST.node 0x8a0400b000 BST.empty BST.empty) BST.empty)) (BST.node 0xb909db000d (BST.node 0xab0d50b0d0 (BST.node 0xa8080b0000 BST.empty BST.empty) BST.empty) (BST.node 0xbb0ccbb000 (BST.node 0xba0d9b00d0 BST.empty BST.empty) BST.empty))))⟩,
  ⟨0xddd0eddd0e, 7, (BST.node 0x8d4040d000 (BST.node 0x44d0200d00 (BST.node 0x1110e0000e BST.empty BST.empty) BST.empty) (BST.node 0xd8808d0000 BST.empty BST.empty)), (BST.node 0x50808d0000 (BST.node 0x1000800000 (BST.node 0x440000000 (BST.node 0x100400000 (BST.node 0x10200000 BST.empty BST.empty) (BST.node 0x11060000e BST.empty BST.empty)) (BST.node 0x54040d000 (BST.node 0x450200d00 BST.empty BST.empty) BST.empty)) (BST.node 0x4080000000 (BST.node 0x1100c0000e (BST.node 0x1010a0000e BST.empty BST.empty) BST.empty) (BST.node 0x44c0000d00 (BST.node 0x4090200d00 BST.empty BST.empty) BST.empty))) (BST.node 0x9d50e0d00e (BST.node 0x890040d000 (BST.node 0x8800000000 (BST.node 0x55d0e00d0e BST.empty BST.empty) BST.empty) (BST.node 0x98008d0000 (BST.node 0x8c4000d000 BST.empty BST.empty) BST.empty)) (BST.node 0xd990ed000e (BST.node 0xcdd060dd00 (BST.node 0xc8800d0000 BST.empty BST.empty) BST.empty) (BST.node 0xddc0cdd000 (BST.node 0xdcd0ad0d00 BST.empty BST.empty) BST.empty))))⟩,
  ⟨0xeeee0eeee0, 7, (BST.node 0x8e4400e000 (BST.node 0x44e2000e00 (BST.node 0x222e0000e0 BST.empty BST.empty) BST.empty) (BST.node 0xe8880e0000 BST.empty BST.empty)), (BST.node 0x60880e0000 (BST.node 0x2008000000 (BST.node 0x440000000 (BST.node 0x204000000 (BST.node 0x22000000 BST.empty BST.empty) (BST.node 0x2260000e0 BST.empty BST.empty)) (BST.node 0x64400e000 (BST.node 0x462000e00 BST.empty BST.empty) BST.empty)) (BST.node 0x4080000000 (BST.node 0x220c0000e0 (BST.node 0x202a0000e0 BST.empty BST.empty) BST.empty) (BST.node 0x44c0000e00 (BST.node 0x40a2000e00 BST.empty BST.empty) BST.empty))) (BST.node 0xae6e00e0e0 (BST.node 0x8a0400e000 (BST.node 0x8800000000 (BST.node 0x66ee000ee0 BST.empty BST.empty) BST.empty) (BST.node 0xa8080e0000 (BST.node 0x8c4000e000 BST.empty BST.empty) BST.empty)) (BST.node 0xeaae0e00e0 (BST.node 0xcee600ee00 (BST.node 0xc8800e0000 BST.empty BST.empty) BST.empty) (BST.node 0xeecc0ee000 (BST.node 0xecea0e0e00 BST.empty BST.empty) BST.empty))))⟩,
  ⟨0x33300333, 4, (BST.node 0x23100030 (BST.node 0x11300003 BST.empty BST.empty) (BST.node 0x32200300 BST.empty BST.empty)), (BST.node 0x22000000 (BST.node 0x10200000 (BST.node 0x1100003 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x1100030 BST.empty BST.empty)) (BST.node 0x10200300 (BST.node 0x10200003 BST.empty BST.empty) BST.empty)) (BST.node 0x33300033 (BST.node 0x22000300 (BST.node 0x22000030 BST.empty BST.empty) BST.empty) (BST.node 0x33300330 (BST.node 0x33300303 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x305503055, 4, (BST.node 0x205100050 (BST.node 0x101500005 BST.empty BST.empty) (BST.node 0x304403000 BST.empty BST.empty)), (BST.node 0x204000000 (BST.node 0x100400000 (BST.node 0x1100005 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x1100050 BST.empty BST.empty)) (BST.node 0x100403000 (BST.node 0x100400005 BST.empty BST.empty) BST.empty)) (BST.node 0x305500055 (BST.node 0x204003000 (BST.node 0x204000050 BST.empty BST.empty) BST.empty) (BST.node 0x305503050 (BST.node 0x305503005 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x3009930099, 4, (BST.node 0x2009100090 (BST.node 0x1001900009 BST.empty BST.empty) (BST.node 0x3008830000 BST.empty BST.empty)), (BST.node 0x2008000000 (BST.node 0x1000800000 (BST.node 0x1100009 (BST.node 0x1100000 BST.empty BST.empty) (BST.node 0x1100090 BST.empty BST.empty)) (BST.node 0x1000830000 (BST.node 0x1000800009 BST.empty BST.empty) BST.empty)) (BST.node 0x3009900099 (BST.node 0x2008030000 (BST.node 0x2008000090 BST.empty BST.empty) BST.empty) (BST.node 0x3009930090 (BST.node 0x3009930009 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x550605506, 4, (BST.node 0x450200500 (BST.node 0x110600006 BST.empty BST.empty) (BST.node 0x540405000 BST.empty BST.empty)), (BST.node 0x440000000 (BST.node 0x100400000 (BST.node 0x10200006 (BST.node 0x10200000 BST.empty BST.empty) (BST.node 0x10200500 BST.empty BST.empty)) (BST.node 0x100405000 (BST.node 0x100400006 BST.empty BST.empty) BST.empty)) (BST.node 0x550600506 (BST.node 0x440005000 (BST.node 0x440000500 BST.empty BST.empty) BST.empty) (BST.node 0x550605500 (BST.node 0x550605006 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x5090a5090a, 4, (BST.node 0x4090200900 (BST.node 0x1010a0000a BST.empty BST.empty) (BST.node 0x5080850000 BST.empty BST.empty)), (BST.node 0x4080000000 (BST.node 0x1000800000 (BST.node 0x1020000a (BST.node 0x10200000 BST.empty BST.empty) (BST.node 0x10200900 BST.empty BST.empty)) (BST.node 0x1000850000 (BST.node 0x100080000a BST.empty BST.empty) BST.empty)) (BST.node 0x5090a0090a (BST.node 0x4080050000 (BST.node 0x4080000900 BST.empty BST.empty) BST.empty) (BST.node 0x5090a50900 (BST.node 0x5090a5000a BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x9900c9900c, 4, (BST.node 0x8900409000 (BST.node 0x1100c0000c BST.empty BST.empty) (BST.node 0x9800890000 BST.empty BST.empty)), (BST.node 0x8800000000 (BST.node 0x1000800000 (BST.node 0x10040000c (BST.node 0x100400000 BST.empty BST.empty) (BST.node 0x100409000 BST.empty BST.empty)) (BST.node 0x1000890000 (BST.node 0x100080000c BST.empty BST.empty) BST.empty)) (BST.node 0x9900c0900c (BST.node 0x8800090000 (BST.node 0x8800009000 BST.empty BST.empty) BST.empty) (BST.node 0x9900c99000 (BST.node 0x9900c9000c BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x666006660, 4, (BST.node 0x462000600 (BST.node 0x226000060 BST.empty BST.empty) (BST.node 0x644006000 BST.empty BST.empty)), (BST.node 0x440000000 (BST.node 0x204000000 (BST.node 0x22000060 (BST.node 0x22000000 BST.empty BST.empty) (BST.node 0x22000600 BST.empty BST.empty)) (BST.node 0x204006000 (BST.node 0x204000060 BST.empty BST.empty) BST.empty)) (BST.node 0x666000660 (BST.node 0x440006000 (BST.node 0x440000600 BST.empty BST.empty) BST.empty) (BST.node 0x666006600 (BST.node 0x666006060 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0x60aa060aa0, 4, (BST.node 0x40a2000a00 (BST.node 0x202a0000a0 BST.empty BST.empty) (BST.node 0x6088060000 BST.empty BST.empty)), (BST.node 0x4080000000 (BST.node 0x2008000000 (BST.node 0x220000a0 (BST.node 0x22000000 BST.empty BST.empty) (BST.node 0x22000a00 BST.empty BST.empty)) (BST.node 0x2008060000 (BST.node 0x20080000a0 BST.empty BST.empty) BST.empty)) (BST.node 0x60aa000aa0 (BST.node 0x4080060000 (BST.node 0x4080000a00 BST.empty BST.empty) BST.empty) (BST.node 0x60aa060a00 (BST.node 0x60aa0600a0 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0xaa0c0aa0c0, 4, (BST.node 0x8a0400a000 (BST.node 0x220c0000c0 BST.empty BST.empty) (BST.node 0xa8080a0000 BST.empty BST.empty)), (BST.node 0x8800000000 (BST.node 0x2008000000 (BST.node 0x2040000c0 (BST.node 0x204000000 BST.empty BST.empty) (BST.node 0x20400a000 BST.empty BST.empty)) (BST.node 0x20080a0000 (BST.node 0x20080000c0 BST.empty BST.empty) BST.empty)) (BST.node 0xaa0c00a0c0 (BST.node 0x88000a0000 (BST.node 0x880000a000 BST.empty BST.empty) BST.empty) (BST.node 0xaa0c0aa000 (BST.node 0xaa0c0a00c0 BST.empty BST.empty) BST.empty)))⟩,
  ⟨0xccc00ccc00, 4, (BST.node 0x8c4000c000 (BST.node 0x44c0000c00 BST.empty BST.empty) (BST.node 0xc8800c0000 BST.empty BST.empty)), (BST.node 0x8800000000 (BST.node 0x4080000000 (BST.node 0x440000c00 (BST.node 0x440000000 BST.empty BST.empty) (BST.node 0x44000c000 BST.empty BST.empty)) (BST.node 0x40800c0000 (BST.node 0x4080000c00 BST.empty BST.empty) BST.empty)) (BST.node 0xccc000cc00 (BST.node 0x88000c0000 (BST.node 0x880000c000 BST.empty BST.empty) BST.empty) (BST.node 0xccc00cc000 (BST.node 0xccc00c0c00 BST.empty BST.empty) BST.empty)))⟩
]

noncomputable abbrev search3 (k : ℕ) := searchAux DM3 TGT3 6 ((1 <<< 6) - 1) [] k
noncomputable abbrev search4 (k : ℕ) := searchAux DM4 TGT4 12 ((1 <<< 12) - 1) subs4 k
noncomputable abbrev search5 (k : ℕ) := searchAux DM5 TGT5 20 ((1 <<< 20) - 1) subs5 k
noncomputable abbrev dispatch5 := dispatch DM5 20 ((1 <<< 20) - 1)

lemma mk_sub_valid {dm tgt dm' tgt' : ℕ} {sp : SubSpec} {vs' : List ℕ}
    (idxs : List ℕ)
    (hdom_sub : Nat.land sp.dom dm = sp.dom)
    (hgt : Nat.land tgt sp.dom ≠ 0)
    (hmask : sp.dom = maskOf idxs)
    (hdm' : dm' = (1 <<< idxs.length) - 1)
    (htgt_map : gather idxs (Nat.land tgt sp.dom) = tgt')
    (ha0_map : (∀ x ∈ sp.a0.toList, gather idxs x ∈ vs') ∧
               (∀ x ∈ sp.a0.toList, Nat.land x sp.dom = x) ∧
               sp.bound ≥ 1 ∧
               (∀ u ∈ sp.a1.toList, ∃ a ∈ sp.a0.toList, ∃ b ∈ sp.a0.toList, a ≠ b ∧ u ≠ 0 ∧ u ∈ opsList sp.dom a b))
    (hlb : ¬ build (bop dm') tgt' (sp.bound - 1) vs'.toFinset) :
    SubValid dm tgt sp := by
  obtain ⟨hsub_vs, hmask_a0, hb1, ha1_ok⟩ := ha0_map
  refine ⟨hdom_sub, hgt, hb1, ?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, b, hb, hab, hu0, huo⟩ := ha1_ok u hu
    exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, hab,
      Finset.mem_erase.mpr ⟨hu0, List.mem_toFinset.mpr huo⟩⟩
  · intro hb
    have hbg := build_gather hmask hdm' (fun x hx => hmask_a0 x (List.mem_toFinset.mp hx)) hb
    rw [htgt_map] at hbg
    have himg : sp.a0.toList.toFinset.image (gather idxs) ⊆ vs'.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (hsub_vs x (List.mem_toFinset.mp hx))
    exact hlb (build_mono (Nat.le_refl _) himg hbg)

lemma lb_of_search {dm tgt sh : ℕ} {subs : List SubSpec} {k : ℕ} {vs : List ℕ} {vsP : List P}
    (hdm : ∀ i < sh, dm.testBit (sh + i) = true ∧ dm.testBit i = true)
    (htgt : ∀ i < sh, differs sh i tgt)
    (hsubs : ∀ sp ∈ subs, SubValid dm tgt sp)
    (hmap : vsP.map P.w = vs)
    (hnd : vs.Nodup)
    (hws : ∀ p ∈ vsP, p.s = sepFn sh ((1 <<< sh) - 1) p.w)
    (hrej : ∀ s : List P, s.Sublist vsP →
      cutsP s = (1 <<< sh) - 1 →
      s.length ≤ k + 1 →
      searchAux dm tgt sh ((1 <<< sh) - 1) subs k (k + 1 - s.length) s = false) :
    ¬ build (bop dm) tgt k vs.toFinset := by
  intro hb
  obtain ⟨S, hSsub, hlive⟩ := compress hb
  let s := vsP.filter (fun p => p.w ∈ S)
  have hsub : s.Sublist vsP := List.filter_sublist
  have hnd_s : (s.map P.w).Nodup := by
    have : (s.map P.w).Sublist (vsP.map P.w) := hsub.map P.w
    rw [hmap] at this
    exact hnd.sublist this
  have hset_s : (s.map P.w).toFinset = S := by
    ext u
    simp only [s, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hpS⟩, rfl⟩; exact hpS
    · intro hu
      have hvs : u ∈ vsP.map P.w := by rw [hmap]; exact List.mem_toFinset.mp (hSsub hu)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvs
      exact ⟨p, ⟨hp, hu⟩, rfl⟩
  have hws_s : ∀ p ∈ s, p.s = sepFn sh ((1 <<< sh) - 1) p.w :=
    fun p hp => hws p (List.mem_of_mem_filter hp)
  have hlive_s : live (bop dm) tgt k (s.map P.w).toFinset := hset_s.symm ▸ hlive
  have hcut : cutsP s = (1 <<< sh) - 1 := cutsP_full hdm htgt hws_s hlive_s
  have hlen : s.length ≤ k + 1 := by
    have := live_card hlive_s
    rw [List.toFinset_card_of_nodup hnd_s, List.length_map] at this; exact this
  have htrue := searchAux_complete hdm htgt hsubs k s hnd_s hws_s hlive_s
  exact Bool.noConfusion ((hrej s hsub hcut hlen).symm.trans htrue)

lemma cutsP_sublist_mono {a b : List P} (hab : a.Sublist b) (i : ℕ)
    (h : (cutsP a).testBit i = true) : (cutsP b).testBit i = true := by
  induction hab with
  | slnil => exact h
  | cons x _ ih =>
    change (Nat.lor x.s (cutsP _)).testBit i = true
    rw [bit_lor, Bool.or_eq_true]; exact Or.inr (ih h)
  | cons_cons x _ ih =>
    change (Nat.lor x.s (cutsP _)).testBit i = true at h ⊢
    rw [bit_lor, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (ih h2)

lemma all_needed_eq {sh : ℕ} {vsP s : List P} (hsub : s.Sublist vsP)
    (hnd : vsP.Nodup)
    (hinj : ∀ a ∈ vsP, ∀ b ∈ vsP, a.w = b.w → a = b)
    (hws : ∀ p ∈ vsP, p.s = sepFn sh ((1 <<< sh) - 1) p.w)
    (hmiss_bad : ∀ p ∈ vsP, cutsP (vsP.filter (fun q => q.w != p.w)) ≠ (1 <<< sh) - 1)
    (hcut : cutsP s = (1 <<< sh) - 1) : s = vsP := by
  by_contra hne
  have hlt : s.length < vsP.length :=
    Nat.lt_of_le_of_ne hsub.length_le (fun h => hne (hsub.eq_of_length h))
  have hmiss : ∃ p ∈ vsP, p ∉ s := by
    by_contra hall; push Not at hall
    have hle : vsP.length ≤ s.length := List.Subperm.length_le (List.subperm_of_subset hnd hall)
    omega
  obtain ⟨p, hp, hps⟩ := hmiss
  have hsubf : s.Sublist (vsP.filter (fun q => q.w != p.w)) := by
    have : s = s.filter (fun q => q.w != p.w) := by
      symm; apply List.filter_eq_self.mpr
      intro q hqs; simp only [bne_iff_ne]; intro heq
      exact hps (hinj q (hsub.subset hqs) p hp heq ▸ hqs)
    rw [this]; exact hsub.filter _
  apply hmiss_bad p hp
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_allOnes_nat]
  by_cases hi : i < sh
  · rw [decide_eq_true hi]
    have h1 : (cutsP s).testBit i = true := by rw [hcut, testBit_allOnes_nat, decide_eq_true hi]
    exact cutsP_sublist_mono hsubf i h1
  · rw [decide_eq_false hi]
    exact cutsP_lt sh _ (fun q hq => hws q (List.mem_of_mem_filter hq)) i (by omega)

theorem k3_reject : search3 3 1 vars3P = false := by
  decide +kernel

lemma k3_lb : ¬ build (bop DM3) TGT3 3 vars3.toFinset := by
  apply lb_of_search (sh := 6) (subs := []) (vsP := vars3P)
    (by decide) (by decide) (fun _ h => by simp at h) (by decide) (by decide) (by decide)
  intro s hsub hcut _
  have heq : s = vars3P := all_needed_eq (sh := 6) hsub (by decide) (by decide) (by decide) (by decide) hcut
  subst heq
  exact k3_reject

lemma subs4_valid : ∀ sp ∈ subs4, SubValid DM4 TGT4 sp := by
  intro sp hsp
  simp only [subs4, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl
  · exact mk_sub_valid idxs43_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs43_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs43_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs43_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k4_reject : search4 6 3 vars4P = false := by
  decide +kernel

lemma k4_lb : ¬ build (bop DM4) TGT4 6 vars4.toFinset := by
  apply lb_of_search (sh := 12) (subs := subs4) (vsP := vars4P)
    (by decide) (by decide) subs4_valid (by decide) (by decide) (by decide)
  intro s hsub hcut _
  have heq : s = vars4P := all_needed_eq (sh := 12) hsub (by decide) (by decide) (by decide) (by decide) hcut
  subst heq
  exact k4_reject

lemma subs5_valid : ∀ sp ∈ subs5, SubValid DM5 TGT5 sp := by
  intro sp hsp
  simp only [subs5, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk_sub_valid idxs54_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k4_lb
  · exact mk_sub_valid idxs54_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k4_lb
  · exact mk_sub_valid idxs54_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k4_lb
  · exact mk_sub_valid idxs54_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k4_lb
  · exact mk_sub_valid idxs54_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k4_lb
  · exact mk_sub_valid idxs53_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb
  · exact mk_sub_valid idxs53_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k3_lb

def w_and : ℕ := 0x1100000
def w_or  : ℕ := 0x333ff000ff
def w_sub : ℕ := 0x1110e0000f
def s1W   : List ℕ := [0x333ff000ff, 0x1111f0000f, 0x222f1000f0, 0x44f2200f00, 0x8f4440f000, 0xf8888f0000]
def s1P   : List P := [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]

def p1_0_1 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
def p1_0_2 : List ℕ := [1, 0, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 14, 13, 15, 16, 18, 17, 19, 21, 20, 22, 23, 28, 29, 30, 31, 24, 25, 26, 27, 32, 34, 33, 35, 36, 38, 37, 39, 40]
def p1_0_3 : List ℕ := [2, 0, 1, 3, 12, 13, 14, 15, 4, 6, 5, 7, 8, 10, 9, 11, 16, 19, 17, 18, 22, 20, 21, 23, 32, 33, 34, 35, 24, 26, 25, 27, 28, 30, 29, 31, 36, 39, 37, 38, 40]
def p1_0_4 : List ℕ := [3, 0, 1, 2, 16, 17, 18, 19, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 23, 20, 21, 22, 36, 37, 38, 39, 24, 27, 25, 26, 28, 31, 29, 30, 32, 35, 33, 34, 40]
def p1_1_0 : List ℕ := [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 29, 28, 30, 31, 33, 32, 34, 35, 37, 36, 38, 39, 40]
def p1_1_2 : List ℕ := [5, 4, 6, 7, 9, 8, 10, 11, 0, 1, 2, 3, 13, 14, 12, 15, 17, 18, 16, 19, 25, 24, 26, 27, 29, 28, 30, 31, 20, 21, 22, 23, 33, 34, 32, 35, 37, 38, 36, 39, 40]
def p1_1_3 : List ℕ := [6, 4, 5, 7, 13, 12, 14, 15, 0, 2, 1, 3, 9, 10, 8, 11, 17, 19, 16, 18, 26, 24, 25, 27, 33, 32, 34, 35, 20, 22, 21, 23, 29, 30, 28, 31, 37, 39, 36, 38, 40]
def p1_1_4 : List ℕ := [7, 4, 5, 6, 17, 16, 18, 19, 0, 3, 1, 2, 9, 11, 8, 10, 13, 15, 12, 14, 27, 24, 25, 26, 37, 36, 38, 39, 20, 23, 21, 22, 29, 31, 28, 30, 33, 35, 32, 34, 40]
def p1_2_0 : List ℕ := [8, 9, 10, 11, 1, 0, 2, 3, 5, 4, 6, 7, 14, 12, 13, 15, 18, 16, 17, 19, 28, 29, 30, 31, 21, 20, 22, 23, 25, 24, 26, 27, 34, 32, 33, 35, 38, 36, 37, 39, 40]
def p1_2_1 : List ℕ := [9, 8, 10, 11, 5, 4, 6, 7, 1, 0, 2, 3, 14, 13, 12, 15, 18, 17, 16, 19, 29, 28, 30, 31, 25, 24, 26, 27, 21, 20, 22, 23, 34, 33, 32, 35, 38, 37, 36, 39, 40]
def p1_2_3 : List ℕ := [10, 8, 9, 11, 14, 12, 13, 15, 1, 2, 0, 3, 5, 6, 4, 7, 18, 19, 16, 17, 30, 28, 29, 31, 34, 32, 33, 35, 21, 22, 20, 23, 25, 26, 24, 27, 38, 39, 36, 37, 40]
def p1_2_4 : List ℕ := [11, 8, 9, 10, 18, 16, 17, 19, 1, 3, 0, 2, 5, 7, 4, 6, 14, 15, 12, 13, 31, 28, 29, 30, 38, 36, 37, 39, 21, 23, 20, 22, 25, 27, 24, 26, 34, 35, 32, 33, 40]
def p1_3_0 : List ℕ := [12, 13, 14, 15, 2, 0, 1, 3, 6, 4, 5, 7, 10, 8, 9, 11, 19, 16, 17, 18, 32, 33, 34, 35, 22, 20, 21, 23, 26, 24, 25, 27, 30, 28, 29, 31, 39, 36, 37, 38, 40]
def p1_3_1 : List ℕ := [13, 12, 14, 15, 6, 4, 5, 7, 2, 0, 1, 3, 10, 9, 8, 11, 19, 17, 16, 18, 33, 32, 34, 35, 26, 24, 25, 27, 22, 20, 21, 23, 30, 29, 28, 31, 39, 37, 36, 38, 40]
def p1_3_2 : List ℕ := [14, 12, 13, 15, 10, 8, 9, 11, 2, 1, 0, 3, 6, 5, 4, 7, 19, 18, 16, 17, 34, 32, 33, 35, 30, 28, 29, 31, 22, 21, 20, 23, 26, 25, 24, 27, 39, 38, 36, 37, 40]
def p1_3_4 : List ℕ := [15, 12, 13, 14, 19, 16, 17, 18, 2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 35, 32, 33, 34, 39, 36, 37, 38, 22, 23, 20, 21, 26, 27, 24, 25, 30, 31, 28, 29, 40]
def p1_4_0 : List ℕ := [16, 17, 18, 19, 3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 36, 37, 38, 39, 23, 20, 21, 22, 27, 24, 25, 26, 31, 28, 29, 30, 35, 32, 33, 34, 40]
def p1_4_1 : List ℕ := [17, 16, 18, 19, 7, 4, 5, 6, 3, 0, 1, 2, 11, 9, 8, 10, 15, 13, 12, 14, 37, 36, 38, 39, 27, 24, 25, 26, 23, 20, 21, 22, 31, 29, 28, 30, 35, 33, 32, 34, 40]
def p1_4_2 : List ℕ := [18, 16, 17, 19, 11, 8, 9, 10, 3, 1, 0, 2, 7, 5, 4, 6, 15, 14, 12, 13, 38, 36, 37, 39, 31, 28, 29, 30, 23, 21, 20, 22, 27, 25, 24, 26, 35, 34, 32, 33, 40]
def p1_4_3 : List ℕ := [19, 16, 17, 18, 15, 12, 13, 14, 3, 2, 0, 1, 7, 6, 4, 5, 11, 10, 8, 9, 39, 36, 37, 38, 35, 32, 33, 34, 23, 22, 20, 21, 27, 26, 24, 25, 31, 30, 28, 29, 40]
def p2_0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
def p2_1 : List ℕ := [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 29, 28, 30, 31, 33, 32, 34, 35, 37, 36, 38, 39, 40]
def p2_2 : List ℕ := [0, 2, 1, 3, 4, 6, 5, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17, 19, 18, 20, 22, 21, 23, 24, 26, 25, 27, 32, 33, 34, 35, 28, 29, 30, 31, 36, 37, 39, 38, 40]
def p2_3 : List ℕ := [0, 3, 1, 2, 4, 7, 5, 6, 16, 17, 18, 19, 8, 9, 11, 10, 12, 13, 15, 14, 20, 23, 21, 22, 24, 27, 25, 26, 36, 37, 38, 39, 28, 29, 31, 30, 32, 33, 35, 34, 40]
def p2_4 : List ℕ := [4, 6, 5, 7, 0, 2, 1, 3, 13, 12, 14, 15, 9, 8, 10, 11, 17, 16, 19, 18, 24, 26, 25, 27, 20, 22, 21, 23, 33, 32, 34, 35, 29, 28, 30, 31, 37, 36, 39, 38, 40]
def p2_5 : List ℕ := [4, 7, 5, 6, 0, 3, 1, 2, 17, 16, 18, 19, 9, 8, 11, 10, 13, 12, 15, 14, 24, 27, 25, 26, 20, 23, 21, 22, 37, 36, 38, 39, 29, 28, 31, 30, 33, 32, 35, 34, 40]
def p2_6 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 16, 17, 18, 19, 12, 13, 14, 15, 20, 21, 23, 22, 24, 25, 27, 26, 28, 29, 31, 30, 36, 37, 38, 39, 32, 33, 34, 35, 40]
def p2_7 : List ℕ := [0, 2, 3, 1, 4, 6, 7, 5, 12, 13, 15, 14, 16, 17, 19, 18, 8, 9, 10, 11, 20, 22, 23, 21, 24, 26, 27, 25, 32, 33, 35, 34, 36, 37, 39, 38, 28, 29, 30, 31, 40]

lemma s1P_perm_0 : s1P.Perm (⟨0x333ff000ff, 0x33300⟩ :: ⟨0x1111f0000f, 0x11110⟩ :: [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
  perm_of_subset_nodup (by decide) (by decide) (by decide) (by decide)
lemma s1P_perm_1 : s1P.Perm (⟨0x333ff000ff, 0x33300⟩ :: ⟨0x44f2200f00, 0x44022⟩ :: [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
  perm_of_subset_nodup (by decide) (by decide) (by decide) (by decide)
lemma s1P_perm_2 : s1P.Perm (⟨0x1111f0000f, 0x11110⟩ :: ⟨0x222f1000f0, 0x22201⟩ :: [⟨0x333ff000ff, 0x33300⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
  perm_of_subset_nodup (by decide) (by decide) (by decide) (by decide)
lemma s1P_perm_3 : s1P.Perm (⟨0x1111f0000f, 0x11110⟩ :: ⟨0x44f2200f00, 0x44022⟩ :: [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
  perm_of_subset_nodup (by decide) (by decide) (by decide) (by decide)
lemma s1P_perm_4 : s1P.Perm (⟨0x44f2200f00, 0x44022⟩ :: ⟨0x8f4440f000, 0x80444⟩ :: [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
  perm_of_subset_nodup (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_step1_and : search5 8 3 [⟨0x1100000, 0x11⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_step1_sub : search5 8 3 [⟨0x1110e0000f, 0x11101⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_or_01 : dispatch5 3 (search5 7) ⟨0x333ff000ff, 0x33300⟩ ⟨0x1111f0000f, 0x11110⟩ [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_or_03 : dispatch5 3 (search5 7) ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_or_12 : dispatch5 3 (search5 7) ⟨0x1111f0000f, 0x11110⟩ ⟨0x222f1000f0, 0x22201⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_or_13 : dispatch5 3 (search5 7) ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem k5_or_34 : dispatch5 3 (search5 7) ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] = false := by
  decide +kernel


lemma hdm5 : ∀ i < 20, DM5.testBit (20 + i) = true ∧ DM5.testBit i = true := by decide
lemma htgt5 : ∀ i < 20, differs 20 i TGT5 := by decide
lemma hs1W_mask : ∀ x ∈ s1W, Nat.land x DM5 = x := by decide
lemma hs1P_map : s1P.map P.w = s1W := by decide
lemma hs1P_nd : (s1P.map P.w).Nodup := by decide
lemma hs1P_ws : ∀ p ∈ s1P, p.s = sepFn 20 ((1 <<< 20) - 1) p.w := by decide
lemma hvars5_mask : ∀ x ∈ vars5, Nat.land x DM5 = x := by decide
lemma hvars5P_map : vars5P.map P.w = vars5 := by decide
lemma hvars5P_nd : (vars5P.map P.w).Nodup := by decide
lemma hvars5P_ws : ∀ p ∈ vars5P, p.s = sepFn 20 ((1 <<< 20) - 1) p.w := by decide

lemma step2_canon_via (idxs : List ℕ) (repA repB : P) (repR : List P)
    {a b z : ℕ} {rest : Finset ℕ}
    (hmask : DM5 = maskOf idxs)
    (hdm : DM5 = (1 <<< idxs.length) - 1)
    (htgt : gather idxs TGT5 = TGT5)
    (hs1_inv : (∀ u ∈ s1W, u ∈ s1W.map (gather idxs)) ∧ (∀ u ∈ s1W.map (gather idxs), u ∈ s1W))
    (hpair : (gather idxs a = repA.w ∧ gather idxs b = repB.w) ∨
             (gather idxs a = repB.w ∧ gather idxs b = repA.w))
    (hrep_perm : s1P.Perm (repA :: repB :: repR))
    (hrep_len : repR.length = 4)
    (hrej : dispatch5 3 (search5 7) repA repB repR = false)
    (hz : z ∈ bop DM5 a b) (hout : z ∉ s1W.toFinset)
    (hrest : s1W.toFinset = insert a (insert b rest))
    (htail : live (bop DM5) TGT5 7 (insert z rest)) : False := by
  have hs1m : ∀ x ∈ s1W.toFinset, Nat.land x DM5 = x := fun x hx =>
    hs1W_mask x (List.mem_toFinset.mp hx)
  have ha_mem : a ∈ s1W.toFinset := by rw [hrest]; simp
  have hb_mem : b ∈ s1W.toFinset := by rw [hrest]; simp
  have hzm : Nat.land z DM5 = z :=
    opsList_mask_pres (hs1m a ha_mem) (hs1m b hb_mem) (List.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
  have hzm_ins : ∀ x ∈ insert z rest, Nat.land x DM5 = x := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxr
    · exact hzm
    · exact hs1m x (by rw [hrest]; simp [hxr])
  have htail' : live (bop DM5) TGT5 7 ((insert z rest).image (gather idxs)) := by
    have h := live_gather hmask hdm hzm_ins htail
    rwa [htgt] at h
  rw [Finset.image_insert] at htail'
  have hs1_eq : s1W.toFinset.image (gather idxs) = s1W.toFinset := by
    ext u
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hs1_inv.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro hu; exact List.mem_map.mp (hs1_inv.1 u hu)
  have hset_rep : (s1P.map P.w).toFinset = insert repA.w (insert repB.w (rest.image (gather idxs))) := by
    rw [hs1P_map, ← hs1_eq, hrest, Finset.image_insert, Finset.image_insert]
    rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']
    · rw [ha', hb']; ext u; simp [or_left_comm]
  obtain ⟨kept, hk, hnd_k, hset_k, hmem_k⟩ := recover_keptP hrep_perm hs1P_nd hset_rep
  let gz := gather idxs z
  have hgz_bop : gz ∈ bop DM5 repA.w repB.w := by
    have hzo := gather_ops idxs a b z (hmask ▸ List.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
    rw [← hdm] at hzo
    have hgz0 : gz ≠ 0 := fun h0 =>
      (Finset.mem_erase.mp hz).1 (gather_inj (hmask ▸ hzm) (by simp [Nat.land]) (h0.trans (gather_zero idxs).symm))
    rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb'] at hzo; exact Finset.mem_erase.mpr ⟨hgz0, List.mem_toFinset.mpr hzo⟩
    · rw [ha', hb'] at hzo
      exact bop_comm DM5 repB.w repA.w ▸ Finset.mem_erase.mpr ⟨hgz0, List.mem_toFinset.mpr hzo⟩
  have hgz_out : gz ∉ s1W.toFinset := by
    intro hm
    rw [← hs1_eq] at hm
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
    have : x = z := gather_inj (hmask ▸ hs1m x hx) (hmask ▸ hzm) hxe
    exact hout (this ▸ hx)
  have hgz_not_k : gz ∉ kept.map P.w := fun hm => by
    obtain ⟨q, hqk, hqw⟩ := List.mem_map.mp hm
    exact hgz_out (List.mem_toFinset.mpr (hs1P_map ▸ List.mem_map.mpr ⟨q, hmem_k q hqk, hqw⟩))
  let pz : P := ⟨gz, sepFn 20 ((1 <<< 20) - 1) gz⟩
  have hnd_zk : ((pz :: kept).map P.w).Nodup := List.nodup_cons.mpr ⟨hgz_not_k, hnd_k⟩
  have hset_zk : ((pz :: kept).map P.w).toFinset = insert gz (rest.image (gather idxs)) := by
    simp [pz, hset_k]
  have hws_zk : ∀ p ∈ pz :: kept, p.s = sepFn 20 ((1 <<< 20) - 1) p.w := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hpk
    · rfl
    · exact hs1P_ws p (hmem_k p hpk)
  have hlive_zk : live (bop DM5) TGT5 7 ((pz :: kept).map P.w).toFinset := hset_zk.symm ▸ htail'
  have hcut : cutsP (pz :: kept) = (1 <<< 20) - 1 := cutsP_full hdm5 htgt5 hws_zk hlive_zk
  have hlen_k : kept.length ≤ 7 := by
    have := live_card hlive_zk
    rw [List.toFinset_card_of_nodup hnd_zk, List.length_map, List.length_cons] at this; omega
  have hrec := searchAux_complete hdm5 htgt5 subs5_valid 7 (pz :: kept) hnd_zk hws_zk hlive_zk
  have hsub_len : 7 + 1 - (pz :: kept).length = 7 - kept.length := by simp
  rw [hsub_len] at hrec
  have hgz_a : gz ≠ repA.w := fun he => hgz_out (List.mem_toFinset.mpr (hs1P_map ▸ List.mem_map.mpr ⟨repA, hrep_perm.mem_iff.mpr (by simp), he.symm⟩))
  have hgz_b : gz ≠ repB.w := fun he => hgz_out (List.mem_toFinset.mpr (hs1P_map ▸ List.mem_map.mpr ⟨repB, hrep_perm.mem_iff.mpr (by simp), he.symm⟩))
  have hgz_r : gz ∉ repR.map P.w := fun hm => by
    obtain ⟨q, hqr, hqw⟩ := List.mem_map.mp hm
    exact hgz_out (List.mem_toFinset.mpr (hs1P_map ▸ List.mem_map.mpr ⟨q, hrep_perm.mem_iff.mpr (by simp [hqr]), hqw⟩))
  have htrue : dispatch5 3 (search5 7) repA repB repR = true :=
    dispatch_complete (dm := DM5) (sh := 20) (search5 7) hgz_bop hgz_a hgz_b hgz_r hk (by omega) hlen_k hcut hrec
  exact Bool.noConfusion (hrej.symm.trans htrue)

lemma k5_s1_or_unsat (hl : live (bop DM5) TGT5 8 s1W.toFinset) : False := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hrest, htail⟩
  · have : s1W.toFinset.card = 6 := by decide
    rw [done] at this; simp at this
  simp only [s1W, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact step2_canon_via p2_0 ⟨0x333ff000ff, 0x33300⟩ ⟨0x1111f0000f, 0x11110⟩ [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_0 rfl k5_or_01 hz hout hrest htail
  · exact step2_canon_via p2_1 ⟨0x333ff000ff, 0x33300⟩ ⟨0x1111f0000f, 0x11110⟩ [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_0 rfl k5_or_01 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_2 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_3 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x333ff000ff, 0x33300⟩ ⟨0x1111f0000f, 0x11110⟩ [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_0 rfl k5_or_01 hz hout hrest htail
  · exact (hab rfl).elim
  · exact step2_canon_via p2_0 ⟨0x1111f0000f, 0x11110⟩ ⟨0x222f1000f0, 0x22201⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_2 rfl k5_or_12 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_2 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_3 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_1 ⟨0x333ff000ff, 0x33300⟩ ⟨0x1111f0000f, 0x11110⟩ [⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_0 rfl k5_or_01 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x1111f0000f, 0x11110⟩ ⟨0x222f1000f0, 0x22201⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_2 rfl k5_or_12 hz hout hrest htail
  · exact (hab rfl).elim
  · exact step2_canon_via p2_1 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_4 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_5 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_1 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact (hab rfl).elim
  · exact step2_canon_via p2_0 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact step2_canon_via p2_6 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact step2_canon_via p2_2 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_2 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_4 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_0 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact (hab rfl).elim
  · exact step2_canon_via p2_7 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact step2_canon_via p2_3 ⟨0x333ff000ff, 0x33300⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_1 rfl k5_or_03 hz hout hrest htail
  · exact step2_canon_via p2_3 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_5 ⟨0x1111f0000f, 0x11110⟩ ⟨0x44f2200f00, 0x44022⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_3 rfl k5_or_13 hz hout hrest htail
  · exact step2_canon_via p2_6 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact step2_canon_via p2_7 ⟨0x44f2200f00, 0x44022⟩ ⟨0x8f4440f000, 0x80444⟩ [⟨0x333ff000ff, 0x33300⟩, ⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0xf8888f0000, 0x8888⟩] (by decide) (by decide) (by decide) (by decide) (by decide) s1P_perm_4 rfl k5_or_34 hz hout hrest htail
  · exact (hab rfl).elim

lemma step1_keep_all {z : ℕ} (hz : z = w_and ∨ z = w_or ∨ z = w_sub)
    {rest : Finset ℕ}
    (hrest : vars5.toFinset = insert 0x1111f0000f (insert 0x222f1000f0 rest))
    (htail : live (bop DM5) TGT5 8 (insert z rest)) : False := by
  have hperm5 : vars5P.Perm (⟨0x1111f0000f, 0x11110⟩ :: ⟨0x222f1000f0, 0x22201⟩ :: [⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩]) :=
    List.Perm.refl _
  obtain ⟨kept, hk, hnd_k, hset_k, hmem_k⟩ := recover_keptP hperm5 hvars5P_nd (hvars5P_map.symm ▸ hrest)
  let pz : P := ⟨z, sepFn 20 ((1 <<< 20) - 1) z⟩
  have hws_zk : ∀ p ∈ pz :: kept, p.s = sepFn 20 ((1 <<< 20) - 1) p.w := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hpk
    · rfl
    · exact hvars5P_ws p (hmem_k p hpk)
  have hset_zk : ((pz :: kept).map P.w).toFinset = insert z rest := by simp [pz, hset_k]
  have hcut : cutsP (pz :: kept) = (1 <<< 20) - 1 := cutsP_full hdm5 htgt5 hws_zk (hset_zk.symm ▸ htail)
  simp only [keepChoicesP, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hz with rfl | rfl | rfl
  · rcases hk with hk_eq | hk_eq | hk_eq | hk_eq
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq
      have hnd_zk : ((pz :: ([⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩])).map P.w).Nodup := by decide
      have htrue := searchAux_complete hdm5 htgt5 subs5_valid 8 _ hnd_zk hws_zk (hset_zk.symm ▸ htail)
      exact Bool.noConfusion (k5_step1_and.symm.trans htrue)
  · rcases hk with hk_eq | hk_eq | hk_eq | hk_eq
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq
      have hs1 : insert w_or rest = s1W.toFinset := by
        rw [← hset_zk]; decide
      exact k5_s1_or_unsat (hs1 ▸ htail)
  · rcases hk with hk_eq | hk_eq | hk_eq | hk_eq
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq; exact absurd hcut (by decide)
    · subst hk_eq
      have hnd_zk : ((pz :: ([⟨0x1111f0000f, 0x11110⟩, ⟨0x222f1000f0, 0x22201⟩, ⟨0x44f2200f00, 0x44022⟩, ⟨0x8f4440f000, 0x80444⟩, ⟨0xf8888f0000, 0x8888⟩])).map P.w).Nodup := by decide
      have htrue := searchAux_complete hdm5 htgt5 subs5_valid 8 _ hnd_zk hws_zk (hset_zk.symm ▸ htail)
      exact Bool.noConfusion (k5_step1_sub.symm.trans htrue)

lemma hp1_1_0_mask : DM5 = maskOf p1_1_0 := by decide
lemma hp1_1_0_dm : DM5 = (1 <<< p1_1_0.length) - 1 := by decide
lemma hp1_1_0_tgt : gather p1_1_0 TGT5 = TGT5 := by decide
lemma hp1_1_0_inv : (∀ u ∈ vars5, u ∈ vars5.map (gather p1_1_0)) ∧ (∀ u ∈ vars5.map (gather p1_1_0), u ∈ vars5) := by decide
lemma hp1_1_0_v0 : gather p1_1_0 0x1111f0000f = 0x222f1000f0 := by decide
lemma hp1_1_0_v1 : gather p1_1_0 0x222f1000f0 = 0x1111f0000f := by decide
lemma h_op4_mask : Nat.land (Nat.land (Nat.xor 0x1111f0000f DM5) 0x222f1000f0) DM5 = Nat.land (Nat.xor 0x1111f0000f DM5) 0x222f1000f0 := by decide
lemma h_op4_swap : gather p1_1_0 (Nat.land (Nat.xor 0x1111f0000f DM5) 0x222f1000f0) = w_sub := by decide
lemma h_op1_eq : Nat.land 0x1111f0000f 0x222f1000f0 = w_and := by decide
lemma h_op2_eq : Nat.lor 0x1111f0000f 0x222f1000f0 = w_or := by decide
lemma h_op3_eq : Nat.land 0x1111f0000f (Nat.xor 0x222f1000f0 DM5) = w_sub := by decide

lemma step1_canon_via (idxs : List ℕ) {a b z : ℕ} {rest : Finset ℕ}
    (hmask : DM5 = maskOf idxs)
    (hdm : DM5 = (1 <<< idxs.length) - 1)
    (htgt : gather idxs TGT5 = TGT5)
    (hv5_inv : (∀ u ∈ vars5, u ∈ vars5.map (gather idxs)) ∧ (∀ u ∈ vars5.map (gather idxs), u ∈ vars5))
    (ha' : gather idxs a = 0x1111f0000f)
    (hb' : gather idxs b = 0x222f1000f0)
    (hz : z ∈ bop DM5 a b)
    (hrest : vars5.toFinset = insert a (insert b rest))
    (htail : live (bop DM5) TGT5 8 (insert z rest)) : False := by
  have hv5m : ∀ x ∈ vars5.toFinset, Nat.land x DM5 = x := fun x hx =>
    hvars5_mask x (List.mem_toFinset.mp hx)
  have ha_mem : a ∈ vars5.toFinset := by rw [hrest]; simp
  have hb_mem : b ∈ vars5.toFinset := by rw [hrest]; simp
  have hzm : Nat.land z DM5 = z :=
    opsList_mask_pres (hv5m a ha_mem) (hv5m b hb_mem) (List.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
  have hzm_ins : ∀ x ∈ insert z rest, Nat.land x DM5 = x := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxr
    · exact hzm
    · exact hv5m x (by rw [hrest]; simp [hxr])
  have htail' : live (bop DM5) TGT5 8 (insert (gather idxs z) (rest.image (gather idxs))) := by
    have h := live_gather hmask hdm hzm_ins htail
    rw [htgt, Finset.image_insert] at h; exact h
  have hv5_eq : vars5.toFinset.image (gather idxs) = vars5.toFinset := by
    ext u; simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hv5_inv.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro hu; exact List.mem_map.mp (hv5_inv.1 u hu)
  have hrest' : vars5.toFinset = insert 0x1111f0000f (insert 0x222f1000f0 (rest.image (gather idxs))) := by
    rw [← hv5_eq, hrest, Finset.image_insert, Finset.image_insert, ha', hb']
  have hzo := gather_ops idxs a b z (hmask ▸ List.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
  rw [← hdm, ha', hb'] at hzo
  simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hzo
  rcases hzo with h1 | h2 | h3 | h4
  · exact step1_keep_all (Or.inl (h1.trans h_op1_eq)) hrest' htail'
  · exact step1_keep_all (Or.inr (Or.inl (h2.trans h_op2_eq))) hrest' htail'
  · exact step1_keep_all (Or.inr (Or.inr (h3.trans h_op3_eq))) hrest' htail'
  · have hsw_m : ∀ x ∈ insert (gather idxs z) (rest.image (gather idxs)), Nat.land x DM5 = x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxr
      · rw [h4]; exact h_op4_mask
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxr
        have : gather idxs y ∈ vars5.toFinset := by
          rw [← hv5_eq]; exact Finset.mem_image_of_mem _ (by rw [hrest]; simp [hy])
        exact hv5m _ this
    have htail2 : live (bop DM5) TGT5 8 (insert (gather p1_1_0 (gather idxs z)) ((rest.image (gather idxs)).image (gather p1_1_0))) := by
      have h := live_gather (idxs := p1_1_0) hp1_1_0_mask hp1_1_0_dm hsw_m htail'
      rw [hp1_1_0_tgt, Finset.image_insert] at h; exact h
    have hv5_eq2 : vars5.toFinset.image (gather p1_1_0) = vars5.toFinset := by
      ext u; simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hp1_1_0_inv.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro hu; exact List.mem_map.mp (hp1_1_0_inv.1 u hu)
    have hrest2 : vars5.toFinset = insert 0x1111f0000f (insert 0x222f1000f0 ((rest.image (gather idxs)).image (gather p1_1_0))) := by
      rw [← hv5_eq2, hrest', Finset.image_insert, Finset.image_insert, hp1_1_0_v0, hp1_1_0_v1]
      ext u; simp [or_left_comm]
    have h4' : gather p1_1_0 (gather idxs z) = w_sub := by
      rw [h4]; exact h_op4_swap
    exact step1_keep_all (Or.inr (Or.inr h4')) hrest2 htail2

lemma k5_lb : ¬ build (bop DM5) TGT5 9 vars5.toFinset := by
  intro hb
  obtain ⟨S, hSsub, hlive⟩ := compress hb
  let s := vars5P.filter (fun p => p.w ∈ S)
  have hsub : s.Sublist vars5P := List.filter_sublist
  have hset_s : (s.map P.w).toFinset = S := by
    ext u
    simp only [s, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hpS⟩, rfl⟩; exact hpS
    · intro hu
      have hvs : u ∈ vars5P.map P.w := by
        rw [hvars5P_map]; exact List.mem_toFinset.mp (hSsub hu)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvs
      exact ⟨p, ⟨hp, hu⟩, rfl⟩
  have hws_s : ∀ p ∈ s, p.s = sepFn 20 ((1 <<< 20) - 1) p.w :=
    fun p hp => hvars5P_ws p (List.mem_of_mem_filter hp)
  have hcut : cutsP s = (1 <<< 20) - 1 := cutsP_full hdm5 htgt5 hws_s (hset_s.symm ▸ hlive)
  have heq : s = vars5P := all_needed_eq (sh := 20) hsub (by decide) (by decide) hvars5P_ws (by decide) hcut
  have hS_eq : S = vars5.toFinset := by
    rw [← hset_s, heq, hvars5P_map]
  rw [hS_eq] at hlive
  rcases first_live hlive with done | ⟨a, ha, b, hb, hab, z, hz, _, rest, hrest, htail⟩
  · have : vars5.toFinset.card = 5 := by decide
    rw [done] at this; simp at this
  simp only [vars5, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact step1_canon_via p1_0_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_0_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_0_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_0_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_1_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact (hab rfl).elim
  · exact step1_canon_via p1_1_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_1_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_1_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_2_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_2_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact (hab rfl).elim
  · exact step1_canon_via p1_2_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_2_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_3_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_3_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_3_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact (hab rfl).elim
  · exact step1_canon_via p1_3_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_4_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_4_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_4_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact step1_canon_via p1_4_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hz hrest htail
  · exact (hab rfl).elim

lemma build_bit40_false {k : ℕ} {A : Finset ℕ} {t : ℕ}
    (hA : ∀ x ∈ A, x.testBit 40 = false)
    (hb : build (bop DM5) t k A) : t.testBit 40 = false := by
  induction k generalizing A with
  | zero => exact hA t hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb', _, z, hz, tail⟩
    · exact ih hA skip
    · apply ih _ tail
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have hz' : x ∈ opsList DM5 a b := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
        simp only [opsList, List.mem_cons, List.not_mem_nil, or_false] at hz'
        have ha0 := hA a ha; have hb0 := hA b hb'
        have hdm40 : DM5.testBit 40 = true := by decide
        rcases hz' with rfl | rfl | rfl | rfl <;>
          simp only [bit_land, bit_lor, bit_xor, ha0, hb0, hdm40] <;> rfl
      · exact hA x hx'

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def isBinary (g : Gate) : Bool :=
  match g.op, g.inputs with
  | .and, [_, _] => true
  | .or, [_, _] => true
  | _, _ => false

def binaryCost (gs : List Gate) : ℕ :=
  (gs.filter isBinary).length

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def bit41 (k : Fin 41) (u : ℕ) : Bool := u.testBit k.val

def action41 (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr Nat.land DM5
  | .or  => (g.inputs.map fun i => w.getD i 0).foldr Nat.lor 0
  | .not => Nat.xor ((g.inputs.head?.map fun i => w.getD i 0).getD 0) DM5
  | _ => 0

lemma read_bit41 (w : List ℕ) (i : ℕ) (k : Fin 41) :
    (w.map (bit41 k)).getD i false = bit41 k (w.getD i 0) := by
  simp only [List.getD, List.getElem?_map]
  cases w[i]? <;> simp [bit41]

lemma action41_spec (w : List ℕ) (g : Gate) (hg : legal g) (k : Fin 41) :
    step (w.map (bit41 k)) g = (w ++ [action41 w g]).map (bit41 k) := by
  have hdm : DM5.testBit k.val = true := by
    have : DM5 = (1 <<< 41) - 1 := by decide
    rw [this, testBit_allOnes_nat, decide_eq_true k.isLt]
  unfold step
  rw [List.map_append, List.map_singleton]
  congr 2
  obtain ⟨op, ins⟩ := g
  have hop : op = .and ∨ op = .or ∨ op = .not := hg.1
  clear hg
  rcases hop with rfl | rfl | rfl
  · simp only [GateOp.eval, action41]
    induction ins with
    | nil => simp [bit41, hdm]
    | cons i rest ih =>
      simp only [List.map_cons, List.all_cons, List.foldr_cons, id_eq, bit41, bit_land, read_bit41]
      simp only [bit41, read_bit41] at ih
      exact congrArg _ ih
  · simp only [GateOp.eval, action41]
    induction ins with
    | nil => simp [bit41]
    | cons i rest ih =>
      simp only [List.map_cons, List.any_cons, List.foldr_cons, id_eq, bit41, bit_lor, read_bit41]
      simp only [bit41, read_bit41] at ih
      exact congrArg _ ih
  · simp only [GateOp.eval, action41]
    cases ins with
    | nil => simp [bit41, hdm]
    | cons i rest =>
      simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some, bit41, bit_xor, hdm, read_bit41]
      cases (w.getD i 0).testBit k.val <;> rfl

def holds41 (av : Finset ℕ) (u : ℕ) : Prop :=
  Nat.land u DM5 = u ∧ (u = 0 ∨ u = DM5 ∨ ∃ t ∈ av, u = t ∨ u = Nat.xor t DM5)

lemma holds41_insert {av : Finset ℕ} {z u : ℕ} (h : holds41 av u) : holds41 (insert z av) u := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | rfl | ⟨t, ht, e⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨t, Finset.mem_insert_of_mem ht, e⟩)

lemma mask_of_xor_mask {t : ℕ} (h : Nat.land (Nat.xor t DM5) DM5 = Nat.xor t DM5) :
    Nat.land t DM5 = t := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) h
  simp only [bit_land, bit_xor] at h1 ⊢
  cases hd : DM5.testBit i
  · simp only [hd, Bool.and_false, Bool.xor_false] at h1 ⊢
    exact h1
  · simp

lemma xor_dm_idem {x : ℕ} (hx : Nat.land x DM5 = x) : Nat.xor (Nat.xor x DM5) DM5 = x := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [bit_xor]
  cases hd : DM5.testBit i
  · have h := congrArg (fun n => n.testBit i) hx; rw [bit_land, hd, Bool.and_false] at h; simp [← h]
  · cases x.testBit i <;> rfl

lemma holds41_not {av : Finset ℕ} {u : ℕ} (h : holds41 av u) : holds41 av (Nat.xor u DM5) := by
  have hm : Nat.land (Nat.xor u DM5) DM5 = Nat.xor u DM5 := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_xor]
    cases hd : DM5.testBit i
    · have h1 := congrArg (fun n => n.testBit i) h.1; rw [bit_land, hd, Bool.and_false] at h1; simp [← h1]
    · simp
  refine ⟨hm, ?_⟩
  rcases h.2 with hu0 | hudm | ⟨t, ht, hut | hut⟩
  · rw [hu0]; exact Or.inr (Or.inl (by decide))
  · rw [hudm]; exact Or.inl (by decide)
  · rw [hut]; exact Or.inr (Or.inr ⟨t, ht, Or.inr rfl⟩)
  · have ht_m : Nat.land t DM5 = t := mask_of_xor_mask (hut ▸ h.1)
    rw [hut, xor_dm_idem ht_m]
    exact Or.inr (Or.inr ⟨t, ht, Or.inl rfl⟩)

lemma and_reach41 {av : Finset ℕ} {u v : ℕ} (hu : holds41 av u) (hv : holds41 av v) :
    holds41 av (Nat.land u v) ∨
    ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop DM5 a b, holds41 (insert z av) (Nat.land u v) := by
  have huv_m : Nat.land (Nat.land u v) DM5 = Nat.land u v := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land]
    cases hd : DM5.testBit i
    · have h1 := congrArg (fun n => n.testBit i) hu.1; rw [bit_land, hd, Bool.and_false] at h1; simp [← h1]
    · simp
  have h0l : ∀ x, Nat.land 0 x = 0 := fun x => by apply Nat.eq_of_testBit_eq; intro i; simp
  have h0r : ∀ x, Nat.land x 0 = 0 := fun x => by apply Nat.eq_of_testBit_eq; intro i; simp
  have hdl : ∀ x, Nat.land x DM5 = x → Nat.land DM5 x = x := fun x hx => by rw [show Nat.land DM5 x = Nat.land x DM5 from Nat.and_comm .., hx]
  have hself : ∀ x, Nat.land x x = x := fun x => by apply Nat.eq_of_testBit_eq; intro i; simp
  have hcomp : ∀ x, Nat.land x DM5 = x → Nat.land x (Nat.xor x DM5) = 0 := fun x hx => by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_xor, Nat.zero_testBit]
    cases hd : DM5.testBit i
    · have h1 := congrArg (fun n => n.testBit i) hx; rw [bit_land, hd, Bool.and_false] at h1; simp [← h1]
    · cases x.testBit i <;> rfl
  rcases hu.2 with hu0 | hudm | ⟨a, ha, hua | hua⟩
  · rw [hu0]; exact Or.inl ⟨by simp [Nat.land], Or.inl (h0l v)⟩
  · rw [hudm, hdl v hv.1]; exact Or.inl hv
  · rcases hv.2 with hv0 | hvdm | ⟨b, hb, hvb | hvb⟩
    · rw [hv0]; exact Or.inl ⟨by simp [Nat.land], Or.inl (h0r u)⟩
    · rw [hvdm, hu.1]; exact Or.inl hu
    · rw [hua, hvb] at huv_m ⊢
      by_cases hab : a = b
      · subst hab; rw [hself]; exact Or.inl (hua ▸ hu)
      · by_cases hz0 : Nat.land a b = 0
        · exact Or.inl ⟨huv_m, Or.inl hz0⟩
        · exact Or.inr ⟨a, ha, b, hb, hab, Nat.land a b, Finset.mem_erase.mpr ⟨hz0, by simp [opsList]⟩,
            ⟨huv_m, Or.inr (Or.inr ⟨Nat.land a b, Finset.mem_insert_self .., Or.inl rfl⟩)⟩⟩
    · rw [hua, hvb] at huv_m ⊢
      by_cases hab : a = b
      · subst hab; exact Or.inl ⟨huv_m, Or.inl (hcomp a (hua ▸ hu.1))⟩
      · by_cases hz0 : Nat.land a (Nat.xor b DM5) = 0
        · exact Or.inl ⟨huv_m, Or.inl hz0⟩
        · exact Or.inr ⟨a, ha, b, hb, hab, Nat.land a (Nat.xor b DM5), Finset.mem_erase.mpr ⟨hz0, by simp [opsList]⟩,
            ⟨huv_m, Or.inr (Or.inr ⟨_, Finset.mem_insert_self .., Or.inl rfl⟩)⟩⟩
  · have ham : Nat.land a DM5 = a := mask_of_xor_mask (hua ▸ hu.1)
    rcases hv.2 with hv0 | hvdm | ⟨b, hb, hvb | hvb⟩
    · rw [hv0]; exact Or.inl ⟨by simp [Nat.land], Or.inl (h0r u)⟩
    · rw [hvdm, hu.1]; exact Or.inl hu
    · rw [hua, hvb] at huv_m ⊢
      by_cases hab : a = b
      · subst hab; rw [show Nat.land (Nat.xor a DM5) a = Nat.land a (Nat.xor a DM5) from Nat.and_comm ..]
        exact Or.inl ⟨by rw [show Nat.land a (Nat.xor a DM5) = Nat.land (Nat.xor a DM5) a from Nat.and_comm ..]; exact huv_m, Or.inl (hcomp a ham)⟩
      · by_cases hz0 : Nat.land (Nat.xor a DM5) b = 0
        · exact Or.inl ⟨huv_m, Or.inl hz0⟩
        · exact Or.inr ⟨a, ha, b, hb, hab, Nat.land (Nat.xor a DM5) b, Finset.mem_erase.mpr ⟨hz0, by simp [opsList]⟩,
            ⟨huv_m, Or.inr (Or.inr ⟨_, Finset.mem_insert_self .., Or.inl rfl⟩)⟩⟩
    · have hbm : Nat.land b DM5 = b := mask_of_xor_mask (hvb ▸ hv.1)
      rw [hua, hvb] at huv_m ⊢
      have hdmorg : Nat.land (Nat.xor a DM5) (Nat.xor b DM5) = Nat.xor (Nat.lor a b) DM5 := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_lor, bit_xor]
        cases hd : DM5.testBit i
        · have h1 := congrArg (fun n => n.testBit i) ham; rw [bit_land, hd, Bool.and_false] at h1
          have h2 := congrArg (fun n => n.testBit i) hbm; rw [bit_land, hd, Bool.and_false] at h2
          simp [← h1, ← h2]
        · cases a.testBit i <;> cases b.testBit i <;> rfl
      rw [hdmorg] at huv_m ⊢
      by_cases hab : a = b
      · subst hab
        have : Nat.lor a a = a := by apply Nat.eq_of_testBit_eq; intro i; simp
        rw [this]; exact Or.inl (hua ▸ hu)
      · by_cases hz0 : Nat.lor a b = 0
        · rw [hz0]; exact Or.inl ⟨by decide, Or.inr (Or.inl (by decide))⟩
        · exact Or.inr ⟨a, ha, b, hb, hab, Nat.lor a b, Finset.mem_erase.mpr ⟨hz0, by simp [opsList]⟩,
            ⟨huv_m, Or.inr (Or.inr ⟨Nat.lor a b, Finset.mem_insert_self .., Or.inr rfl⟩)⟩⟩

lemma or_reach41 {av : Finset ℕ} {u v : ℕ} (hu : holds41 av u) (hv : holds41 av v) :
    holds41 av (Nat.lor u v) ∨
    ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop DM5 a b, holds41 (insert z av) (Nat.lor u v) := by
  have hde : Nat.lor u v = Nat.xor (Nat.land (Nat.xor u DM5) (Nat.xor v DM5)) DM5 := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [bit_land, bit_lor, bit_xor]
    cases hd : DM5.testBit i
    · have h1 := congrArg (fun n => n.testBit i) hu.1; rw [bit_land, hd, Bool.and_false] at h1
      have h2 := congrArg (fun n => n.testBit i) hv.1; rw [bit_land, hd, Bool.and_false] at h2
      simp [← h1, ← h2]
    · cases u.testBit i <;> cases v.testBit i <;> rfl
  rw [hde]
  rcases and_reach41 (holds41_not hu) (holds41_not hv) with h | ⟨a, ha, b, hb, hab, z, hz, hrep⟩
  · exact Or.inl (holds41_not h)
  · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, holds41_not hrep⟩

lemma available_read41 {av : Finset ℕ} {w : List ℕ} (hw : ∀ u ∈ w, holds41 av u) (i : ℕ) :
    holds41 av (w.getD i 0) := by
  simp only [List.getD]
  cases h : w[i]? with
  | none => exact ⟨by simp [Nat.land], Or.inl rfl⟩
  | some u => exact hw u (List.mem_of_getElem? h)

lemma gate_reach41 (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds41 av u) (g : Gate) (hg : legal g) :
    if isBinary g then
      holds41 av (action41 w g) ∨
      ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop DM5 a b, holds41 (insert z av) (action41 w g)
    else holds41 av (action41 w g) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have h0m : Nat.land 0 DM5 = 0 := by simp [Nat.land]
  have hdmm : Nat.land DM5 DM5 = DM5 := by decide
  have hr_or0 : ∀ x, Nat.lor x 0 = x := fun x => by apply Nat.eq_of_testBit_eq; intro i; simp
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [isBinary, Bool.false_eq_true, ite_false, ite_true, action41, List.map, List.foldr,
      List.head?, Option.map, Option.getD, hr_or0]
  all_goals first
    | exact ⟨hdmm, Or.inr (Or.inl rfl)⟩
    | exact ⟨h0m, Or.inl rfl⟩
    | (have hi := available_read41 hw i; rw [hi.1]; exact hi)
    | exact available_read41 hw i
    | exact holds41_not (available_read41 hw i)
    | exact holds41_not ⟨h0m, Or.inl rfl⟩
    | (have hj := available_read41 hw j; rw [hj.1]; exact and_reach41 (available_read41 hw i) hj)
    | exact or_reach41 (available_read41 hw i) (available_read41 hw j)

set_option maxRecDepth 100000 in
theorem compile41 (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds41 av u)
    (he : ∀ k : Fin 41, (gs.foldl step (w.map (bit41 k))).getD out false = bit41 k TGT5) :
    ∃ t, (t = TGT5 ∨ t = Nat.xor TGT5 DM5) ∧ build (bop DM5) t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hread := available_read41 hw out
    have hv : w.getD out 0 = TGT5 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 41
      · simpa only [List.foldl_nil, read_bit41, bit41] using he ⟨i, hi⟩
      · have hdm_f : DM5.testBit i = false := by
          rw [(by decide : DM5 = (1 <<< 41) - 1), testBit_allOnes_nat, decide_eq_false hi]
        have h1 := congrArg (fun n => n.testBit i) hread.1
        rw [bit_land, hdm_f, Bool.and_false] at h1
        have h2 : TGT5.testBit i = false := by
          have ht_m : Nat.land TGT5 DM5 = TGT5 := by decide
          have := congrArg (fun n => n.testBit i) ht_m; rw [bit_land, hdm_f, Bool.and_false] at this; exact this.symm
        rw [← h1, h2]
    rw [hv] at hread
    rcases hread.2 with h0 | hdm | ⟨t, ht, eq | eq⟩
    · exact False.elim ((by decide : TGT5 ≠ 0) h0)
    · exact False.elim ((by decide : TGT5 ≠ DM5) hdm)
    · exact ⟨t, Or.inl eq.symm, ht⟩
    · have ht_m : Nat.land t DM5 = t := mask_of_xor_mask (eq ▸ hread.1)
      have : t = Nat.xor TGT5 DM5 := by
        calc t = Nat.xor (Nat.xor t DM5) DM5 := (xor_dm_idem ht_m).symm
          _ = Nat.xor TGT5 DM5 := by rw [← eq]
      exact ⟨t, Or.inr this, ht⟩
  | cons g gs ih =>
    let z := action41 w g
    have stepOK := action41_spec w g (hg g (by simp))
    have nextEval : ∀ k : Fin 41, (gs.foldl step ((w ++ [z]).map (bit41 k))).getD out false = bit41 k TGT5 := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset ℕ) (hold : ∀ u ∈ w, holds41 A u) (new : holds41 A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach41 w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · simp only [neg, ite_true] at stepClass
      have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
      · obtain ⟨t, ht, run⟩ := cont av hw existing
        exact ⟨t, ht, Or.inl run⟩
      · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds41_insert (hw u hu)) rep
        exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

private abbrev Basis (gs : List Gate) : Prop := ∀ g ∈ gs, legal g

private lemma wires_append (g1 g2 : List Gate) (x : List Bool) :
    Circuit.wires ⟨g1 ++ g2, 0⟩ x = Circuit.wires ⟨g2, 0⟩ (Circuit.wires ⟨g1, 0⟩ x) := by
  simp [Circuit.wires, List.foldl_append]

private lemma wires_append_singleton (pref : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨pref ++ [g], 0⟩ x =
    Circuit.wires ⟨pref, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false)] := by
  rw [wires_append]; rfl

private lemma wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    simp only [Circuit.wires, List.foldl_cons] at ih ⊢
    rw [ih]; simp; omega

private lemma wires_cons_getD_lt (pref : List Gate) (g : Gate) (x : List Bool) (w : ℕ)
    (hw : w < x.length + pref.length) :
    (Circuit.wires ⟨pref ++ [g], 0⟩ x).getD w false = (Circuit.wires ⟨pref, 0⟩ x).getD w false := by
  rw [wires_append_singleton]
  have hlen : (Circuit.wires ⟨pref, 0⟩ x).length = x.length + pref.length := wires_length pref x
  have hlt : w < (Circuit.wires ⟨pref, 0⟩ x).length := by omega
  simp [List.getD, List.getElem?_append_left hlt]

private lemma wires_cons_getD_eq (pref : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.wires ⟨pref ++ [g], 0⟩ x).getD (x.length + pref.length) false =
    g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false) := by
  rw [wires_append_singleton]
  have hlen : (Circuit.wires ⟨pref, 0⟩ x).length = x.length + pref.length := wires_length pref x
  rw [← hlen]; simp [List.getD]

private def Simple (D : List Bool → Prop) (p : ℕ) (f : List Bool → Bool) : Prop :=
  (∀ x, D x → f x = f (x.set p false)) ∨
  (∀ x, D x → f x = x.getD p false) ∨
  (∀ x, D x → f x = !(x.getD p false))

private lemma simple_const (D : List Bool → Prop) (p : ℕ) (b : Bool) :
    Simple D p (fun _ => b) := Or.inl (fun _ _ => rfl)

private lemma simple_not {D : List Bool → Prop} {p : ℕ} {f : List Bool → Bool}
    (hf : Simple D p f) : Simple D p (fun x => !(f x)) := by
  rcases hf with h1 | h2 | h3
  · exact Or.inl (fun x hx => by dsimp only; rw [h1 x hx])
  · exact Or.inr (Or.inr (fun x hx => by dsimp only; rw [h2 x hx]))
  · exact Or.inr (Or.inl (fun x hx => by dsimp only; rw [h3 x hx, Bool.not_not]))

private lemma wire_simple_all {D : List Bool → Prop} {p : ℕ} {pref : List Gate}
    (hlenD : ∀ x, D x → x.length = 8)
    (hpref : ∀ w < 8 + pref.length, Simple D p (fun x => (Circuit.wires ⟨pref, 0⟩ x).getD w false))
    (w : ℕ) : Simple D p (fun x => (Circuit.wires ⟨pref, 0⟩ x).getD w false) := by
  by_cases hw : w < 8 + pref.length
  · exact hpref w hw
  · left; intro x hx; dsimp only
    have h1 : (Circuit.wires ⟨pref, 0⟩ x).length = 8 + pref.length := by rw [wires_length, hlenD x hx]
    have h2 : (Circuit.wires ⟨pref, 0⟩ (x.set p false)).length = 8 + pref.length := by
      rw [wires_length, List.length_set, hlenD x hx]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private lemma gate_non_simple {D : List Bool → Prop} {p : ℕ} {pref : List Gate} {g : Gate}
    (hlenD : ∀ x, D x → x.length = 8)
    (hD : ∀ x, D x → D (x.set p false))
    (hg : legal g)
    (hpref : ∀ w < 8 + pref.length, Simple D p (fun x => (Circuit.wires ⟨pref, 0⟩ x).getD w false))
    (hnot : ¬ Simple D p (fun x => g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false))) :
    isBinary g = true ∧ ∃ g' : Gate,
      (legal g') ∧ isBinary g' = false ∧
      ∀ x, D x → x.getD p false = false →
        g'.op.eval (g'.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false) =
        g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  cases op with
  | not =>
    exfalso; apply hnot
    cases ins with
    | nil => exact simple_const D p true
    | cons a _ => exact simple_not (wire_simple_all hlenD hpref a)
  | mod m => simp at hop
  | maj => simp at hop
  | and =>
    match ins, hlen with
    | [], _ => exact False.elim (hnot (simple_const D p true))
    | [a], _ => exfalso; apply hnot; simpa [GateOp.eval] using wire_simple_all hlenD hpref a
    | [a, b], _ =>
      refine ⟨rfl, ?_⟩
      have ha := wire_simple_all hlenD hpref a
      have hb := wire_simple_all hlenD hpref b
      dsimp only [Simple] at ha hb
      rcases ha with ha1 | ha2 | ha3
      · rcases hb with hb1 | hb2 | hb3
        · exfalso; apply hnot; left; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ha1 x hx, hb1 x hx]
        · refine ⟨⟨.or, []⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, List.any_nil, id_eq, Bool.and_true]
          rw [hb2 x hx, hxp, Bool.and_false]
        · refine ⟨⟨.or, [a]⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false]
          rw [hb3 x hx, hxp, Bool.not_false, Bool.and_true]
      · rcases hb with hb1 | hb2 | hb3
        · refine ⟨⟨.or, []⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, List.any_nil, id_eq, Bool.and_true]
          rw [ha2 x hx, hxp, Bool.false_and]
        · exfalso; apply hnot; right; left; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ha2 x hx, hb2 x hx, Bool.and_self]
        · exfalso; apply hnot; left; intro x hx; have hx' := hD x hx; dsimp only
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ha2 x hx, hb3 x hx, ha2 _ hx', hb3 _ hx']
          cases x.getD p false <;> cases (x.set p false).getD p false <;> rfl
      · rcases hb with hb1 | hb2 | hb3
        · refine ⟨⟨.or, [b]⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false]
          rw [ha3 x hx, hxp, Bool.not_false, Bool.true_and]
        · exfalso; apply hnot; left; intro x hx; have hx' := hD x hx; dsimp only
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ha3 x hx, hb2 x hx, ha3 _ hx', hb2 _ hx']
          cases x.getD p false <;> cases (x.set p false).getD p false <;> rfl
        · exfalso; apply hnot; right; right; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ha3 x hx, hb3 x hx, Bool.and_self]
  | or =>
    match ins, hlen with
    | [], _ => exact False.elim (hnot (simple_const D p false))
    | [a], _ => exfalso; apply hnot; simpa [GateOp.eval] using wire_simple_all hlenD hpref a
    | [a, b], _ =>
      refine ⟨rfl, ?_⟩
      have ha := wire_simple_all hlenD hpref a
      have hb := wire_simple_all hlenD hpref b
      dsimp only [Simple] at ha hb
      rcases ha with ha1 | ha2 | ha3
      · rcases hb with hb1 | hb2 | hb3
        · exfalso; apply hnot; left; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha1 x hx, hb1 x hx]
        · refine ⟨⟨.or, [a]⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [hb2 x hx, hxp, Bool.or_false]
        · refine ⟨⟨.and, []⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, List.all_nil, id_eq, Bool.or_false]
          rw [hb3 x hx, hxp, Bool.not_false, Bool.or_true]
      · rcases hb with hb1 | hb2 | hb3
        · refine ⟨⟨.or, [b]⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha2 x hx, hxp, Bool.false_or]
        · exfalso; apply hnot; right; left; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha2 x hx, hb2 x hx, Bool.or_self]
        · exfalso; apply hnot; left; intro x hx; have hx' := hD x hx; dsimp only
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha2 x hx, hb3 x hx, ha2 _ hx', hb3 _ hx']
          cases x.getD p false <;> cases (x.set p false).getD p false <;> rfl
      · rcases hb with hb1 | hb2 | hb3
        · refine ⟨⟨.and, []⟩, by simp [legal], rfl, fun x hx hxp => ?_⟩
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, List.all_nil, id_eq, Bool.or_false]
          rw [ha3 x hx, hxp, Bool.not_false, Bool.true_or]
        · exfalso; apply hnot; left; intro x hx; have hx' := hD x hx; dsimp only
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha3 x hx, hb2 x hx, ha3 _ hx', hb2 _ hx']
          cases x.getD p false <;> cases (x.set p false).getD p false <;> rfl
        · exfalso; apply hnot; right; right; intro x hx; dsimp only
          simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ha3 x hx, hb3 x hx, Bool.or_self]

private lemma elim_aux (D : List Bool → Prop) (p : ℕ)
    (hlenD : ∀ x, D x → x.length = 8)
    (hD : ∀ x, D x → D (x.set p false))
    (rem pref : List Gate) (o : ℕ) (hrem : Basis rem)
    (hpref : ∀ w < 8 + pref.length, Simple D p (fun x => (Circuit.wires ⟨pref, 0⟩ x).getD w false))
    (hnot : ¬ Simple D p (fun x => (Circuit.wires ⟨pref ++ rem, 0⟩ x).getD o false)) :
    ∃ rem' : List Gate, Basis rem' ∧ binaryCost rem' < binaryCost rem ∧
      ∀ x, D x → x.getD p false = false →
        Circuit.wires ⟨pref ++ rem', 0⟩ x = Circuit.wires ⟨pref ++ rem, 0⟩ x := by
  induction rem generalizing pref with
  | nil =>
    exfalso; apply hnot
    simpa using wire_simple_all hlenD hpref o
  | cons g rest ih =>
    have hg : legal g := hrem g (by simp)
    have hrest : Basis rest := fun x hx => hrem x (by simp [hx])
    by_cases hgs : Simple D p (fun x => g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false))
    · have hpref' : ∀ w < 8 + (pref ++ [g]).length,
          Simple D p (fun x => (Circuit.wires ⟨pref ++ [g], 0⟩ x).getD w false) := by
        intro w hw
        simp only [List.length_append, List.length_singleton] at hw
        by_cases hlt : w < 8 + pref.length
        · have heq : ∀ x, D x → (Circuit.wires ⟨pref ++ [g], 0⟩ x).getD w false =
              (Circuit.wires ⟨pref, 0⟩ x).getD w false := fun x hx => by
            apply wires_cons_getD_lt; rw [hlenD x hx]; exact hlt
          have hpw := hpref w hlt
          dsimp only [Simple] at hpw
          rcases hpw with h1 | h2 | h3
          · exact Or.inl (fun x hx => by dsimp only; rw [heq x hx, heq _ (hD x hx), h1 x hx])
          · exact Or.inr (Or.inl (fun x hx => by dsimp only; rw [heq x hx, h2 x hx]))
          · exact Or.inr (Or.inr (fun x hx => by dsimp only; rw [heq x hx, h3 x hx]))
        · have hweq : w = 8 + pref.length := by omega
          subst hweq
          have heq : ∀ x, D x → (Circuit.wires ⟨pref ++ [g], 0⟩ x).getD (8 + pref.length) false =
              g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pref, 0⟩ x).getD i false) := fun x hx => by
            have := wires_cons_getD_eq pref g x; rwa [hlenD x hx] at this
          dsimp only [Simple] at hgs
          rcases hgs with h1 | h2 | h3
          · exact Or.inl (fun x hx => by dsimp only; rw [heq x hx, heq _ (hD x hx), h1 x hx])
          · exact Or.inr (Or.inl (fun x hx => by dsimp only; rw [heq x hx, h2 x hx]))
          · exact Or.inr (Or.inr (fun x hx => by dsimp only; rw [heq x hx, h3 x hx]))
      have hnot' : ¬ Simple D p (fun x => (Circuit.wires ⟨(pref ++ [g]) ++ rest, 0⟩ x).getD o false) := by
        simpa [List.append_assoc] using hnot
      obtain ⟨rest', hbr', hcr', hwr'⟩ := ih (pref ++ [g]) hrest hpref' hnot'
      refine ⟨g :: rest', ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hg
        · exact hbr' x hx'
      · unfold binaryCost at hcr' ⊢; simp only [List.filter_cons]; cases isBinary g <;> simp <;> omega
      · intro x hx hxp; simpa [List.append_assoc] using hwr' x hx hxp
    · obtain ⟨hbin, g', hg', hbin', hgeval⟩ := gate_non_simple hlenD hD hg hpref hgs
      refine ⟨g' :: rest, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hg'
        · exact hrest x hx'
      · unfold binaryCost; simp only [List.filter_cons, hbin, hbin']; simp
      · intro x hx hxp
        have hstep : Circuit.wires ⟨pref ++ [g'], 0⟩ x = Circuit.wires ⟨pref ++ [g], 0⟩ x := by
          rw [wires_append_singleton, wires_append_singleton, hgeval x hx hxp]
        have h1 : pref ++ (g' :: rest) = (pref ++ [g']) ++ rest := by simp
        have h2 : pref ++ (g :: rest) = (pref ++ [g]) ++ rest := by simp
        calc Circuit.wires ⟨pref ++ (g' :: rest), 0⟩ x
            = Circuit.wires ⟨rest, 0⟩ (Circuit.wires ⟨pref ++ [g'], 0⟩ x) := by
                rw [h1]; exact wires_append (pref ++ [g']) rest x
          _ = Circuit.wires ⟨rest, 0⟩ (Circuit.wires ⟨pref ++ [g], 0⟩ x) := by rw [hstep]
          _ = Circuit.wires ⟨pref ++ (g :: rest), 0⟩ x := by
                rw [h2]; exact (wires_append (pref ++ [g]) rest x).symm

private lemma elim_step (D : List Bool → Prop) (p : ℕ)
    (hlenD : ∀ x, D x → x.length = 8)
    (hD : ∀ x, D x → D (x.set p false))
    (gs : List Gate) (o : ℕ) (hb : Basis gs)
    (hnot : ¬ Simple D p (fun x => Circuit.eval ⟨gs, o⟩ x)) :
    ∃ gs' : List Gate, Basis gs' ∧ binaryCost gs' < binaryCost gs ∧
      ∀ x, D x → x.getD p false = false →
        Circuit.eval ⟨gs', o⟩ x = Circuit.eval ⟨gs, o⟩ x := by
  have hpref : ∀ w < 8 + ([] : List Gate).length,
      Simple D p (fun x => (Circuit.wires ⟨[], 0⟩ x).getD w false) := by
    intro w _
    by_cases hwp : w = p
    · subst hwp; exact Or.inr (Or.inl (fun _ _ => rfl))
    · left; intro x _; simp [Circuit.wires, List.getD, List.getElem?_set_ne (Ne.symm hwp)]
  obtain ⟨gs', hb', hc', hw'⟩ := elim_aux D p hlenD hD gs [] o hb hpref hnot
  refine ⟨gs', hb', hc', fun x hx hxp => ?_⟩
  change (Circuit.wires ⟨[] ++ gs', 0⟩ x).getD o false = (Circuit.wires ⟨[] ++ gs, 0⟩ x).getD o false
  rw [hw' x hx hxp]

def F (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) ||
  (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 4 && x 5) ||
  (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 5 && x 6) ||
  (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def fL (l : List Bool) : Bool := F (fun i : Fin 8 => l.getD i.val false)

private lemma list_ofFn_getD (l : List Bool) (hl : l.length = 8) :
    List.ofFn (fun i : Fin 8 => l.getD i.val false) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

def rowsAll : List ℕ := [0, 0, 0x1111f0000f, 0, 0x222f1000f0, 0x44f2200f00, 0x8f4440f000, 0xf8888f0000]

theorem sample41 : ∀ k : Fin 41, F (fun i : Fin 8 => bit41 k (rowsAll.getD i.val 0)) = bit41 k TGT5 := by
  decide +kernel

private abbrev D0 (l : List Bool) : Prop := l.length = 8
private abbrev D1 (l : List Bool) : Prop := l.length = 8 ∧ l.getD 3 false = false
private abbrev D2 (l : List Bool) : Prop := l.length = 8 ∧ l.getD 3 false = false ∧ l.getD 0 false = false
private abbrev D3 (l : List Bool) : Prop := l.length = 8 ∧ l.getD 3 false = false ∧ l.getD 0 false = false ∧ l.getD 1 false = false

private lemma elim_chain (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = F x) :
    ∃ gsE : List Gate, (∀ g ∈ gsE, legal g) ∧ binaryCost gsE + 3 ≤ binaryCost gs ∧
      ∀ l, D3 l → Circuit.eval ⟨gsE, o⟩ l = fL l := by
  have he0 : ∀ l, D0 l → Circuit.eval ⟨gs, o⟩ l = fL l := by
    intro l hl
    have h1 := he (fun i : Fin 8 => l.getD i.val false)
    rwa [list_ofFn_getD l hl] at h1
  have hns0 : ¬ Simple D0 3 (fun l => Circuit.eval ⟨gs, o⟩ l) := by
    rintro (h1 | h2 | h3)
    · have ha := h1 [true, false, false, true, false, false, false, false] rfl
      dsimp only [List.set] at ha
      rw [he0 _ rfl, he0 _ rfl] at ha; exact Bool.noConfusion ha
    · have hb := h2 [false, false, false, true, false, false, false, false] rfl
      dsimp only at hb
      rw [he0 _ rfl] at hb; exact Bool.noConfusion hb
    · have hc := h3 [false, false, false, false, false, false, false, false] rfl
      dsimp only at hc
      rw [he0 _ rfl] at hc; exact Bool.noConfusion hc
  obtain ⟨gs1, hg1, hc1, he1'⟩ := elim_step D0 3 (fun _ h => h)
    (fun l hl => by show (l.set 3 false).length = 8; rw [List.length_set]; exact hl) gs o hg hns0
  have he1 : ∀ l, D1 l → Circuit.eval ⟨gs1, o⟩ l = fL l := fun l ⟨hl, h0⟩ => (he1' l hl h0).trans (he0 l hl)
  have hns1 : ¬ Simple D1 0 (fun l => Circuit.eval ⟨gs1, o⟩ l) := by
    rintro (h1 | h2 | h3)
    · have ha := h1 [true, false, false, false, true, false, false, false] ⟨rfl, rfl⟩
      dsimp only [List.set] at ha
      rw [he1 _ ⟨rfl, rfl⟩, he1 _ ⟨rfl, rfl⟩] at ha; exact Bool.noConfusion ha
    · have hb := h2 [true, false, false, false, false, false, false, false] ⟨rfl, rfl⟩
      dsimp only at hb
      rw [he1 _ ⟨rfl, rfl⟩] at hb; exact Bool.noConfusion hb
    · have hc := h3 [false, false, false, false, false, false, false, false] ⟨rfl, rfl⟩
      dsimp only at hc
      rw [he1 _ ⟨rfl, rfl⟩] at hc; exact Bool.noConfusion hc
  obtain ⟨gs2, hg2, hc2, he2'⟩ := elim_step D1 0 (fun _ h => h.1)
    (fun l ⟨hl, h0⟩ => ⟨by rw [List.length_set]; exact hl, by rw [List.getD, List.getElem?_set_ne (by decide)]; exact h0⟩) gs1 o hg1 hns1
  have he2 : ∀ l, D2 l → Circuit.eval ⟨gs2, o⟩ l = fL l := fun l ⟨hl, h0, h1⟩ => (he2' l ⟨hl, h0⟩ h1).trans (he1 l ⟨hl, h0⟩)
  have hns2 : ¬ Simple D2 1 (fun l => Circuit.eval ⟨gs2, o⟩ l) := by
    rintro (h1 | h2 | h3)
    · have ha := h1 [false, true, false, false, true, false, false, false] ⟨rfl, rfl, rfl⟩
      dsimp only [List.set] at ha
      rw [he2 _ ⟨rfl, rfl, rfl⟩, he2 _ ⟨rfl, rfl, rfl⟩] at ha; exact Bool.noConfusion ha
    · have hb := h2 [false, true, false, false, false, false, false, false] ⟨rfl, rfl, rfl⟩
      dsimp only at hb
      rw [he2 _ ⟨rfl, rfl, rfl⟩] at hb; exact Bool.noConfusion hb
    · have hc := h3 [false, false, false, false, false, false, false, false] ⟨rfl, rfl, rfl⟩
      dsimp only at hc
      rw [he2 _ ⟨rfl, rfl, rfl⟩] at hc; exact Bool.noConfusion hc
  obtain ⟨gs3, hg3, hc3, he3'⟩ := elim_step D2 1 (fun _ h => h.1)
    (fun l ⟨hl, h0, h1⟩ => ⟨by rw [List.length_set]; exact hl,
      by rw [List.getD, List.getElem?_set_ne (by decide)]; exact h0,
      by rw [List.getD, List.getElem?_set_ne (by decide)]; exact h1⟩) gs2 o hg2 hns2
  have he3 : ∀ l, D3 l → Circuit.eval ⟨gs3, o⟩ l = fL l := fun l ⟨hl, h0, h1, h2⟩ => (he3' l ⟨hl, h0, h1⟩ h2).trans (he2 l ⟨hl, h0, h1⟩)
  exact ⟨gs3, hg3, by omega, he3⟩

theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = F x) :
    12 < binaryCost gs := by
  obtain ⟨gsE, hgE, hcost, heE⟩ := elim_chain gs o hg he
  suffices hB : 9 < binaryCost gsE by omega
  by_contra! low
  have init : ∀ u ∈ rowsAll, holds41 vars5.toFinset u := by
    intro u hu
    simp only [rowsAll, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inr ⟨_, List.mem_toFinset.mpr (by simp [vars5]), Or.inl rfl⟩)⟩
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inr ⟨_, List.mem_toFinset.mpr (by simp [vars5]), Or.inl rfl⟩)⟩
    · exact ⟨by decide, Or.inr (Or.inr ⟨_, List.mem_toFinset.mpr (by simp [vars5]), Or.inl rfl⟩)⟩
    · exact ⟨by decide, Or.inr (Or.inr ⟨_, List.mem_toFinset.mpr (by simp [vars5]), Or.inl rfl⟩)⟩
    · exact ⟨by decide, Or.inr (Or.inr ⟨_, List.mem_toFinset.mpr (by simp [vars5]), Or.inl rfl⟩)⟩
  have evaluate : ∀ k : Fin 41, (gsE.foldl step (rowsAll.map (bit41 k))).getD o false = bit41 k TGT5 := by
    intro k
    have bit0 : bit41 k 0 = false := by simp [bit41]
    have hDE : D3 (rowsAll.map (bit41 k)) := by
      refine ⟨by simp [rowsAll], ?_, ?_, ?_⟩
      · simpa [rowsAll] using bit0
      · simpa [rowsAll] using bit0
      · simpa [rowsAll] using bit0
    have hsame : fL (rowsAll.map (bit41 k)) = F (fun i : Fin 8 => bit41 k (rowsAll.getD i.val 0)) := by
      unfold fL; congr 1; funext i; exact read_bit41 rowsAll i.val k
    change Circuit.eval ⟨gsE, o⟩ (rowsAll.map (bit41 k)) = bit41 k TGT5
    rw [heE _ hDE, hsame]
    exact sample41 k
  obtain ⟨t, ht, run⟩ := compile41 gsE o hgE rowsAll vars5.toFinset init evaluate
  have ht_eq : t = TGT5 := by
    rcases ht with rfl | hneg
    · rfl
    · exfalso
      have h40 := build_bit40_false (fun x hx => (by decide : ∀ u ∈ vars5, u.testBit 40 = false) x (List.mem_toFinset.mp hx)) run
      rw [hneg] at h40
      exact Bool.noConfusion ((by decide : (Nat.xor TGT5 DM5).testBit 40 = true).symm.trans h40)
  subst ht_eq
  exact k5_lb (build_mono low (Finset.Subset.refl _) run)

theorem bridge : ∀ x : Fin 8 → Bool,
    decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = F x := by
  decide +kernel

def wg : List Gate :=
  [⟨.or, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩,
   ⟨.or, [4, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [10, 14]⟩,
   ⟨.or, [15, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 17]⟩]

theorem wfits : ∀ g ∈ wg, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem weval_F : ∀ x : Fin 8 → Bool, Circuit.eval ⟨wg, 21⟩ (List.ofFn x) = F x := by
  decide +kernel

end PEqualNP.Outside.L_meta_122574

theorem PEqualNP.Outside.L_meta_122574 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hlegal hnot1 heval
  by_cases hasNot : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : PEqualNP.Outside.L_meta_122574.binaryCost gates < gates.length :=
      (List.length_filter_lt_length_iff_exists (p := PEqualNP.Outside.L_meta_122574.isBinary)).mpr
        ⟨g, mem, by simp [PEqualNP.Outside.L_meta_122574.isBinary, op]⟩
    have hb := PEqualNP.Outside.L_meta_122574.bound gates o hlegal
      (fun x => (heval x).trans (PEqualNP.Outside.L_meta_122574.bridge x))
    have hlen : PEqualNP.Outside.L_meta_122574.wg.length = 14 := rfl
    refine ⟨PEqualNP.Outside.L_meta_122574.wg, 21, PEqualNP.Outside.L_meta_122574.wfits, by omega, ?_⟩
    intro x
    exact (PEqualNP.Outside.L_meta_122574.weval_F x).trans (PEqualNP.Outside.L_meta_122574.bridge x).symm
  · refine ⟨gates, o, ?_, Nat.le_refl _, heval⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hlegal g hg
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim
