import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_677

open scoped BigOperators

abbrev SP (α : Type) := Finset α × Finset α

theorem erase_extensionality {α : Type} [DecidableEq α]
    {s t : Finset α} {a : α}
    (h : s.erase a = t.erase a)
    (ha : a ∈ s ↔ a ∈ t) : s = t := by
  ext b
  by_cases hb : b = a
  · subst b
    exact ha
  · constructor
    · intro hs
      have hs' : b ∈ s.erase a :=
        Finset.mem_erase.mpr ⟨hb, hs⟩
      rw [h] at hs'
      exact (Finset.mem_erase.mp hs').2
    · intro ht
      have ht' : b ∈ t.erase a :=
        Finset.mem_erase.mpr ⟨hb, ht⟩
      rw [← h] at ht'
      exact (Finset.mem_erase.mp ht').2

theorem subset_of_erase_subset {α : Type} [DecidableEq α]
    {x y : Finset α} {a : α}
    (h : x.erase a ⊆ y)
    (hn : (x \ y).card ≠ 1) : x ⊆ y := by
  intro b hb
  by_cases hba : b = a
  · subst b
    by_contra hay
    apply hn
    have he : x \ y = {a} := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hc
        by_contra hca
        exact hc.2 (h (Finset.mem_erase.mpr ⟨hca, hc.1⟩))
      · intro hc
        subst c
        exact ⟨hb, hay⟩
    rw [he]
    simp
  · exact h (Finset.mem_erase.mpr ⟨hba, hb⟩)

set_option maxHeartbeats 4000000 in
theorem distinct_completions {α : Type} [DecidableEq α]
    (S : Finset α) :
    ∀ R : Finset (SP α),
      (∀ p ∈ R, p.1 ⊆ p.2) →
      (∀ p ∈ R, p.2 ⊆ S) →
      (∀ p ∈ R, ∀ q ∈ R, (p.1 \ q.2).card ≠ 1) →
      ∃ f : SP α → Finset α,
        (∀ p ∈ R, p.1 ⊆ f p ∧ f p ⊆ p.2) ∧
        (∀ p ∈ R, ∀ q ∈ R, f p = f q → p = q) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro R hs hS hn
      have he (p : SP α) (hp : p ∈ R) :
          p = (∅, ∅) := by
        have hy : p.2 = ∅ :=
          le_antisymm (hS p hp) (Finset.empty_subset _)
        have hx : p.1 = ∅ := by
          apply le_antisymm
          · rw [← hy]
            exact hs p hp
          · exact Finset.empty_subset _
        exact Prod.ext hx hy
      refine ⟨fun _ => ∅, ?_, ?_⟩
      · intro p hp
        rw [he p hp]
        simp
      · intro p hp q hq _
        exact (he p hp).trans (he q hq).symm
  | @insert a S ha ih =>
      intro R hs hS hn

      let pr : SP α → SP α :=
        fun p => (p.1.erase a, p.2.erase a)

      let one : SP α → Prop :=
        fun p => a ∈ p.1 ∨
          (a ∈ p.2 ∧
            ∃ q ∈ R, a ∉ q.2 ∧ pr q = pr p)

      let R₁ := R.filter one
      let R₀ := R.filter (fun p => ¬ one p)

      have sub₁ : R₁ ⊆ R := by
        intro p hp
        exact (Finset.mem_filter.mp hp).1

      have sub₀ : R₀ ⊆ R := by
        intro p hp
        exact (Finset.mem_filter.mp hp).1

      have side₁ : ∀ p ∈ R₁, a ∈ p.2 := by
        intro p hp
        have h : one p := (Finset.mem_filter.mp hp).2
        change a ∈ p.1 ∨
          (a ∈ p.2 ∧
            ∃ q ∈ R, a ∉ q.2 ∧ pr q = pr p) at h
        rcases h with hx | hy
        · exact hs p (sub₁ hp) hx
        · exact hy.1

      have side₀ : ∀ p ∈ R₀, a ∉ p.1 := by
        intro p hp hx
        have h : ¬ one p := (Finset.mem_filter.mp hp).2
        exact h (Or.inl hx)

      have same₁ :
          ∀ p ∈ R₁, ∀ q ∈ R₁,
            pr p = pr q → a ∈ p.1 → a ∈ q.1 := by
        intro p hp q hq e hpa
        by_contra hqa
        have h : one q := (Finset.mem_filter.mp hq).2
        change a ∈ q.1 ∨
          (a ∈ q.2 ∧
            ∃ t ∈ R, a ∉ t.2 ∧ pr t = pr q) at h
        rcases h with h | ⟨_, t, ht, hta, he⟩
        · exact hqa h
        · have ee : pr p = pr t := e.trans he.symm
          have ex : p.1.erase a = t.1.erase a :=
            congrArg Prod.fst ee
          have hh : p.1.erase a ⊆ t.2 := by
            rw [ex]
            intro b hb
            exact hs t ht (Finset.mem_erase.mp hb).2
          exact hta
            (subset_of_erase_subset hh
              (hn p (sub₁ hp) t ht) hpa)

      have inj₁ :
          ∀ p ∈ R₁, ∀ q ∈ R₁,
            pr p = pr q → p = q := by
        intro p hp q hq e
        apply Prod.ext
        · apply erase_extensionality
          · exact congrArg Prod.fst e
          · exact ⟨same₁ p hp q hq e,
              same₁ q hq p hp e.symm⟩
        · apply erase_extensionality
          · exact congrArg Prod.snd e
          · exact ⟨fun _ => side₁ q hq,
              fun _ => side₁ p hp⟩

      have same₀ :
          ∀ p ∈ R₀, ∀ q ∈ R₀,
            pr p = pr q → a ∈ p.2 → a ∈ q.2 := by
        intro p hp q hq e hpa
        by_contra hqa
        have h : ¬ one p := (Finset.mem_filter.mp hp).2
        apply h
        exact Or.inr ⟨hpa, q, sub₀ hq, hqa, e.symm⟩

      have inj₀ :
          ∀ p ∈ R₀, ∀ q ∈ R₀,
            pr p = pr q → p = q := by
        intro p hp q hq e
        apply Prod.ext
        · apply erase_extensionality
          · exact congrArg Prod.fst e
          · exact ⟨fun h => False.elim (side₀ p hp h),
              fun h => False.elim (side₀ q hq h)⟩
        · apply erase_extensionality
          · exact congrArg Prod.snd e
          · exact ⟨same₀ p hp q hq e,
              same₀ q hq p hp e.symm⟩

      have project
          (T : Finset (SP α))
          (hT : T ⊆ R)
          (hside :
            (∀ p ∈ T, a ∈ p.2) ∨
            (∀ p ∈ T, a ∉ p.1)) :
          ∃ f : SP α → Finset α,
            (∀ p ∈ T.image pr,
              p.1 ⊆ f p ∧ f p ⊆ p.2) ∧
            (∀ p ∈ T.image pr, ∀ q ∈ T.image pr,
              f p = f q → p = q) := by
        apply ih (T.image pr)
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          intro b hb
          change b ∈ q.1.erase a at hb
          change b ∈ q.2.erase a
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hb).1,
              hs q (hT hq) (Finset.mem_erase.mp hb).2⟩
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          intro b hb
          change b ∈ q.2.erase a at hb
          have hh := Finset.mem_erase.mp hb
          rcases Finset.mem_insert.mp
              (hS q (hT hq) hh.2) with e | e
          · exact False.elim (hh.1 e)
          · exact e
        · intro p hp q hq
          obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
          have e :
              p'.1.erase a \ q'.2.erase a =
                p'.1 \ q'.2 := by
            ext b
            by_cases hb : b = a
            · subst b
              rcases hside with hh | hh
              · simp [hh q' hq']
              · simp [hh p' hp']
            · simp [Finset.mem_erase, hb]
          change (p'.1.erase a \ q'.2.erase a).card ≠ 1
          rw [e]
          exact hn p' (hT hp') q' (hT hq')

      obtain ⟨f₁, hf₁, hi₁⟩ :=
        project R₁ sub₁ (Or.inl side₁)
      obtain ⟨f₀, hf₀, hi₀⟩ :=
        project R₀ sub₀ (Or.inr side₀)

      have lift₁ (p : SP α) (hp : p ∈ R₁) :
          p.1.erase a ⊆ f₁ (pr p) ∧
          f₁ (pr p) ⊆ p.2.erase a :=
        hf₁ (pr p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

      have lift₀ (p : SP α) (hp : p ∈ R₀) :
          p.1.erase a ⊆ f₀ (pr p) ∧
          f₀ (pr p) ⊆ p.2.erase a :=
        hf₀ (pr p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

      have absent₁ (p : SP α) (hp : p ∈ R₁) :
          a ∉ f₁ (pr p) := by
        intro h
        exact (Finset.mem_erase.mp ((lift₁ p hp).2 h)).1 rfl

      have absent₀ (p : SP α) (hp : p ∈ R₀) :
          a ∉ f₀ (pr p) := by
        intro h
        exact (Finset.mem_erase.mp ((lift₀ p hp).2 h)).1 rfl

      let f : SP α → Finset α :=
        fun p => if one p then insert a (f₁ (pr p))
          else f₀ (pr p)

      have bit (p : SP α) (hp : p ∈ R) :
          a ∈ f p ↔ one p := by
        by_cases h : one p
        · simp [f, h]
        · have hp₀ : p ∈ R₀ :=
            Finset.mem_filter.mpr ⟨hp, h⟩
          simp [f, h, absent₀ p hp₀]

      refine ⟨f, ?_, ?_⟩
      · intro p hp
        by_cases h : one p
        · have hp₁ : p ∈ R₁ :=
            Finset.mem_filter.mpr ⟨hp, h⟩
          change p.1 ⊆ f p ∧ f p ⊆ p.2
          rw [show f p = insert a (f₁ (pr p)) by simp [f, h]]
          constructor
          · intro b hb
            by_cases hba : b = a
            · simp [hba]
            · exact Finset.mem_insert.mpr
                (Or.inr ((lift₁ p hp₁).1
                  (Finset.mem_erase.mpr ⟨hba, hb⟩)))
          · intro b hb
            rcases Finset.mem_insert.mp hb with e | e
            · subst b
              exact side₁ p hp₁
            · exact (Finset.mem_erase.mp
                ((lift₁ p hp₁).2 e)).2
        · have hp₀ : p ∈ R₀ :=
            Finset.mem_filter.mpr ⟨hp, h⟩
          change p.1 ⊆ f p ∧ f p ⊆ p.2
          rw [show f p = f₀ (pr p) by simp [f, h]]
          constructor
          · intro b hb
            have hba : b ≠ a := by
              intro e
              subst b
              exact side₀ p hp₀ hb
            exact (lift₀ p hp₀).1
              (Finset.mem_erase.mpr ⟨hba, hb⟩)
          · intro b hb
            exact (Finset.mem_erase.mp
              ((lift₀ p hp₀).2 hb)).2

      · intro p hp q hq e
        have he : one p ↔ one q := by
          rw [← bit p hp, ← bit q hq, e]
        by_cases h : one p
        · have hq' := he.mp h
          have hp₁ : p ∈ R₁ :=
            Finset.mem_filter.mpr ⟨hp, h⟩
          have hq₁ : q ∈ R₁ :=
            Finset.mem_filter.mpr ⟨hq, hq'⟩
          have ee := congrArg (fun s : Finset α => s.erase a) e
          have ef : f₁ (pr p) = f₁ (pr q) := by
            simpa [f, h, hq', absent₁ p hp₁,
              absent₁ q hq₁] using ee
          exact inj₁ p hp₁ q hq₁
            (hi₁ (pr p)
              (Finset.mem_image.mpr ⟨p, hp₁, rfl⟩)
              (pr q)
              (Finset.mem_image.mpr ⟨q, hq₁, rfl⟩) ef)
        · have hq' : ¬ one q := fun hh => h (he.mpr hh)
          have hp₀ : p ∈ R₀ :=
            Finset.mem_filter.mpr ⟨hp, h⟩
          have hq₀ : q ∈ R₀ :=
            Finset.mem_filter.mpr ⟨hq, hq'⟩
          have ef : f₀ (pr p) = f₀ (pr q) := by
            simpa [f, h, hq'] using e
          exact inj₀ p hp₀ q hq₀
            (hi₀ (pr p)
              (Finset.mem_image.mpr ⟨p, hp₀, rfl⟩)
              (pr q)
              (Finset.mem_image.mpr ⟨q, hq₀, rfl⟩) ef)

set_option maxHeartbeats 3000000 in
theorem marked_shadow_bound
    (n m b r : ℕ)
    (R : Finset (SP (Fin n)))
    (f : SP (Fin n) → Finset (Fin n))
    (hx : ∀ p ∈ R, p.1.card = m)
    (hy : ∀ p ∈ R, p.2.card = b)
    (hr : ∀ p ∈ R, (f p).card = r)
    (hf : ∀ p ∈ R, p.1 ⊆ f p ∧ f p ⊆ p.2)
    (hi : ∀ p ∈ R, ∀ q ∈ R, f p = f q → p = q)
    (hn : ∀ p ∈ R, ∀ q ∈ R, (p.1 \ q.2).card ≠ 1) :
    R.card * m ≤ (b - r + 1) * Nat.choose n (r - 1) := by
  classical

  let D : Finset (Σ _ : SP (Fin n), Fin n) :=
    R.sigma (fun p => p.1)

  let shadow : (Σ _ : SP (Fin n), Fin n) → Finset (Fin n) :=
    fun d => (f d.1).erase d.2

  let Z := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)

  have get (d : Σ _ : SP (Fin n), Fin n) (hd : d ∈ D) :
      d.1 ∈ R ∧ d.2 ∈ d.1.1 :=
    Finset.mem_sigma.mp hd

  have marked (d : Σ _ : SP (Fin n), Fin n) (hd : d ∈ D) :
      d.2 ∈ f d.1 :=
    (hf d.1 (get d hd).1).1 (get d hd).2

  have reconstruct
      (d : Σ _ : SP (Fin n), Fin n) (hd : d ∈ D) :
      insert d.2 (shadow d) = f d.1 := by
    exact Finset.insert_erase (marked d hd)

  have hD : D.card = R.card * m := by
    change (R.sigma (fun p => p.1)).card = R.card * m
    rw [Finset.card_sigma]
    calc
      (∑ p ∈ R, p.1.card) = ∑ _p ∈ R, m :=
        Finset.sum_congr rfl (fun p hp => hx p hp)
      _ = R.card * m := by simp

  have hZ : Z.card = Nat.choose n (r - 1) := by
    simp [Z, Finset.card_powersetCard]

  have maps : Set.MapsTo shadow ↑D ↑Z := by
    intro d hd
    change shadow d ∈ Z
    apply Finset.mem_powersetCard.mpr
    constructor
    · exact Finset.subset_univ _
    · change ((f d.1).erase d.2).card = r - 1
      rw [Finset.card_erase_of_mem (marked d hd),
        hr d.1 (get d hd).1]

  have fiber_bound (z : Finset (Fin n)) :
      (D.filter (fun d => shadow d = z)).card ≤ b - r + 1 := by
    let F := D.filter (fun d => shadow d = z)
    change F.card ≤ b - r + 1
    by_cases hF : F.Nonempty
    · obtain ⟨q, hq⟩ := hF
      have hqD : q ∈ D := (Finset.mem_filter.mp hq).1
      have hqz : shadow q = z := (Finset.mem_filter.mp hq).2
      let T := insert q.2 (q.1.2 \ f q.1)

      have hm :
          Set.MapsTo
            (fun d : (Σ _ : SP (Fin n), Fin n) => d.2)
            ↑F ↑T := by
        intro d hd
        have hdF : d ∈ F := hd
        have hdD : d ∈ D := (Finset.mem_filter.mp hdF).1
        have hdz : shadow d = z := (Finset.mem_filter.mp hdF).2
        change d.2 ∈ insert q.2 (q.1.2 \ f q.1)
        by_cases e : d.2 = q.2
        · exact Finset.mem_insert.mpr (Or.inl e)
        · apply Finset.mem_insert.mpr
          right
          apply Finset.mem_sdiff.mpr
          constructor
          · have hsub : d.1.1.erase d.2 ⊆ q.1.2 := by
              intro a ha
              have ha' := Finset.mem_erase.mp ha
              have hw : a ∈ shadow d :=
                Finset.mem_erase.mpr
                  ⟨ha'.1, (hf d.1 (get d hdD).1).1 ha'.2⟩
              rw [hdz, ← hqz] at hw
              exact (hf q.1 (get q hqD).1).2
                (Finset.mem_erase.mp hw).2
            have hs : d.1.1 ⊆ q.1.2 :=
              subset_of_erase_subset hsub
                (hn d.1 (get d hdD).1 q.1 (get q hqD).1)
            exact hs (get d hdD).2
          · intro hh
            have hh' : d.2 ∈ shadow q :=
              Finset.mem_erase.mpr ⟨e, hh⟩
            rw [hqz, ← hdz] at hh'
            exact (Finset.mem_erase.mp hh').1 rfl

      have hin :
          Set.InjOn
            (fun d : (Σ _ : SP (Fin n), Fin n) => d.2)
            ↑F := by
        intro d hd e he hde
        change d.2 = e.2 at hde
        have hdF : d ∈ F := hd
        have heF : e ∈ F := he
        have hdD : d ∈ D := (Finset.mem_filter.mp hdF).1
        have heD : e ∈ D := (Finset.mem_filter.mp heF).1
        have hdz : shadow d = z := (Finset.mem_filter.mp hdF).2
        have hez : shadow e = z := (Finset.mem_filter.mp heF).2
        have hv : f d.1 = f e.1 := by
          calc
            f d.1 = insert d.2 (shadow d) :=
              (reconstruct d hdD).symm
            _ = insert e.2 (shadow e) := by rw [hde, hdz, hez]
            _ = f e.1 := reconstruct e heD
        have hp : d.1 = e.1 :=
          hi d.1 (get d hdD).1 e.1 (get e heD).1 hv
        cases d
        cases e
        simp_all

      have hcard : F.card ≤ T.card :=
        Finset.card_le_card_of_injOn
          (fun d : (Σ _ : SP (Fin n), Fin n) => d.2) hm hin

      have hs :
          (q.1.2 \ f q.1).card = b - r := by
        rw [Finset.card_sdiff_of_subset
          (hf q.1 (get q hqD).1).2,
          hy q.1 (get q hqD).1,
          hr q.1 (get q hqD).1]

      have hnot : q.2 ∉ q.1.2 \ f q.1 := by
        intro hh
        exact (Finset.mem_sdiff.mp hh).2 (marked q hqD)

      have hT : T.card = b - r + 1 := by
        simp [T, hnot, hs]

      exact hcard.trans (le_of_eq hT)

    · have he : F = ∅ := by
        ext d
        simp only [Finset.notMem_empty, iff_false]
        intro hd
        exact hF ⟨d, hd⟩
      simp [he]

  have hsum :
      D.card = ∑ z ∈ Z, (D.filter (fun d => shadow d = z)).card :=
    Finset.card_eq_sum_card_fiberwise maps

  calc
    R.card * m = D.card := hD.symm
    _ = ∑ z ∈ Z, (D.filter (fun d => shadow d = z)).card := hsum
    _ ≤ ∑ _z ∈ Z, (b - r + 1) :=
      Finset.sum_le_sum (fun z _ => fiber_bound z)
    _ = (b - r + 1) * Nat.choose n (r - 1) := by
      simp [hZ, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
theorem central_choose_bound
    (m g : ℕ) (hm : 1 ≤ m) (hg : g ^ 2 ≤ m)
    (r : ℕ) :
    (2 * m + g).choose r ≤ 2 * (2 * m + g).choose m := by
  let n := 2 * m + g
  let C : ℕ → ℕ := fun k => n.choose (m + k)

  have hrec (k : ℕ) (hk : k ≤ g) :
      C (k + 1) * (m + k + 1) =
        C k * (m + g - k) := by
    have hh := Nat.choose_succ_right_eq n (m + k)
    have he : n - (m + k) = m + g - k := by
      dsimp [n]
      omega
    rw [he] at hh
    simpa [C, Nat.add_assoc] using hh

  have hind :
      ∀ k : ℕ, 2 * k ≤ g →
        m * C k ≤ m * C 0 + k * g * C k := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have hk' : 2 * k ≤ g := by omega
        have hkg : k ≤ g := by omega
        have hlt : m + k < n / 2 := by
          dsimp [n]
          omega
        have hmon : C k ≤ C (k + 1) := by
          simpa [C, Nat.add_assoc] using
            (Nat.choose_le_succ_of_lt_half_left hlt)
        have h₁ :
            C (k + 1) * m ≤ C (k + 1) * (m + k + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h₂ :
            C k * (m + g - k) ≤ C k * (m + g) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h₃ : g * C k ≤ g * C (k + 1) :=
          Nat.mul_le_mul_left _ hmon
        have hstep :
            m * C (k + 1) ≤ m * C k + g * C (k + 1) := by
          nlinarith only [hrec k hkg, h₁, h₂, h₃]
        have h₄ : k * g * C k ≤ k * g * C (k + 1) :=
          Nat.mul_le_mul_left _ hmon
        nlinarith only [ih hk', hstep, h₄]

  let t := g / 2

  have ht : 2 * t ≤ g := by
    dsimp [t]
    omega

  have htg : 2 * (t * g) ≤ m := by
    have hh := Nat.mul_le_mul_right g ht
    nlinarith only [hh, hg]

  have hmul :
      2 * (t * g) * C t ≤ m * C t :=
    Nat.mul_le_mul_right _ htg

  have hfinal : m * C t ≤ 2 * m * C 0 := by
    nlinarith only [hind t ht, hmul]

  have hfin : C t ≤ 2 * C 0 := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h
      (show 0 < m by omega)
    nlinarith only [hh, hfinal]

  have hmiddle : n / 2 = m + t := by
    dsimp [n, t]
    omega

  change n.choose r ≤ 2 * n.choose m
  calc
    n.choose r ≤ n.choose (n / 2) :=
      Nat.choose_le_middle r n
    _ = C t := by rw [hmiddle]
    _ ≤ 2 * C 0 := hfin
    _ = 2 * n.choose m := by simp [C]

theorem sum_double_triangle (l c : ℕ) :
    (∑ k ∈ Finset.range l, (k + 1) * (2 * c)) =
      l * (l + 1) * c := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end PEqualNP.Outside.L_clb_677

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_clb_677 : (
  ∀ (n μ g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ μ → g ^ 2 ≤ μ → n = 2 * μ + g →
    (∀ x ∈ A, x.card = μ) → (∀ y ∈ B, y.card = μ + g) →
    (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
    ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card * μ ≤
      (g + 2) ^ 2 * Nat.choose n μ
  ) := by
  classical
  intro n μ g A B hm hg hN hA hB hfree

  let R : Finset (L_clb_677.SP (Fin n)) :=
    (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)

  have hR (p : L_clb_677.SP (Fin n)) (hp : p ∈ R) :
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 := by
    have h := Finset.mem_filter.mp hp
    have h' := Finset.mem_product.mp h.1
    exact ⟨h'.1, h'.2, h.2⟩

  have hx : ∀ p ∈ R, p.1.card = μ :=
    fun p hp => hA p.1 (hR p hp).1

  have hy : ∀ p ∈ R, p.2.card = μ + g :=
    fun p hp => hB p.2 (hR p hp).2.1

  have hn : ∀ p ∈ R, ∀ q ∈ R, (p.1 \ q.2).card ≠ 1 :=
    fun p hp q hq => hfree p.1 (hR p hp).1 q.2 (hR q hq).2.1

  obtain ⟨f, hf, hi⟩ :=
    L_clb_677.distinct_completions
      (Finset.univ : Finset (Fin n)) R
      (fun p hp => (hR p hp).2.2)
      (fun _ _ => Finset.subset_univ _) hn

  have hrange (p : L_clb_677.SP (Fin n)) (hp : p ∈ R) :
      μ ≤ (f p).card ∧ (f p).card ≤ μ + g := by
    constructor
    · rw [← hx p hp]
      exact Finset.card_le_card (hf p hp).1
    · rw [← hy p hp]
      exact Finset.card_le_card (hf p hp).2

  let deficit : L_clb_677.SP (Fin n) → ℕ :=
    fun p => μ + g - (f p).card

  have hmaps : Set.MapsTo deficit ↑R ↑(Finset.range (g + 1)) := by
    intro p hp
    change deficit p ∈ Finset.range (g + 1)
    apply Finset.mem_range.mpr
    have hh := hrange p hp
    dsimp [deficit]
    omega

  have hpartition :
      R.card =
        ∑ k ∈ Finset.range (g + 1),
          (R.filter (fun p => deficit p = k)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps

  have hchoose (r : ℕ) :
      n.choose r ≤ 2 * n.choose μ := by
    rw [hN]
    exact L_clb_677.central_choose_bound μ g hm hg r

  have hlevel (k : ℕ) (hk : k ∈ Finset.range (g + 1)) :
      (R.filter (fun p => deficit p = k)).card * μ ≤
        (k + 1) * (2 * n.choose μ) := by
    have hk' : k ≤ g := by
      have hh := Finset.mem_range.mp hk
      omega

    let T := R.filter (fun p => deficit p = k)

    have hT : T ⊆ R := Finset.filter_subset _ _

    have hr : ∀ p ∈ T, (f p).card = μ + g - k := by
      intro p hp
      have he : deficit p = k := (Finset.mem_filter.mp hp).2
      have hh := hrange p (hT hp)
      dsimp [deficit] at he
      omega

    have hb :=
      L_clb_677.marked_shadow_bound n μ (μ + g)
        (μ + g - k) T f
        (fun p hp => hx p (hT hp))
        (fun p hp => hy p (hT hp))
        hr
        (fun p hp => hf p (hT hp))
        (fun p hp q hq => hi p (hT hp) q (hT hq))
        (fun p hp q hq => hn p (hT hp) q (hT hq))

    have he : μ + g - (μ + g - k) + 1 = k + 1 := by
      omega

    rw [he] at hb

    exact hb.trans (Nat.mul_le_mul_left _ (hchoose _))

  change R.card * μ ≤ (g + 2) ^ 2 * n.choose μ

  calc
    R.card * μ =
        (∑ k ∈ Finset.range (g + 1),
          (R.filter (fun p => deficit p = k)).card) * μ := by
      rw [← hpartition]
    _ = ∑ k ∈ Finset.range (g + 1),
          (R.filter (fun p => deficit p = k)).card * μ := by
      rw [Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (g + 1),
          (k + 1) * (2 * n.choose μ) :=
      Finset.sum_le_sum (fun k hk => hlevel k hk)
    _ = (g + 1) * (g + 1 + 1) * n.choose μ :=
      L_clb_677.sum_double_triangle (g + 1) (n.choose μ)
    _ ≤ (g + 2) ^ 2 * n.choose μ := by
      apply Nat.mul_le_mul_right
      nlinarith
