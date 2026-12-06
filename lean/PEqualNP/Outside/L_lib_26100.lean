import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26100 : (∀ (n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → ℤ) (x y : Fin (n + 1)),
  let term : (Fin (n + 1) → Fin (n + 1) → ℤ) → Equiv.Perm (Fin (n + 1)) → ℤ := fun N s =>
    ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin (n + 1), N i (s i)
  let cut : Finset (Fin (n + 1)) → Fin (n + 1) → Fin (n + 1) → ℤ := fun S i j =>
    if j = x then (if i ∈ S then M i x else 0) else (if j = y then (if i ∈ S then 0 else M i x) else M i j)
  let pair : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ := fun a b i j =>
    if j = x then (if i = a then M i x else 0) else (if j = y then (if i = b then M i x else 0) else M i j)
  let pos : Fin (n + 1) → Fin (n + 1) → Prop := fun a b => ∃ s : Equiv.Perm (Fin (n + 1)), 0 < term (pair a b) s
  let neg : Fin (n + 1) → Fin (n + 1) → Prop := fun a b => ∃ s : Equiv.Perm (Fin (n + 1)), term (pair a b) s < 0
  x ≠ y →
  ((∃ S : Finset (Fin (n + 1)), (∃ s : Equiv.Perm (Fin (n + 1)), 0 < term (cut S) s) ∧
      (∀ s : Equiv.Perm (Fin (n + 1)), 0 ≤ term (cut S) s)) ↔
   (∃ a b : Fin (n + 1), pos a b ∧ ¬ Relation.ReflTransGen neg a b))) := by
  intro n M x y term cut pair pos neg hxy
  have hcut : ∀ (S : Finset (Fin (n + 1))) (s : Equiv.Perm (Fin (n + 1))),
      term (cut S) s = if s.symm x ∈ S ∧ s.symm y ∉ S
        then term (pair (s.symm x) (s.symm y)) s else 0 := by
    intro S s
    split_ifs with h
    · obtain ⟨ha, hb⟩ := h
      simp only [term]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases h1 : s i = x
      · have hi : i = s.symm x := by rw [← h1]; simp
        subst hi
        simp [cut, pair, ha]
      · by_cases h2 : s i = y
        · have hi : i = s.symm y := by rw [← h2]; simp
          subst hi
          simp [cut, pair, hb, hxy.symm]
        · simp [cut, pair, h1, h2]
    · simp only [term]
      apply mul_eq_zero_of_right
      by_cases ha : s.symm x ∈ S
      · have hb : s.symm y ∈ S := by
          by_contra hb; exact h ⟨ha, hb⟩
        exact Finset.prod_eq_zero (i := s.symm y) (Finset.mem_univ _)
          (by simp [cut, hb, hxy.symm])
      · exact Finset.prod_eq_zero (i := s.symm x) (Finset.mem_univ _)
          (by simp [cut, ha])
  have hpair : ∀ (a b : Fin (n + 1)) (s : Equiv.Perm (Fin (n + 1))),
      term (pair a b) s ≠ 0 → s.symm x = a ∧ s.symm y = b := by
    intro a b s hne
    simp only [term] at hne
    have hp := right_ne_zero_of_mul hne
    constructor
    · by_contra ha
      exact hp (Finset.prod_eq_zero (i := s.symm x) (Finset.mem_univ _) (by simp [pair, ha]))
    · by_contra hb
      exact hp (Finset.prod_eq_zero (i := s.symm y) (Finset.mem_univ _)
        (by simp [pair, hb, hxy.symm]))
  constructor
  · rintro ⟨S, ⟨s, hs⟩, hall⟩
    rw [hcut] at hs
    split_ifs at hs with h
    · refine ⟨s.symm x, s.symm y, ⟨s, hs⟩, ?_⟩
      intro hr
      have key : ∀ c, Relation.ReflTransGen neg (s.symm x) c → c ∈ S := by
        intro c hc
        induction hc with
        | refl => exact h.1
        | @tail c d _ hcd ih =>
          by_contra hd
          obtain ⟨t, ht⟩ := hcd
          have ⟨e1, e2⟩ := hpair c d t (ne_of_lt ht)
          have := hall t
          rw [hcut] at this
          split_ifs at this with hc
          · rw [e1, e2] at this
            exact absurd ht (not_lt.mpr this)
          · exact hc (by rw [e1, e2]; exact ⟨ih, hd⟩)
      exact h.2 (key _ hr)
    · exact absurd hs (lt_irrefl 0)
  · rintro ⟨a, b, ⟨s, hs⟩, hnr⟩
    classical
    refine ⟨Finset.univ.filter (fun c => Relation.ReflTransGen neg a c), ⟨s, ?_⟩, ?_⟩
    · have ⟨e1, e2⟩ := hpair a b s (ne_of_gt hs)
      rw [hcut]
      split_ifs with hc
      · rw [e1, e2]; exact hs
      · exfalso; apply hc
        rw [e1, e2]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Relation.ReflTransGen.refl, hnr⟩
    · intro t
      rw [hcut]
      split_ifs with h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        by_contra hlt
        exact h.2 (h.1.tail ⟨t, not_le.mp hlt⟩)
      · exact le_refl 0
