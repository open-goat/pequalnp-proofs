import Mathlib
import PEqualNP.Defs
theorem aux_k4_24957 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = false) →
    ∀ a b d e : Fin n, a ≠ b → d ≠ e →
      (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
        (adj (f x) (f y) = true ∨ (f x = a ∧ f y = b) ∨ (f x = b ∧ f y = a) ∨ (f x = d ∧ f y = e) ∨ (f x = e ∧ f y = d))) →
      adj a d = true ∧ adj a e = true ∧ adj b d = true ∧ adj b e = true := by
  intro n adj hs hirr htri a b d e hab hde hex
  obtain ⟨f, hf⟩ := hex
  have finj : ∀ x y : Fin 4, f x = f y → x = y := by
    intro x y h
    by_contra hxy
    have h2 := hf x y hxy
    rw [h, hirr] at h2
    rcases h2 with h3 | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact absurd h3 (by decide)
    · exact hab (h4.symm.trans h5)
    · exact hab (h5.symm.trans h4)
    · exact hde (h4.symm.trans h5)
    · exact hde (h5.symm.trans h4)
  have uAB : ∀ i j k l : Fin 4, ((f i = a ∧ f j = b) ∨ (f i = b ∧ f j = a)) →
      ((f k = a ∧ f l = b) ∨ (f k = b ∧ f l = a)) → (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    intro i j k l h1 h2
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact Or.inl ⟨finj _ _ (h1.trans h2.symm), finj _ _ (h1'.trans h2'.symm)⟩
    · exact Or.inr ⟨finj _ _ (h1.trans h2'.symm), finj _ _ (h1'.trans h2.symm)⟩
    · exact Or.inr ⟨finj _ _ (h1.trans h2'.symm), finj _ _ (h1'.trans h2.symm)⟩
    · exact Or.inl ⟨finj _ _ (h1.trans h2.symm), finj _ _ (h1'.trans h2'.symm)⟩
  have uDE : ∀ i j k l : Fin 4, ((f i = d ∧ f j = e) ∨ (f i = e ∧ f j = d)) →
      ((f k = d ∧ f l = e) ∨ (f k = e ∧ f l = d)) → (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    intro i j k l h1 h2
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact Or.inl ⟨finj _ _ (h1.trans h2.symm), finj _ _ (h1'.trans h2'.symm)⟩
    · exact Or.inr ⟨finj _ _ (h1.trans h2'.symm), finj _ _ (h1'.trans h2.symm)⟩
    · exact Or.inr ⟨finj _ _ (h1.trans h2'.symm), finj _ _ (h1'.trans h2.symm)⟩
    · exact Or.inl ⟨finj _ _ (h1.trans h2.symm), finj _ _ (h1'.trans h2'.symm)⟩
  obtain ⟨pA, hpA⟩ : ∃ p : ℕ, ∀ i j : Fin 4, i < j →
      ((f i = a ∧ f j = b) ∨ (f i = b ∧ f j = a)) → 4 * i.val + j.val = p := by
    by_cases hx : ∃ i j : Fin 4, i < j ∧ ((f i = a ∧ f j = b) ∨ (f i = b ∧ f j = a))
    · obtain ⟨i, j, hij, h⟩ := hx
      refine ⟨4 * i.val + j.val, fun k l hkl h' => ?_⟩
      rcases uAB k l i j h' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hij (lt_asymm hkl)
    · exact ⟨0, fun i j hij h => absurd ⟨i, j, hij, h⟩ hx⟩
  obtain ⟨pD, hpD⟩ : ∃ p : ℕ, ∀ i j : Fin 4, i < j →
      ((f i = d ∧ f j = e) ∨ (f i = e ∧ f j = d)) → 4 * i.val + j.val = p := by
    by_cases hx : ∃ i j : Fin 4, i < j ∧ ((f i = d ∧ f j = e) ∨ (f i = e ∧ f j = d))
    · obtain ⟨i, j, hij, h⟩ := hx
      refine ⟨4 * i.val + j.val, fun k l hkl h' => ?_⟩
      rcases uDE k l i j h' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hij (lt_asymm hkl)
    · exact ⟨0, fun i j hij h => absurd ⟨i, j, hij, h⟩ hx⟩
  have r : ∀ i j : Fin 4, i ≠ j → adj (f i) (f j) = false →
      ((f i = a ∧ f j = b) ∨ (f i = b ∧ f j = a)) ∨ ((f i = d ∧ f j = e) ∨ (f i = e ∧ f j = d)) := by
    intro i j hij h
    rcases hf i j hij with h' | h' | h' | h' | h'
    · rw [h] at h'; exact absurd h' (by decide)
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  have r01 := r 0 1 (by decide)
  have r02 := r 0 2 (by decide)
  have r03 := r 0 3 (by decide)
  have r12 := r 1 2 (by decide)
  have r13 := r 1 3 (by decide)
  have r23 := r 2 3 (by decide)
  have c01 : adj (f 0) (f 1) = false → (1 = pA ∨ 1 = pD) := fun h =>
    (r01 h).elim (fun hh => Or.inl (hpA 0 1 (by decide) hh)) (fun hh => Or.inr (hpD 0 1 (by decide) hh))
  have c02 : adj (f 0) (f 2) = false → (2 = pA ∨ 2 = pD) := fun h =>
    (r02 h).elim (fun hh => Or.inl (hpA 0 2 (by decide) hh)) (fun hh => Or.inr (hpD 0 2 (by decide) hh))
  have c03 : adj (f 0) (f 3) = false → (3 = pA ∨ 3 = pD) := fun h =>
    (r03 h).elim (fun hh => Or.inl (hpA 0 3 (by decide) hh)) (fun hh => Or.inr (hpD 0 3 (by decide) hh))
  have c12 : adj (f 1) (f 2) = false → (6 = pA ∨ 6 = pD) := fun h =>
    (r12 h).elim (fun hh => Or.inl (hpA 1 2 (by decide) hh)) (fun hh => Or.inr (hpD 1 2 (by decide) hh))
  have c13 : adj (f 1) (f 3) = false → (7 = pA ∨ 7 = pD) := fun h =>
    (r13 h).elim (fun hh => Or.inl (hpA 1 3 (by decide) hh)) (fun hh => Or.inr (hpD 1 3 (by decide) hh))
  have c23 : adj (f 2) (f 3) = false → (11 = pA ∨ 11 = pD) := fun h =>
    (r23 h).elim (fun hh => Or.inl (hpA 2 3 (by decide) hh)) (fun hh => Or.inr (hpD 2 3 (by decide) hh))
  have t012 := htri (f 0) (f 1) (f 2)
  have t013 := htri (f 0) (f 1) (f 3)
  have t023 := htri (f 0) (f 2) (f 3)
  have t123 := htri (f 1) (f 2) (f 3)
  clear hpA hpD r hf
  cases h01 : adj (f 0) (f 1) <;> cases h02 : adj (f 0) (f 2) <;> cases h03 : adj (f 0) (f 3) <;>
  cases h12 : adj (f 1) (f 2) <;> cases h13 : adj (f 1) (f 3) <;> cases h23 : adj (f 2) (f 3) <;>
  simp only [h01, h02, h03, h12, h13, h23, Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true,
    true_implies, false_implies] at t012 t013 t023 t123 c01 c02 c03 c12 c13 c23 <;>
  first
  | (exfalso; omega)
  | (rcases r01 h01 with hP | hP <;> rcases r23 h23 with hQ | hQ <;>
     first
     | exact absurd (uAB _ _ _ _ hP hQ) (by decide)
     | exact absurd (uDE _ _ _ _ hP hQ) (by decide)
     | (rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hQ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (subst h1 h2 h3 h4
         exact ⟨by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption),
           by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption)⟩)))
  | (rcases r02 h02 with hP | hP <;> rcases r13 h13 with hQ | hQ <;>
     first
     | exact absurd (uAB _ _ _ _ hP hQ) (by decide)
     | exact absurd (uDE _ _ _ _ hP hQ) (by decide)
     | (rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hQ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (subst h1 h2 h3 h4
         exact ⟨by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption),
           by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption)⟩)))
  | (rcases r03 h03 with hP | hP <;> rcases r12 h12 with hQ | hQ <;>
     first
     | exact absurd (uAB _ _ _ _ hP hQ) (by decide)
     | exact absurd (uDE _ _ _ _ hP hQ) (by decide)
     | (rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hQ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (subst h1 h2 h3 h4
         exact ⟨by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption),
           by first | assumption | (rw [hs]; assumption), by first | assumption | (rw [hs]; assumption)⟩)))


theorem PEqualNP.Outside.L_lib_24957 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = false) →
    ∀ a b d e f : Fin n, a ≠ b → d ≠ e → e ≠ f →
      (∃ g : Fin 4 → Fin n, ∀ x y, x ≠ y →
        (adj (g x) (g y) = true ∨ (g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a) ∨ (g x = d ∧ g y = e) ∨ (g x = e ∧ g y = d))) →
      (∃ g : Fin 4 → Fin n, ∀ x y, x ≠ y →
        (adj (g x) (g y) = true ∨ (g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a) ∨ (g x = e ∧ g y = f) ∨ (g x = f ∧ g y = e))) →
      adj d f = false ∧ ¬ (d = a ∧ f = b) ∧ ¬ (d = b ∧ f = a) := by
  intro n adj hs hirr htri a b d e f hab hde hef h1 h2
  obtain ⟨had, hae, hbd, hbe⟩ := aux_k4_24957 n adj hs hirr htri a b d e hab hde h1
  obtain ⟨-, haf, -, hbf⟩ := aux_k4_24957 n adj hs hirr htri a b e f hab hef h2
  refine ⟨?_, ?_, ?_⟩
  · exact htri d a f (by rw [hs]; exact had) haf
  · rintro ⟨rfl, -⟩
    rw [hirr] at had
    exact absurd had (by decide)
  · rintro ⟨rfl, -⟩
    rw [hirr] at hbd
    exact absurd hbd (by decide)
