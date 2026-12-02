import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7096 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 15 (fun j i => Nat.testBit (([12, 20, 53, 60, 7, 31, 45, 0, 26, 48, 11, 25, 33, 59, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 4, 4, 28, 4, 13, 13, 4, 8, 4, 8, 8, 4, 8, 4, 4, 0, 21, 28, 4, 21, 4, 4, 16, 16, 4, 16, 4, 16, 4, 4, 21, 0, 52, 5, 21, 37, 4, 16, 52, 5, 21, 37, 55, 32, 28, 28, 52, 0, 4, 28, 61, 4, 24, 52, 8, 24, 32, 56, 32, 4, 4, 5, 4, 0, 15, 5, 4, 6, 4, 15, 5, 5, 15, 6, 13, 21, 21, 28, 15, 0, 13, 4, 27, 16, 15, 27, 5, 27, 6, 13, 4, 37, 61, 5, 13, 0, 4, 8, 32, 13, 13, 37, 41, 32, 4, 4, 4, 4, 4, 4, 4, 0, 8, 16, 8, 8, 32, 8, 32, 8, 16, 16, 24, 6, 27, 8, 8, 0, 16, 27, 24, 8, 27, 18, 4, 16, 52, 52, 4, 16, 32, 16, 16, 0, 8, 16, 32, 56, 32, 8, 4, 5, 8, 15, 15, 13, 8, 27, 8, 0, 27, 41, 27, 43, 8, 16, 21, 24, 5, 27, 13, 8, 24, 16, 27, 0, 41, 27, 8, 4, 4, 37, 32, 5, 5, 37, 32, 8, 32, 41, 41, 0, 41, 32, 8, 16, 55, 56, 15, 27, 41, 8, 27, 56, 27, 27, 41, 0, 43, 4, 4, 32, 32, 6, 6, 32, 32, 18, 32, 43, 8, 32, 43, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
