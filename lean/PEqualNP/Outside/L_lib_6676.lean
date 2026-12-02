import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6676 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 37, 40, 48, 54, 0, 14, 34, 51, 21, 25, 28, 31, 11, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 1, 8, 16, 18, 8, 10, 10, 18, 16, 27, 30, 27, 10, 27, 1, 0, 32, 32, 36, 1, 5, 32, 33, 5, 1, 5, 5, 1, 53, 8, 32, 0, 32, 32, 8, 8, 32, 32, 1, 8, 8, 8, 8, 41, 16, 32, 32, 0, 50, 16, 6, 32, 49, 16, 16, 16, 16, 1, 49, 18, 36, 32, 50, 0, 6, 6, 38, 50, 52, 16, 30, 30, 6, 52, 8, 1, 8, 16, 6, 0, 6, 32, 1, 1, 1, 8, 1, 1, 1, 10, 5, 8, 6, 6, 6, 0, 6, 6, 5, 8, 30, 30, 10, 29, 10, 32, 32, 32, 38, 32, 6, 0, 50, 1, 1, 6, 6, 10, 32, 18, 33, 32, 49, 50, 1, 6, 50, 0, 19, 19, 16, 19, 19, 49, 16, 5, 1, 16, 52, 1, 5, 1, 19, 0, 29, 29, 29, 1, 29, 27, 1, 8, 16, 16, 1, 8, 1, 19, 29, 0, 29, 27, 9, 29, 30, 5, 8, 16, 30, 8, 30, 6, 16, 29, 29, 0, 29, 8, 29, 27, 5, 8, 16, 30, 1, 30, 6, 19, 29, 27, 29, 0, 27, 29, 10, 1, 8, 1, 6, 1, 10, 10, 19, 1, 9, 8, 27, 0, 9, 27, 53, 41, 49, 52, 1, 29, 32, 49, 29, 29, 29, 29, 9, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
