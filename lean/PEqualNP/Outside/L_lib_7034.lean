import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7034 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([14, 11, 55, 61, 62, 38, 2, 22, 28, 17, 26, 8, 42, 4] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 10, 6, 12, 30, 6, 6, 6, 12, 3, 10, 10, 10, 6, 10, 0, 3, 9, 10, 3, 3, 3, 9, 3, 10, 9, 10, 3, 6, 3, 0, 53, 54, 54, 3, 54, 21, 19, 19, 3, 34, 6, 12, 9, 53, 0, 60, 44, 3, 21, 60, 21, 30, 9, 44, 12, 30, 10, 54, 60, 0, 46, 6, 30, 30, 19, 30, 10, 46, 6, 6, 3, 54, 44, 46, 0, 6, 6, 6, 3, 6, 6, 34, 6, 6, 3, 3, 3, 6, 6, 0, 6, 6, 3, 10, 10, 10, 6, 6, 3, 54, 21, 30, 6, 6, 0, 30, 19, 30, 6, 6, 6, 12, 9, 21, 60, 30, 6, 6, 30, 0, 21, 30, 12, 10, 12, 3, 3, 19, 21, 19, 3, 3, 19, 21, 0, 19, 9, 3, 21, 10, 10, 19, 30, 30, 6, 10, 30, 30, 19, 0, 10, 10, 6, 10, 9, 3, 9, 10, 6, 10, 6, 12, 9, 10, 0, 10, 12, 10, 10, 34, 44, 46, 34, 10, 6, 10, 3, 10, 10, 0, 6, 6, 3, 6, 12, 6, 6, 6, 6, 12, 21, 6, 12, 6, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
