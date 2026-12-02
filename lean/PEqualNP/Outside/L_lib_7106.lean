import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7106 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3720763490 : Nat) + (3019430373 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([17, 5, 51, 43, 34, 18, 27, 23, 6, 39, 52, 57, 24, 12, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 19, 3, 0, 16, 19, 19, 0, 3, 16, 25, 16, 0, 0, 21, 0, 3, 3, 0, 0, 3, 7, 4, 7, 4, 9, 0, 4, 0, 19, 3, 0, 35, 35, 19, 19, 19, 2, 35, 48, 49, 16, 0, 33, 3, 3, 35, 0, 35, 2, 59, 3, 2, 35, 33, 41, 8, 8, 41, 0, 0, 35, 35, 0, 2, 2, 2, 2, 35, 36, 33, 0, 0, 42, 16, 0, 19, 2, 2, 0, 19, 19, 2, 2, 16, 16, 16, 0, 0, 19, 3, 19, 59, 2, 19, 0, 19, 2, 3, 16, 25, 25, 8, 8, 19, 7, 19, 3, 2, 19, 19, 0, 7, 7, 20, 19, 16, 4, 0, 0, 4, 2, 2, 2, 2, 2, 7, 0, 7, 4, 0, 0, 4, 0, 3, 7, 35, 35, 35, 2, 3, 7, 7, 0, 36, 33, 0, 4, 33, 16, 4, 48, 33, 36, 16, 16, 20, 4, 36, 0, 48, 16, 4, 36, 25, 9, 49, 41, 33, 16, 25, 19, 0, 33, 48, 0, 25, 8, 41, 16, 0, 16, 8, 0, 16, 25, 16, 0, 0, 16, 25, 0, 8, 8, 0, 4, 0, 8, 0, 0, 8, 4, 4, 4, 4, 8, 8, 0, 8, 0, 0, 33, 41, 42, 0, 8, 0, 0, 33, 36, 41, 8, 8, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
