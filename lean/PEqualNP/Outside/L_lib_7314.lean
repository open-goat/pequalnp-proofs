import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7314 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([31, 47, 21, 13, 37, 48, 61, 59, 62, 22, 26, 14, 11, 0, 35] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 23, 15, 5, 20, 63, 27, 30, 23, 27, 15, 15, 5, 7, 15, 0, 5, 15, 39, 32, 45, 43, 63, 7, 15, 15, 15, 5, 39, 23, 5, 0, 5, 5, 20, 53, 23, 20, 20, 20, 5, 5, 5, 5, 15, 15, 5, 0, 5, 5, 45, 15, 15, 5, 8, 15, 15, 5, 5, 5, 39, 5, 5, 0, 32, 45, 39, 38, 5, 5, 5, 5, 5, 39, 20, 32, 20, 5, 32, 0, 49, 49, 50, 20, 24, 8, 8, 32, 32, 63, 45, 53, 45, 45, 49, 0, 63, 63, 20, 24, 15, 15, 5, 39, 27, 43, 23, 15, 39, 49, 63, 0, 63, 23, 27, 15, 27, 8, 43, 30, 63, 20, 15, 38, 50, 63, 63, 0, 30, 30, 30, 15, 8, 34, 23, 7, 20, 5, 5, 20, 20, 23, 30, 0, 30, 30, 7, 20, 7, 27, 15, 20, 8, 5, 24, 24, 27, 30, 30, 0, 30, 27, 8, 27, 15, 15, 5, 15, 5, 8, 15, 15, 30, 30, 30, 0, 15, 8, 7, 15, 15, 5, 15, 5, 8, 15, 27, 15, 7, 27, 15, 0, 8, 43, 5, 5, 5, 5, 5, 32, 5, 8, 8, 20, 8, 8, 8, 0, 32, 7, 39, 5, 5, 39, 32, 39, 43, 34, 7, 27, 7, 43, 32, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
