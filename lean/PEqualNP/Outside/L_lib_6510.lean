import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6510 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([61, 6, 13, 24, 39, 48, 3, 18, 20, 44, 0, 17, 34, 54, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 29, 25, 37, 52, 7, 16, 28, 45, 9, 25, 32, 52, 25, 7, 0, 7, 2, 7, 2, 2, 2, 22, 12, 2, 2, 2, 22, 2, 29, 7, 0, 9, 7, 9, 7, 2, 12, 12, 9, 9, 2, 7, 9, 25, 2, 9, 0, 2, 16, 2, 16, 16, 12, 16, 16, 2, 16, 25, 37, 7, 7, 2, 0, 32, 7, 2, 7, 36, 2, 7, 38, 38, 7, 52, 2, 9, 16, 32, 0, 2, 16, 16, 32, 16, 16, 32, 52, 16, 7, 2, 7, 2, 7, 2, 0, 2, 2, 2, 2, 19, 2, 2, 19, 16, 2, 2, 16, 2, 16, 2, 0, 16, 2, 2, 16, 2, 22, 19, 28, 22, 12, 16, 7, 16, 2, 16, 0, 12, 16, 16, 2, 22, 16, 45, 12, 12, 12, 36, 32, 2, 2, 12, 0, 12, 9, 32, 36, 9, 9, 2, 9, 16, 2, 16, 2, 2, 16, 12, 0, 16, 2, 2, 2, 25, 2, 9, 16, 7, 16, 19, 16, 16, 9, 16, 0, 2, 16, 19, 32, 2, 2, 2, 38, 32, 2, 2, 2, 32, 2, 2, 0, 38, 2, 52, 22, 7, 16, 38, 52, 2, 22, 22, 36, 2, 16, 38, 0, 19, 25, 2, 9, 25, 7, 16, 19, 19, 16, 9, 2, 19, 2, 19, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
