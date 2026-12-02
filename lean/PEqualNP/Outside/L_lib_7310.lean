import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7310 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3805748543 : Nat) + (29175130 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([45, 38, 29, 30, 53, 51, 33, 5, 12, 17, 20, 56, 2, 42] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 61, 63, 61, 63, 41, 37, 44, 61, 61, 61, 47, 47, 47, 0, 63, 62, 54, 54, 39, 39, 46, 54, 54, 62, 34, 46, 61, 63, 0, 28, 61, 63, 61, 21, 28, 21, 28, 61, 28, 63, 63, 62, 28, 0, 63, 63, 63, 28, 28, 28, 28, 62, 26, 62, 61, 54, 61, 63, 0, 49, 49, 37, 61, 49, 21, 61, 54, 63, 63, 54, 63, 63, 49, 0, 49, 49, 63, 49, 54, 59, 34, 59, 41, 39, 61, 63, 49, 49, 0, 37, 44, 49, 49, 57, 34, 41, 37, 39, 21, 28, 37, 49, 37, 0, 13, 21, 21, 61, 7, 47, 44, 46, 28, 28, 61, 63, 44, 13, 0, 28, 28, 60, 14, 46, 61, 54, 21, 28, 49, 49, 49, 21, 28, 0, 21, 57, 19, 59, 61, 54, 28, 28, 21, 54, 49, 21, 28, 21, 0, 60, 6, 62, 61, 62, 61, 62, 61, 59, 57, 61, 60, 57, 60, 0, 58, 58, 47, 34, 28, 26, 54, 34, 34, 7, 14, 19, 6, 58, 0, 34, 47, 46, 63, 62, 63, 59, 41, 47, 46, 59, 62, 58, 34, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
