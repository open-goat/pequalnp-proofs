import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

theorem OG.S7d08baf690034cac4ccec0365ee1a21a :
    ∀ (R : Type) [CommRing R] (G : (Fin 5 → Bool) → R),
    (∀ x y : Fin 5 → Bool, (∑ i : Fin 5, if x i = y i then (0 : R) else
      (-1 : R) ^ (Finset.univ.filter fun j : Fin 5 => j < i ∧ x j ≠ y j).card *
        G (Function.update x i (!(x i))) * G (Function.update y i (!(y i)))) = 0) →
    G ![false, false, false, false, false] ^ 2 * G ![true, true, true, false, false] = 0 := by
  intro R _ G h
  let v (a b c : Bool) : Fin 5 → Bool := ![a, b, c, false, false]
  have u₀ (a b c d : Bool) : Function.update (v a b c) 0 d = v d b c := by
    funext i; fin_cases i <;> rfl
  have u₁ (a b c d : Bool) : Function.update (v a b c) 1 d = v a d c := by
    funext i; fin_cases i <;> rfl
  have u₂ (a b c d : Bool) : Function.update (v a b c) 2 d = v a b d := by
    funext i; fin_cases i <;> rfl
  -- Two one-bit differences give the vanishing products with the zero word.
  have hb := h (v false true false) (v false false false)
  have hc := h (v false false true) (v false false false)
  -- The three-bit difference gives the alternating sum with signs +, -, +.
  have habc := h (v true false false) (v false true true)
  simp only [Fin.sum_univ_five, u₀, u₁, u₂] at hb hc habc
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  simp +decide [v, hu, Finset.filter_insert] at hb hc habc
  -- Multiply by the zero-word value and cancel both cross terms.
  linear_combination G (v false false false) * habc + G (v true true false) * hc -
    G (v true false true) * hb
