import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_4020 :
(¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 13, 16, 18, 20, 22, 24, 28, 33, 41, 48, 50, 56, 71, 77, 79, 86, 94, 99, 103, 105, 107, 109, 111, 114, 115, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have key : ∀ (P : (Fin 7 → Bool) → Prop) (inst : DecidablePred P) (a : Fin 7 → Bool), P a →
      a ∈ @Finset.filter (Fin 7 → Bool) P inst Finset.univ := by
    intro P inst a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  have hx := (h (![true, true, false, false, false, false, false] : Fin 7 → Bool)).1 (key _ _ _ (by
    refine ⟨fun p => (if p = (![false, false, false, false, false, false, false] : Fin 7 → Bool) then 3 else 0)
        + (if p = (![true, false, false, false, false, false, false] : Fin 7 → Bool) then 1 else 0)
        + (if p = (![false, true, false, false, false, false, false] : Fin 7 → Bool) then 1 else 0), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      decide
    · intro i
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and]
      revert i
      decide))
  rw [Finset.mem_filter] at hx
  exact absurd hx.2 (by decide)
