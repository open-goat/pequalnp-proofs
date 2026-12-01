import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_4180 :
(¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 23, 26, 30, 40, 41, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 86, 87, 97, 101, 104, 105, 109, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel)) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have key : ∀ (P : (Fin 7 → Bool) → Prop) (inst : DecidablePred P) (a : Fin 7 → Bool), P a →
      a ∈ @Finset.filter (Fin 7 → Bool) P inst Finset.univ := by
    intro P inst a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  have hx := (h (![true, true, false, false, false, false, false] : Fin 7 → Bool)).1 (key _ _ _ (by
    refine ⟨fun p => (if p = (![false, false, false, false, false, false, false] : Fin 7 → Bool) then 2 else 0)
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
