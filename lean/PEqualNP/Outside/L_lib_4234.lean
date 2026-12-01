import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_4234 :
(¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 14, 15, 17, 19, 21, 23, 25, 27, 30, 31, 33, 35, 36, 39, 41, 43, 46, 47, 49, 51, 52, 53, 55, 62, 65, 72, 74, 75, 76, 78, 80, 81, 84, 86, 88, 91, 92, 94, 96, 97, 100, 102, 104, 106, 108, 110, 112, 113, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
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
  have hx := (h (![false, true, true, true, false, false, false] : Fin 7 → Bool)).1 (key _ _ _ (by
    refine ⟨fun p => (if p = (![false, false, false, false, false, false, false] : Fin 7 → Bool) then 2 else 0)
        + (if p = (![false, true, false, false, false, false, false] : Fin 7 → Bool) then 1 else 0)
        + (if p = (![false, false, true, true, false, false, false] : Fin 7 → Bool) then 1 else 0), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      decide
    · intro i
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and]
      revert i
      decide))
  rw [Finset.mem_filter] at hx
  exact absurd hx.2 (by decide)
