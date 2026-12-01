import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3894 : (¬ (let rel : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 36, 37, 38, 39, 56, 57, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  intro h
  dsimp only at h
  have key := Finset.ext_iff.mp h ![false, false, false, false, false, false]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at key
  refine absurd (key.mp ⟨fun p =>
      if p = ![false, false, false, true, false, false] then 1 else
      if p = ![false, false, true, false, true, false] then 1 else
      if p = ![false, false, true, true, true, false] then 3 else
      0,
    ?_, ?_⟩) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
