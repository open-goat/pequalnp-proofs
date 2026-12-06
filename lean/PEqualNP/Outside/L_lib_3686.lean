import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3686 : (¬ (let rel : Finset (Fin 5 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 30} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)) := by
  intro h
  dsimp only at h
  have key := Finset.ext_iff.mp h (fun _ => false)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at key
  refine absurd (key.mp ⟨fun p => if p = ![true, false, false, false, false] ∨
      p = ![false, true, false, true, false] ∨ p = ![true, true, false, true, false] then 1 else 0,
    ?_, ?_⟩) ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
