import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_4736 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  let x : Fin 6 → Bool := fun i => decide (i.val = 1 ∨ i.val = 2)
  have hx := (Finset.ext_iff.mp h x).mpr
  apply absurd (hx ?_) ?_
  · apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = (fun _ => false) then 2 else if p = (fun i => decide (i.val = 1)) ∨ p = (fun i => decide (i.val = 2)) then 1 else 0, ?_, ?_⟩
    · decide
    · dsimp only [x]
      decide
  · dsimp only [x]
    decide
