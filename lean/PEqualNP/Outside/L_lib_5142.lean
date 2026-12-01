import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5142 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 44, 48, 50, 52, 54, 56, 60, 67, 71, 73, 75, 77, 79, 83, 88, 90, 91, 92, 94, 97, 99, 101, 102, 103, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  let pt : Nat → (Fin 7 → Bool) := fun n i => n.testBit i
  let c : (Fin 7 → Bool) → ZMod 2 := fun q => if q = pt 0 ∨ q = pt 2 ∨ q = pt 19 then 1 else 0
  have hmem := congrArg (fun T => pt 17 ∈ T) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hin : ∃ c : (Fin 7 → Bool) → ZMod 2, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 44, 48, 50, 52, 54, 56, 60, 67, 71, 73, 75, 77, 79, 83, 88, 90, 91, 92, 94, 97, 99, 101, 102, 103, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧ ∀ i, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 44, 48, 50, 52, 54, 56, 60, 67, 71, 73, 75, 77, 79, 83, 88, 90, 91, 92, 94, 97, 99, 101, 102, 103, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i then 1 else 0)) = (if pt 17 i then 1 else 0) :=
    ⟨c, by decide +kernel, by decide +kernel⟩
  have := hmem.mpr hin
  revert this
  decide +kernel
