import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_4032

private def point (n : Nat) (i : Fin 7) : Bool := n.testBit i

private theorem outside (R : Finset (Fin 7 → Bool))
    (h₁ : point 1 ∈ R) (h₂ : point 2 ∈ R) (h₃ : point 3 ∈ R)
    (h₀ : point 0 ∉ R) :
    ¬ (@Finset.filter _ (fun x => ∃ c : (Fin 7 → Bool) → ZMod 4,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0)) =
        (if x i then 1 else 0)) (fun _ => Classical.propDecidable _) Finset.univ = R) := by
  intro h
  apply h₀ ∘ (Finset.ext_iff.mp h (point 0)).mp
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Finset.univ (point 0)).mpr ?_
  refine ⟨Finset.mem_univ _, fun p => (if p = point 1 then 1 else 0) +
    (if p = point 2 then 1 else 0) - (if p = point 3 then 1 else 0), ?_, ?_⟩
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', h₁, h₂, h₃]
  · intro i
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', h₁, h₂, h₃, ite_true]
    revert i
    decide +kernel

end PEqualNP.Outside.L_lib_4032

theorem PEqualNP.Outside.L_lib_4032 : (¬ (
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 18, 25, 26, 27, 28, 29, 30, 33, 34, 35, 45, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 82, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 117, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  apply PEqualNP.Outside.L_lib_4032.outside
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  all_goals decide +kernel
