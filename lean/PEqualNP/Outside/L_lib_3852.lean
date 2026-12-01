import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3852

def point (code : Nat) : Fin 6 → Bool := fun i => code.testBit i.val

def relation : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 56, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (v : Bool) : ZMod 4 := if v then 1 else 0

def weights (p : Fin 6 → Bool) : ZMod 4 :=
  if p = point 0 then 1 else if p = point 2 then -1 else if p = point 7 then 1 else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem weight_sum : (∑ p ∈ relation, weights p) = 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem weight_coordinates : ∀ i, (∑ p ∈ relation, weights p * bit (p i)) = bit (point 5 i) := by
  decide +kernel

theorem point_outside : point 5 ∉ relation := by
  decide +kernel

end PEqualNP.Outside.L_lib_3852

open PEqualNP.Outside.L_lib_3852 in
theorem PEqualNP.Outside.L_lib_3852 : ¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 56, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  intro claimed
  let InHull : (Fin 6 → Bool) → Prop := fun x =>
    ∃ c : (Fin 6 → Bool) → ZMod 4,
      (∑ p ∈ relation, c p) = 1 ∧ ∀ i, (∑ p ∈ relation, c p * bit (p i)) = bit (x i)
  let hull : Finset (Fin 6 → Bool) :=
    @Finset.filter (Fin 6 → Bool) InHull (fun x => Classical.propDecidable (InHull x)) Finset.univ
  change hull = relation at claimed
  have combination : InHull (point 5) := ⟨weights, weight_sum, weight_coordinates⟩
  have inside : point 5 ∈ hull :=
    (@Finset.mem_filter (Fin 6 → Bool) InHull (fun x => Classical.propDecidable (InHull x))
      Finset.univ (point 5)).2 ⟨Finset.mem_univ _, combination⟩
  exact point_outside (claimed ▸ inside)
