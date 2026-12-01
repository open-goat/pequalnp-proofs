import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3878

def point (code : Nat) : Fin 6 → Bool := fun i => code.testBit i.val

def relation : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 12, 15, 17, 19, 20, 21, 22, 23, 28, 30, 33, 35, 40, 41, 42, 43, 44, 46, 48, 51, 52, 54, 56, 58, 60, 62} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (v : Bool) : ZMod 2 := if v then 1 else 0

def weights (p : Fin 6 → Bool) : ZMod 2 :=
  if p = point 1 then 1 else if p = point 12 then -1 else if p = point 3 then 1 else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem weight_sum : (∑ p ∈ relation, weights p) = 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem weight_coordinates : ∀ i, (∑ p ∈ relation, weights p * bit (p i)) = bit (point 14 i) := by
  decide +kernel

theorem point_outside : point 14 ∉ relation := by
  decide +kernel

end PEqualNP.Outside.L_lib_3878

open PEqualNP.Outside.L_lib_3878 in
theorem PEqualNP.Outside.L_lib_3878 : ¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 12, 15, 17, 19, 20, 21, 22, 23, 28, 30, 33, 35, 40, 41, 42, 43, 44, 46, 48, 51, 52, 54, 56, 58, 60, 62} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel) := by
  intro claimed
  let InHull : (Fin 6 → Bool) → Prop := fun x =>
    ∃ c : (Fin 6 → Bool) → ZMod 2,
      (∑ p ∈ relation, c p) = 1 ∧ ∀ i, (∑ p ∈ relation, c p * bit (p i)) = bit (x i)
  let hull : Finset (Fin 6 → Bool) :=
    @Finset.filter (Fin 6 → Bool) InHull (fun x => Classical.propDecidable (InHull x)) Finset.univ
  change hull = relation at claimed
  have combination : InHull (point 14) := ⟨weights, weight_sum, weight_coordinates⟩
  have inside : point 14 ∈ hull :=
    (@Finset.mem_filter (Fin 6 → Bool) InHull (fun x => Classical.propDecidable (InHull x))
      Finset.univ (point 14)).2 ⟨Finset.mem_univ _, combination⟩
  exact point_outside (claimed ▸ inside)
