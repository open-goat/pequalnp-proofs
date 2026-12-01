import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4443

abbrev Point := Fin 4 → Bool

def bitValue (b : Bool) : ZMod 4 := if b then 1 else 0

def relation : Finset Point :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
    ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1))

lemma weight_characterization : ∀ x : Point,
    x ∈ relation ↔ (∑ i : Fin 4, bitValue (x i)) = 2 := by
  decide +kernel

def combination (b : Bool → ZMod 4) (R : Finset Point) (x : Point) : Prop :=
  ∃ c : Point → ZMod 4, (∑ p ∈ R, c p) = 1 ∧
    ∀ i : Fin 4, (∑ p ∈ R, c p * b (p i)) = b (x i)

noncomputable def affine (b : Bool → ZMod 4) (R : Finset Point) : Finset Point :=
  @Finset.filter Point (combination b R)
    (fun x => Classical.propDecidable (combination b R x)) Finset.univ

lemma supported_combination (b : Bool → ZMod 4) (R : Finset Point)
    {x : Point} (hx : x ∈ R) : combination b R x := by
  classical
  let c : Point → ZMod 4 := fun p => if p = x then 1 else 0
  refine ⟨c, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hx]
    · simp [c]
    · intro p _ hp
      simp [c, hp]
  · intro i
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [c]
    · intro p _ hp
      simp [c, hp]

lemma equal_of_weight (b : Bool → ZMod 4) (R : Finset Point)
    (characterize : ∀ x : Point, x ∈ R ↔ (∑ i : Fin 4, b (x i)) = 2) :
    R = affine b R := by
  classical
  apply Finset.ext
  intro x
  rw [affine, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · exact supported_combination b R
  · rintro ⟨c, total, coordinates⟩
    apply (characterize x).mpr
    calc
      (∑ i : Fin 4, b (x i)) = ∑ i : Fin 4, ∑ p ∈ R, c p * b (p i) :=
        Finset.sum_congr rfl (fun i _ => (coordinates i).symm)
      _ = ∑ p ∈ R, ∑ i : Fin 4, c p * b (p i) := Finset.sum_comm
      _ = ∑ p ∈ R, c p * 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.mul_sum, (characterize p).mp hp]
      _ = 2 := by rw [← Finset.sum_mul, total, one_mul]

end PEqualNP.Outside.L_lib_4443

open PEqualNP.Outside.L_lib_4443 in
theorem PEqualNP.Outside.L_lib_4443 : (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel
) := equal_of_weight bitValue relation weight_characterization
