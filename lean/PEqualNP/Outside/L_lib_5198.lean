import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

theorem PEqualNP.Outside.L_lib_5198 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  classical
  intro hEq
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  change rel = hull 3 rel at hEq
  let p : Fin 7 → Bool := fun _ => false
  let q : Fin 7 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1)
  let r : Fin 7 → Bool := fun i => decide (i.val = 1)
  let x : Fin 7 → Bool := fun i => decide (i.val = 0)
  have hp : p ∈ rel := by decide
  have hq : q ∈ rel := by decide
  have hr : r ∈ rel := by decide
  have hx : x ∉ rel := by decide
  have hpq : p ≠ q := by decide
  have hpr : p ≠ r := by decide
  have hqr : q ≠ r := by decide
  let c : (Fin 7 → Bool) → ZMod 3 := fun y =>
    (if y = p then 1 else 0) + (if y = q then 1 else 0) + (if y = r then 2 else 0)
  have hsum : (∑ y ∈ rel, c y) = 1 := by
    simp [c, Finset.sum_add_distrib, hp, hq, hr]
    decide
  have hpoint : ∀ i : Fin 7, bit 3 (p i) + bit 3 (q i) + 2 * bit 3 (r i) = bit 3 (x i) := by decide
  have hcoords : ∀ i : Fin 7, (∑ y ∈ rel, c y * bit 3 (y i)) = bit 3 (x i) := by
    intro i
    calc
      (∑ y ∈ rel, c y * bit 3 (y i)) =
          (∑ y ∈ rel, (if y = p then (1 : ZMod 3) else 0) * bit 3 (y i)) +
            (∑ y ∈ rel, (if y = q then (1 : ZMod 3) else 0) * bit 3 (y i)) +
            (∑ y ∈ rel, (if y = r then (2 : ZMod 3) else 0) * bit 3 (y i)) := by
        simp only [c, add_mul, Finset.sum_add_distrib]
      _ = bit 3 (p i) + bit 3 (q i) + 2 * bit 3 (r i) := by
        simp [Finset.sum_ite_eq', hp, hq, hr]
      _ = bit 3 (x i) := hpoint i
  have hxHull : x ∈ hull 3 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, hsum, hcoords⟩
  have hxIn : x ∈ rel := (Finset.ext_iff.mp hEq x).mpr hxHull
  exact hx hxIn







