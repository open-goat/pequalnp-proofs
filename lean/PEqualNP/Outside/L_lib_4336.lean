import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4336_aux

def R : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0
def InHull (k : Nat) (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
noncomputable def hull (k : Nat) (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def p0 : Fin 7 → Bool := ![false,false,false,false,false,false,false]
def p1 : Fin 7 → Bool := ![true,false,false,false,false,false,false]
def p2 : Fin 7 → Bool := ![false,true,false,false,false,false,false]
def p3 : Fin 7 → Bool := ![true,true,false,false,false,false,false]
def coeff (p : Fin 7 → Bool) : ZMod 3 := if p = p0 then 2 else if p = p1 ∨ p = p2 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : p3 ∉ R := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_sum : (∑ p ∈ R, coeff p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_coord : ∀ i : Fin 7, (∑ p ∈ R, coeff p * bit 3 (p i)) = bit 3 (p3 i) := by decide +kernel

theorem included : p3 ∈ hull 3 R := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨coeff, coeff_sum, coeff_coord⟩⟩

end PEqualNP.Outside.L_lib_4336_aux

open PEqualNP.Outside.L_lib_4336_aux in
theorem PEqualNP.Outside.L_lib_4336 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) := by
  change ¬ hull 3 R = R
  intro h
  exact excluded (h ▸ included)
