import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5114

-- The 0/1 point px lies outside the relation but is an affine combination modulo 3 of the members q0, q1, q2.
def q0 : Fin 7 → Bool := ![false, false, false, false, false, false, false]
def q1 : Fin 7 → Bool := ![false, true, false, false, false, false, false]
def q2 : Fin 7 → Bool := ![false, false, true, true, false, false, false]
def px : Fin 7 → Bool := ![false, true, true, true, false, false, false]
def cw : (Fin 7 → Bool) → ZMod 3 := fun p => if p = q0 then (2 : ZMod 3) else if p = q1 then (1 : ZMod 3) else if p = q2 then (1 : ZMod 3) else 0

end PEqualNP.Outside.L_lib_5114

open PEqualNP.Outside.L_lib_5114 in
theorem PEqualNP.Outside.L_lib_5114 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 14, 15, 17, 19, 21, 23, 25, 27, 30, 31, 33, 35, 36, 39, 41, 43, 46, 47, 49, 51, 52, 53, 55, 62, 65, 72, 74, 75, 76, 78, 80, 81, 84, 86, 88, 91, 92, 94, 96, 97, 100, 102, 104, 106, 108, 110, 112, 113, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hx := (h px).mpr ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    revert hx; decide +kernel
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : ({q0, q1, q2} : Finset (Fin 7 → Bool)) ⊆ Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 14, 15, 17, 19, 21, 23, 25, 27, 30, 31, 33, 35, 36, 39, 41, 43, 46, 47, 49, 51, 52, 53, 55, 62, 65, 72, 74, 75, 76, 78, 80, 81, 84, 86, 88, 91, 92, 94, 96, 97, 100, 102, 104, 106, 108, 110, 112, 113, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1)) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> decide +kernel
    have hzero : ∀ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 14, 15, 17, 19, 21, 23, 25, 27, 30, 31, 33, 35, 36, 39, 41, 43, 46, 47, 49, 51, 52, 53, 55, 62, 65, 72, 74, 75, 76, 78, 80, 81, 84, 86, 88, 91, 92, 94, 96, 97, 100, 102, 104, 106, 108, 110, 112, 113, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1)), p ∉ ({q0, q1, q2} : Finset (Fin 7 → Bool)) → cw p = 0 := by
      intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp only [cw, if_neg hp.1, if_neg hp.2.1, if_neg hp.2.2]
    refine ⟨cw, ?_, fun i => ?_⟩
    · rw [← Finset.sum_subset hsub (fun p hp hq => hzero p hp hq)]
      decide +kernel
    · rw [← Finset.sum_subset hsub (fun p hp hq => by rw [hzero p hp hq, zero_mul])]
      revert i; decide +kernel
