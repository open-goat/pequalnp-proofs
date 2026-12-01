import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4260_aux

def pt (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val

def supp : Finset (Fin 7 → Bool) := {pt 0, pt 2, pt 3}

def coeff (p : Fin 7 → Bool) : ZMod 4 :=
  if p = pt 0 then 1 else (if p = pt 2 then 3 else (if p = pt 3 then 1 else (0)))

theorem coeff_zero_of_not_mem (p : Fin 7 → Bool) (hp : p ∉ supp) : coeff p = 0 := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [coeff, hp]

theorem sum_supp : (∑ p ∈ supp, coeff p) = (1 : ZMod 4) := by
  decide

theorem sum_supp_coord (i : Fin 7) :
    (∑ p ∈ supp, coeff p * (if p i then (1 : ZMod 4) else 0)) =
      (if pt 1 i then (1 : ZMod 4) else 0) := by
  fin_cases i <;> decide

end PEqualNP.Outside.L_lib_4260_aux

open PEqualNP.Outside.L_lib_4260_aux in
theorem PEqualNP.Outside.L_lib_4260 :
  ¬ (let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel) := by
  intro h
  dsimp only at h
  have hsub : supp ⊆ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    intro p hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> (simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
  have hsum1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)), coeff p) = 1 := by
    rw [← Finset.sum_subset hsub (fun p _ hp => coeff_zero_of_not_mem p hp)]
    exact sum_supp
  have hsum2 : ∀ i : Fin 7, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)), coeff p * (if p i then (1 : ZMod 4) else 0)) = (if pt 1 i then (1 : ZMod 4) else 0) := by
    intro i
    rw [← Finset.sum_subset hsub (fun p _ hp => by rw [coeff_zero_of_not_mem p hp, zero_mul])]
    exact sum_supp_coord i
  have hin : pt 1 ∈ @Finset.filter (Fin 7 → Bool) (fun x => ∃ c : (Fin 7 → Bool) → ZMod 4, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧ ∀ i, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i then (1 : ZMod 4) else 0)) = (if x i then (1 : ZMod 4) else 0)) (fun x => Classical.propDecidable _) Finset.univ :=
    (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) Finset.univ (pt 1)).mpr ⟨Finset.mem_univ _, ⟨coeff, hsum1, hsum2⟩⟩
  rw [h] at hin
  have hnot : pt 1 ∉ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 10, 11, 14, 15, 17, 19, 21, 23, 26, 27, 30, 31, 33, 37, 42, 46, 48, 49, 51, 52, 53, 55, 58, 62, 65, 69, 72, 74, 75, 76, 78, 79, 81, 85, 90, 94, 96, 97, 100, 101, 104, 106, 108, 110, 112, 113, 116, 117, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  exact hnot hin
