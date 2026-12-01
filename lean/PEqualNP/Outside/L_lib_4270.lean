import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4270_aux

def pt (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val

def supp : Finset (Fin 7 → Bool) := {pt 8, pt 10, pt 16}

def coeff (p : Fin 7 → Bool) : ZMod 3 :=
  if p = pt 8 then 2 else (if p = pt 10 then 1 else (if p = pt 16 then 1 else (0)))

theorem coeff_zero_of_not_mem (p : Fin 7 → Bool) (hp : p ∉ supp) : coeff p = 0 := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [coeff, hp]

theorem sum_supp : (∑ p ∈ supp, coeff p) = (1 : ZMod 3) := by
  decide

theorem sum_supp_coord (i : Fin 7) :
    (∑ p ∈ supp, coeff p * (if p i then (1 : ZMod 3) else 0)) =
      (if pt 18 i then (1 : ZMod 3) else 0) := by
  fin_cases i <;> decide

end PEqualNP.Outside.L_lib_4270_aux

open PEqualNP.Outside.L_lib_4270_aux in
theorem PEqualNP.Outside.L_lib_4270 :
  ¬ (let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel) := by
  intro h
  dsimp only at h
  have hsub : supp ⊆ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    intro p hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> (simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
  have hsum1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)), coeff p) = 1 := by
    rw [← Finset.sum_subset hsub (fun p _ hp => coeff_zero_of_not_mem p hp)]
    exact sum_supp
  have hsum2 : ∀ i : Fin 7, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)), coeff p * (if p i then (1 : ZMod 3) else 0)) = (if pt 18 i then (1 : ZMod 3) else 0) := by
    intro i
    rw [← Finset.sum_subset hsub (fun p _ hp => by rw [coeff_zero_of_not_mem p hp, zero_mul])]
    exact sum_supp_coord i
  have hin : pt 18 ∈ @Finset.filter (Fin 7 → Bool) (fun x => ∃ c : (Fin 7 → Bool) → ZMod 3, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧ ∀ i, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i then (1 : ZMod 3) else 0)) = (if x i then (1 : ZMod 3) else 0)) (fun x => Classical.propDecidable _) Finset.univ :=
    (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) Finset.univ (pt 18)).mpr ⟨Finset.mem_univ _, ⟨coeff, hsum1, hsum2⟩⟩
  rw [h] at hin
  have hnot : pt 18 ∉ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 26, 27, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91, 100, 101, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  exact hnot hin
