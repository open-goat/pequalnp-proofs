import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3964 : (¬ (
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 12, 14, 20, 22, 28, 30, 33, 35, 52, 54, 60, 67, 73, 75, 92, 94, 97, 99, 105, 107, 113, 115, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel)) := by
  intro h
  extract_lets R bit InHull hull at h
  let point (n : Nat) (i : Fin 7) := n.testBit i
  have h0 : point 0 ∈ R := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide⟩
  have h1 : point 1 ∈ R := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide⟩
  have h4 : point 4 ∈ R := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by decide⟩
  have h5 : point 5 ∉ R := by
    intro hm
    have := (Finset.mem_filter.mp hm).2
    exact (by decide : ¬ _) this
  apply h5
  rw [← h]
  unfold hull
  exact (@Finset.mem_filter _ (InHull 3 R) (fun x => Classical.propDecidable _) Finset.univ (point 5)).mpr ⟨Finset.mem_univ _, by
    unfold InHull
    classical
    refine ⟨fun p => (if p = point 1 then 1 else 0) + (if p = point 4 then 1 else 0) -
      (if p = point 0 then 1 else 0), ?_, ?_⟩
    · change (∑ p ∈ R, _) = _
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h1, h4]
    · intro i
      simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', h0, h1, h4, if_true]
      fin_cases i <;> decide⟩
