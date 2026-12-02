import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3511 : (
let rel : Finset (Fin 2 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 2, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 2 → Bool) → (Fin 2 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 2 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 2 → Bool) → Finset (Fin 2 → Bool) := fun k R =>
  @Finset.filter (Fin 2 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel
) := by
  classical
  dsimp only
  ext x
  constructor
  · intro _
    simp
  · intro hx
    apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ x).2
    refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp
    · intro i
      rw [Finset.sum_eq_single x]
      · simp
      · intro p _ h
        simp [h]
      · exact fun h => (h hx).elim
