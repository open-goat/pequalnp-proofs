import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

theorem PEqualNP.Outside.L_lib_3586 : (¬ (
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  intro h
  have hm := Finset.ext_iff.mp h (fun _ => false)
  refine (not_congr hm).mpr ?_ ?_
  · decide +kernel
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩

    refine ⟨fun p => if (∑ i : Fin 4, if p i then 1 else 0 : Nat) = 3 then 1 else 0, ?_⟩
    decide +kernel
