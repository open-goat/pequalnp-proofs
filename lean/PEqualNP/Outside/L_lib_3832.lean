import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

theorem PEqualNP.Outside.L_lib_3832 : (¬ (
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 12, 13, 17, 18, 19, 20, 21, 42, 43, 44, 45, 46, 50, 51, 53, 60, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel)) := by
  intro h
  extract_lets rel bit InHull hull at h
  let x : Fin 6 → Bool := fun _ => false
  have outside : x ∉ rel := by
    rw [Finset.mem_filter]
    decide +kernel
  apply outside
  rw [← h]
  apply (@Finset.mem_filter _ (InHull 3 rel) (fun y => Classical.propDecidable _) Finset.univ x).2
  refine ⟨Finset.mem_univ _, ?_⟩
  let code := fun p : Fin 6 → Bool =>
    ∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0
  refine ⟨fun p => if code p = 1 ∨ code p = 2 then 1 else if code p = 3 then 2 else 0, ?_⟩
  dsimp only [code, rel, bit, x]
  decide +kernel
