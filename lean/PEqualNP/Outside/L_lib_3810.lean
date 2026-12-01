import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_3810 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel)) := by
  classical
  dsimp only
  intro eq
  let z : Fin 6 → Bool := fun i => (8 : Nat).testBit i.val
  let code (p : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0
  let c (p : Fin 6 → Bool) : ZMod 4 :=
    if code p = 0 ∨ code p = 12 then 1 else if code p = 4 then 3 else 0
  have membership := Finset.ext_iff.mp eq z
  apply (show ¬ _ from ?_) (membership.mp ?_)
  · decide +kernel
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ z).mpr
    refine ⟨Finset.mem_univ _, c, ?_, ?_⟩ <;> decide +kernel
