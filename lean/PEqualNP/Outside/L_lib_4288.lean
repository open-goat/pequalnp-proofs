import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_4288 : (¬ (
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel)) := by
  classical
  dsimp only
  intro eq
  let z : Fin 7 → Bool := fun i => (1 : Nat).testBit i.val
  let code (p : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0
  let c (p : Fin 7 → Bool) : ZMod 3 :=
    if code p = 0 ∨ code p = 5 then 1 else if code p = 4 then 2 else 0
  have membership := Finset.ext_iff.mp eq z
  apply (show ¬ _ from ?_) (membership.mp ?_)
  · decide +kernel
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ z).mpr
    refine ⟨Finset.mem_univ _, c, ?_, ?_⟩ <;> decide +kernel
