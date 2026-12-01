import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3513 :
    let rel : Finset (Fin 2 → Bool) :=
      Finset.univ.filter (fun p =>
        ((∑ i : Fin 2, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔
          (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 2 → Bool) → (Fin 2 → Bool) → Prop :=
      fun k R x =>
        ∃ c : (Fin 2 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 2 → Bool) → Finset (Fin 2 → Bool) :=
      fun k R =>
        @Finset.filter (Fin 2 → Bool) (fun x => InHull k R x)
          (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
    hull 3 rel = rel := by
  intro rel bit InHull hull
  classical
  have hrel : rel = Finset.univ := by
    ext p
    simp [rel]
  rw [hrel]
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp
    · intro i
      change (∑ p ∈ Finset.univ, (if p = x then (1 : ZMod 3) else 0) * bit 3 (p i)) =
        bit 3 (x i)
      rw [Finset.sum_eq_single x]
      · simp [bit]
      · intro p _ hpx
        simp [hpx]
      · simp
