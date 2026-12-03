import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3505 :
let rel : Finset (Fin 1 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 1 → Bool) → (Fin 1 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 1 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 1 → Bool) → Finset (Fin 1 → Bool) := fun k R =>
  @Finset.filter (Fin 1 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel := by
  intro rel bit InHull hull
  have hr : rel = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    simp
  rw [hr]
  apply Finset.eq_univ_of_forall
  intro x
  show x ∈ @Finset.filter (Fin 1 → Bool) (fun x => InHull 2 Finset.univ x) (fun x => Classical.propDecidable (InHull 2 Finset.univ x)) Finset.univ
  refine (@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 2 Finset.univ x)) _ _).2 ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    simp
