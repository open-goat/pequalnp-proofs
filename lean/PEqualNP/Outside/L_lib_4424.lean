import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4424 : let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel := by
  intro bit InHull hull rel
  have h : rel = ∅ := by
    ext x
    simp [rel]
  rw [h]
  symm
  have key : ∀ x, ¬ InHull 4 ∅ x := by
    rintro x ⟨c, h0, -⟩
    rw [Finset.sum_empty] at h0
    exact absurd h0 (by decide)
  clear_value InHull
  exact @Finset.filter_false_of_mem _ (fun x => InHull 4 ∅ x) (fun x => Classical.propDecidable (InHull 4 ∅ x)) _ (fun x _ => key x)
