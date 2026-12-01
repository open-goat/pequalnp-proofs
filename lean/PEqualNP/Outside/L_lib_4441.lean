import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4441 :
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel := by
  intro bit InHull hull rel
  have key : ∀ p ∈ rel, (∑ i : Fin 4, bit 3 (p i)) = 2 := by
    simp only [rel, bit]
    decide
  have back : ∀ x : Fin 4 → Bool, (∑ i : Fin 4, bit 3 (x i)) = 2 → x ∈ rel := by
    simp only [rel, bit]
    decide
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [hx]
    · intro i
      simp [ite_mul, hx]
  · rintro ⟨c, h1, h2⟩
    apply back
    calc (∑ i : Fin 4, bit 3 (x i)) = ∑ i : Fin 4, ∑ p ∈ rel, c p * bit 3 (p i) := by
          simp only [h2]
      _ = ∑ p ∈ rel, c p * ∑ i : Fin 4, bit 3 (p i) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = ∑ p ∈ rel, c p * 2 := Finset.sum_congr rfl (fun p hp => by rw [key p hp])
      _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]
