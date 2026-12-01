import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4734

private def x0 : Fin 6 → Bool := fun i => Nat.testBit 6 i.val
private def p0 : Fin 6 → Bool := fun i => Nat.testBit 0 i.val
private def p1 : Fin 6 → Bool := fun i => Nat.testBit 2 i.val
private def p2 : Fin 6 → Bool := fun i => Nat.testBit 4 i.val

private def c0 : (Fin 6 → Bool) → ZMod 2 := fun p =>
  if p = p0 then (1 : ZMod 2) else if p = p1 then (1 : ZMod 2) else if p = p2 then (1 : ZMod 2) else 0

theorem _root_.PEqualNP.Outside.L_lib_4734 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have hsub : ({p0, p1, p2} : Finset (Fin 6 → Bool)) ⊆ Finset.univ.filter (fun p : Fin 6 → Bool =>
      ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hmem : x0 ∈ Finset.univ.filter (fun p : Fin 6 → Bool =>
      ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try simp only [eq_self_iff_true] at hsub
    refine ⟨c0, ?_, ?_⟩
    · rw [← Finset.sum_subset hsub (fun p _ hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [c0, hp.1, hp.2.1, hp.2.2])]
      decide
    · intro i
      rw [← Finset.sum_subset hsub (fun p _ hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [c0, hp.1, hp.2.1, hp.2.2])]
      revert i
      decide
  revert hmem
  decide

end PEqualNP.Outside.L_lib_4734
