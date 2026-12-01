import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_3501

theorem reidx {b k : Nat} (R : Finset (Fin b → Bool)) (hR : ∀ p ∈ R, (fun i => !p i) ∈ R)
    (g : (Fin b → Bool) → ZMod k) :
    (∑ p ∈ R, g (fun i => !p i)) = ∑ p ∈ R, g p := by
  apply Finset.sum_nbij' (fun p i => !p i) (fun p i => !p i)
  · intro p hp; exact hR p hp
  · intro p hp; exact hR p hp
  · intro p _; funext i; simp
  · intro p _; funext i; simp
  · intro p _; rfl

end PEqualNP.Outside.L_lib_3501

theorem PEqualNP.Outside.L_lib_3501 : ∀ (b m : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin b → Bool) → (Fin b → Bool) → Prop := fun k R x =>
    ∃ c : (Fin b → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin b → Bool) → Finset (Fin b → Bool) := fun k R =>
    @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R) := by
  intro b m swap SC bit InHull hull R hR x hx
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨c, h1, h2⟩ := hx
  refine ⟨fun p => c (fun i => !p i), ?_, ?_⟩
  · rw [PEqualNP.Outside.L_lib_3501.reidx R hR c]; exact h1
  · intro i
    have key := PEqualNP.Outside.L_lib_3501.reidx R hR
      (fun q => c q * bit m (!q i))
    simp only [Bool.not_not] at key
    rw [key]
    have e : ∀ q : Fin b → Bool, c q * bit m (!q i) = c q - c q * bit m (q i) := by
      intro q; cases q i <;> simp [bit]
    simp only [e, Finset.sum_sub_distrib, h1, h2 i, swap]
    cases x i <;> simp [bit]
