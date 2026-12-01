import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3501 : (∀ (b m : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin b → Bool) → (Fin b → Bool) → Prop := fun k R x =>
    ∃ c : (Fin b → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin b → Bool) → Finset (Fin b → Bool) := fun k R =>
    @Finset.filter (Fin b → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  ∀ R : Finset (Fin b → Bool), SwapClosed R → SwapClosed (hull m R)) := by
  intro b m swap SwapClosed bit InHull hull R hR x hx
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨c, hsum, hcoord⟩ := hx
  have hswap_invol : ∀ p : Fin b → Bool, swap (swap p) = p := by
    intro p; funext i; simp [swap]
  have hbit_not : ∀ v : Bool, bit m (!v) = 1 - bit m v := by
    intro v; cases v <;> simp [bit]
  refine ⟨fun p => c (swap p), ?_, ?_⟩
  · have h1 : (∑ p ∈ R, c (swap p)) = ∑ q ∈ R, c q := by
      refine Finset.sum_nbij' (fun p => swap p) (fun q => swap q)
        (fun p hp => hR p hp) (fun q hq => hR q hq)
        (fun p _ => hswap_invol p) (fun q _ => hswap_invol q) (fun _ _ => rfl)
    exact h1.trans hsum
  · intro i
    have h1 : (∑ p ∈ R, c (swap p) * bit m (p i)) = ∑ q ∈ R, c q * bit m ((swap q) i) := by
      refine Finset.sum_nbij' (fun p => swap p) (fun q => swap q)
        (fun p hp => hR p hp) (fun q hq => hR q hq)
        (fun p _ => hswap_invol p) (fun q _ => hswap_invol q) ?_
      intro p _
      simp [hswap_invol]
    rw [h1]
    have h2 : (∑ q ∈ R, c q * bit m ((swap q) i)) = ∑ q ∈ R, (c q - c q * bit m (q i)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      change c q * bit m (!q i) = c q - c q * bit m (q i)
      rw [hbit_not, mul_sub, mul_one]
    rw [h2, Finset.sum_sub_distrib, hsum, hcoord i]
    exact (hbit_not (x i)).symm
