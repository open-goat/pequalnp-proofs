import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_lib_4574

def pa : Fin 5 → Bool := fun _ => false
def pb : Fin 5 → Bool := fun i => decide (i = 0)
def pd : Fin 5 → Bool := fun i => decide (i = 1)
def px : Fin 5 → Bool := fun i => decide (i = 0 ∨ i = 1)

end PEqualNP.Outside.L_lib_4574

theorem PEqualNP.Outside.L_lib_4574 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 10, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  extract_lets bit InHull hull rel at h
  have mem : ∀ p : Fin 5 → Bool, p ∈ rel ↔
      (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
        ({0, 1, 2, 4, 5, 6, 10, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) := by
    intro p
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hsub : ({L_lib_4574.pa, L_lib_4574.pb, L_lib_4574.pd} : Finset (Fin 5 → Bool)) ⊆ rel := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [mem] <;> decide
  have key : ∀ f : (Fin 5 → Bool) → ZMod 3,
      (∀ p, p ≠ L_lib_4574.pa → p ≠ L_lib_4574.pb → p ≠ L_lib_4574.pd → f p = 0) →
      ∑ p ∈ rel, f p = f L_lib_4574.pa + (f L_lib_4574.pb + f L_lib_4574.pd) := by
    intro f hf
    rw [← Finset.sum_subset hsub (fun p _ hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact hf p hp.1 hp.2.1 hp.2.2)]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  let c : (Fin 5 → Bool) → ZMod 3 := fun p =>
    if p = L_lib_4574.pa then 2 else if p = L_lib_4574.pb ∨ p = L_lib_4574.pd then 1 else 0
  have hc0 : ∀ p, p ≠ L_lib_4574.pa → p ≠ L_lib_4574.pb → p ≠ L_lib_4574.pd → c p = 0 := by
    intro p h1 h2 h3
    simp only [c, h1, h2, h3, or_self, ite_false]
  have hx : L_lib_4574.px ∈ hull 3 rel := by
    simp only [hull, InHull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨c, ?_, fun i => ?_⟩
    · rw [key c hc0]
      decide
    · rw [key (fun p => c p * bit 3 (p i)) (fun p h1 h2 h3 => by rw [hc0 p h1 h2 h3, zero_mul])]
      revert i
      simp only [c, bit]
      decide
  have hn : L_lib_4574.px ∉ rel := by
    rw [mem]
    decide
  rw [← h] at hx
  exact hn hx
