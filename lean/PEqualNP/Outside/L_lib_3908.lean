import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3908

abbrev Point := Fin 6 → Bool

def point (n : ℕ) : Point := fun i => n.testBit i.val

def rel : Finset Point :=
  Finset.univ.filter (fun p =>
    ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({0, 1, 2, 3, 6, 9, 10, 11, 14, 49, 52, 53, 54, 57, 60, 61, 62, 63} : Finset Nat)) ↔
    (0 : Nat) = 1)

def bit (v : Bool) : ZMod 2 := if v then 1 else 0

def inHull (R : Finset Point) (x : Point) : Prop :=
  ∃ c : Point → ZMod 2,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i)

noncomputable def hull (R : Finset Point) : Finset Point :=
  @Finset.filter Point (fun x => inHull R x) (fun x => Classical.propDecidable (inHull R x))
    Finset.univ

def delta (q p : Point) : ZMod 2 := if p = q then 1 else 0

theorem sum_delta (S : Finset Point) (q : Point) (hq : q ∈ S) :
    (∑ p ∈ S, delta q p) = 1 := by
  simp [delta, hq]

theorem sum_delta_mul (S : Finset Point) (q : Point) (hq : q ∈ S) (i : Fin 6) :
    (∑ p ∈ S, delta q p * bit (p i)) = bit (q i) := by
  simp_rw [delta, ite_mul, one_mul, zero_mul]
  simp [hq]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mem4 : point 4 ∈ rel := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mem7 : point 7 ∈ rel := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mem5 : point 5 ∈ rel := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem notMem6 : point 6 ∉ rel := by decide +kernel

theorem coord (i : Fin 6) : bit (point 4 i) + bit (point 7 i) - bit (point 5 i) = bit (point 6 i) :=
  (by decide +kernel : ∀ j : Fin 6, bit (point 4 j) + bit (point 7 j) - bit (point 5 j) = bit (point 6 j)) i

theorem inHull6 : inHull rel (point 6) := by
  let c : Point → ZMod 2 := fun p => delta (point 4) p + delta (point 7) p - delta (point 5) p
  refine ⟨c, ?_, ?_⟩
  · simp [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_delta, mem4, mem7, mem5]
  · intro i
    simpa [c, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_delta_mul, mem4, mem7, mem5] using coord i

theorem hull_ne : hull rel ≠ rel := by
  classical
  intro h
  have hh : point 6 ∈ hull rel := by
    rw [hull, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, inHull6⟩
  exact notMem6 (h ▸ hh)

end PEqualNP.Outside.L_lib_3908

theorem PEqualNP.Outside.L_lib_3908 : ¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 6, 9, 10, 11, 14, 49, 52, 53, 54, 57, 60, 61, 62, 63} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel) := by
  exact PEqualNP.Outside.L_lib_3908.hull_ne
