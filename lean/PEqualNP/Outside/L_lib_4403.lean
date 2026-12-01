import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4403

def bitH : Bool → ZMod 2 := fun v => if v then 1 else 0

def relF : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))

def InHullF (R : Finset (Fin 3 → Bool)) (x : Fin 3 → Bool) : Prop :=
  ∃ c : (Fin 3 → Bool) → ZMod 2,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitH (p i)) = bitH (x i)

noncomputable def hullF : Finset (Fin 3 → Bool) :=
  @Finset.filter (Fin 3 → Bool) (fun x => InHullF relF x) (fun x => Classical.propDecidable (InHullF relF x))
    Finset.univ

def p0 : Fin 3 → Bool := fun _ => false
def p2 : Fin 3 → Bool := fun i => i = 1
def p3 : Fin 3 → Bool := fun i => i ≠ 2
def xt : Fin 3 → Bool := fun i => i = 0
def cc : (Fin 3 → Bool) → ZMod 2 := fun p => if p = p0 ∨ p = p2 ∨ p = p3 then 1 else 0

theorem xt_mem_hullF : xt ∈ hullF := by
  classical
  rw [hullF, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [InHullF]
  refine ⟨cc, ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> simp only [bitH] <;> decide

theorem xt_not_mem_relF : xt ∉ relF := by
  unfold relF
  decide

theorem relF_ne_hullF : relF ≠ hullF := by
  intro h
  have hx : xt ∈ hullF := xt_mem_hullF
  rw [← h] at hx
  exact xt_not_mem_relF hx

end PEqualNP.Outside.L_lib_4403

theorem PEqualNP.Outside.L_lib_4403 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  change PEqualNP.Outside.L_lib_4403.relF = PEqualNP.Outside.L_lib_4403.hullF at h
  exact PEqualNP.Outside.L_lib_4403.relF_ne_hullF h
