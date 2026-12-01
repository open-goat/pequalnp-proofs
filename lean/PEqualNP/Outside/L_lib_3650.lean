import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3650

def relation : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p =>
    ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1))

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x)
    (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def row (r : Nat) (i : Fin 4) : Bool := r.testBit i.val

def coefficients (p : Fin 4 → Bool) : ZMod 2 :=
  if p = row 0 ∨ p = row 2 ∨ p = row 3 then 1 else 0

lemma missing : row 1 ∉ relation := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma inHull : InHull 2 relation (row 1) := by
  refine ⟨coefficients, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

lemma unequal : hull 2 relation ≠ relation := by
  classical
  intro equal
  have in_hull : row 1 ∈ hull 2 relation :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inHull⟩
  exact missing (equal ▸ in_hull)

end PEqualNP.Outside.L_lib_3650

theorem PEqualNP.Outside.L_lib_3650 :
    (¬ (let rel : Finset (Fin 4 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1))
        let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 4 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
          @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
            Finset.univ
        hull 2 rel = rel)) := by
  exact PEqualNP.Outside.L_lib_3650.unequal
