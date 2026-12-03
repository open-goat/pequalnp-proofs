import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5268 :
  ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  dsimp only
  rintro ⟨i, j, hij, h⟩
  fin_cases i <;> fin_cases j
  · -- pair 0 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 0 1
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 0 == p 1) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 2) || decide (k = 3)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 0) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 0 2
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 0 == p 2) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 2) then (3 : ZMod 4) else if p = fun k => decide (k = 0) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 0 3
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 0 == p 3) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 3) then (3 : ZMod 4) else if p = fun k => decide (k = 0) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 0 4
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 0 == p 4) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 2) || decide (k = 4) then (1 : ZMod 4) else if p = fun k => decide (k = 2) || decide (k = 4) then (3 : ZMod 4) else if p = fun k => decide (k = 0) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 0 5
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 0 == p 5) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 2) || decide (k = 3)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 0) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 1 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 1 1
    exfalso
    exact absurd hij (by decide)
  · -- pair 1 2
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 1 == p 2) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 2) then (3 : ZMod 4) else if p = fun k => decide (k = 1) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 1 3
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 1 == p 3) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 3) then (3 : ZMod 4) else if p = fun k => decide (k = 1) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 1 4
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 1 == p 4) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 1) || decide (k = 2) || decide (k = 3)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 1) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 1) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 1 5
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 1 == p 5) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 1) || decide (k = 2) || decide (k = 4) then (1 : ZMod 4) else if p = fun k => decide (k = 1) || decide (k = 2) || decide (k = 4) then (3 : ZMod 4) else if p = fun k => decide (k = 1) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 2 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 2 1
    exfalso
    exact absurd hij (by decide)
  · -- pair 2 2
    exfalso
    exact absurd hij (by decide)
  · -- pair 2 3
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 2 == p 3) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1) || decide (k = 2)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 2) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 2 4
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 2 == p 4) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1) || decide (k = 2)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 2) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 2 5
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 2 == p 5) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1) || decide (k = 2)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 2) then (1 : ZMod 4) else if p = fun k => decide (k = 2) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 3 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 3 1
    exfalso
    exact absurd hij (by decide)
  · -- pair 3 2
    exfalso
    exact absurd hij (by decide)
  · -- pair 3 3
    exfalso
    exact absurd hij (by decide)
  · -- pair 3 4
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 3 == p 4) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1) || decide (k = 3)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 3) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 3 5
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 3 == p 5) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 1) || decide (k = 3)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 1) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 0) || decide (k = 3) then (1 : ZMod 4) else if p = fun k => decide (k = 3) then (3 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 4 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 4 1
    exfalso
    exact absurd hij (by decide)
  · -- pair 4 2
    exfalso
    exact absurd hij (by decide)
  · -- pair 4 3
    exfalso
    exact absurd hij (by decide)
  · -- pair 4 4
    exfalso
    exact absurd hij (by decide)
  · -- pair 4 5
    let S : Finset (Fin 6 → Bool) := ((Finset.univ : Finset (Fin 6 → Bool)).filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))).filter (fun p => (p 4 == p 5) == false)
    have hf : ∀ x, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      simpa [S] using h false
    let x : Fin 6 → Bool := fun k => decide (k = 0) || decide (k = 2) || decide (k = 4)
    have hxS : x ∉ S := by decide
    have hR : ∃ c : (Fin 6 → Bool) → ZMod 4,
        (∑ p ∈ S, c p) = 1 ∧
        ∀ k : Fin 6, (∑ p ∈ S, c p * (if p k then (1 : ZMod 4) else 0)) = (if x k then 1 else 0) := by
      refine ⟨fun p => if p = fun k => decide (k = 0) || decide (k = 1) || decide (k = 2) || decide (k = 4) then (1 : ZMod 4) else if p = fun k => decide (k = 1) || decide (k = 2) || decide (k = 4) then (3 : ZMod 4) else if p = fun k => decide (k = 2) || decide (k = 4) then (1 : ZMod 4) else 0, ?_, ?_⟩
      · decide
      · intro k; fin_cases k <;> decide
    exact hxS ((hf x).2 hR)
  · -- pair 5 0
    exfalso
    exact absurd hij (by decide)
  · -- pair 5 1
    exfalso
    exact absurd hij (by decide)
  · -- pair 5 2
    exfalso
    exact absurd hij (by decide)
  · -- pair 5 3
    exfalso
    exact absurd hij (by decide)
  · -- pair 5 4
    exfalso
    exact absurd hij (by decide)
  · -- pair 5 5
    exfalso
    exact absurd hij (by decide)
