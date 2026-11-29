import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_72917

def a (i j : ℕ) : Gate := ⟨GateOp.and, [i, j]⟩
def o (i j : ℕ) : Gate := ⟨GateOp.or, [i, j]⟩

def witness : Circuit where
  gates := [
    o 5 6,
    o 10 7,
    o 11 8,
    o 10 9,
    o 7 8,
    o 7 9,
    o 1 2,
    a 0 14,
    a 16 12,
    a 3 13,
    a 4 15,
    o 17 18,
    o 19 20,
    o 21 22
  ]
  output := 23

end PEqualNP.Outside.L_meta_72917

open PEqualNP.Outside.L_meta_72917 in
theorem PEqualNP.Outside.L_meta_72917 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609964 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [Monotone2, witness, a, o]
  · intro j hj i hi
    have hj14 : j < 14 := by simpa [witness] using hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [NestedCover.gateAt, witness, a, o] <;> omega
  · decide
  · intro u v
    fin_cases u <;> fin_cases v <;> decide +kernel
