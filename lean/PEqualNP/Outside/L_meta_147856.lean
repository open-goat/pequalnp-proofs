import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147856

def wit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    { op := .and, inputs := [3, 2] },
    { op := .and, inputs := [0, 6] },
    { op := .not, inputs := [7] },
    { op := .and, inputs := [8, 5] },
    { op := .not, inputs := [9] }
  ]
  output := 10

end PEqualNP.Outside.L_meta_147856

theorem PEqualNP.Outside.L_meta_147856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390972223881215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_147856.wit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147856.wit]
  · decide
  · intro x
    revert x
    decide
