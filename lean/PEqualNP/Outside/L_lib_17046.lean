import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (42810687834618104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
