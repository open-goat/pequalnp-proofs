import PEqualNP.Defs

set_option maxRecDepth 1000000

theorem PEqualNP.Outside.L_lib_16595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56295484711534 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  decide