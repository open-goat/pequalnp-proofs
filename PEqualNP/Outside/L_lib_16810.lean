import PEqualNP.Defs

set_option maxRecDepth 1000000

theorem PEqualNP.Outside.L_lib_16810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18162158801371756543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  decide