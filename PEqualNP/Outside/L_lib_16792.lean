import PEqualNP.Defs

set_option maxRecDepth 1000000

theorem PEqualNP.Outside.L_lib_16792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14607918049004994645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  decide