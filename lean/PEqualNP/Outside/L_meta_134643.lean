import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_134643 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472539197177651264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩,
      ⟨.or, [1, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [6]⟩,
      ⟨.and, [2, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩,
      ⟨.and, [13, 14]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [15, 16]⟩,
      ⟨.and, [9, 17]⟩], 18⟩
  decide +kernel
