import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_135552 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196728492062685872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩,
      ⟨.not, [7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [6, 8]⟩,
      ⟨.not, [11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 13]⟩,
      ⟨.or, [9, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩ ?_
  decide +kernel
