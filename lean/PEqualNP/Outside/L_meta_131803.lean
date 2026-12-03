import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_131803 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1155737263591320298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply hasCircuitSize_of_colReplay (C := ⟨[
    ⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩,
    ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩,
    ⟨.or, [0, 10]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [12, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩)
  decide +kernel
