import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134533

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [13]⟩,
    ⟨.or, [6, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134533

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_134533 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157312738597024725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay L_meta_134533.witness
  decide +kernel
