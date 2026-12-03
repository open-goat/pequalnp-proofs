import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135281

open PEqualNP.CircuitLowerBounds

-- The inputs are wires 0 through 5; the gates append wires 6 through 18.
private def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135281

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_135281 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432283518508769299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_135281.witness (by decide +kernel)
