import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134543

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 11]⟩,
    ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩,
    ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134543

open PEqualNP.Outside.L_meta_134543 in
theorem PEqualNP.Outside.L_meta_134543 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3720029368167198960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay circuit (by decide +kernel)
