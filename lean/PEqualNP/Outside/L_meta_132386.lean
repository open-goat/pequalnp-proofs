import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132386

def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [8, 11]⟩,
    ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [9, 17]⟩]
  output := 18

end PEqualNP.Outside.L_meta_132386

theorem PEqualNP.Outside.L_meta_132386 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513860371962972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132386.witness (by decide +kernel)
