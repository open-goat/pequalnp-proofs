import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135612_aux

theorem PEqualNP.Outside.L_meta_135612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5506916546211016864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135612_aux.witness (by decide +kernel)
