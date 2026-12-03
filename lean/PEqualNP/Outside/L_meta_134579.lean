import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134579_aux

theorem PEqualNP.Outside.L_meta_134579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196760651250990024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134579_aux.witness (by decide +kernel)
