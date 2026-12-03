import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135607_aux

theorem PEqualNP.Outside.L_meta_135607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982336682443714432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135607_aux.witness (by decide +kernel)
