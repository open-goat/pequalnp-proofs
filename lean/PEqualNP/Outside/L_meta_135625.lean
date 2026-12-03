import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135625_aux

theorem PEqualNP.Outside.L_meta_135625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48131855796596736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135625_aux.witness (by decide +kernel)
