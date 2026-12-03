import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135614_aux

theorem PEqualNP.Outside.L_meta_135614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (427354807648273476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135614_aux.witness (by decide +kernel)
