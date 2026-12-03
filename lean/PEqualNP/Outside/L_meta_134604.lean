import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134604_aux

theorem PEqualNP.Outside.L_meta_134604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579316148815130112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134604_aux.witness (by decide +kernel)
