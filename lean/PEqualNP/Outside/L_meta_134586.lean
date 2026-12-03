import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134586_aux

theorem PEqualNP.Outside.L_meta_134586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868138153117543048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134586_aux.witness (by decide +kernel)
