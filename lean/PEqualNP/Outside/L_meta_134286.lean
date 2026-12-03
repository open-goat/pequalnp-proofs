import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134286_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134286_aux

theorem PEqualNP.Outside.L_meta_134286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13329732391876203487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134286_aux.witness (by decide +kernel)
