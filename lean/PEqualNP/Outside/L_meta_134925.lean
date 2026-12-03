import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134925_aux

theorem PEqualNP.Outside.L_meta_134925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373748219856226474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134925_aux.witness (by decide +kernel)
