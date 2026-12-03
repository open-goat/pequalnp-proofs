import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133014_aux

theorem PEqualNP.Outside.L_meta_133014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933482779187866352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133014_aux.witness (by decide +kernel)
