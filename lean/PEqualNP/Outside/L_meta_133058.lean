import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133058_aux

theorem PEqualNP.Outside.L_meta_133058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2300808346540457728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133058_aux.witness (by decide +kernel)
