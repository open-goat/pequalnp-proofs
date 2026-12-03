import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134188_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134188_aux

theorem PEqualNP.Outside.L_meta_134188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689309077716602784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134188_aux.witness (by decide +kernel)
