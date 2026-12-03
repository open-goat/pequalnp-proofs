import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134645_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134645_aux

theorem PEqualNP.Outside.L_meta_134645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13542042235980020908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134645_aux.witness (by decide +kernel)
