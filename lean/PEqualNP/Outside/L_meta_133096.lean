import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133096_aux

theorem PEqualNP.Outside.L_meta_133096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10078919450525172567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133096_aux.witness (by decide +kernel)
