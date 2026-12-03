import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133990_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133990_aux

theorem PEqualNP.Outside.L_meta_133990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14253705900249281788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133990_aux.witness (by decide +kernel)
