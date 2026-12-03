import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133161_aux

theorem PEqualNP.Outside.L_meta_133161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16421218262704959373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133161_aux.witness (by decide +kernel)
