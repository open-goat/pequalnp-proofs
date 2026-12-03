import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [6, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133126_aux

theorem PEqualNP.Outside.L_meta_133126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419899089280864529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133126_aux.witness (by decide +kernel)
