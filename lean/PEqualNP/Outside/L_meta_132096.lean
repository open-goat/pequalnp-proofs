import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132096_aux

theorem PEqualNP.Outside.L_meta_132096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18033725729090812723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132096_aux.witness (by decide +kernel)
