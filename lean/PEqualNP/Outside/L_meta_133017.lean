import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133017_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.not, [16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133017_aux

theorem PEqualNP.Outside.L_meta_133017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374862401542558643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133017_aux.witness (by decide +kernel)
