import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133003_aux

theorem PEqualNP.Outside.L_meta_133003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444764336308123511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133003_aux.witness (by decide +kernel)
