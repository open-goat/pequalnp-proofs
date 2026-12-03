import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133997_aux

theorem PEqualNP.Outside.L_meta_133997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574421578098168832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133997_aux.witness (by decide +kernel)
