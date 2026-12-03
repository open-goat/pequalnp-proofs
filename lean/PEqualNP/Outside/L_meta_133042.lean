import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133042_aux

theorem PEqualNP.Outside.L_meta_133042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339271381824766047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133042_aux.witness (by decide +kernel)
