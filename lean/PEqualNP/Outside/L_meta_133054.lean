import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133054_aux

theorem PEqualNP.Outside.L_meta_133054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739039253496574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133054_aux.witness (by decide +kernel)
