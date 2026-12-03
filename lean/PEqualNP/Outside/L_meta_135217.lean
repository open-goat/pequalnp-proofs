import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135217_aux

theorem PEqualNP.Outside.L_meta_135217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996739630791365043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135217_aux.witness (by decide +kernel)
