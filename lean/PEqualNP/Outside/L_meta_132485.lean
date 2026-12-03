import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132485_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132485_aux

theorem PEqualNP.Outside.L_meta_132485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996645733927783050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132485_aux.witness (by decide +kernel)
