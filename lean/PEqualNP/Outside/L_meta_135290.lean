import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135290_aux

theorem PEqualNP.Outside.L_meta_135290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104732488953792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135290_aux.witness (by decide +kernel)
