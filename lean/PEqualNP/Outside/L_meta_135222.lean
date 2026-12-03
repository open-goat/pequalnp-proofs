import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135222_aux

theorem PEqualNP.Outside.L_meta_135222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9867536869199428531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135222_aux.witness (by decide +kernel)
