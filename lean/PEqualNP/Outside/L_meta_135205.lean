import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135205_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135205_aux

theorem PEqualNP.Outside.L_meta_135205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445714922168931669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135205_aux.witness (by decide +kernel)
