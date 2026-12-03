import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134190_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134190_aux

theorem PEqualNP.Outside.L_meta_134190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6182416205526039290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134190_aux.witness (by decide +kernel)
