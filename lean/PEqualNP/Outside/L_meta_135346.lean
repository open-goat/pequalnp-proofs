import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135346_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135346_aux

theorem PEqualNP.Outside.L_meta_135346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4215152004163043392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135346_aux.witness (by decide +kernel)
