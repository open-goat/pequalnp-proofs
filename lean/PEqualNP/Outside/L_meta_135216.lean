import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135216_aux

theorem PEqualNP.Outside.L_meta_135216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799493848051213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135216_aux.witness (by decide +kernel)
