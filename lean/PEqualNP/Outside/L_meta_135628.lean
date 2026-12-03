import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135628_aux

theorem PEqualNP.Outside.L_meta_135628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66053891198419714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135628_aux.witness (by decide +kernel)
