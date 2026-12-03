import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132475_aux

theorem PEqualNP.Outside.L_meta_132475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838266817403456499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132475_aux.witness (by decide +kernel)
