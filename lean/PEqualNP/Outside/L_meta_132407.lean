import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132407_aux

theorem PEqualNP.Outside.L_meta_132407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465774028452812117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132407_aux.witness (by decide +kernel)
