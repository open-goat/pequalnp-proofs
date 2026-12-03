import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133416_aux

theorem PEqualNP.Outside.L_meta_133416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16351134169413857199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133416_aux.witness (by decide +kernel)
