import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132364_aux

theorem PEqualNP.Outside.L_meta_132364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915058626019162111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132364_aux.witness (by decide +kernel)
