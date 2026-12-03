import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135505_aux

theorem PEqualNP.Outside.L_meta_135505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925638198632202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135505_aux.witness (by decide +kernel)
