import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134889_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 12]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134889_aux

theorem PEqualNP.Outside.L_meta_134889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139129007460250368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134889_aux.witness (by decide +kernel)
