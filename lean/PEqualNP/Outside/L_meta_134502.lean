import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134502_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134502_aux

theorem PEqualNP.Outside.L_meta_134502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18168121379012096562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134502_aux.witness (by decide +kernel)
