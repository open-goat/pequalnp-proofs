import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134057_aux

theorem PEqualNP.Outside.L_meta_134057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4608308315454372522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134057_aux.witness (by decide +kernel)
