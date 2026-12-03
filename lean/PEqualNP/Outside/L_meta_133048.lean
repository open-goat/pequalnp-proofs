import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_133048_aux

theorem PEqualNP.Outside.L_meta_133048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375530921450751047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133048_aux.witness (by decide +kernel)
