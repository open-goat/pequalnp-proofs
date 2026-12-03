import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134935_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134935_aux

theorem PEqualNP.Outside.L_meta_134935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969798814754735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134935_aux.witness (by decide +kernel)
