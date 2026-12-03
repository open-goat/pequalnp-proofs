import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134896_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134896_aux

theorem PEqualNP.Outside.L_meta_134896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (129761922828075914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134896_aux.witness (by decide +kernel)
