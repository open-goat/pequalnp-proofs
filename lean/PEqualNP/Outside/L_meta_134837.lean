import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134837_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134837_aux

theorem PEqualNP.Outside.L_meta_134837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16864549451612536927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134837_aux.witness (by decide +kernel)
