import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135109_aux

theorem PEqualNP.Outside.L_meta_135109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14469441698608840591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135109_aux.witness (by decide +kernel)
