import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 9]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135569_aux

theorem PEqualNP.Outside.L_meta_135569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16107219757157580807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135569_aux.witness (by decide +kernel)
