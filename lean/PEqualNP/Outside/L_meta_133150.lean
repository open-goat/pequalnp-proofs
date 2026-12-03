import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133150_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133150_aux

theorem PEqualNP.Outside.L_meta_133150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446714270923146453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133150_aux.witness (by decide +kernel)
