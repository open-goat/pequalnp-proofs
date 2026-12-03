import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133077_aux

theorem PEqualNP.Outside.L_meta_133077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642709798367587840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133077_aux.witness (by decide +kernel)
