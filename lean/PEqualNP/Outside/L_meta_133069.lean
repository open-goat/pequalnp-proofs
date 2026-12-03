import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133069_aux

theorem PEqualNP.Outside.L_meta_133069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16105118353516920912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133069_aux.witness (by decide +kernel)
