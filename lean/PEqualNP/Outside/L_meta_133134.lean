import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133134_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133134_aux

theorem PEqualNP.Outside.L_meta_133134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927622528260243251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133134_aux.witness (by decide +kernel)
