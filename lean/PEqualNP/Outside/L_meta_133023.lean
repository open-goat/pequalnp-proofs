import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133023_aux

theorem PEqualNP.Outside.L_meta_133023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169750325745100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133023_aux.witness (by decide +kernel)
