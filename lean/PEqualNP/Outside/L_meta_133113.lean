import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133113_aux

theorem PEqualNP.Outside.L_meta_133113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167914218981691151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133113_aux.witness (by decide +kernel)
