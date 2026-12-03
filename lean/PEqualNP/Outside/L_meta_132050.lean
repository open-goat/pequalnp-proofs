import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132050_aux

theorem PEqualNP.Outside.L_meta_132050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132050_aux.witness (by decide +kernel)
