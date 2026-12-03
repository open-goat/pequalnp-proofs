import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134011_aux

theorem PEqualNP.Outside.L_meta_134011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144313832006545632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134011_aux.witness (by decide +kernel)
