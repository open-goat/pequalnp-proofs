import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132376_aux

theorem PEqualNP.Outside.L_meta_132376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14472786600363401393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132376_aux.witness (by decide +kernel)
