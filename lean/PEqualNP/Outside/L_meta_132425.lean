import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132425_aux

theorem PEqualNP.Outside.L_meta_132425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107701389427535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132425_aux.witness (by decide +kernel)
