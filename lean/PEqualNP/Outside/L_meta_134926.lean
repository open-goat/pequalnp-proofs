import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134926_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134926_aux

theorem PEqualNP.Outside.L_meta_134926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048803392794109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134926_aux.witness (by decide +kernel)
