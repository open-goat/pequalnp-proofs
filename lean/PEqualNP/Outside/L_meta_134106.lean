import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134106_aux

theorem PEqualNP.Outside.L_meta_134106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216360656364690833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134106_aux.witness (by decide +kernel)
