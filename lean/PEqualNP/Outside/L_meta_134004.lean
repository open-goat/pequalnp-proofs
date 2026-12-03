import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134004_aux

theorem PEqualNP.Outside.L_meta_134004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17277478353481303301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134004_aux.witness (by decide +kernel)
