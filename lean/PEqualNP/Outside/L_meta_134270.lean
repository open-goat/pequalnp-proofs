import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134270_aux

theorem PEqualNP.Outside.L_meta_134270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428799312738649156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134270_aux.witness (by decide +kernel)
