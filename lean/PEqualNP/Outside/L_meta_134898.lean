import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134898_aux

theorem PEqualNP.Outside.L_meta_134898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739040786566348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134898_aux.witness (by decide +kernel)
