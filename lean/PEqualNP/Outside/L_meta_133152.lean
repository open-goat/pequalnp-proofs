import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133152_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133152_aux

theorem PEqualNP.Outside.L_meta_133152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18159714862538978420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133152_aux.witness (by decide +kernel)
