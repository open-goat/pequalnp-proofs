import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134628_aux

theorem PEqualNP.Outside.L_meta_134628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15984269809142661171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134628_aux.witness (by decide +kernel)
