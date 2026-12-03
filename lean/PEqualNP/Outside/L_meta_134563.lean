import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134563_aux

theorem PEqualNP.Outside.L_meta_134563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442503132519984871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134563_aux.witness (by decide +kernel)
