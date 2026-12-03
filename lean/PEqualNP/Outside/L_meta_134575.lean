import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134575_aux

theorem PEqualNP.Outside.L_meta_134575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682036863088500816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134575_aux.witness (by decide +kernel)
