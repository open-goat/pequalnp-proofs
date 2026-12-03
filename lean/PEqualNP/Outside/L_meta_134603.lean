import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134603_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134603_aux

theorem PEqualNP.Outside.L_meta_134603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445897517060631055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134603_aux.witness (by decide +kernel)
