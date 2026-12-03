import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134025_aux

theorem PEqualNP.Outside.L_meta_134025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285960524893574421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134025_aux.witness (by decide +kernel)
