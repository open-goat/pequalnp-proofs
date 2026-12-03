import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134909_aux

theorem PEqualNP.Outside.L_meta_134909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446697893516509443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134909_aux.witness (by decide +kernel)
