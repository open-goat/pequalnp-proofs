import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134541_aux

theorem PEqualNP.Outside.L_meta_134541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217242550308687043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134541_aux.witness (by decide +kernel)
