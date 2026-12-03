import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134866_aux

theorem PEqualNP.Outside.L_meta_134866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022178444058837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134866_aux.witness (by decide +kernel)
