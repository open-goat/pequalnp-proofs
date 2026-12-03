import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 10]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134557_aux

theorem PEqualNP.Outside.L_meta_134557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689562934477837808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134557_aux.witness (by decide +kernel)
