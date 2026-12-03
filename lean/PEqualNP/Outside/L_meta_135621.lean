import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135621_aux

theorem PEqualNP.Outside.L_meta_135621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446198966027161658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135621_aux.witness (by decide +kernel)
