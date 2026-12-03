import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132419_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [15, 7]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132419_aux

theorem PEqualNP.Outside.L_meta_132419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852469707428268544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132419_aux.witness (by decide +kernel)
