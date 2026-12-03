import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134588_aux

theorem PEqualNP.Outside.L_meta_134588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077628894673620087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134588_aux.witness (by decide +kernel)
