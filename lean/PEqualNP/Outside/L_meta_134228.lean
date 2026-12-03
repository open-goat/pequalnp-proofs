import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134228_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134228_aux

theorem PEqualNP.Outside.L_meta_134228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650270765875975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134228_aux.witness (by decide +kernel)
