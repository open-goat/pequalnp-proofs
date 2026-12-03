import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133061_aux

theorem PEqualNP.Outside.L_meta_133061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199955540490825856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133061_aux.witness (by decide +kernel)
