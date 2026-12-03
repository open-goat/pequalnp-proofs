import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134886_aux

theorem PEqualNP.Outside.L_meta_134886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15638073875553530879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134886_aux.witness (by decide +kernel)
