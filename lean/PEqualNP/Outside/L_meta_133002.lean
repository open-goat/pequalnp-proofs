import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133002_aux

theorem PEqualNP.Outside.L_meta_133002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726507241730085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133002_aux.witness (by decide +kernel)
