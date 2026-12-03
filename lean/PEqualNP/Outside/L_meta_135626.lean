import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135626_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135626_aux

theorem PEqualNP.Outside.L_meta_135626 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428776125992741631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135626_aux.witness (by decide +kernel)
