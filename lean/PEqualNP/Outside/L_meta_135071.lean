import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135071_aux

theorem PEqualNP.Outside.L_meta_135071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229779626840100544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135071_aux.witness (by decide +kernel)
