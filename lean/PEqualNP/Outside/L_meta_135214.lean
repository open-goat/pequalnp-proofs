import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135214_aux

theorem PEqualNP.Outside.L_meta_135214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611766938998486838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135214_aux.witness (by decide +kernel)
