import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134899_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134899_aux

theorem PEqualNP.Outside.L_meta_134899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520850921034018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134899_aux.witness (by decide +kernel)
