import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132404_aux

theorem PEqualNP.Outside.L_meta_132404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373276909975555533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132404_aux.witness (by decide +kernel)
