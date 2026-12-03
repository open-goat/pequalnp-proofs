import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132423_aux

theorem PEqualNP.Outside.L_meta_132423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997089988604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132423_aux.witness (by decide +kernel)
