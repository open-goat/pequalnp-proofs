import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩,
    ⟨.not, [6]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [10, 11]⟩,
    ⟨.or, [3, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132280_aux

theorem PEqualNP.Outside.L_meta_132280 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095500553777248994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132280_aux.witness (by decide +kernel)
