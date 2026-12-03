import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134100_aux

theorem PEqualNP.Outside.L_meta_134100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149064788031111152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134100_aux.witness (by decide +kernel)
