import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131965_aux

theorem PEqualNP.Outside.L_meta_131965 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066946397629128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131965_aux.witness (by decide +kernel)
