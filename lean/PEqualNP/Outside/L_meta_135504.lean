import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135504_aux

theorem PEqualNP.Outside.L_meta_135504 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441149900275115236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_135504_aux.witness (by decide +kernel)
