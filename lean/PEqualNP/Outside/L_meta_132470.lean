import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132470
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132470

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839764704422365327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132470.wit (by decide +kernel)
