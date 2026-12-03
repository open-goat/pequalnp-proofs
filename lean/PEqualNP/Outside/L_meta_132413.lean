import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132413
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132413

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839492385644408558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132413.wit (by decide +kernel)
