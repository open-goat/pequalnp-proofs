import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131494
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131494

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216457916453159934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131494.wit (by decide +kernel)
