import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131164
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131164

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9619835655446102239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131164.wit (by decide +kernel)
