import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133081
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133081

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527614524027416848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133081.wit (by decide +kernel)
