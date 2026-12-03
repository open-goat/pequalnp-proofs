import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131997
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131997

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1013010776231702506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131997.wit (by decide +kernel)
