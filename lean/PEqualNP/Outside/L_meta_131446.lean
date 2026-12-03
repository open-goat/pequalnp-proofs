import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131446
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131446

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614317640680979387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131446.wit (by decide +kernel)
