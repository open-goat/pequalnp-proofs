import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131453
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131453

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838271172487253777 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131453.wit (by decide +kernel)
