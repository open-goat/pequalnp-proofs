import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131505
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131505

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369761733560524748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131505.wit (by decide +kernel)
