import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134006
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134006

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8495044130016862368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134006.wit (by decide +kernel)
