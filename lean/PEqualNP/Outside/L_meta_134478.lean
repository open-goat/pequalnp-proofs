import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134478
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134478

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71963589010762368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134478.wit (by decide +kernel)
