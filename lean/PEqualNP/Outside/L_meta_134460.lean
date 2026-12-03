import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134460
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134460

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738539468634263301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134460.wit (by decide +kernel)
