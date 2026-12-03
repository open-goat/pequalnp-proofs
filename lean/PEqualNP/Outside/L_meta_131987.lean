import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131987
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131987

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867447383218598434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131987.wit (by decide +kernel)
