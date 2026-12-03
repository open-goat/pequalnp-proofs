import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133987
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133987

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13708109529357330600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133987.wit (by decide +kernel)
