import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133998
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133998

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294098314508892923 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133998.wit (by decide +kernel)
