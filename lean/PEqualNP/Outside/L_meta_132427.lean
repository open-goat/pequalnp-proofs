import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132427
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132427

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3332432827873442304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132427.wit (by decide +kernel)
