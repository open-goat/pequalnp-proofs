import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133999
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133999

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12308849954891424482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133999.wit (by decide +kernel)
