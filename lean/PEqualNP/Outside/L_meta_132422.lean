import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132422
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132422

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441678550334500526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132422.wit (by decide +kernel)
