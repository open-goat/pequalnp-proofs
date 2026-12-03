import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132366
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132366

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6908469946733330560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132366.wit (by decide +kernel)
