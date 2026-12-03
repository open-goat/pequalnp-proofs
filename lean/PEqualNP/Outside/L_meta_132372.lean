import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132372
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132372

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086315984238444551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132372.wit (by decide +kernel)
