import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132409
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132409

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325348280964022271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132409.wit (by decide +kernel)
