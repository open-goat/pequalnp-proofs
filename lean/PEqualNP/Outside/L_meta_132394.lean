import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132394
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132394

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254756217207442447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132394.wit (by decide +kernel)
