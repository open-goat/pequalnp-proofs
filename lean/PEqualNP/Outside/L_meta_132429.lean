import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132429
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132429

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9198721709308905480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132429.wit (by decide +kernel)
