import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134395
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134395

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217055831634258088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134395.wit (by decide +kernel)
