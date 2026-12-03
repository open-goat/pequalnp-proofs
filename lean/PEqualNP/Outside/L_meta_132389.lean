import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132389
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132389

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11598428085950808064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132389.wit (by decide +kernel)
