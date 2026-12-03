import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132495
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132495

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221781836770839620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132495.wit (by decide +kernel)
