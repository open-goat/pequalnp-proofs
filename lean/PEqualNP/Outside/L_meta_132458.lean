import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132458
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132458

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432758693810032730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132458.wit (by decide +kernel)
