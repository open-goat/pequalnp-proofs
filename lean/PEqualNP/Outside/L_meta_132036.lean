import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132036
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132036

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152696311133119024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132036.wit (by decide +kernel)
