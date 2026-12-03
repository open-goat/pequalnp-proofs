import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132424
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132424

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18359148183358887253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132424.wit (by decide +kernel)
