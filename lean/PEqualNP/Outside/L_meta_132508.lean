import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132508
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132508

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1113515493186338880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132508.wit (by decide +kernel)
