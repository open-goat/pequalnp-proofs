import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131454
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131454

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433534339436380113 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131454.wit (by decide +kernel)
