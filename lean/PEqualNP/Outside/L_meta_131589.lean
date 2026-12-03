import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131589
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131589

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8106268770583735404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131589.wit (by decide +kernel)
