import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134000
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134000

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3964849925815990784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134000.wit (by decide +kernel)
