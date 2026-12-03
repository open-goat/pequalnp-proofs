import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134474
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134474

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1998225215828134924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134474.wit (by decide +kernel)
