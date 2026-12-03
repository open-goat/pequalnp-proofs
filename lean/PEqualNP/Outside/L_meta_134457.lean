import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134457
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134457

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519401856625803256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134457.wit (by decide +kernel)
