import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134443
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134443

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316419995543796464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134443.wit (by decide +kernel)
