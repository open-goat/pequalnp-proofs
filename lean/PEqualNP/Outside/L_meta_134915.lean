import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134915
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134915

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723426012140675308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134915.wit (by decide +kernel)
