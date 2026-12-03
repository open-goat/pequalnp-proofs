import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133994
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133994

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322846724640902094 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133994.wit (by decide +kernel)
