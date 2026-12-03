import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133085
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133085

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313455824983295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133085.wit (by decide +kernel)
