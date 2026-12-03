import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133007
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133007

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420064760262054128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133007.wit (by decide +kernel)
