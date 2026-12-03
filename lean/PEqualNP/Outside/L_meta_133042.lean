import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133042
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133042

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339271381824766047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133042.wit (by decide +kernel)
