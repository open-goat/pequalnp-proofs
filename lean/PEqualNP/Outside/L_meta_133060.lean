import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133060
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133060

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3323074368658319872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133060.wit (by decide +kernel)
