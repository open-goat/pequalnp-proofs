import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133065
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133065

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771803234593484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133065.wit (by decide +kernel)
