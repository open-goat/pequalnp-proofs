import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132414
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132414

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17605947827464105710 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132414.wit (by decide +kernel)
