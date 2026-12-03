import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132349
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132349

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974344582899193343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132349.wit (by decide +kernel)
