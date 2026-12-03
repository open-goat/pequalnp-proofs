import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132395
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [9]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132395

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12749709604003263487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132395.wit (by decide +kernel)
