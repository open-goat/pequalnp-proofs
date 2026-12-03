import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132373
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132373

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6003952860525032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132373.wit (by decide +kernel)
