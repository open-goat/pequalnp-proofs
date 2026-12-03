import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134801
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134801

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922111406081280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134801.wit (by decide +kernel)
