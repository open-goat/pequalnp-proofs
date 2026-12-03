import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134012
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134012

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834791823627521228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134012.wit (by decide +kernel)
