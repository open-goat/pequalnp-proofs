import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134007
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134007

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259629878041366655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134007.wit (by decide +kernel)
