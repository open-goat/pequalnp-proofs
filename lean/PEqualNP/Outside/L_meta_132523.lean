import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132523
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132523

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822986007525977668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132523.wit (by decide +kernel)
