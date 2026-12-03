import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132459
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132459

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13776665212057848836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132459.wit (by decide +kernel)
