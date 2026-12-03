import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132500
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132500

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373747496742354949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132500.wit (by decide +kernel)
