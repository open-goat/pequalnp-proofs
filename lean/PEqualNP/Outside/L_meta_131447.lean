import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131447
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131447

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764164945183748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131447.wit (by decide +kernel)
