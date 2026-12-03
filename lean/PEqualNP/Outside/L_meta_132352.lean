import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132352
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132352

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681860936986535796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132352.wit (by decide +kernel)
