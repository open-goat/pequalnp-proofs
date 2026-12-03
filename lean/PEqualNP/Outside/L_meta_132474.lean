import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132474
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132474

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5511982077018045178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132474.wit (by decide +kernel)
