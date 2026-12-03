import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132434
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132434

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444766017948068008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132434.wit (by decide +kernel)
