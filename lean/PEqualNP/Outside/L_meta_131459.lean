import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131459
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131459

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493484348222516428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131459.wit (by decide +kernel)
