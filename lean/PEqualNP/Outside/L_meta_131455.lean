import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131455
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131455

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11556117207777776403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131455.wit (by decide +kernel)
