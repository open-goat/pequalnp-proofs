import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134427
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134427

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17581828644626552277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134427.wit (by decide +kernel)
