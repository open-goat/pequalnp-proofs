import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134934
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134934

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12264146432192941630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134934.wit (by decide +kernel)
