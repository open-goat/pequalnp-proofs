import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134429
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134429

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3062175398356502728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134429.wit (by decide +kernel)
