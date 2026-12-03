import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134805
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134805

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4965832298206342656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134805.wit (by decide +kernel)
