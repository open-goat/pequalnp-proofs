import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132392
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132392

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320910632592085008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132392.wit (by decide +kernel)
