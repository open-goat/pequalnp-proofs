import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132020
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [7]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132020

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230040056700141548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132020.wit (by decide +kernel)
