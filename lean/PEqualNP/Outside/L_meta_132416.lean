import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132416
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132416

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306847697439537661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132416.wit (by decide +kernel)
