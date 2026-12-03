import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132407
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132407

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465774028452812117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132407.wit (by decide +kernel)
