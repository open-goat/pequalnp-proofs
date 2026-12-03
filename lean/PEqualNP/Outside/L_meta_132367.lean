import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132367
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132367

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132367 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432449348534382341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132367.wit (by decide +kernel)
