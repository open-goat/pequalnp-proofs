import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132391
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132391

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313109537514062595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132391.wit (by decide +kernel)
