import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131591
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131591

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9103178907493923840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131591.wit (by decide +kernel)
