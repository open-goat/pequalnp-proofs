import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131442
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131442

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8390207140005989376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131442.wit (by decide +kernel)
