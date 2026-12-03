import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133094
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133094

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1137949223832715002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133094.wit (by decide +kernel)
