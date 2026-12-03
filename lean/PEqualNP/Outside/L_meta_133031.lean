import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133031
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133031

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700834761669335891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133031.wit (by decide +kernel)
