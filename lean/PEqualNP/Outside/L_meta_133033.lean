import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133033
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [8]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133033

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4027048070368784576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133033.wit (by decide +kernel)
