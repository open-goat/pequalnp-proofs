import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133106
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133106

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216213932329078286 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133106.wit (by decide +kernel)
