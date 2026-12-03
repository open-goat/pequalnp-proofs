import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133013
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133013

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21447607667424892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133013.wit (by decide +kernel)
