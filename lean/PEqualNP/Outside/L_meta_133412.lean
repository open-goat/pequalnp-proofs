import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133412
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133412

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862264008828374101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133412.wit (by decide +kernel)
