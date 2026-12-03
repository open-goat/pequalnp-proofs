import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133045
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133045

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834274606941550581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133045.wit (by decide +kernel)
