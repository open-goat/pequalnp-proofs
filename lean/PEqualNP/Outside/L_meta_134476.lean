import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134476
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134476

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899994506285862538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134476.wit (by decide +kernel)
