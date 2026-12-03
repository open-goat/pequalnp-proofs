import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132363
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132363

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302440873222230784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132363.wit (by decide +kernel)
