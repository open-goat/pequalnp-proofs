import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132408
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132408

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13975093031975616512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132408.wit (by decide +kernel)
