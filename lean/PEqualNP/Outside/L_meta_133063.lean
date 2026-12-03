import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133063
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133063

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970142560173756757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133063.wit (by decide +kernel)
