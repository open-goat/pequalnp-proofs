import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132355
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132355

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4882029470951473136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132355.wit (by decide +kernel)
