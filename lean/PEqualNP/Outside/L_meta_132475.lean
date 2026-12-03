import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132475
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132475

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838266817403456499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132475.wit (by decide +kernel)
