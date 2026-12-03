import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132483
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132483

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230545594948669434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132483.wit (by decide +kernel)
