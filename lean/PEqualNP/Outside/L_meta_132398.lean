import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132398
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132398

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811005691533426828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132398.wit (by decide +kernel)
