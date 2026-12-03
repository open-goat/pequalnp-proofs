import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132505
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132505

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791418353616666624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132505.wit (by decide +kernel)
