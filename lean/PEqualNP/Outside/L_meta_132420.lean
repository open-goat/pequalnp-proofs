import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132420
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132420

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522902275471236552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132420.wit (by decide +kernel)
