import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132365
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132365

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872317016482994112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132365.wit (by decide +kernel)
