import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132384
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132384

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3471990319890493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132384.wit (by decide +kernel)
