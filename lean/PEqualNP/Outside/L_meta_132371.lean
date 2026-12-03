import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132371
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132371

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (409546778420716192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132371.wit (by decide +kernel)
