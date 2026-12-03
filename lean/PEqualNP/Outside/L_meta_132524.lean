import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132524
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132524

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189034468481309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132524.wit (by decide +kernel)
