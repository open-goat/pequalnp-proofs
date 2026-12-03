import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132498
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132498

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211482554990540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132498.wit (by decide +kernel)
