import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132374
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132374

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459739456700992524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132374.wit (by decide +kernel)
