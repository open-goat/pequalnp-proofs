import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132457
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132457

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230005033659646081 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132457.wit (by decide +kernel)
