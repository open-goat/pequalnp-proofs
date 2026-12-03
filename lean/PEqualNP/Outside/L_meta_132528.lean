import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132528
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132528

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608477256319135980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132528.wit (by decide +kernel)
