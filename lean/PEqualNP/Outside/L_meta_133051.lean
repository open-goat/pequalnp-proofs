import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133051
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133051

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684224476056167588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133051.wit (by decide +kernel)
