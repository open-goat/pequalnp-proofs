import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132019
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132019

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172987793625362560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132019.wit (by decide +kernel)
