import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131999
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131999

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11562861199786803440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131999.wit (by decide +kernel)
