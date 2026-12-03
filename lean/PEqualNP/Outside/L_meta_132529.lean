import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132529
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132529

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187273762280620032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132529.wit (by decide +kernel)
