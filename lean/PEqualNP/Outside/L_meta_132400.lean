import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132400
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132400

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132400.wit (by decide +kernel)
