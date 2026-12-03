import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132378
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132378

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612466412408979584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132378.wit (by decide +kernel)
