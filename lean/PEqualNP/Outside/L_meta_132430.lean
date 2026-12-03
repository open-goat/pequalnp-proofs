import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132430
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132430

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (130903452090896076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132430.wit (by decide +kernel)
