import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133103
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133103

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4553208630649846384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133103.wit (by decide +kernel)
