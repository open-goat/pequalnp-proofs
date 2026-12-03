import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134013
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134013

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364813627211382984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134013.wit (by decide +kernel)
